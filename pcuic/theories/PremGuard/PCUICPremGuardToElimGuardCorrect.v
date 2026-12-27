(* Distributed under the terms of the MIT license. *)
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia Morphisms.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICAnnotatedTerm PCUICRecursionSyntax PCUICSize PCUICAnnotationSkeleton PCUICNamelessDef PCUICReflect PCUICOnFreeVars PCUICGuardSpecification PCUICInductiveRenaming
  PCUICCumulativitySpec PCUICInduction PCUICTyping PCUICSigmaCalculus PCUICUnivSubst PCUICLiftSubst PCUICClosed PCUICContextSubst PCUICCtxInst PCUICClosedTyp PCUICSubslet PCUICSubstCongr PCUICAlphaAdmissible PCUICGlobalEnv.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityUniformParameters PCUICSyntacticPositivityUniformParametersLemmas.
From MetaRocq.PCUIC.PremGuard Require Import PCUICPremGuardToElimGuard.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityEliminators PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require PCUICSyntacticPositivityEliminatorsCorrect.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilationSpecification PCUICGuardCompilationLemmas.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICOnFreeVarsConv PCUICRenameConv PCUICInstConv PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
Import PCUICFixElimGuardUniverses.
From MetaRocq.PCUIC.PremGuard Require PCUICFixPremGuard PCUICFixPremGuardLemmas PCUICFixPremGuardCorrect.
Import PCUICFixPremGuardLemmas.Prefix.
Import PCUICEnvironment OptionMonadNotation RecursionSyntax.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp PCUICConversionBoundary.
From MetaRocq.PCUIC Require Import PCUICCases PCUICIrrelevantIota.
Set Default Goal Selector "!".

Section Raising.

Local Lemma read_source_type_up s d :
  read_source_type (up_def s d) = read_source_type d.
Proof. destruct d. reflexivity. Qed.

Local Lemma recover_encoding_inputs_raise Σ defs defs' :
  raised_mfix defs defs' ->
  recover_encoding_inputs Σ defs' = recover_encoding_inputs Σ defs.
Proof.
  intros h. destruct h as [|d d' ds ds' [->|[s ->]] h].
  - reflexivity.
  - reflexivity.
  - destruct d as [na ty body r s0].
    unfold recover_encoding_inputs. cbn [nth_error rarg dtype dsort up_def].
    destruct r as [|r].
    + reflexivity.
    + replace (strip_prods (S r) (tUp s0 s ty)) with (strip_prods (S r) ty) by reflexivity.
      destruct (strip_prods (S r) ty) as [[ctx tail]|]; cbn [obind]; [|reflexivity].
      destruct (strip_up tail); try reflexivity.
      match goal with
      | |- context [PCUICFixPremGuard.view_appplied_tInd ?domain] =>
        destruct (PCUICFixPremGuard.view_appplied_tInd domain) as [[[ind u] args]|]
      end; cbn [obind]; [|reflexivity].
      destruct (lookup_env Σ (inductive_mind ind)) as [[|mib]|]; try reflexivity.
      destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|]; cbn [obind]; [|reflexivity].
      destruct (S r - (mib.(ind_npars) - count_uniform_parameters (inductive_mind ind) mib +
        context_assumptions component.(ind_indices))); reflexivity.
Qed.

Local Lemma close_encoded_method_up nfixed s d encoded :
  (let* (fixed, result, result_sort) :=
     strip_prods_s nfixed (up_def s d).(dtype) (up_def s d).(dsort) in
   Some (it_mkLambda_or_LetIn fixed result result_sort encoded)) =
  (let* (fixed, result, result_sort) :=
     strip_prods_s nfixed d.(dtype) d.(dsort) in
   Some (it_mkLambda_or_LetIn fixed result result_sort encoded)).
Proof. destruct nfixed, d; reflexivity. Qed.

Local Lemma raised_nth_error {A : Type} (defs defs' : mfixpoint) i
    (k : def sort term -> option A) :
  raised_mfix defs defs' ->
  (forall s d, k (up_def s d) = k d) ->
  (let* d := nth_error defs' i in k d) = (let* d := nth_error defs i in k d).
Proof.
  intros raised stable.
  induction raised as [|d d' ds ds' head tail ih] in i |- *.
  - destruct i; reflexivity.
  - destruct i.
    + destruct head as [->|[s ->]]; [reflexivity|exact (stable s d)].
    + exact (ih i).
Qed.

Local Lemma encode_methods_raise defs defs' fixed s methods sources values :
  raised_mfix defs defs' ->
  encode_methods defs' fixed s methods sources values =
  encode_methods defs fixed s methods sources values.
Proof.
  intros raised.
  have lengths := Forall2_length raised.
  have arguments := raised_mfix_map rarg _ _ (fun _ _ => eq_refl) raised.
  induction methods in sources, values |- *; destruct sources;
    cbn [encode_methods]; try reflexivity.
  have step : encode_method defs' fixed s a values p = encode_method defs fixed s a values p.
  { unfold encode_method. rw -lengths.
    move: arguments => / (f_equal (mapi (fun i r =>
      (#|subst_context values 0 (method_inputs a)| + (#|defs| - S i), r)))) arguments.
    now rw !mapi_map in arguments; rw arguments. }
  now rw step IHmethods.
Qed.

Local Lemma prepare_sources_raise nfixed idecls defs defs' :
  raised_mfix defs defs' ->
  map2i (fun _ idecl source =>
    let* (ctx, result, result_sort) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result result_sort)
    idecls defs' =
  map2i (fun _ idecl source =>
    let* (ctx, result, result_sort) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result result_sort)
    idecls defs.
Proof.
  unfold map2i. generalize 0 as start.
  intros start raised.
  induction raised as [|d d' ds ds' [->|[s ->]] _ ih] in idecls, start |- *;
    destruct idecls; cbn [map2i_rec]; try reflexivity.
  - now rw ih.
  - rw ih read_source_type_up.
    unfold prepare_source. destruct d. reflexivity.
Qed.

Local Lemma check_common_result_sort_raise defs defs' :
  raised_mfix defs defs' ->
  PCUICFixPremGuard.check_common_result_sort defs' = PCUICFixPremGuard.check_common_result_sort defs.
Proof.
  intros raised.
  have fix_sorts := raised_mfix_map
    (fun d => PCUICFixPremGuard.fix_result_sort d.(rarg) d.(dtype)) defs defs'
    (fun _ _ => eq_refl) raised.
  unfold PCUICFixPremGuard.check_common_result_sort.
  destruct defs as [|d defs], defs' as [|d' defs']; cbn in fix_sorts; try discriminate; [reflexivity|].
  injection fix_sorts as at_head _. rw at_head.
  destruct (PCUICFixPremGuard.fix_result_sort (rarg d) (dtype d)) as [s|]; [|reflexivity].
  eapply raised_mfix_forallb; [reflexivity|exact raised].
Qed.

Lemma encode_fix_raise Σ defs defs' i :
  raised_mfix defs defs' -> encode_fix Σ defs' i = encode_fix Σ defs i.
Proof.
  intros h.
  unfold encode_fix. rw (check_common_result_sort_raise _ _ h).
  destruct (PCUICFixPremGuard.check_common_result_sort defs); [|reflexivity].
  rw (recover_encoding_inputs_raise _ _ _ h).
  destruct (recover_encoding_inputs Σ.1 defs) as [[[[[[kn mib] u] fixed] uniform] s]|];
    cbn [obind]; [|reflexivity].
  destruct prepare_eliminator as [[params methods]|]; cbn [obind]; [|reflexivity].
  rw (prepare_sources_raise _ _ _ _ h).
  destruct (map_option_out (map2i _ mib.(ind_bodies) defs)) as [sources|];
    cbn [obind]; [|reflexivity].
  destruct make_context_subst as [values|]; cbn [obind]; [|reflexivity].
  rw (encode_methods_raise _ _ _ _ _ _ _ h).
  destruct (encode_methods defs #|fixed| s (List.rev methods)
    (List.concat (map source_branches sources)) values) as [methods'|]; cbn [obind]; [|reflexivity].
  destruct (gen_elim_components_prepared mib kn u s params) as [components|];
    cbn [obind]; [|reflexivity].
  destruct (nth_error (map (close_component #|mib.(ind_bodies)| s) components) i)
    as [selected|]; cbn [obind]; [|reflexivity].
  destruct (apply_arguments_from_type selected.(dtype)
      (tFix (map (close_component #|mib.(ind_bodies)| s) components) i) []
      (uniform ++ map source_motive sources ++ methods')) as [encoded|];
    cbn [obind]; [|reflexivity].
  apply raised_nth_error; [exact h|].
  intros upper d. apply (close_encoded_method_up #|fixed|).
Qed.

End Raising.
Section RaisingConversion.
Context {cf : checker_flags}.
Lemma encode_fix_raising_conversion {gc : GuardChecker}
    Σ Γ defs defs' i T t t' :
  mfix_raises Σ defs defs' ->
  encode_fix Σ defs i = Some t ->
  encode_fix Σ defs' i = Some t' ->
  @typing cf gc Σ Γ t T ->
  @convSpec0 cf gc (@typing cf gc) Σ Γ t' t T.
Proof.
  intros raises encoded encoded' typed.
  rw (encode_fix_raise _ _ _ _ (raises_raised_mfix Σ raises)) encoded in encoded'.
  injection encoded' as <-. now apply conv_Refl.
Qed.

End RaisingConversion.

Section UniverseSubstitution.
Context (v : Instance.t).
Local Abbreviation SU := (subst_instance v).

Local Lemma strip_prods_s_instance n ty s :
  strip_prods_s n (SU ty) (SU s) =
  option_map (fun '(ctx, result, rs) => (SU ctx, SU result, SU rs)) (strip_prods_s n ty s).
Proof.
  induction n in ty, s |- *; [reflexivity|].
  cbn [strip_prods_s]. rw strip_up_subst_instance.
  destruct (strip_up ty); cbn [subst_instance subst_instance_constr obind]; try reflexivity.
  rw IHn. destruct (strip_prods_s n t2 _) as [[[tel result] rs]|];
    cbn [obind option_map]; [now rw subst_instance_app_ctx|reflexivity].
Qed.

Local Lemma apply_arguments_from_type_instance ty f values args :
  apply_arguments_from_type (SU ty) (SU f) (map SU values) (map SU args) =
  option_map SU (apply_arguments_from_type ty f values args).
Proof.
  induction ty in f, values, args |- *; try (destruct args; reflexivity).
  - apply IHty.
  - destruct args as [|a args]; [reflexivity|].
    cbn [subst_instance subst_instance_constr apply_arguments_from_type map option_map].
    rw -!subst_instance_subst. exact (IHty2 (tApp na sA sB (subst values 0 ty1) (subst values 1 ty2) f a)
      (a :: values) args).
  - cbn [subst_instance subst_instance_constr apply_arguments_from_type map option_map].
    rw -subst_instance_subst. exact (IHty3 f (subst values 0 ty1 :: values) args).
Qed.

End UniverseSubstitution.

Section Calls.
Context (v : Instance.t).
Local Abbreviation SU := (subst_instance v).

Local Lemma apply_hypothesis_arguments_instance ty f values args :
  apply_hypothesis_arguments (SU ty) (SU f) (SU values) (SU args) =
  SU (apply_hypothesis_arguments ty f values args).
Proof.
  induction ty in f, values, args |- *; cbn [apply_hypothesis_arguments
    subst_instance subst_instance_constr subst_instance_list];
    try (symmetry; apply subst_instance_mkApps).
  - apply IHty.
  - destruct args as [|arg args]; [reflexivity|].
    cbn [map apply_hypothesis_arguments subst_instance_annot map_annot_su aa_arg].
    rw -!(subst_instance_subst v _ _ _).
    exact (IHty2 (tApp na sA sB (subst values 0 ty1) (subst values 1 ty2) f arg.(aa_arg))
      (arg.(aa_arg) :: values) args).
  - rw -(subst_instance_subst v _ _ _).
    exact (IHty3 f (subst values 0 ty1 :: values) args).
Qed.

Local Lemma decompose_app_rec_instance t spine :
  decompose_app_rec (SU t) (SU spine) =
  let '(head, args) := decompose_app_rec t spine in (SU head, SU args).
Proof.
  induction t in spine |- *; try reflexivity.
  exact (IHt3 (mk_app_annot na sA sB t1 t2 t4 :: spine)).
Qed.

Local Lemma apply_hypothesis_instance rarg ctx depth spine :
  apply_hypothesis rarg (SU ctx) depth (SU spine) =
  option_map SU (apply_hypothesis rarg ctx depth spine).
Proof.
  unfold apply_hypothesis.
  change (SU spine) with (map SU spine). rw nth_error_map.
  destruct (nth_error spine rarg) as [arg|]; [|reflexivity].
  cbn [obind option_map].
  replace (decompose_app (SU arg).(aa_arg)) with
    (decompose_app_rec (SU arg.(aa_arg)) (SU ([] : list app_annot))) by reflexivity.
  rw decompose_app_rec_instance. unfold decompose_app.
  destruct (decompose_app_rec arg.(aa_arg) []) as [head args].
  destruct head; try reflexivity.
  change (SU ctx) with (map SU ctx). cbn [subst_instance subst_instance_constr]. rw nth_error_map.
  destruct (nth_error ctx (n - depth - 1)) as [decl|]; [|reflexivity].
  cbn [obind option_map].
  rw subst_instance_mkApps map_skipn.
  f_equal. rw -apply_hypothesis_arguments_instance.
  now rw subst_instance_lift.
Qed.

Local Lemma substitute_reccall_instance rargs ctx depth t spine :
  substitute_reccall rargs (SU ctx) depth (SU t) (SU spine) =
  SU (substitute_reccall rargs ctx depth t spine).
Proof.
  induction t in rargs, depth, spine |- * using term_forall_list_ind;
    cbn [substitute_reccall subst_instance subst_instance_constr];
    try rw subst_instance_mkApps; try reflexivity.
  { destruct (lookup_recarg n rargs) as [rarg|]; cbn [obind].
    + rw apply_hypothesis_instance.
      destruct (apply_hypothesis rarg ctx depth spine); [reflexivity|].
      now rw subst_instance_mkApps.
    + now rw subst_instance_mkApps. }
  all: cbn [subst_instance subst_instance_constr].
  1,6,7: do 2 f_equal; rw !map_map; eapply All_map_eq; [exact X|intros arg ih; exact (ih _ _ [])].
  { now rw -IHt1 -IHt2. }
  { now rw -IHt1 -IHt2 -IHt3. }
  { now rw -IHt1 -IHt2 -IHt3 -IHt4. }
  { rw -IHt3. now rw (IHt1 rargs depth []) (IHt2 _ _ []) (IHt4 rargs depth []). }
  { destruct X as [params [indices [_ ret]]].
    cbn [map_predicate pparams pindices pcontext psort puinst preturn id].
    rw -IHt. unfold map_predicate. cbn [pparams pindices pcontext psort puinst preturn id]. rw -ret. do 2 f_equal.
    + f_equal.
      * rw !map_map. eapply All_map_eq; [exact params|intros arg ih; exact (ih _ _ [])].
      * rw !map_map. eapply All_map_eq; [exact indices|intros arg ih; exact (ih _ _ [])].
    + rw !map_map. eapply All_map_eq; [exact X0|].
      intros br [_ ih]. unfold map_branch. cbn [bbody bcontext id].
      now rw -ih. }
  { rw -(IHt rargs depth []).
    change (SU ([] : list app_annot)) with ([] : list app_annot).
    do 2 f_equal.
    rw !map_map. eapply All_map_eq; [exact X|].
    intros param ih. exact (ih _ _ []). }
  1-2: rw length_map; do 2 f_equal; rw !map_map;
    eapply All_map_eq; [exact X|intros d [ty body]; unfold map_def_su, map_def; cbn [dtype dbody dname dsort rarg];
      now rw -ty -body].
  - do 2 f_equal. rw !mapu_prim_compose_rew.
    eapply primProp_map_eq; [exact X|intro; reflexivity|intros arg ih; exact (ih _ _ [])].
  - now rw -IHt.
  - now rw -(IHt1 rargs depth []) -(IHt2 rargs depth []).
  - now rw -IHt.
Qed.
End Calls.

Section EncodingInstance.
Context (v : Instance.t).
Local Abbreviation SU := (subst_instance v).
Local Abbreviation SD := (map_def_su (subst_instance_sort v) SU SU).

Local Lemma recover_encoding_inputs_instance Σ defs :
  recover_encoding_inputs Σ (subst_instance_mfix defs v) =
  option_map (fun '(kn, mib, u, fixed, uniform, s) =>
    (kn, mib, SU u, SU fixed, map SU uniform, SU s))
    (recover_encoding_inputs Σ defs).
Proof.
  have strip_lifts_instance : forall t, strip_lifts (SU t) = SU (strip_lifts t).
  { induction t; cbn [strip_lifts subst_instance subst_instance_constr]; auto. }
  destruct defs as [|d defs]; [reflexivity|].
  unfold recover_encoding_inputs, subst_instance_mfix.
  cbn [map map_def_su nth_error rarg dtype obind].
  rw PCUICFixPremGuardLemmas.Prefix.strip_prods_instance.
  destruct (strip_prods d.(rarg) d.(dtype)) as [[ctx ty]|]; cbn [obind option_map]; [|reflexivity].
  rw strip_up_subst_instance.
  destruct (strip_up ty); cbn [subst_instance subst_instance_constr]; try reflexivity.
  rw strip_lifts_instance PCUICFixPremGuardLemmas.Prefix.prefix_inductive_view_instance.
  destruct (PCUICFixPremGuard.view_appplied_tInd (strip_lifts t1)) as [[[ind u] args]|];
    cbn [obind option_map]; [|reflexivity].
  destruct (lookup_env Σ ind.(inductive_mind)) as [[|mib]|]; try reflexivity.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|];
    cbn [obind option_map]; [|reflexivity].
  rw PCUICFixPremGuardLemmas.Prefix.strip_prods_instance.
  destruct (strip_prods _ d.(dtype)) as [[fixed residual]|]; cbn [obind option_map]; [|reflexivity].
  rw firstn_map !map_map.
  have args_agree : forall (r : nat -> nat) l, map (fun a => rename r (SU a)) l = map (fun a => SU (rename r a)) l.
  { intros r l. apply map_ext. intro a. apply rename_subst_instance. }
  now rw args_agree.
Qed.

Local Lemma exchange_fixed_arguments_instance nfix nfixed depth body :
  exchange_fixed_arguments nfix nfixed depth (SU body) =
  SU (exchange_fixed_arguments nfix nfixed depth body).
Proof.
  unfold exchange_fixed_arguments.
  destruct (nfixed == 0); [reflexivity|apply rename_subst_instance].
Qed.

Local Lemma decompose_entry_instance n body :
  decompose_entry n (SU body) =
  option_map (fun '(entry, lifts) => (SU entry, map (fun '(arity, target) => (SU arity, SU target)) lifts))
    (decompose_entry n body).
Proof.
  induction body in n |- *; destruct n; cbn [decompose_entry subst_instance subst_instance_constr]; try reflexivity.
  all: try solve [apply IHbody3].
  - rw IHbody. destruct (decompose_entry 0 body) as [[entry lifts]|]; reflexivity.
  - cbn [strip_prods obind]. rw IHbody2. destruct (decompose_entry 0 body2) as [[entry lifts]|]; reflexivity.
  - rw PCUICFixPremGuardLemmas.Prefix.strip_prods_instance.
    destruct (strip_prods _ body1) as [[ctx arity]|]; cbn [option_map obind]; [|reflexivity].
    rw IHbody2. destruct (decompose_entry _ body2) as [[entry lifts]|]; reflexivity.
Qed.

Local Lemma apply_entry_lifts_instance n lifts body :
  apply_entry_lifts n (map (fun '(arity, target) => (SU arity, SU target)) lifts) (SU body) =
  SU (apply_entry_lifts n lifts body).
Proof.
  induction lifts as [|[arity target] lifts ih]; [reflexivity|].
  unfold apply_entry_lifts in *. cbn [map fold_right].
  now rw subst_instance_up_at subst_instance_lift ih.
Qed.

Local Lemma map2i_instance {A B C} (input : B -> B) (output : C -> C)
    (f f' : nat -> A -> B -> C) xs ys :
  (forall i x y, f' i x (input y) = output (f i x y)) ->
  map2i f' xs (map input ys) = map output (map2i f xs ys).
Proof.
  intros commutes. unfold map2i. generalize 0 as i.
  induction xs as [|x xs ih] in ys |- *; intros i; destruct ys;
    cbn [map2i_rec map]; try reflexivity.
  now rw commutes ih.
Qed.

Local Definition subst_source (source : encoding_source) : encoding_source :=
  {| source_motive := SU source.(source_motive);
     source_branches := map (fun '(depth, br) => (depth, map_branch SU id br)) source.(source_branches) |}.

Local Lemma prepare_source_instance nfixed idecl source :
  (let* (ctx, result, s) := read_source_type (SD source) in
   prepare_source nfixed idecl (SD source) (firstn (S source.(rarg) - nfixed) ctx) result s) =
  option_map subst_source
  (let* (ctx, result, s) := read_source_type source in
   prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s).
Proof.
  unfold read_source_type. cbn [map_def_su rarg dtype dsort]. rw strip_prods_s_instance.
  destruct (strip_prods_s _ source.(dtype) source.(dsort)) as [[[ctx result] s]|]; [|reflexivity].
  cbn [obind option_map]. unfold prepare_source. cbn [map_def_su rarg dbody].
  rw decompose_entry_instance.
  destruct decompose_entry as [[entry lifts]|]; [|reflexivity].
  destruct entry; try reflexivity. destruct entry; try reflexivity. destruct n; [|reflexivity].
  cbn [obind option_map subst_instance subst_instance_constr].
  unfold subst_source, make_motive.
  cbn [source_motive source_branches option_map].
  rw subst_instance_it_mkLambda_or_LetIn -subst_instance_univ_super firstn_map.
  f_equal. f_equal.
  - change (SU (firstn (S source.(rarg) - nfixed) ctx))
      with (map SU (firstn (S source.(rarg) - nfixed) ctx)).
    now rw firstn_map.
  - rw !map_map. apply map_ext.
    intros [ctx0 body]. unfold map_branch, id. cbn [bcontext bbody].
    now rw apply_entry_lifts_instance.
Qed.

Local Lemma encode_method_instance defs nfixed s method values depth br :
  encode_method (subst_instance_mfix defs v) nfixed (SU s) (subst_eliminator_method v method)
    (SU values) (depth, map_branch SU id br) =
  SU (encode_method defs nfixed s method values (depth, br)).
Proof.
  unfold encode_method, subst_eliminator_method.
  cbn [fst snd method_inputs method_result method_field_positions method_motive_arguments bbody map_branch].
  rw -subst_instance_subst_context.
  set ctx := subst_context values 0 (method_inputs method).
  have len : #|SU ctx| = #|ctx| by apply length_map.
  rw len.
  unfold subst_instance_mfix. rw length_map.
  rw exchange_fixed_arguments_instance.
  have map_subst : forall terms,
    map (subst (SU values) #|ctx|) (SU terms) =
    SU (map (subst values #|ctx|) terms).
  { intros terms. change (map (subst (SU values) #|ctx|) (map SU terms) =
      map SU (map (subst values #|ctx|) terms)).
    rw !map_map. apply map_ext. intro a. symmetry. apply subst_instance_subst. }
  rw map_subst -subst_instance_rev.
  have positions : forall fields, SU (map tRel fields) = map tRel fields.
  { intros fields. change (map SU (map tRel fields) = map tRel fields). now rw map_map. }
  rw -{1}(positions (method_field_positions method)) -subst_instance_app.
  rw -subst_instance_lift_context subst_instance_it_mkLambda_or_LetIn -rename_subst_instance.
  rw -(substitute_reccall_instance v) -subst_instance_subst.
  rw mapi_map. do 4 f_equal.
  rw -inst_subst_instance. apply inst_ext. intro n.
  unfold Basics.compose. rw nth_error_map.
  destruct nth_error; cbn [option_map]; [symmetry; apply subst_instance_lift|reflexivity].
Qed.

Local Lemma encode_methods_instance defs nfixed s methods sources values :
  encode_methods (subst_instance_mfix defs v) nfixed (SU s)
    (map (subst_eliminator_method v) methods)
    (map (fun '(depth, br) => (depth, map_branch SU id br)) sources) (SU values) =
  option_map (map SU) (encode_methods defs nfixed s methods sources values).
Proof.
  induction methods in sources, values |- *;
    destruct sources as [|[depth br] sources]; cbn [map encode_methods]; try reflexivity.
  rw encode_method_instance.
  change (SU (encode_method defs nfixed s a values (depth, br)) :: SU values)
    with (SU (encode_method defs nfixed s a values (depth, br) :: values)).
  rw IHmethods. now destruct (encode_methods defs nfixed s methods sources
    (encode_method defs nfixed s a values (depth, br) :: values)).
Qed.

Local Lemma collect_sources_instance nfixed idecls defs :
  map_option_out (map2i (fun _ idecl source =>
    let* (ctx, result, s) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s)
    idecls (subst_instance_mfix defs v)) =
  option_map (map subst_source)
    (map_option_out (map2i (fun _ idecl source =>
      let* (ctx, result, s) := read_source_type source in
      prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s)
      idecls defs)).
Proof.
  set prepare := fun (_ : nat) idecl source =>
    let* (ctx, result, s) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s.
  change (subst_instance_mfix defs v) with (map SD defs).
  rw (map2i_instance SD (option_map subst_source) prepare prepare idecls defs).
  - intros i idecl source. exact (prepare_source_instance nfixed idecl source).
  - apply map_option_out_map_option_map.
Qed.

Local Lemma prepared_block_instance kn mib u s params :
  make_eliminator_parameters kn u mib s = Some params ->
  make_eliminator_parameters kn (SU u) mib (SU s) = Some (subst_eliminator_parameters v params) ->
  option_map (map (close_component #|mib.(ind_bodies)| (SU s)))
    (gen_elim_components_prepared mib kn (SU u) (SU s) (subst_eliminator_parameters v params)) =
  option_map (map SD)
    (option_map (map (close_component #|mib.(ind_bodies)| s))
      (gen_elim_components_prepared mib kn u s params)).
Proof.
  intros prepared prepared_instance.
  have commute := gen_elim_block_subst_instance v mib kn u s.
  unfold gen_elim_block, gen_elim_components in commute.
  now rw prepared prepared_instance in commute.
Qed.

Local Lemma close_encoded_method_instance nfixed (source : def sort term) (encoded : term) :
  (let* (fixed, result, result_sort) :=
     strip_prods_s nfixed (SU source).(dtype) (SU source).(dsort) in
   Some (it_mkLambda_or_LetIn fixed result result_sort (SU encoded))) =
  option_map SU
    (let* (fixed, result, result_sort) :=
       strip_prods_s nfixed source.(dtype) source.(dsort) in
     Some (it_mkLambda_or_LetIn fixed result result_sort encoded)).
Proof.
  cbn [subst_instance subst_instance_def map_def_su dtype dsort].
  rw strip_prods_s_instance.
  destruct (strip_prods_s _ source.(dtype) source.(dsort)) as [[[ctx result] rs]|];
    cbn [obind option_map]; [|reflexivity].
  now rw subst_instance_it_mkLambda_or_LetIn.
Qed.

Lemma encode_fix_subst_instance Σ defs i compiled :
  encode_fix Σ defs i = Some compiled ->
  encode_fix Σ (subst_instance_mfix defs v) i = Some (SU compiled).
Proof.
  unfold encode_fix.
  destruct (PCUICFixPremGuard.check_common_result_sort defs) eqn:common; [|discriminate].
  have common_instance : PCUICFixPremGuard.check_common_result_sort (subst_instance_mfix defs v).
  { eapply PCUICFixPremGuardCorrect.check_common_result_sort_map with (f := SU : sort -> sort);
      [|exact common].
    intros d s result. cbn [map_def_su rarg dtype].
    now rw PCUICFixPremGuardCorrect.fix_result_sort_instance result. }
  rw common_instance.
  intros success.
  change (Some (SU compiled)) with (option_map SU (Some compiled)).
  rw -success.
  rw recover_encoding_inputs_instance.
  destruct (recover_encoding_inputs Σ.1 defs) as [[[[[[kn mib] u] fixed] uniform] s]|];
    cbn [obind option_map]; [|reflexivity].
  have ctx_length : #|SU fixed| = #|fixed| by apply length_map.
  rw ctx_length.
  have prepared_su := prepare_eliminator_subst_instance v
    (fun methods method => method :: methods) (map (subst_eliminator_method v))
    (fun _ _ => eq_refl) kn u mib s [].
  cbn [map] in prepared_su.
  rw prepared_su.
  destruct (prepare_eliminator (fun methods method => method :: methods) [] kn u mib s)
    as [[params methods]|] eqn:prepared; cbn [obind option_map]; [|reflexivity].
  have orig_params : make_eliminator_parameters kn u mib s = Some params.
  { rw make_eliminator_parameters_equation.
    rw -(prepare_eliminator_parameters (fun methods method => method :: methods) []).
    now rw prepared. }
  have instance_params : make_eliminator_parameters kn (SU u) mib (SU s) =
      Some (subst_eliminator_parameters v params).
  { rw make_eliminator_parameters_equation.
    rw -(prepare_eliminator_parameters (fun methods method => method :: methods) []).
    now rw prepared_su. }
  rw collect_sources_instance.
  destruct (map_option_out (map2i _ mib.(ind_bodies) defs)) as [sources|];
    cbn [obind option_map]; [|reflexivity].
  cbn [elim_motives elim_uniform subst_eliminator_parameters].
  have motives : map source_motive (map subst_source sources) =
    map SU (map source_motive sources).
  { now rw !map_map. }
  rw motives.
  change (map SU uniform) with (SU uniform).
  have commute := make_context_subst_instance v
    (List.rev (params.(elim_motives) ++ params.(elim_uniform)))
    (uniform ++ map source_motive sources) [].
  rw !subst_instance_app subst_instance_rev subst_instance_app in commute.
  rw commute.
  destruct (make_context_subst _ _ []) as [values|]; cbn [obind option_map]; [|reflexivity].
  have branches : forall srcs, concat (map source_branches (map subst_source srcs)) =
    map (fun '(depth, br) => (depth, map_branch SU id br))
      (concat (map source_branches srcs)).
  { induction srcs; cbn [map concat]; [reflexivity|].
    now rw map_app IHsrcs. }
  rw branches -map_rev encode_methods_instance.
  destruct (encode_methods _ _ _ _ _ _) as [encoded_methods|];
    cbn [obind option_map]; [|reflexivity].
  have blocks := prepared_block_instance kn mib u s params orig_params instance_params.
  destruct (gen_elim_components_prepared mib kn u s params) as [components|];
    destruct (gen_elim_components_prepared mib kn (SU u) (SU s) (subst_eliminator_parameters v params))
      as [components'|]; cbn [obind option_map] in *; try discriminate; try reflexivity.
  injection blocks as ->.
  rw nth_error_map.
  destruct (nth_error (map (close_component #|mib.(ind_bodies)| s) components) i) as [selected|];
    cbn [obind option_map]; [|reflexivity].
  rw -!map_app.
  change (dtype (SD selected)) with (SU (dtype selected)).
  change (tFix (map SD (map (close_component #|mib.(ind_bodies)| s) components)) i)
    with (SU (tFix (map (close_component #|mib.(ind_bodies)| s) components) i)).
  rw (apply_arguments_from_type_instance v _ _ [] _).
  destruct (apply_arguments_from_type _ _ [] _) as [encoded|];
    cbn [obind option_map]; [|reflexivity].
  unfold subst_instance_mfix. rw nth_error_map.
  destruct (nth_error defs i) as [source|]; cbn [obind option_map]; [|reflexivity].
  exact (close_encoded_method_instance #|fixed| source encoded).
Qed.

End EncodingInstance.
Lemma encode_fix_compile_tFix_instance Σ :
  compile_tFix_instance encode_fix Σ.
Proof.
  intros defs i compiled u success.
  now apply encode_fix_subst_instance.
Qed.

(** De Bruijn lifting of recursive-call replacement. *)

(** De Bruijn lifting of recursive-call replacement. *)
Lemma lookup_recarg_lift rargs n k :
  Forall (fun entry => entry.1 < k) rargs ->
  forall i, lookup_recarg (lift_renaming n k i) rargs = lookup_recarg i rargs.
Proof.
  intros bounds i.
  induction bounds as [|[rel arg] rargs bound bounds ih]; [reflexivity|].
  cbn [lookup_recarg]. unfold lift_renaming in *.
  destruct (k <=? i) eqn:cutoff; [|reflexivity].
  apply Nat.leb_le in cutoff. cbn in bound.
  have different_i : (i == rel) = false by (apply Nat.eqb_neq; lia).
  have different_lift : (n + i == rel) = false by (apply Nat.eqb_neq; lia).
  now rw different_i different_lift ih.
Qed.

Lemma lift_rargs_bounded rargs k depth :
  Forall (fun entry => entry.1 < k) rargs ->
  Forall (fun entry => entry.1 < depth + k) (lift_rargs depth rargs).
Proof.
  intros bounds.
  induction bounds as [|[rel arg] rargs bound bounds ih].
  - constructor.
  - cbn [lift_rargs map] in *. constructor; [cbn in *; lia|exact ih].
Qed.

Lemma lift_mkApps_spine n k f args :
  lift n k (mkApps f args) =
  mkApps (lift n k f) (map (map_annot_k (lift n) k) args).
Proof.
  induction args as [|a args ih] in f |- *; [reflexivity|].
  cbn [mkApps map]. rw ih. reflexivity.
Qed.

Lemma apply_hypothesis_arguments_lift n k ty f values args :
  apply_hypothesis_arguments (lift n (#|values| + k) ty)
    (lift n k f) (map (lift n k) values) (map (map_annot_k (lift n) k) args) =
  lift n k (apply_hypothesis_arguments ty f values args).
Proof.
  induction ty in f, values, args |- *; cbn [apply_hypothesis_arguments lift];
    try reflexivity; try now rw lift_mkApps_spine.
  - apply IHty.
  - destruct args as [|a args]; [reflexivity|].
    cbn [map apply_hypothesis_arguments map_annot_k aa_arg].
    cbn [lift].
    rw -(distr_lift_subst ty1) -(distr_lift_subst_rec ty2 _ _ 1).
    exact (IHty2
      (tApp na sA sB (subst values 0 ty1) (subst values 1 ty2) f a.(aa_arg))
      (a.(aa_arg) :: values) args).
  - rw -(distr_lift_subst ty1).
    exact (IHty3 f (subst values 0 ty1 :: values) args).
Qed.

Lemma decompose_app_rec_lift n k t spine :
  decompose_app_rec (lift n k t) (map (map_annot_k (lift n) k) spine) =
  let '(head, args) := decompose_app_rec t spine in
  (lift n k head, map (map_annot_k (lift n) k) args).
Proof.
  induction t in spine |- *; try reflexivity.
  exact (IHt3 (mk_app_annot na sA sB t1 t2 t4 :: spine)).
Qed.

Lemma apply_hypothesis_lift n k rarg ctx depth spine :
  0 < k ->
  let cutoff := depth + #|ctx| + k in
  apply_hypothesis rarg (PCUICEnvironment.lift_context n k ctx) depth
    (map (map_annot_k (lift n) cutoff) spine) =
  option_map (lift n cutoff) (apply_hypothesis rarg ctx depth spine).
Proof.
  intro positive; cbn zeta.
  set (cutoff := depth + #|ctx| + k).
  unfold apply_hypothesis.
  rw nth_error_map.
  destruct (nth_error spine rarg) as [arg|]; [|reflexivity].
  cbn [bind option_map map_annot_k aa_arg].
  unfold decompose_app.
  change (@nil app_annot) with (map (map_annot_k (lift n) cutoff) []) at 1.
  rw decompose_app_rec_lift.
  destruct (decompose_app_rec (aa_arg arg) []) as [head args].
  destruct head; try reflexivity.
  cbn [lift].
  destruct (cutoff <=? n0) eqn:bound.
  - apply Nat.leb_le in bound.
    rw !nth_error_lift_context.
    assert (outside : nth_error ctx (n0 - depth - 1) = None)
      by (apply nth_error_None; unfold cutoff in bound; lia).
    assert (outside' : nth_error ctx (n + n0 - depth - 1) = None)
      by (apply nth_error_None; unfold cutoff in bound; lia).
    now rw outside outside'.
  - apply Nat.leb_gt in bound.
    rw nth_error_lift_context.
    destruct (nth_error ctx (n0 - depth - 1)) as [decl|] eqn:decl_at;
      [|reflexivity].
    cbn [option_map bind map_decl decl_type].
    rw lift_mkApps_spine map_skipn.
    f_equal. f_equal.
    set (local := depth + S (n0 - depth - 1)).
    have len := nth_error_Some_length decl_at.
    assert (cut : k + #|ctx| - S (n0 - depth - 1) + local = cutoff)
      by (unfold local, cutoff; lia).
    assert (var : lift n cutoff (tRel (n0 - 1)) = tRel (n0 - 1)).
    { cbn [lift]. destruct (cutoff <=? n0 - 1) eqn:test; [apply Nat.leb_le in test; lia|reflexivity]. }
    rw (permute_lift _ n _ local 0); [lia|].
    rw cut.
    replace (tRel (n0 - 1)) with (lift n cutoff (tRel (n0 - 1))) at 1 by exact var.
    exact (apply_hypothesis_arguments_lift n cutoff _ (tRel (n0 - 1)) [] args).
Qed.

Lemma lift_rargs_bounded_under rargs depth extra env_length k :
  Forall (fun entry => entry.1 < depth + env_length + k) rargs ->
  Forall (fun entry => entry.1 < extra + depth + env_length + k) (lift_rargs extra rargs).
Proof.
  intro h.
  replace (extra + depth + env_length + k) with (extra + (depth + env_length + k)) by lia.
  now apply lift_rargs_bounded.
Qed.

Lemma substitute_reccall_lift n k ctx depth rargs t spine :
  0 < k ->
  let cutoff := depth + #|ctx| + k in
  Forall (fun entry => entry.1 < cutoff) rargs ->
  substitute_reccall rargs (PCUICEnvironment.lift_context n k ctx) depth
    (lift n cutoff t) (map (map_annot_k (lift n) cutoff) spine) =
  lift n cutoff (substitute_reccall rargs ctx depth t spine).
Proof.
  intros positive.
  cbn zeta.
  induction t in rargs, depth, spine |- * using term_forall_list_ind;
    intros bounds.
  all: try solve [cbn [lift substitute_reccall]; rw lift_mkApps_spine; reflexivity].
  { change (lift n (depth + #|ctx| + k) (tRel n0)) with
      (tRel (lift_renaming n (depth + #|ctx| + k) n0)).
    cbn [substitute_reccall].
    rw (lookup_recarg_lift _ n _ bounds).
    destruct (lookup_recarg n0 rargs) as [rarg|]; cbn [bind].
    + rw (apply_hypothesis_lift n k rarg _ _ _ positive).
      destruct (apply_hypothesis rarg ctx depth spine); [reflexivity|].
      now rw lift_mkApps_spine.
    + now rw lift_mkApps_spine. }
  all: cbn [lift substitute_reccall].
  all: try rw lift_mkApps_spine.
  all: cbn [lift].
  all: try reflexivity.
  all: try solve [now rw -IHt].
  1,6,7: do 2 f_equal; rw !map_map; eapply All_map_eq; [exact X|];
    intros arg ih; exact (ih _ _ [] bounds).
  { rw -(IHt1 depth rargs [] bounds).
    now rw -(IHt2 (1 + depth) (lift_rargs 1 rargs) [] (lift_rargs_bounded_under _ _ 1 _ _ bounds)). }
  { rw -(IHt1 depth rargs [] bounds).
    have bounded := lift_rargs_bounded_under _ _ 1 _ _ bounds.
    now rw -(IHt2 _ _ [] bounded) -(IHt3 _ _ [] bounded). }
  { rw -(IHt1 depth rargs [] bounds) -(IHt2 depth rargs [] bounds).
    have bounded := lift_rargs_bounded_under _ _ 1 _ _ bounds.
    now rw -(IHt3 _ _ [] bounded) -(IHt4 _ _ [] bounded). }
  { rw -(IHt3 depth rargs _ bounds).
    do 2 f_equal; cbn -[lift substitute_reccall].
    unfold PCUICAst.map_annot_k, PCUICAst.PCUICTerm.map_annot_k.
    cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
    rw -(IHt1 depth rargs [] bounds) -(IHt4 depth rargs [] bounds).
    have bounded := lift_rargs_bounded_under _ _ 1 _ _ bounds.
    now rw -(IHt2 _ _ [] bounded). }
  { destruct X as [params [indices [_ ret]]].
    unfold map_predicate_k.
    cbn [pparams pindices pcontext psort puinst preturn id].
    rw -(IHt depth rargs [] bounds).
    have bounded := lift_rargs_bounded_under _ _ #|pcontext p| _ _ bounds.
    replace (#|pcontext p| + (depth + #|ctx| + k)) with
      (#|pcontext p| + depth + #|ctx| + k) by lia.
    rw -(ret _ _ [] bounded).
    do 2 f_equal.
    + f_equal.
      * rw !map_map. eapply All_map_eq; [exact params|].
        intros arg ih. exact (ih _ _ [] bounds).
      * rw !map_map. eapply All_map_eq; [exact indices|].
        intros arg ih. exact (ih _ _ [] bounds).
    + rw !map_map. eapply All_map_eq; [exact X0|].
      intros br [_ ih]. unfold map_branch_k.
      cbn [bcontext bbody id].
      have bounded' := lift_rargs_bounded_under _ _ #|bcontext br| _ _ bounds.
      replace (#|bcontext br| + (depth + #|ctx| + k)) with
        (#|bcontext br| + depth + #|ctx| + k) by lia.
      now rw -(ih _ _ [] bounded'). }
  { rw -(IHt depth rargs [] bounds).
    do 2 f_equal. rw !map_map.
    eapply All_map_eq; [exact X|].
    intros param ih. exact (ih _ _ [] bounds). }
  1-2: rw !length_map; do 2 f_equal; rw !map_map;
    eapply All_map_eq; [exact X|];
    intros d [ty body]; unfold map_def, map_def_su; cbn [dtype dbody dname dsort rarg];
    have bounded := lift_rargs_bounded_under _ _ #|m| _ _ bounds;
    replace (#|m| + (depth + #|ctx| + k)) with (#|m| + depth + #|ctx| + k) by lia;
    now rw -(ty _ _ [] bounds) -(body _ _ [] bounded).
  { do 2 f_equal.
    destruct p as [? []]; try reflexivity.
    destruct a; cbn in X |- *.
    unfold PCUICPrimitive.map_array_model. cbn.
    destruct X as [ty [default values]].
    rw (ty _ _ [] bounds) (default _ _ [] bounds).
    do 3 f_equal. rw !map_map.
    eapply All_map_eq; [exact values|].
    intros subterm ih. exact (ih _ _ [] bounds). }
  { now rw -(IHt1 depth rargs [] bounds) -(IHt2 depth rargs [] bounds). }
Qed.

(** Scope of generated eliminators, including declarations copied into
    application annotations and case context schemas. *)
Module EliminatorClosure.

Local Lemma closed_context_field_type n (ctx : context) i (d : context_decl) :
  closedn_ctx n ctx -> nth_error ctx i = Some d ->
  closedn (#|ctx| - S i + n) d.(decl_type).
Proof.
  induction ctx as [|head ctx ih] in i |- *; [destruct i;discriminate|].
  rw closedn_ctx_cons. move/andP=> [tail head_closed].
  destruct i as [|i]; cbn [nth_error]; intro found.
  - injection found as ->. cbn [length Nat.sub].
    replace (S #|ctx| - 1 + n) with (n + #|ctx|) by lia.
    destruct d as [na [value|] A sd]; cbn [closed_decl test_decl decl_body decl_type] in head_closed |- *;
      [exact (proj2 (andb_prop _ _ head_closed))|exact head_closed].
  - apply (ih _ tail found).
Qed.

Local Lemma decompose_prod_decls_closed k ty s ctx result r :
  closedn k ty -> decompose_prod_decls ty s = (ctx, result, r) ->
  closedn_ctx k ctx /\ closedn (k + #|ctx|) result.
Proof.
  induction ty in k, s, ctx, result, r |- *;
    intros cl decomp; cbn [decompose_prod_decls] in decomp;
    try solve [injection decomp as <- <- <-; cbn [length];
      rw Nat.add_0_r; auto]; try solve [eapply IHty; eassumption].
  - cbn [closedn] in cl. move/andP: cl => [dom codom].
    destruct (decompose_prod_decls ty2 sB) as [[inner concl] sd] eqn:next.
    injection decomp as <- <- <-.
    destruct (IHty2 (S k) _ _ _ _ codom next) as [inner_closed concl_closed].
    rw closedn_ctx_app closedn_ctx_tip length_app.
    cbn [length closed_decl test_decl]. rw Nat.add_1_r.
    split; [apply/andP; split; [exact dom|exact inner_closed]|].
    replace (k + (#|inner| + 1)) with (S k + #|inner|) by lia. exact concl_closed.
  - cbn [closedn] in cl. move/andP: cl => [/andP [/andP [value dom] codom] _].
    destruct (decompose_prod_decls ty3 s) as [[inner concl] sd] eqn:next.
    injection decomp as <- <- <-.
    destruct (IHty3 (S k) _ _ _ _ codom next) as [inner_closed concl_closed].
    rw closedn_ctx_app closedn_ctx_tip length_app.
    cbn [length closed_decl test_decl]. rw Nat.add_1_r.
    split; [apply/andP; split; [apply/andP; tauto|exact inner_closed]|].
    replace (k + (#|inner| + 1)) with (S k + #|inner|) by lia. exact concl_closed.
Qed.

Local Lemma make_context_subst_closed k ctx args values result :
  closedn_ctx (k + #|values|) (List.rev ctx) ->
  forallb (closedn k) args -> forallb (closedn k) values ->
  make_context_subst ctx args values = Some result ->
  forallb (closedn k) result /\ #|result| = #|values| + #|ctx|.
Proof.
  induction ctx as [|d ctx ih] in args, values |- *.
  - destruct args; cbn; intros _ _ vals found; [|discriminate found].
    injection found as <-. now rw Nat.add_0_r.
  - cbn [List.rev make_context_subst].
    rw closedn_ctx_app closedn_ctx_tip. move/andP=> [decl_closed ctx_closed].
    cbn [length] in ctx_closed. rw Nat.add_1_r in ctx_closed.
    destruct d as [na [value|] ty sd]; cbn [decl_body] in *.
    + intros args_closed vals generated.
      move/andP: decl_closed => [value_closed _].
      have : forallb (closedn k) (subst values 0 value :: values).
      { cbn [forallb]. rw vals andb_true_r. now apply closedn_subst0. }
      intro extended.
      destruct (ih args (subst values 0 value :: values) ltac:(now cbn [length]; rw Nat.add_succ_r) args_closed extended generated)
        as [closed len_result]. split; [exact closed|cbn [length] in *; lia].
    + destruct args as [|arg args]; [discriminate|].
      move/andP=> [arg_closed args_closed] vals generated.
      have extended : forallb (closedn k) (arg :: values) by now cbn [forallb]; rw vals arg_closed.
      destruct (ih args (arg :: values) ltac:(now cbn [length]; rw Nat.add_succ_r) args_closed extended generated)
        as [closed len_result]. split; [exact closed|cbn [length] in *; lia].
Qed.

Local Definition closed_annotated k (out : annotated_term) :=
  closedn k out.(annotated_value) /\ closedn k out.(annotated_type).

Local Lemma apply_telescope_closed k decls result s f values args out :
  closedn_ctx (k + #|values|) (List.rev decls) ->
  closedn (k + #|values| + #|decls|) result ->
  closedn k f -> forallb (closedn k) values -> forallb (closedn k) args ->
  apply_telescope decls result s f values args = Some out ->
  closed_annotated k out.
Proof.
  unfold apply_telescope.
  destruct (make_context_subst decls args values) as [sub|] eqn:sub_at;
    intros decls_closed result_closed f_closed values_closed args_closed computed;
    cbn [bind] in computed; [|discriminate computed].
  injection computed as <-.
  split; cbn [annotated_value annotated_type].
  - rw closedn_mkApps f_closed andb_true_l.
    eapply closedn_app_spine_tel; eassumption.
  - destruct (make_context_subst_closed _ _ _ _ _ decls_closed args_closed values_closed sub_at)
      as [sub_closed sub_length].
    apply closedn_subst0; [exact sub_closed|].
    now rw sub_length Nat.add_assoc.
Qed.

Local Lemma apply_rel_closed ctx position args out :
  closedn_ctx 0 ctx ->
  forallb (closedn #|ctx|) args ->
  apply_rel ctx position args = Some out ->
  closed_annotated #|ctx| out.
Proof.
  unfold apply_rel.
  destruct (nth_error ctx position) as [d|] eqn:decl; cbn [bind]; [|discriminate].
  destruct (decompose_prod_decls (lift0 (S position) d.(decl_type)) d.(decl_sort))
    as [[tele result] s] eqn:decomposed.
  intros ctx_closed args_closed applied.
  have position_bound : position < #|ctx| by eapply nth_error_Some_length; exact decl.
  have decl_closed := closed_context_field_type _ _ _ _ ctx_closed decl.
  have type_closed : closedn #|ctx| (lift0 (S position) d.(decl_type)).
  { replace #|ctx| with (#|ctx| - S position + 0 + S position) by lia.
    now apply closedn_lift. }
  destruct (decompose_prod_decls_closed _ _ _ _ _ _ type_closed decomposed)
    as [tele_closed result_closed].
  eapply apply_telescope_closed; [| | | |exact args_closed|exact applied].
  - now cbn [length]; rw Nat.add_0_r List.rev_involutive.
  - now cbn [length]; rw Nat.add_0_r List.length_rev.
  - cbn [closedn]. now apply Nat.ltb_lt.
  - reflexivity.
Qed.

Local Lemma apply_source_type_closed k ty s f values args out :
  closedn (k + #|values|) ty ->
  closedn k f -> forallb (closedn k) values -> forallb (closedn k) args ->
  apply_source_type ty s f values args = Some out ->
  closed_annotated k out.
Proof.
  induction ty in s, f, values, args |- *;
    intros type_closed f_closed values_closed args_closed computed;
    cbn [apply_source_type] in computed;
    try solve [destruct args; [|discriminate]; injection computed as <-;
      split; cbn [annotated_value annotated_type]; [exact f_closed|exact (closedn_subst0 _ _ _ values_closed type_closed)]].
  - eapply IHty; eassumption.
  - destruct args as [|arg args]; [discriminate|].
    cbn [closedn] in type_closed. move/andP: type_closed => [dom codom].
    move/andP: args_closed => [arg_closed args_closed].
    eapply IHty2; [| | |exact args_closed|exact computed].
    + now cbn [length]; rw Nat.add_succ_r.
    + cbn [closedn].
      have dom' : closedn k (subst values 0 ty1) by now apply closedn_subst0.
      have codom' : closedn (S k) (subst values 1 ty2).
      { rw -Nat.add_1_r. eapply closedn_subst; [exact values_closed|].
        now rw Nat.add_1_r Nat.add_succ_l. }
      now rw dom' codom' f_closed arg_closed.
    + cbn [forallb]. now rw arg_closed values_closed.
  - cbn [closedn] in type_closed.
    move/andP: type_closed => [/andP [/andP [value _] body] _].
    eapply IHty3; [|exact f_closed| |exact args_closed|exact computed].
    + now cbn [length]; rw Nat.add_succ_r.
    + cbn [forallb]. rw values_closed andb_true_r. now apply closedn_subst0.
Qed.

Local Lemma apply_source_rel_closed ctx position args out :
  closedn_ctx 0 ctx ->
  forallb (closedn #|ctx|) args ->
  apply_source_rel ctx position args = Some out ->
  closed_annotated #|ctx| out.
Proof.
  unfold apply_source_rel.
  destruct (nth_error ctx position) as [d|] eqn:decl; cbn [bind]; [|discriminate].
  intros ctx_closed args_closed applied.
  have position_bound : position < #|ctx| by eapply nth_error_Some_length; exact decl.
  have decl_closed := closed_context_field_type _ _ _ _ ctx_closed decl.
  eapply apply_source_type_closed; [| | |exact args_closed|exact applied].
  - cbn [length]. replace (#|ctx| + 0) with (#|ctx| - S position + 0 + S position) by lia.
    now apply closedn_lift.
  - cbn [closedn]. now apply Nat.ltb_lt.
  - reflexivity.
Qed.

Local Lemma context_arguments_closed Γ offset k :
  offset + #|Γ| <= k ->
  forallb (closedn k) (context_arguments Γ offset).
Proof.
  intro bound. unfold context_arguments.
  apply forallb_forall. intros t member.
  eapply (@closed_upwards (offset + #|Γ|) t); [|exact bound].
  apply (proj1 (forallb_forall _ _) (closedn_to_extended_list_k Γ offset)).
  exact member.
Qed.

Local Lemma closed_context_append k (inner outer : context) :
  closedn_ctx k outer ->
  closedn_ctx (#|outer| + k) inner ->
  closedn_ctx k (inner ++ outer).
Proof.
  intros outer_closed inner_closed. rw closedn_ctx_app Nat.add_comm.
  now rw outer_closed inner_closed.
Qed.

Local Lemma make_ind_closed kn u i uniform nonuniform indices extra :
  closedn (extra + #|uniform| + #|nonuniform| + #|indices|)
    (make_ind kn u i uniform nonuniform indices extra).
Proof.
  unfold make_ind. cbn [closedn]. rw !forallb_app.
  apply/andP; split; [|apply/andP; split]; apply context_arguments_closed; lia.
Qed.

Local Lemma make_return_context_closed kn u i component uniform nonuniform extra :
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx (#|nonuniform| + #|uniform|) (get_indices u component) ->
  closedn_ctx (extra + #|uniform|)
    (make_return_context kn u i component uniform nonuniform extra).
Proof.
  intros params indices. unfold make_return_context.
  rw closedn_ctx_cons.
  apply/andP; split.
  - apply closed_context_append; [now apply closedn_ctx_lift|].
    rw lift_context_length.
    replace (#|nonuniform| + (extra + #|uniform|)) with (extra + (#|nonuniform| + #|uniform|)) by lia.
    now apply closedn_ctx_lift.
  - unfold closed_decl, test_decl. cbn [vass decl_body decl_type option_default].
    rw andb_true_l length_app !lift_context_length.
    replace (extra + #|uniform| + (#|get_indices u component| + #|nonuniform|)) with
      (extra + #|uniform| + #|nonuniform| + #|get_indices u component|) by lia.
    exact (make_ind_closed _ _ _ _ _ _ _).
Qed.

Local Lemma make_type_pred_closed kn u i component s uniform nonuniform extra :
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx (#|nonuniform| + #|uniform|) (get_indices u component) ->
  closedn (extra + #|uniform|) (make_type_pred kn u i component s uniform nonuniform extra).1.
Proof.
  intros params indices. unfold make_type_pred, close_prods. cbn [fst].
  rw closedn_it_mkProd_or_LetIn andb_true_r.
  change (closedn_ctx (extra + #|uniform|) (make_return_context kn u i component uniform nonuniform extra)).
  now apply make_return_context_closed.
Qed.

Local Lemma make_rec_call_hyp_closed kn mib s n_uparams Γ pred_offset arg_position arg_type arg_sort hyp :
  closedn_ctx 0 Γ ->
  closedn #|Γ| arg_type ->
  make_rec_call_hyp kn mib s n_uparams Γ pred_offset arg_position arg_type arg_sort =
    Some (Some hyp) ->
  closedn #|Γ| hyp.1.
Proof.
  intros ctx_closed arg_type_closed. unfold make_rec_call_hyp, recursive_field_view.
  destruct (decompose_prod_decls arg_type arg_sort) as [[locals head] sd] eqn:decomposed.
  destruct head; try discriminate.
  destruct (kn == inductive_mind ind); [|discriminate].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
  destruct (apply_source_rel (locals ++ Γ) (arg_position + #|locals|)
    (context_arguments locals 0)) as [value|] eqn:generated_value;
    cbn [bind]; [|discriminate].
  unfold make_pred.
  destruct (apply_rel (locals ++ Γ)
    (pred_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
    (skipn n_uparams (firstn mib.(ind_npars) args) ++
      skipn mib.(ind_npars) args ++ [value.(annotated_value)])) as [out|] eqn:generated;
    cbn [bind]; [|discriminate].
  intros computed. injection computed as <-.
  destruct (decompose_prod_decls_closed _ _ _ _ _ _ arg_type_closed decomposed)
    as [locals_closed head_closed].
  have ctx' : closedn_ctx 0 (locals ++ Γ).
  { apply closed_context_append; [exact ctx_closed|]. now rw Nat.add_0_r. }
  destruct (apply_source_rel_closed _ _ (context_arguments locals 0) _ ctx' ltac:(apply context_arguments_closed; rw length_app; lia) generated_value)
    as [value_closed _].
  have args_closed : forallb (closedn #|locals ++ Γ|) args.
  { rw length_app Nat.add_comm. exact head_closed. }
  have first_closed : forallb (closedn #|locals ++ Γ|) (firstn mib.(ind_npars) args).
  { have split_args : firstn mib.(ind_npars) args ++ skipn mib.(ind_npars) args = args.
    { apply firstn_skipn. }
    rw -split_args forallb_app in args_closed.
    exact (proj1 (andb_prop _ _ args_closed)). }
  have all_closed : forallb (closedn #|locals ++ Γ|)
    (skipn n_uparams (firstn mib.(ind_npars) args) ++
      skipn mib.(ind_npars) args ++ [value.(annotated_value)]).
  { rw !forallb_app. cbn [forallb].
    rw value_closed (forallb_skipn _ _ _ first_closed) (forallb_skipn _ _ _ args_closed).
    reflexivity. }
  destruct (apply_rel_closed _ _ _ _ ctx' all_closed generated) as [out_closed _].
  cbn [close_prods fst].
  rw closedn_it_mkProd_or_LetIn locals_closed andb_true_l.
  rw -(Nat.add_comm #|locals|) -length_app.
  exact out_closed.
Qed.

Local Lemma closed_decl_relocate (arg : context_decl) k (positions : list nat) extra :
  closed_decl (k + #|positions|) arg ->
  Forall (fun i => i < k + extra) positions ->
  closed_decl (k + extra) (map_decl (relocate_fields positions extra) arg).
Proof.
  intros arg_closed positions_bound.
  have values_closed : forallb (closedn (k + extra)) (map tRel positions).
  { rw forallb_map. apply forallb_forall.
    intros i member. apply Nat.ltb_lt.
    exact (proj1 (Forall_forall _ _) positions_bound i member). }
  have relocate_closed : forall t, closedn (k + #|positions|) t ->
    closedn (k + extra) (relocate_fields positions extra t).
  { intros t closed. unfold relocate_fields.
    apply closedn_subst0; [exact values_closed|].
    rw length_map.
    replace (k + extra + #|positions|) with (k + #|positions| + extra) by lia.
    now apply closedn_lift. }
  destruct arg as [na [value|] ty s]; cbn [map_decl closed_decl test_decl decl_body decl_type] in *.
  - move/andP: arg_closed => [value_closed ty_closed].
    apply/andP. split; now apply relocate_closed.
  - now apply relocate_closed.
Qed.

Local Lemma make_args_and_rec_calls_closed kn mib s n_uparams pred_offset base args ctx positions
    final_ctx final_positions :
  closedn_ctx 0 base ->
  closedn_ctx #|base| ctx ->
  closedn_ctx (#|base| + #|positions|) (List.rev args) ->
  Forall (fun i => i < #|ctx|) positions ->
  make_args_and_rec_calls kn mib s n_uparams pred_offset base args ctx positions =
    Some (final_ctx, final_positions) ->
  closedn_ctx #|base| final_ctx /\
  Forall (fun i => i < #|final_ctx|) final_positions.
Proof.
  intros base_closed.
  unfold make_args_and_rec_calls.
  induction args as [|arg args ih] in ctx, positions |- *.
  - intros ctx_closed _ bounded eq. injection eq as <- <-. now split.
  - cbn [map interleave_induction_hypotheses List.rev].
    rw closedn_ctx_app closedn_ctx_tip.
    rw Nat.sub_0_r.
    move=> ctx_closed /andP [arg_closed args_closed] positions_bound.
    set (arg' := map_decl (relocate_fields positions #|ctx|) arg).
    have relocated : closed_decl (#|base| + #|ctx|) arg'.
    { apply closed_decl_relocate; [exact arg_closed|].
      eapply Forall_impl; [exact positions_bound|]. intros i hi. cbn in hi. lia. }
    have extended : closedn_ctx #|base| (arg' :: ctx).
    { now rw closedn_ctx_cons ctx_closed relocated. }
    have args_closed' : closedn_ctx (#|base| + (S #|positions|)) (List.rev args).
    { cbn [length] in args_closed. rw Nat.add_1_r in args_closed. now rw Nat.add_succ_r. }
    have one_step : Forall (fun i => i < #|arg' :: ctx|) (0 :: map S positions).
    { cbn [length]. constructor; [lia|].
      apply Forall_map. eapply Forall_impl; [exact positions_bound|]. cbn in *; lia. }
    destruct (decl_body arg') as [value|] eqn:body_at.
    + cbn [bind]. apply ih; [exact extended| |exact one_step].
      cbn [length]. now rw length_map.
    + destruct (make_rec_call_hyp kn mib s n_uparams (arg' :: ctx ++ base)
        (pred_offset + S #|ctx|) 0 (lift0 1 arg'.(decl_type)) arg'.(decl_sort))
        as [[hyp|]|] eqn:hyp_at; cbn [bind]; [| |discriminate].
      * have full_context : closedn_ctx 0 ((arg' :: ctx) ++ base).
        { apply closed_context_append; [exact base_closed|]. now rw Nat.add_0_r. }
        have arg_type_closed : closedn #|arg' :: ctx ++ base| (lift0 1 arg'.(decl_type)).
        { cbn [length]. rw length_app.
          replace (S (#|ctx| + #|base|)) with (#|base| + #|ctx| + 1) by lia.
          apply closedn_lift.
          unfold closed_decl, test_decl in relocated.
          exact (proj2 (andb_prop _ _ relocated)). }
        pose proof (hyp_closed := make_rec_call_hyp_closed _ _ _ _ _ _ _ _ _ _
          full_context arg_type_closed hyp_at).
        apply ih; [| |].
        -- rw closedn_ctx_cons extended andb_true_l. cbn [closed_decl test_decl decl_body decl_type length].
           cbn [length] in hyp_closed. rw length_app in hyp_closed.
           now replace (#|base| + S #|ctx|) with (S (#|ctx| + #|base|)) by lia.
        -- cbn [length]. now rw !length_map.
        -- change (Forall (fun i => i < S (S #|ctx|)) (map S (0 :: map S positions))).
           apply Forall_map.
           eapply Forall_impl; [exact one_step|]. cbn [length] in *; lia.
      * apply ih; [exact extended| |exact one_step].
        cbn [length]. now rw length_map.
Qed.

Local Lemma constructor_values_closed k (args : context) positions :
  Forall (fun i => i < k) positions ->
  forallb (closedn k) (List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine args positions))).
Proof.
  rw forallb_rev. induction args as [|d args ih] in positions |- *; [reflexivity|].
  destruct positions as [|i positions]; [reflexivity|].
  inversion 1 as [|? ? bounded rest]; subst.
  cbn [combine flat_map fst snd]. destruct d.(decl_body).
  - exact (ih _ rest).
  - cbn [app forallb closedn]. rw (proj2 (Nat.ltb_lt _ _) bounded). exact (ih _ rest).
Qed.

Local Lemma forallb_subst_instance_closed k u ts :
  forallb (closedn k) ts -> forallb (closedn k) (map (subst_instance u) ts).
Proof.
  induction ts as [|t ts ih]; cbn [map forallb]; [reflexivity|].
  rw closedn_subst_instance. move/andP=> [t_closed ts_closed].
  now rw t_closed (ih ts_closed).
Qed.

Local Lemma interleave_positions_length build s base_depth args ctx positions final_ctx final_positions :
  interleave_induction_hypotheses build s base_depth args ctx positions =
    Some (final_ctx, final_positions) ->
  #|final_positions| = #|positions| + #|args|.
Proof.
  induction args as [|[original arg] args ih] in ctx, positions |- *.
  - cbn. intros eq. injection eq as <- <-. now rw Nat.add_0_r.
  - cbn [interleave_induction_hypotheses].
    destruct (build ctx original (map_decl
      (relocate_fields positions (#|ctx| - base_depth)) arg)) as [[hyp|]|];
      cbn [bind]; [| |discriminate].
    all: intros computed; apply ih in computed; cbn [length] in *;
      rw ?length_map in computed; cbn [length] in computed; rw ?length_map in computed; lia.
Qed.

Module ElimFacts := PCUICSyntacticPositivityEliminatorsCorrect.

(** A generated IH closes a motive application over the field's locals. *)
Definition induction_hypothesis_shape (ty : term) : Prop :=
  exists locals ctx position params indices field motive s,
    make_pred (locals ++ ctx) position params indices field = Some motive /\
    ty = it_mkProd_or_LetIn locals s motive.(annotated_value).

Lemma induction_hypothesis_telescope ty :
  induction_hypothesis_shape ty ->
  exists locals result s, isApp result = true /\
    ty = it_mkProd_or_LetIn locals s result.
Proof.
  intros (locals & ctx & position & params & indices & field & motive & s & made & ->).
  exists locals, motive.(annotated_value), s. split; [|reflexivity].
  now eapply ElimFacts.make_pred_isApp.
Qed.

Definition field_hypothesis_at (ctx : context) (position : nat) : Prop :=
  0 < position /\
  exists ih, nth_error ctx (position - 1) = Some ih /\
    induction_hypothesis_shape ih.(decl_type).

Local Lemma field_hypothesis_at_weaken (ctx : context) decl position :
  field_hypothesis_at ctx position ->
  field_hypothesis_at (decl :: ctx) (S position).
Proof.
  intros [positive [ih [found shape]]].
  split; [lia|]. exists ih. split; [|exact shape].
  destruct position; [lia|].
  replace (S (S position) - 1) with (S position) by lia.
  replace (S position - 1) with position in found by lia.
  exact found.
Qed.

(** The positions record constructor fields in reverse insertion order.
    Prepending declarations shifts all earlier field and IH positions
    together. *)
Lemma interleave_induction_hypotheses_layout
    (select : context_decl -> Prop) build s base_depth args ctx positions
    originals final_ctx final_positions :
  (forall ctx positions original arg output,
    In (original, arg) args ->
    build ctx original (map_decl
      (relocate_fields positions (#|ctx| - base_depth)) arg) = Some output ->
    select original ->
    exists ih, output = Some ih /\ induction_hypothesis_shape ih.1) ->
  Forall2 (fun original position =>
    select original -> field_hypothesis_at ctx position) originals positions ->
  interleave_induction_hypotheses build s base_depth args ctx positions =
    Some (final_ctx, final_positions) ->
  Forall2 (fun original position =>
    select original -> field_hypothesis_at final_ctx position)
    (List.rev (map fst args) ++ originals) final_positions.
Proof.
  induction args as [|[original arg] args ih] in ctx, positions, originals |- *.
  - intros make_ih layout computed. now injection computed as <- <-.
  - intros make_ih layout. cbn [interleave_induction_hypotheses].
    set (field := map_decl (relocate_fields positions (#|ctx| - base_depth)) arg).
    destruct (build ctx original field) as [[hyp|]|] eqn:built;
      cbn [bind]; [| |discriminate].
    all: intros computed; cbn [map List.rev fst]; rw -app_assoc.
    + eapply ih; [| |exact computed].
      * intros. eapply make_ih; [right; eassumption|eassumption|assumption].
      * cbn [map app]. constructor.
        -- intros selected.
           destruct (make_ih _ _ _ _ _ (or_introl eq_refl) built selected)
             as [h [[= <-] shape]].
           split; [lia|]. eexists. split; [reflexivity|exact shape].
        -- rw map_map. apply Forall2_map_right.
           eapply Forall2_impl; [exact layout|].
           intros field_decl position same selected. now do 2 apply field_hypothesis_at_weaken.
    + eapply ih; [| |exact computed].
      * intros. eapply make_ih; [right; eassumption|eassumption|assumption].
      * constructor.
        -- intros selected.
           destruct (make_ih _ _ _ _ _ (or_introl eq_refl) built selected)
             as [h [bad _]].
           discriminate bad.
        -- apply Forall2_map_right.
           eapply Forall2_impl; [exact layout|].
           intros field_decl position same selected. now apply field_hypothesis_at_weaken.
Qed.

Lemma recursive_field_view_isSome_signature kn ty s :
  isSome (recursive_field_view kn ty s) =
  match ElimFacts.recursive_signature ty with
  | Some (ind, _) => eqb kn ind.(inductive_mind)
  | None => false
  end.
Proof.
  pose proof (signature := ElimFacts.recursive_signature_decompose ty s).
  pose proof (terminal := decompose_prod_decls_head ty s).
  unfold recursive_field_view.
  destruct (decompose_prod_decls ty s) as [[locals head] sort].
  rewrite <- signature.
  destruct head; try reflexivity;
    try solve [destruct terminal as [no_product no_wrapper];
      cbn in no_product, no_wrapper; discriminate].
  cbn [ElimFacts.recursive_signature]. now destruct (kn == ind.(inductive_mind)).
Qed.

Local Definition is_selected_constructor_field kn (d : context_decl) :=
  negb (isSome d.(decl_body)) && isSome (recursive_field_view kn d.(decl_type) d.(decl_sort)).

Local Lemma make_rec_call_hyp_shape kn mib s nup ctx offset position ty sort output :
  recursive_field_view kn ty sort <> None ->
  make_rec_call_hyp kn mib s nup ctx offset position ty sort = Some output ->
  exists ih, output = Some ih /\ induction_hypothesis_shape ih.1.
Proof.
  unfold make_rec_call_hyp.
  destruct (recursive_field_view kn ty sort) as [[[locals ind] args]|]; [|congruence].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
  destruct (apply_source_rel (locals ++ ctx) (position + #|locals|)
    (context_arguments locals 0)) as [field|]; cbn [bind]; [|discriminate].
  destruct (make_pred _ _ _ _ _) as [motive|] eqn:computed; cbn [bind]; [|discriminate].
  intros _ [= <-]. eexists. split; [reflexivity|].
  unfold induction_hypothesis_shape.
  exists locals, ctx. do 5 eexists. exists s.
  split; [exact computed|reflexivity].
Qed.

Local Lemma make_args_and_rec_calls_layout kn mib s nup offset base args ctx positions
    originals final_ctx final_positions :
  Forall2 (fun original position =>
    is_selected_constructor_field kn original -> field_hypothesis_at ctx position)
    originals positions ->
  make_args_and_rec_calls kn mib s nup offset base args ctx positions =
    Some (final_ctx, final_positions) ->
  Forall2 (fun original position =>
    is_selected_constructor_field kn original -> field_hypothesis_at final_ctx position)
    (List.rev args ++ originals) final_positions.
Proof.
  intros layout generated. unfold make_args_and_rec_calls in generated.
  have list_eq : map fst (map (fun d : context_decl => (d, d)) args) = args
    by rw map_map /= map_id.
  rw -list_eq.
  eapply interleave_induction_hypotheses_layout; [|exact layout|exact generated].
  intros processed field_positions original arg output member made selected.
  apply in_map_iff in member as [d [[= <- <-] _]].
  cbn [map_decl decl_body decl_type decl_sort] in made.
  move/andP: selected => [assumption_field recursive_field].
  destruct d.(decl_body) eqn:body; [discriminate|].
  eapply make_rec_call_hyp_shape; [|exact made].
  intro missing.
  have before := recursive_field_view_isSome_signature kn d.(decl_type) d.(decl_sort).
  have after := recursive_field_view_isSome_signature kn
    (lift0 1 (relocate_fields field_positions (#|processed| - 0) d.(decl_type))) d.(decl_sort).
  rw missing /= ElimFacts.recursive_signature_lift ElimFacts.recursive_signature_relocate -before in after.
  now rw -after in recursive_field.
Qed.

(** The position of an IH in a successfully generated open method, as
    indexed by the original constructor context. *)
Lemma make_eliminator_method_field_hypothesis kn u mib s component constructor ctor
    uniform nonuniform previous outer method field_index position :
  make_eliminator_method kn u mib s component constructor ctor uniform nonuniform
    previous outer = Some method ->
  nth_error (PCUICFixPremGuard.recursive_field_selection (mkInd kn component) ctor.(cstr_args))
    field_index = Some true ->
  nth_error method.(method_field_positions) field_index = Some position ->
  field_hypothesis_at method.(method_inputs) position.
Proof.
  unfold make_eliminator_method, get_args.
  set (extra := #|mib.(ind_bodies)| + previous).
  set (nuparams := lift_context extra 0 nonuniform).
  set (args := subst_instance u ctor.(cstr_args)).
  set (lifted := lift_context extra #|nonuniform| args).
  destruct (make_args_and_rec_calls kn mib s #|context_arguments uniform 0|
    (#|nonuniform| + previous) (nuparams ++ outer) (List.rev lifted) [] [])
    as [[fields positions]|] eqn:layout; cbn [bind]; [|discriminate].
  destruct (make_pred _ _ _ _ _) as [motive|]; cbn [bind]; [|discriminate].
  intros [= <-] selected found. cbn [method_field_positions method_inputs] in *.
  pose proof (ordered := make_args_and_rec_calls_layout _ _ _ _ _ _ _ _ _ [] _ _
    (Forall2_nil _) layout).
  rw List.rev_involutive app_nil_r in ordered.
  unfold PCUICFixPremGuard.recursive_field_selection in selected.
  rw nth_error_map in selected.
  destruct (nth_error ctor.(cstr_args) field_index) as [field|] eqn:field_at; [|discriminate].
  cbn in selected. injection selected as selected.
  have lifted_at : nth_error lifted field_index =
    Some (map_decl (lift extra (#|nonuniform| + #|args| - S field_index))
      (subst_instance u field)).
  { unfold lifted, args. rw nth_error_lift_context.
    change (subst_instance u ctor.(cstr_args)) with
      (map (subst_instance u) ctor.(cstr_args)).
    now rw nth_error_map field_at. }
  have selected_lifted : is_selected_constructor_field kn
    (map_decl (lift extra (#|nonuniform| + #|args| - S field_index))
      (subst_instance u field)).
  { unfold is_selected_constructor_field.
    destruct field as [na [body|] A sort]; [discriminate selected|].
    change (isSome (recursive_field_view kn A sort) = true) in selected.
    change (isSome (recursive_field_view kn
      (lift extra (#|nonuniform| + #|args| - S field_index) (subst_instance u A))
      (subst_instance_sort u sort)) = true).
    rw recursive_field_view_isSome_signature in selected.
    now rw recursive_field_view_isSome_signature ElimFacts.recursive_signature_lift ElimFacts.recursive_signature_instance. }
  pose proof (has_ih := Forall2_nth_error field_index _ _ ordered lifted_at found selected_lifted).
  destruct has_ih as [positive [ih [ih_at type_shape]]].
  split; [exact positive|]. exists ih. split; [|exact type_shape].
  now apply nth_error_app_left.
Qed.

(** The open telescope and its arguments are scoped under the same prefix. *)
Local Lemma make_eliminator_method_closed kn u mib s component constructor ctor uniform nonuniform previous outer out :
  #|outer| = #|uniform| + #|mib.(ind_bodies)| + previous ->
  closedn_ctx 0 outer ->
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx (#|nonuniform| + #|uniform|) ctor.(cstr_args) ->
  forallb (closedn (#|nonuniform| + #|uniform| + #|ctor.(cstr_args)|)) ctor.(cstr_indices) ->
  make_eliminator_method kn u mib s component constructor ctor uniform nonuniform previous outer = Some out ->
  closedn_ctx #|outer| out.(method_inputs) ×
  closedn (#|method_inputs out| + #|outer|) out.(method_result) ×
  forallb (closedn (#|method_inputs out| + #|outer|)) out.(method_motive_arguments) ×
  Forall (fun position => position < #|method_inputs out|) out.(method_field_positions) ×
  #|out.(method_field_positions)| = #|ctor.(cstr_args)| ×
  #|out.(method_motive_arguments)| = S (context_assumptions nonuniform + #|ctor.(cstr_indices)|).
Proof.
  intros outer_len outer_closed nonuniform_closed args_closed indices_closed.
  unfold make_eliminator_method, get_args.
  set (extra := #|mib.(ind_bodies)| + previous).
  set (nuparams' := lift_context extra 0 nonuniform).
  set (base := nuparams' ++ outer).
  set (args := subst_instance u ctor.(cstr_args)).
  destruct (make_args_and_rec_calls kn mib s #|context_arguments uniform 0|
    (#|nonuniform| + previous) base (List.rev (lift_context extra #|nonuniform| args)) [] [])
    as [[fields positions]|] eqn:fields_at; cbn [bind]; [|discriminate].
  have nuparams_closed : closedn_ctx #|outer| nuparams'.
  { unfold nuparams', extra. rw outer_len.
    replace (#|uniform| + #|mib.(ind_bodies)| + previous)
      with (#|mib.(ind_bodies)| + previous + #|uniform|) by lia.
    now apply closedn_ctx_lift. }
  have base_closed : closedn_ctx 0 base.
  { unfold base. apply closed_context_append; [exact outer_closed|].
    now rw Nat.add_0_r. }
  have args_closed' : closedn_ctx #|base| (lift_context extra #|nonuniform| args).
  { unfold base, nuparams'. rw length_app lift_context_length outer_len.
    unfold extra, args.
    replace (#|nonuniform| + (#|uniform| + #|mib.(ind_bodies)| + previous)) with
      (#|mib.(ind_bodies)| + previous + (#|nonuniform| + #|uniform|)) by lia.
    apply closedn_ctx_lift. now rw closedn_subst_instance_context. }
  destruct (make_args_and_rec_calls_closed _ _ _ _ _ base (List.rev (lift_context extra #|nonuniform| args)) [] [] fields positions base_closed
    eq_refl ltac:(now cbn [length]; rw Nat.add_0_r List.rev_involutive) (Forall_nil _) fields_at)
    as [fields_closed positions_bound].
  unfold make_pred.
  set (indices := map (fun t => relocate_fields positions #|fields|
    (lift extra (#|args| + #|nonuniform|) t)) (map (subst_instance u) ctor.(cstr_indices))).
  set (params := context_arguments uniform (#|fields| + #|nonuniform| + extra) ++
    context_arguments nonuniform #|fields|).
  set (values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine args positions))).
  destruct (apply_rel (fields ++ base) (#|fields| + #|nonuniform| + previous + (#|mib.(ind_bodies)| - S component))
    (context_arguments nonuniform #|fields| ++ indices ++
      [tConstruct (mkInd kn component) constructor u (params ++ values)]))
    as [result|] eqn:computed; cbn [bind]; [|discriminate].
  intros generated. injection generated as <-.
  have base_len : #|base| = #|nonuniform| + #|outer| by unfold base, nuparams'; rw length_app lift_context_length.
  have params_closed : forallb (closedn #|fields ++ base|) params.
  { unfold params. rw forallb_app. apply/andP; split;
      apply context_arguments_closed; rw length_app base_len outer_len; unfold extra; lia. }
  have values_closed : forallb (closedn #|fields ++ base|) values.
  { apply constructor_values_closed. eapply Forall_impl; [exact positions_bound|].
    intros i hi. cbn in hi. rw length_app. lia. }
  have positions_len : #|positions| = #|args|.
  { unfold make_args_and_rec_calls in fields_at.
    apply interleave_positions_length in fields_at.
    cbn [length] in fields_at.
    now rw length_map List.length_rev lift_context_length in fields_at. }
  have indices_closed' : forallb (closedn #|fields ++ base|) indices.
  { unfold indices. rw forallb_map.
    apply forallb_forall. intros ind_value member.
    apply in_map_iff in member as [raw [<- raw_member]].
    apply closedn_subst0.
    + rw forallb_map. apply forallb_forall. intros i member.
      apply Nat.ltb_lt. rw length_app.
      pose proof (proj1 (Forall_forall _ _) positions_bound i member) as hi. cbn in hi. lia.
    + have raw_closed := proj1 (forallb_forall _ _) indices_closed raw raw_member.
      rw length_app length_map positions_len base_len outer_len.
      unfold extra, args. rw subst_instance_length.
      replace (#|fields| + (#|nonuniform| + (#|uniform| + #|mib.(ind_bodies)| + previous)) + #|cstr_args ctor|) with
        (#|nonuniform| + #|uniform| + #|cstr_args ctor| + (#|mib.(ind_bodies)| + previous) + #|fields|) by lia.
      apply closedn_lift, closedn_lift. now rw closedn_subst_instance. }
  have args_result_closed : forallb (closedn #|fields ++ base|)
    (context_arguments nonuniform #|fields| ++ indices ++
      [tConstruct (mkInd kn component) constructor u (params ++ values)]).
  { rw !forallb_app indices_closed'. cbn [forallb closedn].
    rw forallb_app params_closed values_closed. cbn. rw andb_true_r.
    apply context_arguments_closed. rw length_app base_len. lia. }
  have full_context : closedn_ctx 0 (fields ++ base).
  { apply closed_context_append; [exact base_closed|]. now rw Nat.add_0_r. }
  destruct (apply_rel_closed _ _ _ _ full_context args_result_closed computed) as [result_closed _].
  cbn [method_inputs method_result method_motive_arguments method_field_positions].
  have size : #|fields ++ base| = #|fields ++ nuparams'| + #|outer|.
  { rw (length_app fields base) (length_app fields nuparams') base_len. unfold nuparams'. rw lift_context_length. lia. }
  split.
  - apply closed_context_append; [exact nuparams_closed|].
    unfold nuparams'. rw lift_context_length. now rw base_len in fields_closed.
  - rw -size. split; [exact result_closed|]. split; [exact args_result_closed|].
    split.
    + eapply Forall_impl; [exact positions_bound|].
      intros i hi. cbn in hi. rw length_app. lia.
    + split.
      * rw positions_len. apply subst_instance_length.
      * unfold indices. rw !length_app !length_map context_arguments_length.
        cbn [length]. lia.
Qed.

Local Lemma make_type_ctor_closed kn u mib s component constructor ctor uniform nonuniform previous outer out :
  #|outer| = #|uniform| + #|mib.(ind_bodies)| + previous ->
  closedn_ctx 0 outer ->
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx (#|nonuniform| + #|uniform|) ctor.(cstr_args) ->
  forallb (closedn (#|nonuniform| + #|uniform| + #|ctor.(cstr_args)|)) ctor.(cstr_indices) ->
  make_type_ctor kn u mib s component constructor ctor uniform nonuniform previous outer = Some out ->
  closedn #|outer| out.1.
Proof.
  intros len outer_closed nu args indices.
  unfold make_type_ctor.
  destruct make_eliminator_method as [method|] eqn:made; [|discriminate].
  intros [= <-].
  destruct (make_eliminator_method_closed _ _ _ _ _ _ _ _ _ _ _ _ len outer_closed nu args indices made)
    as [inputs [result _]].
  unfold close_method. cbn [close_prods fst].
  rw closedn_it_mkProd_or_LetIn. apply/andP. split; [exact inputs|].
  now rw Nat.add_comm.
Qed.

Local Lemma closedn_ctx_rev_mapi {A} k (f : nat -> A -> context_decl) xs :
  (forall i x, nth_error xs i = Some x -> closed_decl (k + i) (f i x)) ->
  closedn_ctx k (List.rev (mapi f xs)).
Proof.
  unfold mapi.
  suffices lem : forall start k xs,
    (forall i x, nth_error xs i = Some x -> closed_decl (k + i) (f (start + i) x)) ->
    closedn_ctx k (List.rev (mapi_rec f xs start)).
  { intros h. exact (lem 0 k xs h). }
  intros start k' xs'.
  induction xs' as [|x xs' ih] in start, k' |- *; [reflexivity|].
  intros closed. cbn [mapi_rec List.rev].
  apply closed_context_append.
  - rw closedn_ctx_tip. rw -(Nat.add_0_r k') -(Nat.add_0_r start).
    exact (closed 0 x eq_refl).
  - apply ih. intros i y found. cbn [length Nat.add].
    rw -!Nat.add_succ_r.
    exact (closed (S i) y found).
Qed.

Local Lemma make_pred_context_closed kn u mib s uniform nonuniform :
  closedn_ctx #|uniform| nonuniform ->
  Forall (fun component => closedn_ctx (#|nonuniform| + #|uniform|) (get_indices u component)) mib.(ind_bodies) ->
  closedn_ctx #|uniform| (make_pred_context kn u mib s uniform nonuniform).
Proof.
  intros params components. unfold make_pred_context.
  apply closedn_ctx_rev_mapi. intros i component found.
  cbn [closed_decl test_decl decl_body decl_type].
  rw Nat.add_comm. apply make_type_pred_closed; [exact params|].
  apply (proj1 (Forall_forall _ _) components component).
  now eapply nth_error_In.
Qed.

Local Definition closed_ctor_args_indices n ctor :=
  closedn_ctx n ctor.(cstr_args) /\
  forallb (closedn (n + #|ctor.(cstr_args)|)) ctor.(cstr_indices).

Local Lemma make_ctor_context_closed kn u mib s uniform nonuniform preds ctors previous ctx methods :
  closedn_ctx 0 uniform ->
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx #|uniform| preds ->
  #|preds| = #|mib.(ind_bodies)| ->
  #|ctx| = previous ->
  closedn_ctx (#|uniform| + #|preds|) ctx ->
  Forall (fun '(_, _, ctor) => closed_ctor_args_indices (#|nonuniform| + #|uniform|) ctor) ctors ->
  make_ctor_context kn u mib s uniform nonuniform preds ctors previous ctx = Some methods ->
  closedn_ctx (#|uniform| + #|preds|) methods /\ #|methods| = previous + #|ctors|.
Proof.
  intros uniform_closed nonuniform_closed preds_closed preds_length.
  induction ctors as [|[[component constructor] ctor] ctors ih] in previous, ctx |- *.
  - rewrite make_ctor_context_nil. cbn [length]. intros <- ctx_closed _ result.
    injection result as <-. now rw Nat.add_0_r.
  - intros ctx_length ctx_closed ctors_closed.
    inversion ctors_closed as [|? ? ctor_closed ctors_tail]; subst.
    destruct ctor_closed as [args_closed indices_closed].
    rewrite make_ctor_context_cons.
    destruct (make_type_ctor kn u mib s component constructor ctor uniform nonuniform #|ctx| (ctx ++ preds ++ uniform))
      as [ty|] eqn:head; cbn [bind]; [|discriminate].
    intros tail.
    have outer_closed : closedn_ctx 0 (ctx ++ preds ++ uniform).
    { apply closed_context_append.
      - apply closed_context_append; [exact uniform_closed|]. now rw Nat.add_0_r.
      - rw length_app Nat.add_0_r Nat.add_comm. exact ctx_closed. }
    have outer_length : #|ctx ++ preds ++ uniform| = #|uniform| + #|mib.(ind_bodies)| + #|ctx|.
    { rw !length_app preds_length. lia. }
    have head_closed := make_type_ctor_closed _ _ _ _ _ _ _ _ _ _ _ _
      outer_length outer_closed nonuniform_closed args_closed indices_closed head.
    have ctx' : closedn_ctx (#|uniform| + #|preds|)
      (vass (mkBindAnn (nNamed (cstr_name ctor)) (relevance_of_sort s)) ty.2 ty.1 :: ctx).
    { rw closedn_ctx_cons ctx_closed andb_true_l. cbn [closed_decl test_decl decl_body decl_type].
      rw !length_app in head_closed.
      now replace (#|uniform| + #|preds| + #|ctx|) with (#|ctx| + (#|preds| + #|uniform|)) by lia. }
    destruct (ih _ _ eq_refl ctx' ctors_tail tail) as [methods_closed methods_length].
    split; [exact methods_closed|]. cbn [length] in *. lia.
Qed.

Local Lemma constructors_closed mib n :
  Forall (fun component => Forall (closed_ctor_args_indices n) component.(ind_ctors)) mib.(ind_bodies) ->
  Forall (fun '(_, _, ctor) => closed_ctor_args_indices n ctor) (constructors mib).
Proof.
  intro all.
  unfold constructors.
  apply Forall_forall. intros [[component constructor] ctor] member.
  apply in_concat in member as [constructors' [component_member ctor_member]].
  apply In_nth_error in component_member as [i component_at].
  rw nth_error_mapi in component_at.
  destruct (nth_error mib.(ind_bodies) i) as [body|] eqn:body_at; [|discriminate].
  cbn [option_map] in component_at. injection component_at as <-.
  apply In_nth_error in ctor_member as [j ctor_at].
  rw nth_error_mapi in ctor_at.
  destruct (nth_error body.(ind_ctors) j) as [ctor'|] eqn:ctor'_at; [|discriminate].
  cbn [option_map] in ctor_at. injection ctor_at as <- <- <-.
  apply (proj1 (Forall_forall _ _) (proj1 (Forall_forall _ _) all body (nth_error_In _ _ body_at))).
  now eapply nth_error_In.
Qed.

Local Lemma split_params_closed n mib u uniform nonuniform :
  closedn_ctx 0 mib.(ind_params) ->
  get_params_sep n mib u = (uniform, nonuniform) ->
  closedn_ctx 0 uniform /\ closedn_ctx #|uniform| nonuniform /\
  #|nonuniform| + #|uniform| = #|mib.(ind_params)|.
Proof.
  intros params_closed split.
  pose proof (partition := get_params_sep_partition _ _ _ _ _ split).
  have scoped : closedn_ctx 0 (subst_instance u mib.(ind_params)).
  { now rw closedn_subst_instance_context. }
  rw partition closedn_ctx_app Nat.add_0_l in scoped.
  move/andP: scoped => [u_closed nu_closed]. split; [exact u_closed|].
  split; [exact nu_closed|].
  apply (f_equal (@length _)) in partition.
  now rw subst_instance_length length_app in partition.
Qed.

Record eliminator_parameter_scope mib (p : eliminator_parameters) : Prop := {
  eliminator_uniform_closed : closedn_ctx 0 p.(elim_uniform);
  eliminator_nonuniform_closed : closedn_ctx #|p.(elim_uniform)| p.(elim_nonuniform);
  eliminator_parameter_length : #|p.(elim_nonuniform)| + #|p.(elim_uniform)| = #|mib.(ind_params)|;
  eliminator_parameter_assumptions : context_assumptions p.(elim_uniform) + context_assumptions p.(elim_nonuniform) = context_assumptions mib.(ind_params);
  eliminator_motives_length : #|p.(elim_motives)| = #|mib.(ind_bodies)|;
  eliminator_shared_closed : closedn_ctx 0 (shared_inputs p)
}.

Lemma make_eliminator_parameters_closed kn mib u s p :
  closed_inductive_decl mib ->
  make_eliminator_parameters kn u mib s = Some p ->
  eliminator_parameter_scope mib p.
Proof.
  move/andP=> [params_closed bodies_closed]. rewrite make_eliminator_parameters_equation. cbv zeta.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u)
    as [uniform nonuniform] eqn:split.
  destruct (split_params_closed _ _ _ _ _ params_closed split)
    as [uniform_closed [nonuniform_closed params_len]].
  set (preds := make_pred_context kn u mib s uniform nonuniform).
  have preds_len : #|preds| = #|mib.(ind_bodies)|.
  { unfold preds, make_pred_context. now rw List.length_rev mapi_length. }
  have preds_closed : closedn_ctx #|uniform| preds.
  { unfold preds. apply make_pred_context_closed; [exact nonuniform_closed|].
    apply Forall_forall. intros body member. unfold get_indices.
    rw closedn_subst_instance_context params_len.
    pose proof (scope := proj1 (forallb_forall _ _) bodies_closed body member).
    unfold closed_inductive_body in scope.
    move/andP: scope => [/andP [/andP [_ scoped] _] _]. exact scoped. }
  destruct (make_ctor_context kn u mib s uniform nonuniform preds (constructors mib) 0 [])
    as [methods|] eqn:methods_at; cbn [bind]; [|discriminate].
  have ctors_closed : Forall (fun '(_, _, ctor) => closed_ctor_args_indices (#|nonuniform| + #|uniform|) ctor)
    (constructors mib).
  { rw params_len. apply constructors_closed. apply Forall_forall.
    intros body member.
    pose proof (scope := proj1 (forallb_forall _ _) bodies_closed body member).
    unfold closed_inductive_body in scope.
    move/andP: scope => [/andP [_ ctors] _].
    apply Forall_forall. intros ctor ctor_member.
    pose proof (ctor_scope := proj1 (forallb_forall _ _) ctors ctor ctor_member).
    unfold closed_constructor_body in ctor_scope.
    move/andP: ctor_scope => [/andP [args indices] _]. now split. }
  destruct (make_ctor_context_closed _ _ _ _ _ _ preds _ 0 [] _
    uniform_closed nonuniform_closed preds_closed preds_len eq_refl eq_refl ctors_closed methods_at)
    as [methods_closed _].
  intros result. injection result as <-.
  constructor; try assumption.
  - cbn [elim_uniform elim_nonuniform].
    pose proof (partition := get_params_sep_partition _ _ _ _ _ split).
    apply (f_equal context_assumptions) in partition.
    rw context_assumptions_subst_instance context_assumptions_app in partition.
    now rw Nat.add_comm.
  - unfold shared_inputs; cbn [elim_methods elim_motives elim_uniform].
    apply closed_context_append.
    + apply closed_context_append; [exact uniform_closed|]. now rw Nat.add_0_r.
    + rw length_app Nat.add_0_r Nat.add_comm. exact methods_closed.
Qed.

Local Lemma make_signature_closed kn mib u s p i component sg :
  eliminator_parameter_scope mib p ->
  closedn_ctx #|mib.(ind_params)| component.(ind_indices) ->
  make_signature kn u mib s p i component = Some sg ->
  closedn_ctx 0 sg.(elim_inputs) /\
  closedn #|sg.(elim_inputs)| sg.(elim_result).
Proof.
  intros [uniform_closed nonuniform_closed params_len _ motives_len shared_closed] indices_closed.
  unfold make_signature.
  set (indices := get_indices u component).
  set (shared := shared_inputs p).
  set (locals := make_return_context kn u i component p.(elim_uniform) p.(elim_nonuniform)
    (#|mib.(ind_bodies)| + #|p.(elim_methods)|)).
  have shared_len : #|shared| = #|mib.(ind_bodies)| + #|p.(elim_methods)| + #|p.(elim_uniform)|.
  { unfold shared, shared_inputs. rw !length_app motives_len. lia. }
  have locals_closed : closedn_ctx #|shared| locals.
  { unfold locals. rw shared_len. apply make_return_context_closed;
      [exact nonuniform_closed|].
    unfold get_indices. now rw closedn_subst_instance_context params_len. }
  have local_len : #|locals| = S (#|indices| + #|p.(elim_nonuniform)|).
  { unfold locals, make_return_context, indices. cbn [length].
    now rw length_app !lift_context_length. }
  have inputs_closed : closedn_ctx 0 (locals ++ shared).
  { apply closed_context_append; [exact shared_closed|]. now rw Nat.add_0_r. }
  unfold make_pred.
  destruct (apply_rel (locals ++ shared)
     (#|p.(elim_nonuniform)| + #|indices| + 1 + #|p.(elim_methods)| + (#|mib.(ind_bodies)| - S i))
     (context_arguments p.(elim_nonuniform) (S #|indices|) ++ context_arguments indices 1 ++ [tRel 0]))
     as [result|] eqn:generated; cbn [bind]; [|discriminate].
  intros result_at. injection result_at as <-. cbn [elim_inputs elim_result].
  split; [exact inputs_closed|].
  have args_closed : forallb (closedn #|locals ++ shared|)
    (context_arguments p.(elim_nonuniform) (S #|indices|) ++ context_arguments indices 1 ++ [tRel 0]).
  { rw !forallb_app. apply/andP; split; [|apply/andP; split].
    - apply context_arguments_closed. rw length_app local_len. lia.
    - apply context_arguments_closed. rw length_app local_len. lia.
    - cbn [forallb closedn]. rw andb_true_r. apply Nat.ltb_lt. rw length_app local_len. lia. }
  exact (proj1 (apply_rel_closed _ _ _ _ inputs_closed args_closed generated)).
Qed.

Lemma gen_elim_type_closed mib ind u s ty :
  closed_inductive_decl mib ->
  gen_elim_type mib ind u s = Some ty ->
  closedn 0 ty.
Proof.
  intros mib_closed. unfold gen_elim_type.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:component_at;
    cbn [bind]; [|discriminate].
  destruct (make_eliminator_parameters ind.(inductive_mind) u mib s)
    as [p|] eqn:params_at; cbn [bind]; [|discriminate].
  destruct (make_signature ind.(inductive_mind) u mib s p ind.(inductive_ind) component)
    as [sg|] eqn:signature_at; cbn [bind]; [|discriminate].
  intros generated. injection generated as <-.
  pose proof (params_closed := make_eliminator_parameters_closed _ _ _ _ _ mib_closed params_at).
  have component_closed : closedn_ctx #|mib.(ind_params)| component.(ind_indices).
  { move/andP: mib_closed => [_ bodies_closed].
    have body_closed := proj1 (forallb_forall _ _) bodies_closed component (nth_error_In _ _ component_at).
    unfold closed_inductive_body in body_closed.
    move/andP: body_closed => [/andP [/andP [_ indices_closed] _] _]. exact indices_closed. }
  destruct (make_signature_closed _ _ _ _ _ _ _ _ params_closed component_closed signature_at)
    as [inputs_closed result_closed].
  unfold close_signature, close_prods. cbn [fst].
  now rw closedn_it_mkProd_or_LetIn inputs_closed andb_true_l.
Qed.

Local Lemma close_lambdas_closed (ambient : context) locals out :
  closedn_ctx #|ambient| locals ->
  closed_annotated (#|locals ++ ambient|) out ->
  closedn #|ambient| (close_lambdas locals out).(annotated_value).
Proof.
  intros locals_closed [value_closed type_closed]. unfold close_lambdas.
  rw length_app Nat.add_comm in value_closed, type_closed.
  now apply closedn_it_mkLambda_or_LetIn with (Γ := ambient).
Qed.

Local Lemma make_rec_call_proof_closed kn mib n_uparams Γ shared_args fix_offset position ty s call :
  closedn_ctx 0 Γ ->
  forallb (closedn #|Γ|) shared_args ->
  closedn #|Γ| ty ->
  make_rec_call_proof kn mib n_uparams Γ shared_args fix_offset position ty s = Some (Some call) ->
  closedn #|Γ| call.
Proof.
  intros ctx_closed shared_closed ty_closed. unfold make_rec_call_proof, recursive_field_view.
  destruct (decompose_prod_decls ty s) as [[locals head] sd] eqn:decomposed.
  destruct head; try discriminate.
  destruct (kn == inductive_mind ind); [|discriminate].
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
  destruct (apply_source_rel (locals ++ Γ) (position + #|locals|)
    (context_arguments locals 0)) as [value|] eqn:generated_value;
    cbn [bind]; [|discriminate].
  destruct (apply_rel (locals ++ Γ)
    (fix_offset + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)
    (map (lift0 #|locals|) shared_args ++ skipn n_uparams args ++ [value.(annotated_value)]))
    as [out|] eqn:generated; cbn [bind]; [|discriminate].
  intros computed. injection computed as <-.
  destruct (decompose_prod_decls_closed _ _ _ _ _ _ ty_closed decomposed)
    as [locals_closed head_closed].
  have ctx' : closedn_ctx 0 (locals ++ Γ).
  { apply closed_context_append; [exact ctx_closed|]. now rw Nat.add_0_r. }
  destruct (apply_source_rel_closed _ _ (context_arguments locals 0) _ ctx'
      ltac:(apply context_arguments_closed; rw length_app; lia) generated_value)
    as [value_closed _].
  have args_closed : forallb (closedn #|locals ++ Γ|) args.
  { rw length_app Nat.add_comm. exact head_closed. }
  have all_closed : forallb (closedn #|locals ++ Γ|)
    (map (lift0 #|locals|) shared_args ++ skipn n_uparams args ++ [value.(annotated_value)]).
  { rw !forallb_app (forallb_skipn _ _ _ args_closed). cbn [forallb].
    rw value_closed !andb_true_r forallb_map. apply forallb_forall.
    intros a member. rw length_app Nat.add_comm.
    apply closedn_lift. exact (proj1 (forallb_forall _ _) shared_closed a member). }
  eapply close_lambdas_closed; [exact locals_closed|].
  exact (apply_rel_closed _ _ _ _ ctx' all_closed generated).
Qed.

Local Lemma compute_args_fix_closed kn mib n_uparams Γ shared_args fix_offset fields values :
  closedn_ctx 0 Γ -> forallb (closedn #|Γ|) shared_args ->
  Forall (fun '(i, d) =>
    i < #|Γ| /\ closedn #|Γ| (lift0 (S i) d.(decl_type))) fields ->
  compute_args_fix kn mib n_uparams Γ shared_args fix_offset fields = Some values ->
  forallb (closedn #|Γ|) values.
Proof.
  intros ctx_closed shared_closed.
  induction fields as [|[i d] fields ih] in values |- *.
  - cbn [compute_args_fix]. intros _ generated. now injection generated as <-.
  - intro h. inversion h as [|? ? scope fields_closed]; subst. destruct scope as [bound decl_closed].
    cbn [compute_args_fix].
    destruct (compute_args_fix kn mib n_uparams Γ shared_args fix_offset fields)
      as [rest|] eqn:rest_at; cbn [bind]; [|discriminate].
    have rest_closed := ih _ fields_closed eq_refl.
    destruct d.(decl_body); [intros generated; now injection generated as <-|].
    destruct (make_rec_call_proof kn mib n_uparams Γ shared_args fix_offset i
      (lift0 (S i) d.(decl_type)) d.(decl_sort)) as [[call|]|] eqn:call_at;
      cbn [bind]; [| |discriminate].
    all: intros generated; injection generated as <-; cbn [forallb closedn];
      rw (proj2 (Nat.ltb_lt _ _) bound) rest_closed.
    + now rw (make_rec_call_proof_closed _ _ _ _ _ _ _ _ _ _ ctx_closed shared_closed decl_closed call_at).
    + reflexivity.
Qed.

Local Lemma context_field_positions_closed (fields : context) (ambient : context) :
  closedn_ctx #|ambient| fields ->
  Forall (fun '(i, d) =>
    i < #|fields ++ ambient| /\ closedn #|fields ++ ambient| (lift0 (S i) d.(decl_type)))
    (List.rev (mapi (fun i d => (i,d)) fields)).
Proof.
  intros fields_closed.
  apply Forall_rev. apply Forall_forall.
  intros [i d] member. apply In_nth_error in member as [j found].
  rw nth_error_mapi in found.
  destruct (nth_error fields j) as [decl|] eqn:decl_at; [|discriminate].
  cbn [option_map] in found. injection found as <- <-.
  have bound : j < #|fields| by eapply nth_error_Some_length; exact decl_at.
  rw length_app. split; [lia|].
  replace (#|fields| + #|ambient|) with (#|fields| - S j + #|ambient| + S j) by lia.
  apply closedn_lift.
  exact (closed_context_field_type _ _ _ _ fields_closed decl_at).
Qed.

Local Lemma make_case_closed kn u mib s component body uniform nonuniform nctors shared Γ out :
  #|nonuniform| + #|uniform| = #|mib.(ind_params)| ->
  context_assumptions uniform + context_assumptions nonuniform =
    context_assumptions mib.(ind_params) ->
  #|shared| = #|uniform| + #|mib.(ind_bodies)| + nctors ->
  #|Γ| = #|nonuniform| + #|body.(ind_indices)| + 1 + #|shared| + #|mib.(ind_bodies)| ->
  closedn_ctx 0 Γ ->
  closedn_ctx #|mib.(ind_params)| body.(ind_indices) ->
  Forall (fun ctor => closedn_ctx #|mib.(ind_params)| ctor.(cstr_args)) body.(ind_ctors) ->
  closedn_ctx (context_assumptions mib.(ind_params)) (ind_predicate_context (mkInd kn component) mib body) ->
  Forall (fun ctor => closedn_ctx (context_assumptions mib.(ind_params))
    (cstr_branch_context (mkInd kn component) mib ctor)) body.(ind_ctors) ->
  make_case kn u mib s component body uniform nonuniform nctors shared Γ = Some out ->
  closed_annotated #|Γ| out.
Proof.
  intros params_len params_count shared_len Γ_len Γ_closed indices_closed ctor_ctx pred_cache branch_cache.
  unfold make_case.
  set (indices := get_indices u body).
  have indices_len : #|indices| = #|body.(ind_indices)| by unfold indices, get_indices; rw subst_instance_length.
  set (nindices := #|indices|).
  rw -indices_len in Γ_len. fold nindices in Γ_len.
  set (extra := #|mib.(ind_bodies)| + nctors).
  set (local_depth := #|nonuniform| + nindices + 1).
  fold local_depth in Γ_len.
  set (params := context_arguments uniform (extra + local_depth) ++ context_arguments nonuniform (S nindices)).
  have actual_params_count : #|params| = context_assumptions mib.(ind_params).
  { unfold params. now rw length_app !context_arguments_length. }
  have args_params_closed : forallb (closedn #|Γ|) params.
  { unfold params. rw forallb_app. apply/andP; split;
      apply context_arguments_closed; rw Γ_len shared_len; unfold extra, local_depth; lia. }
  set (pred_indices := lift_context (S nindices) 0 (lift_context extra #|nonuniform| indices)).
  have pred_indices_len : #|pred_indices| = nindices
    by unfold pred_indices, nindices; rw !lift_context_length.
  set (pred_ctx := vass (mkBindAnn nAnon body.(ind_relevance)) (subst_instance_sort u body.(ind_sort))
    (tInd (mkInd kn component) u (map (lift0 nindices) params ++ context_arguments pred_indices 0)) :: pred_indices).
  have pred_ctx_len : #|pred_ctx| = S nindices by unfold pred_ctx; cbn [length]; rw pred_indices_len.
  have pred_indices_closed : closedn_ctx #|Γ| pred_indices.
  { unfold pred_indices. eapply closedn_ctx_upwards.
    - apply closedn_ctx_lift, closedn_ctx_lift.
      unfold indices, get_indices. now rw closedn_subst_instance_context.
    - rw Γ_len shared_len. unfold extra, local_depth. lia. }
  have pred_ctx_closed : closedn_ctx 0 (pred_ctx ++ Γ).
  { apply closed_context_append; [exact Γ_closed|]. rw Nat.add_0_r.
    unfold pred_ctx. rw closedn_ctx_cons pred_indices_closed andb_true_l.
    unfold closed_decl, test_decl. cbn [vass decl_body decl_type closedn option_default]. rw andb_true_l.
    rw pred_indices_len forallb_app. apply/andP; split.
    - rw forallb_map. apply forallb_forall. intros a member.
      apply closedn_lift. exact (proj1 (forallb_forall _ _) args_params_closed a member).
    - apply context_arguments_closed. lia. }
  unfold make_pred.
  destruct (apply_rel (pred_ctx ++ Γ)
    (local_depth + nctors + (#|mib.(ind_bodies)| - S component) + S nindices)
    (context_arguments nonuniform (S nindices + S nindices) ++
      context_arguments indices 1 ++ [tRel 0])) as [pred_return|] eqn:pred_return_at;
      cbn [bind]; [|discriminate].
  have pred_return_args_closed : forallb (closedn #|pred_ctx ++ Γ|)
    (context_arguments nonuniform (S nindices + S nindices) ++ context_arguments indices 1 ++ [tRel 0]).
  { rw !forallb_app. apply/andP; split; [|apply/andP; split].
    - apply context_arguments_closed. rw length_app pred_ctx_len Γ_len. unfold local_depth. lia.
    - apply context_arguments_closed. rw length_app pred_ctx_len. fold nindices. lia.
    - cbn [forallb closedn]. rw andb_true_r. apply Nat.ltb_lt. rw length_app pred_ctx_len. lia. }
  pose proof (pred_return_closed := proj1 (apply_rel_closed _ _ _ _
    pred_ctx_closed pred_return_args_closed pred_return_at)).
  set (pred := {| puinst := u; pparams := params; pindices := context_arguments indices 1;
    psort := s; pcontext := ind_predicate_context (mkInd kn component) mib body;
    preturn := pred_return.(annotated_value) |}).
  have pred_closed : test_predicate_k (fun _ => true) closedn #|Γ| pred.
  { unfold pred, test_predicate_k. cbn [puinst pparams pindices pcontext preturn].
    rw args_params_closed actual_params_count pred_cache ind_predicate_context_length -indices_len.
    cbn. rw length_app pred_ctx_len in pred_return_closed. rw pred_return_closed !andb_true_r.
    apply context_arguments_closed. rw Γ_len. unfold local_depth, nindices. lia. }
  set (previous := fold_left (fun n body => n + #|body.(ind_ctors)|)
    (firstn component mib.(ind_bodies)) 0).
  set (generate_branch := fun j ctor =>
    let args := (get_args u ctor).1 in
    let args := lift_context (S nindices) 0 (lift_context extra #|nonuniform| args) in
    let* values := compute_args_fix kn mib #|context_arguments uniform 0| (args ++ Γ)
      (context_arguments shared (#|args| + local_depth))
      (#|args| + local_depth + #|shared|) (List.rev (mapi (fun i d => (i,d)) args)) in
    let* result := apply_rel (args ++ Γ) (#|args| + local_depth + (nctors - S (previous + j)))
      (context_arguments nonuniform (#|args| + S nindices) ++ values) in
    Some {| bcontext := cstr_branch_context (mkInd kn component) mib ctor;
      bbody := result.(annotated_value) |}).
  destruct (map_option_out (mapi generate_branch body.(ind_ctors))) as [branches|] eqn:branches_at;
    cbn [bind]; [|discriminate].
  destruct (apply_rel Γ (local_depth + nctors + (#|mib.(ind_bodies)| - S component))
    (context_arguments nonuniform (S nindices) ++ context_arguments indices 1 ++ [tRel 0]))
    as [out'|] eqn:out_at; cbn [bind]; [|discriminate].
  intros out_generated. injection out_generated as <-.
  split.
  - cbn [annotated_value closedn]. rw pred_closed. cbn.
    have positive : 0 < #|Γ| by rw Γ_len; unfold local_depth; lia.
    rw (proj2 (Nat.ltb_lt _ _) positive). cbn.
    unfold test_branches_k. apply forallb_forall. intros branch member.
    apply In_nth_error in member as [j branch_at].
    destruct (nth_map_option_out _ _ _ _ _ branches_at branch_at) as [ctor [ctor_at generated]].
    unfold generate_branch in generated.
    set (args := lift_context (S nindices) 0 (lift_context extra #|nonuniform| (get_args u ctor).1)) in generated.
    have args_len : #|args| = #|ctor.(cstr_args)| by unfold args, get_args; cbn [fst]; rw !lift_context_length subst_instance_length.
    have ctx_closed : closedn_ctx #|Γ| args.
    { have source_ctx := proj1 (Forall_forall _ _) ctor_ctx ctor (nth_error_In _ _ ctor_at).
      unfold args. eapply closedn_ctx_upwards.
      - apply closedn_ctx_lift, closedn_ctx_lift.
        cbn [get_args fst]. now rw closedn_subst_instance_context.
      - rw Γ_len shared_len -params_len. unfold extra, local_depth. lia. }
    have full_closed : closedn_ctx 0 (args ++ Γ)
      by apply closed_context_append; [exact Γ_closed|now rw Nat.add_0_r].
    destruct (compute_args_fix kn mib #|context_arguments uniform 0| (args ++ Γ)
      (context_arguments shared (#|args| + local_depth))
      (#|args| + local_depth + #|shared|) (List.rev (mapi (fun i d => (i,d)) args))) as [values|] eqn:values_at;
      cbn [bind] in generated; [|discriminate].
    have shared_args_closed : forallb (closedn #|args ++ Γ|)
      (context_arguments shared (#|args| + local_depth)).
    { apply context_arguments_closed. rw length_app Γ_len. lia. }
    have fields_closed := context_field_positions_closed _ _ ctx_closed.
    have values_closed := compute_args_fix_closed _ _ _ _ _ _ _ _ full_closed shared_args_closed fields_closed values_at.
    destruct (apply_rel (args ++ Γ) (#|args| + local_depth + (nctors - S (previous + j)))
      (context_arguments nonuniform (#|args| + S nindices) ++ values)) as [result|] eqn:result_at;
      cbn [bind] in generated; [|discriminate].
    have app_args_closed : forallb (closedn #|args ++ Γ|)
      (context_arguments nonuniform (#|args| + S nindices) ++ values).
    { rw forallb_app values_closed andb_true_r.
      apply context_arguments_closed. rw length_app Γ_len. unfold local_depth. lia. }
    pose proof (result_closed := proj1 (apply_rel_closed _ _ _ _ full_closed app_args_closed result_at)).
    injection generated as <-.
    have cache_closed := proj1 (Forall_forall _ _) branch_cache ctor (nth_error_In _ _ ctor_at).
    unfold test_branch_k. cbn [bcontext bbody pparams].
    rw actual_params_count cstr_branch_context_length cache_closed andb_true_l.
    now rw -args_len -length_app.
  - cbn [annotated_type].
    have out_args_closed : forallb (closedn #|Γ|)
      (context_arguments nonuniform (S nindices) ++ context_arguments indices 1 ++ [tRel 0]).
    { rw !forallb_app. apply/andP; split; [|apply/andP; split].
      - apply context_arguments_closed. rw Γ_len. unfold local_depth. lia.
      - apply context_arguments_closed. rw Γ_len. unfold local_depth. fold nindices. lia.
      - cbn [forallb closedn]. rw andb_true_r. apply Nat.ltb_lt. rw Γ_len. unfold local_depth. lia. }
    exact (proj1 (apply_rel_closed _ _ _ _ Γ_closed out_args_closed out_at)).
Qed.

Local Lemma make_signature_inputs_length kn u mib s p i component sg :
  make_signature kn u mib s p i component = Some sg ->
  #|sg.(elim_inputs)| = #|p.(elim_nonuniform)| + #|component.(ind_indices)| + 1 + #|shared_inputs p|.
Proof.
  unfold make_signature.
  destruct make_pred; cbn [bind]; [|discriminate].
  intros generated. injection generated as <-.
  cbn [elim_inputs]. unfold make_return_context. cbn [length].
  rw !length_app !lift_context_length. unfold get_indices. rw subst_instance_length. lia.
Qed.

Local Lemma make_fix_context_closed signatures :
  Forall (fun sg => closedn_ctx 0 sg.(elim_inputs) /\ closedn #|sg.(elim_inputs)| sg.(elim_result)) signatures ->
  closedn_ctx 0 (make_fix_context signatures).
Proof.
  intros signature_scopes. unfold make_fix_context.
  apply closedn_ctx_rev_mapi. intros i sg found.
  pose proof (scope := proj1 (Forall_forall _ _) signature_scopes sg (nth_error_In _ _ found)).
  destruct scope as [inputs_closed result_closed].
  cbn [closed_decl test_decl decl_body decl_type].
  rw Nat.add_0_l. apply closedn_lift with (k := 0).
  unfold close_signature, close_prods. cbn [fst].
  now rw closedn_it_mkProd_or_LetIn inputs_closed andb_true_l.
Qed.

Local Lemma gen_elim_components_closed {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib u s components :
  wf Σ.1 ->
  declared_minductive Σ.1 kn mib ->
  gen_elim_components mib kn u s = Some components ->
  Forall (fun c =>
    let sg := c.(component_signature) in
    closedn_ctx 0 sg.(elim_inputs) /\
    closedn #|sg.(elim_inputs)| sg.(elim_result) /\
    closed_annotated (#|sg.(elim_inputs)| + #|mib.(ind_bodies)|) c.(component_case))
    components.
Proof.
  intros wfΣ declared.
  pose proof (mib_closed := declared_minductive_closed (wfΣ := wfΣ) declared).
  have indices_closed : forall component i, nth_error mib.(ind_bodies) i = Some component ->
    closedn_ctx #|mib.(ind_params)| component.(ind_indices).
  { intros component i found. move/andP: mib_closed => [_ bodies_closed].
    have scope := proj1 (forallb_forall _ _) bodies_closed component (nth_error_In _ _ found).
    unfold closed_inductive_body in scope.
    move/andP: scope => [/andP [/andP [_ scoped] _] _]. exact scoped. }
  unfold gen_elim_components, gen_elim_components_prepared.
  destruct (make_eliminator_parameters kn u mib s) as [p|] eqn:params_at; cbn [bind]; [|discriminate].
  destruct (map_option_out (mapi (make_signature kn u mib s p) mib.(ind_bodies))) as [signatures|] eqn:signatures_at;
    cbn [bind]; [|discriminate].
  pose proof (params_closed := make_eliminator_parameters_closed _ _ _ _ _ mib_closed params_at).
  have nsignatures : #|signatures| = #|mib.(ind_bodies)|.
  { apply map_option_out_length in signatures_at. now rw mapi_length in signatures_at. }
  have signatures_closed : Forall (fun sg =>
    closedn_ctx 0 sg.(elim_inputs) /\ closedn #|sg.(elim_inputs)| sg.(elim_result)) signatures.
  { apply Forall_forall. intros sg member. apply In_nth_error in member as [i sg_at].
    destruct (nth_map_option_out _ _ _ _ _ signatures_at sg_at) as [body [body_at generated]].
    eapply make_signature_closed; [exact params_closed|exact (indices_closed _ _ body_at)|exact generated]. }
  set (fix_ctx := make_fix_context signatures).
  set (ninds := #|mib.(ind_bodies)|).
  set (shared := lift_context ninds 0 (shared_inputs p)).
  have fix_ctx_closed : closedn_ctx 0 fix_ctx by now apply make_fix_context_closed.
  have fix_ctx_len : #|fix_ctx| = ninds.
  { unfold fix_ctx, make_fix_context, ninds. now rw List.length_rev mapi_length. }
  have shared_len : #|shared| = #|p.(elim_uniform)| + ninds + #|p.(elim_methods)|.
  { unfold shared, shared_inputs, ninds.
    rw lift_context_length !length_app (eliminator_motives_length _ _ params_closed). lia. }
  set (build := fun i body =>
    let* sg := nth_error signatures i in
    let* value := make_case kn u mib s i body p.(elim_uniform) p.(elim_nonuniform)
      #|p.(elim_methods)| shared (component_body_context ninds sg ++ fix_ctx) in
    Some {| component_signature := sg; component_case := value |}).
  intros generated_components.
  apply Forall_forall. intros c member. apply In_nth_error in member as [i c_at].
  destruct (nth_map_option_out build _ _ _ _ generated_components c_at) as [body [body_at generated]].
  unfold build in generated.
  destruct (nth_error signatures i) as [sg|] eqn:sg_at; cbn [bind] in generated; [|discriminate].
  set (Γ := component_body_context ninds sg ++ fix_ctx) in generated.
  destruct (make_case kn u mib s i body p.(elim_uniform) p.(elim_nonuniform)
    #|p.(elim_methods)| shared Γ) as [value|] eqn:value_at; cbn [bind] in generated; [|discriminate].
  injection generated as <-. cbn [component_signature component_case].
  pose proof (sg_closed := proj1 (Forall_forall _ _) signatures_closed sg (nth_error_In _ _ sg_at)).
  destruct sg_closed as [input_closed result_closed]. split; [exact input_closed|].
  split; [exact result_closed|].
  have Γ_length : #|Γ| = #|sg.(elim_inputs)| + ninds
    by unfold Γ, component_body_context; rw length_app lift_context_length fix_ctx_len.
  rw -Γ_length.
  have body_declared : declared_inductive Σ.1 (mkInd kn i) mib body by now split.
  have built_sg : make_signature kn u mib s p i body = Some sg.
  { destruct (nth_map_option_out _ _ _ _ _ signatures_at sg_at) as [found [found_at generated]].
    now rw body_at in found_at; injection found_at as <-. }
  have ctx_closed : closedn_ctx 0 Γ.
  { unfold Γ, component_body_context. apply closed_context_append; [exact fix_ctx_closed|].
    rw fix_ctx_len Nat.add_0_r.
    have lifted := closedn_ctx_lift ninds 0 0 _ input_closed. now rw Nat.add_0_r in lifted. }
  have branch_args : Forall (fun ctor => closedn_ctx #|mib.(ind_params)| ctor.(cstr_args)) body.(ind_ctors).
  { pose proof (scope := closed_ind_closed_cstrs mib_closed body_declared).
    apply Forall_forall. intros ctor mem.
    destruct (All_In _ _ _ mem scope) as [ctor_scope]. unfold closed_constructor_body in ctor_scope.
    move/andP: ctor_scope => [/andP [args _] _]. exact args. }
  eapply make_case_closed; try eassumption.
  - exact (eliminator_parameter_length _ _ params_closed).
  - exact (eliminator_parameter_assumptions _ _ params_closed).
  - rw Γ_length (make_signature_inputs_length _ _ _ _ _ _ _ _ built_sg).
    unfold shared. now rw lift_context_length.
  - exact (indices_closed _ _ body_at).
  - now eapply closed_ind_predicate_context.
  - apply Forall_forall. intros ctor member.
    pose proof (args_closed := proj1 (Forall_forall _ _) branch_args ctor member).
    unfold cstr_branch_context.
    move/andP: mib_closed => [params_scope _].
    exact (PCUICClosed.closedn_ctx_expand_lets 0 _ _ params_scope args_closed).
Qed.

Lemma gen_elim_term_closed {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) mib ind u s body :
  wf Σ.1 ->
  declared_minductive Σ.1 ind.(inductive_mind) mib ->
  gen_elim_term mib ind u s = Some body ->
  closedn 0 body.
Proof.
  intros wfΣ declared. unfold gen_elim_term, gen_elim_block.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); cbn [bind]; [|discriminate].
  destruct (gen_elim_components mib ind.(inductive_mind) u s) as [components|] eqn:components_at;
    cbn [bind option_map]; [|discriminate].
  intros generated. injection generated as <-.
  have scopes := gen_elim_components_closed Σ _ _ _ _ _ wfΣ declared components_at.
  have components_length : #|components| = #|mib.(ind_bodies)|.
  { unfold gen_elim_components, gen_elim_components_prepared in components_at.
    destruct (make_eliminator_parameters _ _ _ _) as [p|]; cbn [bind] in components_at; [|discriminate].
    destruct (map_option_out _) as [signatures|]; cbn [bind] in components_at; [|discriminate].
    now apply map_option_out_length in components_at; rw mapi_length in components_at. }
  cbn [closedn]. rw length_map components_length Nat.add_0_r forallb_map.
  apply forallb_forall. intros c member.
  pose proof (scope := proj1 (Forall_forall _ _) scopes c member).
  destruct scope as [input_closed [result_closed case_closed]].
  unfold close_component, test_def. cbn [dtype dbody].
  apply/andP. split.
  - unfold close_signature, close_prods. cbn [fst].
    now rw closedn_it_mkProd_or_LetIn input_closed andb_true_l.
  - set (ambient := repeat (vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort Sort.type0)) #|mib.(ind_bodies)|).
    have ambient_len : #|ambient| = #|mib.(ind_bodies)| by unfold ambient; rw repeat_length.
    rw -ambient_len. apply close_lambdas_closed.
    + rw ambient_len. unfold component_body_context.
      have lifted := closedn_ctx_lift #|mib.(ind_bodies)| 0 0 _ input_closed. now rw Nat.add_0_r in lifted.
    + rw length_app ambient_len. unfold component_body_context. now rw lift_context_length.
Qed.

(** Selected constructor fields retain their adjacent induction hypothesis
    in the open method telescope. *)
Definition method_selected_hypotheses kn component (ctor : constructor_body)
    (method : eliminator_method) : Prop :=
  forall field_index position,
    nth_error (PCUICFixPremGuard.recursive_field_selection (mkInd kn component) ctor.(cstr_args))
      field_index = Some true ->
    nth_error method.(method_field_positions) field_index = Some position ->
    field_hypothesis_at method.(method_inputs) position.

Definition method_scope kn (base nnonuniform previous : nat)
    (ctor : nat * nat * constructor_body) (method : eliminator_method) : Type :=
  let outer := base + previous in
  let depth := #|method.(method_inputs)| in
  closedn_ctx outer method.(method_inputs) ×
  closedn (depth + outer) method.(method_result) ×
  forallb (closedn (depth + outer)) method.(method_motive_arguments) ×
  Forall (fun position => position < depth) method.(method_field_positions) ×
  #|method.(method_field_positions)| = #|ctor.2.(cstr_args)| ×
  #|method.(method_motive_arguments)| = S (nnonuniform + #|ctor.2.(cstr_indices)|) ×
  method_selected_hypotheses kn ctor.1.1 ctor.2 method.

Local Lemma fold_methods_closed kn u mib s uniform nonuniform preds ctors previous ctx collected out methods :
  closedn_ctx 0 uniform ->
  closedn_ctx #|uniform| nonuniform ->
  closedn_ctx #|uniform| preds ->
  #|preds| = #|mib.(ind_bodies)| ->
  #|ctx| = previous ->
  closedn_ctx (#|uniform| + #|preds|) ctx ->
  Forall (fun '(_, _, ctor) => closed_ctor_args_indices (#|nonuniform| + #|uniform|) ctor) ctors ->
  fold_eliminator_methods (fun ms m => m :: ms) kn u mib s uniform nonuniform preds ctors
    previous ctx collected = Some (out, methods) ->
  ∑ ordered, methods = List.rev ordered ++ collected ×
    All2i (method_scope kn (#|uniform| + #|preds|) (context_assumptions nonuniform))
      previous ctors ordered.
Proof.
  intros uniform_closed nonuniform_closed preds_closed preds_length.
  induction ctors as [|[[component constructor] ctor] ctors ih] in previous, ctx, collected |- *.
  - intros _ _ _ generated. injection generated as <- <-. exists []. now split; [|constructor].
  - intros ctx_length ctx_closed ctors_closed.
    have ctor_closed := Forall_inv ctors_closed.
    have args_closed := proj1 ctor_closed.
    have indices_closed := proj2 ctor_closed.
    have ctors_tail := Forall_inv_tail ctors_closed.
    subst previous.
    cbn [fold_eliminator_methods].
    destruct (make_eliminator_method kn u mib s component constructor ctor uniform nonuniform
      #|ctx| (ctx ++ preds ++ uniform)) as [method|] eqn:head; cbn [obind]; [|discriminate].
    intros tail.
    have outer_closed : closedn_ctx 0 (ctx ++ preds ++ uniform).
    { apply closed_context_append.
      - apply closed_context_append; [exact uniform_closed|]. now rw Nat.add_0_r.
      - rw length_app Nat.add_0_r Nat.add_comm. exact ctx_closed. }
    have outer_length : #|ctx ++ preds ++ uniform| = #|uniform| + #|mib.(ind_bodies)| + #|ctx|.
    { rw !length_app preds_length. lia. }
    have head_closed := make_eliminator_method_closed _ _ _ _ _ _ _ _ _ _ _ _
      outer_length outer_closed nonuniform_closed args_closed indices_closed head.
    have scoped : method_scope kn (#|uniform| + #|preds|) (context_assumptions nonuniform)
      #|ctx| (component, constructor, ctor) method.
    { unfold method_scope. cbn [fst snd]. rw -preds_length in outer_length.
      rw outer_length in head_closed.
      destruct head_closed as (closed_ctx & closed_result & closed_args & positions_bound & positions_count & motive_count).
      split; [exact closed_ctx|]. split; [exact closed_result|].
      split; [exact closed_args|]. split; [exact positions_bound|].
      split; [exact positions_count|]. split; [exact motive_count|].
      intros field_index position selected placed.
      exact (make_eliminator_method_field_hypothesis _ _ _ _ _ _ _ _ _ _ _ _ field_index position head selected placed). }
    set ty := close_method s method in tail.
    have type_closed : closedn #|ctx ++ preds ++ uniform| ty.1.
    { apply (make_type_ctor_closed kn u mib s component constructor ctor
        uniform nonuniform #|ctx| (ctx ++ preds ++ uniform) ty);
        try assumption.
      unfold make_type_ctor, ty. now rw head. }
    have ctx' : closedn_ctx (#|uniform| + #|preds|)
      (vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s)) ty.2 ty.1 :: ctx).
    { rw closedn_ctx_cons ctx_closed andb_true_l. cbn [closed_decl test_decl decl_body decl_type].
      rw !length_app in type_closed.
      now replace (#|uniform| + #|preds| + #|ctx|) with (#|ctx| + (#|preds| + #|uniform|)) by lia. }
    destruct (ih _ _ (method :: collected) eq_refl ctx' ctors_tail tail) as [ordered [eq scopes]].
    exists (method :: ordered). split.
    + cbn [List.rev]. now rw -app_assoc.
    + constructor; assumption.
Qed.

Lemma prepare_eliminator_methods_closed kn mib u s params open_methods :
  closed_inductive_decl mib ->
  prepare_eliminator (fun ms m => m :: ms) [] kn u mib s = Some (params, open_methods) ->
  All2i (method_scope kn (#|params.(elim_uniform)| + #|params.(elim_motives)|)
    (context_assumptions params.(elim_nonuniform))) 0 (constructors mib) (List.rev open_methods).
Proof.
  move/andP => [params_closed bodies_closed].
  unfold prepare_eliminator.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u)
    as [uniform nonuniform] eqn:split.
  destruct (split_params_closed _ _ _ _ _ params_closed split)
    as [uniform_closed [nonuniform_closed params_len]].
  set (preds := make_pred_context kn u mib s uniform nonuniform).
  have preds_len : #|preds| = #|mib.(ind_bodies)|.
  { unfold preds, make_pred_context. now rw List.length_rev mapi_length. }
  have preds_closed : closedn_ctx #|uniform| preds.
  { unfold preds. apply make_pred_context_closed; [exact nonuniform_closed|].
    apply Forall_forall. intros body member. unfold get_indices.
    rw closedn_subst_instance_context params_len.
    pose proof (scope := proj1 (forallb_forall _ _) bodies_closed body member).
    unfold closed_inductive_body in scope.
    move/andP: scope => [/andP [/andP [_ scoped] _] _]. exact scoped. }
  have ctors_closed : Forall (fun '(_, _, ctor) => closed_ctor_args_indices (#|nonuniform| + #|uniform|) ctor)
    (constructors mib).
  { rw params_len. apply constructors_closed. apply Forall_forall.
    intros body member.
    pose proof (scope := proj1 (forallb_forall _ _) bodies_closed body member).
    unfold closed_inductive_body in scope.
    move/andP: scope => [/andP [_ ctors] _].
    apply Forall_forall. intros ctor ctor_member.
    pose proof (ctor_scope := proj1 (forallb_forall _ _) ctors ctor ctor_member).
    unfold closed_constructor_body in ctor_scope.
    move/andP: ctor_scope => [/andP [args indices] _]. now split. }
  destruct (fold_eliminator_methods (fun ms m => m :: ms) kn u mib s uniform nonuniform
    preds (constructors mib) 0 [] []) as [[methods reversed]|] eqn:generated;
    cbn [obind]; [|discriminate].
  intros [= <- <-].
  destruct (fold_methods_closed kn u mib s uniform nonuniform preds (constructors mib) 0 [] [] methods reversed
    uniform_closed nonuniform_closed preds_closed preds_len eq_refl eq_refl ctors_closed generated)
    as [ordered [eq scoped]].
  rewrite eq app_nil_r List.rev_involutive. exact scoped.
Qed.

End EliminatorClosure.

Module TypedTermLift.

Fixpoint compilation_term_size t : nat :=
  match t with
  | tRel i => 1
  | tEvar ev args => S (list_size compilation_term_size args)
  | tUp _ _ A => S (compilation_term_size A)
  | tUpA T _ f => S (compilation_term_size T + compilation_term_size f)
  | tLambda na _ _ T C M => S (compilation_term_size T + compilation_term_size C + compilation_term_size M)
  | tApp _ _ _ A B u v => S (compilation_term_size A + compilation_term_size B + compilation_term_size u + compilation_term_size v)
  | tProd na _ _ A B => S (compilation_term_size A + compilation_term_size B)
  | tLetIn na _ b t b' T => S (compilation_term_size b + compilation_term_size t + compilation_term_size b' + compilation_term_size T)
  | tCase ind p c brs => S (predicate_size compilation_term_size p +
    compilation_term_size c + list_size (branch_size compilation_term_size) brs)
  | tInd _ _ args => S (list_size compilation_term_size args)
  | tConstruct _ _ _ args => S (list_size compilation_term_size args)
  | tProj p _ pars _ c => S (list_size compilation_term_size pars + compilation_term_size c)
  | tFix mfix idx => S (mfixpoint_size compilation_term_size mfix)
  | tCoFix mfix idx => S (mfixpoint_size compilation_term_size mfix)
  | tStr _ _ expansion => S (compilation_term_size expansion)
  | tPrim p => S (prim_size compilation_term_size p)
  | _ => 1
  end.

Section TypedLift.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext) (bound : nat).
Context (reject_cofix : forall Σ Γ defs, @cofix_guard gc Σ Γ defs -> False).
Local Abbreviation translate := (translate_fixpoints compile_tFix Σ').

Definition compile_typed_fixpoint_lift_below (Σ : global_env_ext) : Type :=
  forall Γ defs defs' focus compiled n k,
    compilation_term_size (tFix defs focus) < bound ->
    @typed_fixpoint_block cf gc Σ Γ defs ->
    translate_mfixpoint translate defs = Some defs' ->
    compile_tFix Σ' defs' focus = Some compiled ->
    compile_tFix Σ' (lift_mfixpoint n k defs') focus = Some (lift n k compiled).

Local Definition lift_compatible t :=
  forall n k out, translate t = Some out -> translate (lift n k t) = Some (lift n k out).

Local Definition typed_lift_compatible Σ t :=
  compilation_term_size t < bound -> compile_typed_fixpoint_lift_below Σ -> lift_compatible t.

Local Lemma all_lift_compatible Σ xs :
  list_size compilation_term_size xs <= bound ->
  All (typed_lift_compatible Σ) xs ->
  compile_typed_fixpoint_lift_below Σ ->
  All lift_compatible xs.
Proof.
  intros bound_xs ih compile_lift.
  induction ih as [|a xs ha hs ih]; constructor.
  - apply ha; [cbn [list_size] in bound_xs; lia|exact compile_lift].
  - apply ih. cbn [list_size] in bound_xs. lia.
Qed.

Local Ltac typed_lift_children :=
  repeat match goal with
    | e : (translate ?t = Some ?t'), ih : lift_compatible ?t |-
        context [translate (lift ?n ?k ?t)] =>
      rw (ih n k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All lift_compatible ?xs |-
        context [translate_list translate (map (lift ?n ?k) ?xs)] =>
      rw (PCUICGuardCompilationLemmas.translate_lift_list compile_tFix Σ' xs n k ys ih e)
    | e : (translate ?t = Some ?t'), ih : typed_lift_compatible ?Σ ?t,
      compile_lift : compile_typed_fixpoint_lift_below ?Σ |-
        context [translate (lift ?n ?k ?t)] =>
      rw (ih ltac:(cbn [compilation_term_size] in *; lia) compile_lift n k t' e)
    | e : translate_list translate ?xs = Some ?ys, ih : All (typed_lift_compatible ?Σ) ?xs,
      compile_lift : compile_typed_fixpoint_lift_below ?Σ |-
        context [translate_list translate (map (lift ?n ?k) ?xs)] =>
      rw (PCUICGuardCompilationLemmas.translate_lift_list compile_tFix Σ' xs n k ys
        (all_lift_compatible Σ xs ltac:(cbn [compilation_term_size] in *; lia) ih compile_lift) e)
    end.

Local Ltac unpack_translation h :=
  repeat lazymatch type of h with
    | (let* x := ?u in _) = Some _ =>
        let e := fresh "e" in destruct u eqn:e; cbv beta iota in h; try discriminate
    | option_map _ ?u = Some _ =>
        let e := fresh "e" in destruct u eqn:e; cbn [option_map] in h; try discriminate
    end.

Local Lemma ctx_inst_typed_lift Σ Γ args Δ :
  ctx_inst (Prop_conj typing (fun Σ _ t _ => typed_lift_compatible Σ t) Σ) Γ args Δ ->
  All (typed_lift_compatible Σ) args.
Proof.
  intro h; induction h as [|na s t i args Δ [typed ih] inst tail|na s b t args Δ inst tail].
  - constructor.
  - now constructor.
  - exact tail.
Qed.

Local Lemma translate_lift_predicate_bodies p p' n k :
  (All lift_compatible p.(pparams) × All lift_compatible p.(pindices) × lift_compatible p.(preturn)) ->
  translate_predicate translate p = Some p' ->
  translate_predicate translate (map_predicate_k id (lift n) k p) =
    Some (map_predicate_k id (lift n) k p').
Proof.
  destruct p as [params indices sort univ ctx ret].
  intros [hp [hi hr]] h.
  unfold translate_predicate in h |- *.
  cbn [map_predicate_k pparams pindices pcontext preturn psort puinst] in *.
  unpack_translation h. injection h as <-.
  cbn [map_predicate_k pcontext pparams pindices preturn psort puinst].
  typed_lift_children.
  match goal with
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rw (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Local Lemma translate_lift_branch_bodies branches branches' n k :
  All (fun br => lift_compatible br.(bbody)) branches ->
  translate_branches translate branches = Some branches' ->
  translate_branches translate (map_branches_k (lift n) id k branches) =
    Some (map_branches_k (lift n) id k branches').
Proof.
  intros hall. unfold translate_branches, map_branches_k.
  apply translate_list_map.
  induction hall as [|[ctx body] bs hb hall ih]; constructor; auto.
  intros b' h. unfold translate_branch, map_branch_k in h |- *.
  cbn [bcontext bbody id] in *.
  unpack_translation h. injection h as <-.
  cbn [bcontext bbody].
  typed_lift_children.
  match goal with
  | e : translate_context translate ctx = Some ?ctx' |- _ =>
      cbn [map_predicate_k pcontext bcontext]; rw (translate_list_length (translate_decl translate) _ _ e)
  end.
  reflexivity.
Qed.

Lemma translate_typed_term_lift_below :
  forall Σ, wf Σ.1 -> forall Γ t T, @typing cf gc Σ Γ t T -> typed_lift_compatible Σ t.
Proof.
  apply (typing_ind_env
    (fun Σ _ t _ => typed_lift_compatible Σ t)
    (fun Σ _ => lift_wf_term (typed_lift_compatible Σ))
    (fun _ _ => unit)).
  1: { intros Σ wfΣ Γ [tm ty su rel] [tm_ih [s [[ty_ty ty_ih] _]]].
    cbn [lift_wf_term j_term j_typ]. split; [|exact ty_ih].
    destruct tm as [tm|]; [exact tm_ih.2|exact tt]. }
  1: intros; exact tt.
  all: repeat lazymatch goal with |- typed_lift_compatible _ _ => idtac | |- forall _, _ => intro | |- let _ := _ in _ => intro end.
  all: repeat match goal with
    | h : lift_wf_term _ _ |- _ => destruct h as [term_ih type_ih]; cbn [j_term j_typ option_default] in term_ih, type_ih
    | h : PCUICTyping.ctx_inst _ _ _ _ |- _ =>
        apply ctx_inst_typed_lift in h
    end.
  all: try solve [contradiction | exfalso; eapply reject_cofix; eassumption].
  all: try assumption.
  all: unfold typed_lift_compatible, lift_compatible at 1.
  all: intros small compile_lift amount cutoff out translated.
  all: cbn [lift translate_fixpoints] in translated |- *.
  all: try solve [injection translated as <-; reflexivity].
  all: try solve [
    unpack_translation translated; injection translated as <-; cbn [lift];
    typed_lift_children; reflexivity].
  - rw -H11 in X2.
    change (S (predicate_size compilation_term_size p + compilation_term_size c + list_size (branch_size compilation_term_size) brs) < bound) in small.
    destruct (All_app X2) as [params indices_ih].
    have raw_branches : All (fun br => typed_lift_compatible Σ br.(bbody)) brs.
    { eapply All2i_All_right; [exact X4|]. intros i ctor br [_ [_ [[_ ih] _]]]. exact ih. }
    have branches : All (fun br => lift_compatible br.(bbody)) brs.
    { apply In_All. intros br member.
      destruct (In_nth_error _ _ member) as [i at_i].
      pose proof (nth_error_all at_i raw_branches) as ih.
      pose proof (nth_error_size (branch_size compilation_term_size) at_i) as measure.
      unfold branch_size at 1 in measure. apply ih; [lia|exact compile_lift]. }
    have predicate :
      All lift_compatible p.(pparams) × All lift_compatible p.(pindices) × lift_compatible p.(preturn).
    { split; [|split].
      - eapply (all_lift_compatible Σ p.(pparams)); [|exact params|exact compile_lift]. unfold predicate_size in small. lia.
      - eapply (all_lift_compatible Σ p.(pindices)); [|exact indices_ih|exact compile_lift]. unfold predicate_size in small. lia.
      - apply H3; [unfold predicate_size in small; lia|exact compile_lift]. }
    unpack_translation translated. injection translated as <-. cbn [lift].
    match goal with
    | ep : translate_predicate translate p = Some ?p',
      eb : translate_branches translate brs = Some ?brs' |- _ =>
      rw (translate_lift_predicate_bodies _ _ _ _ predicate ep)
         (translate_lift_branch_bodies _ _ _ _ branches eb)
    end.
    typed_lift_children. reflexivity.
  - destruct (translate_mfixpoint translate mfix) as [defs'|] eqn:members;
      cbn [bind] in translated; [|discriminate].
    have compatible : tFixProp lift_compatible lift_compatible mfix.
    { apply In_All. intros d member.
      destruct (In_nth_error _ _ member) as [i at_i].
      destruct (nth_error_all at_i X0) as [_ hty].
      destruct (nth_error_all at_i X2) as [hb _].
      change (typed_lift_compatible Σ d.(dtype)) in hty.
      change (typed_lift_compatible Σ d.(dbody)) in hb.
      pose proof (nth_error_size (def_size compilation_term_size) at_i) as measure.
      change (S (mfixpoint_size compilation_term_size mfix) < bound) in small.
      unfold mfixpoint_size in small. unfold def_size at 1 in measure.
      split; [apply hty|apply hb]; try lia; exact compile_lift. }
    rw (PCUICGuardCompilationLemmas.translate_lift_defs compile_tFix Σ' _ _ _ _ _
      compatible members).
    cbn [bind].
    have block : @typed_fixpoint_block cf gc Σ Γ mfix.
    { constructor; [exact wfΓ|exact H|now apply All_def_type_c_of|
        now apply All_def_body_c_of|exact H2]. }
    have lifted := compile_lift Γ mfix defs' n out amount cutoff small block members translated.
    unfold lift_mfixpoint in lifted.
    unfold translate_mfixpoint in members.
    rw -(translate_list_length _ _ _ members) in lifted.
    exact lifted.
  - destruct p as [tag []]; try (injection translated as <-; reflexivity).
    destruct a as [level default ty values].
    match goal with
    | hyp : primitive_typing_hyps _ _ _ _ |- _ =>
      inversion hyp; subst; clear hyp
    end.
    cbn [array_type array_default array_value] in *.
    cbn in translated |- *.
    unfold RecursionSyntax.obind in translated |- *.
    unfold option_map in translated.
    change (map_option_out (map translate values)) with (translate_list translate values) in translated.
    destruct (translate default) eqn:ed, (translate ty) eqn:et,
      (translate_list translate values) eqn:ev; try discriminate.
    injection translated as <-.
    cbn.
    change (map_option_out (map translate (map (lift amount cutoff) values)))
      with (translate_list translate (map (lift amount cutoff) values)).
    change (S (compilation_term_size default + compilation_term_size ty + list_size compilation_term_size values) < bound) in small.
    change (All (typed_lift_compatible Σ) values) in hvalue.
    typed_lift_children. reflexivity.
  - change ((let* ty' := translate (tProd na sA sB A B) in
        option_map (tUpA ty' s') (translate f)) = Some out) in translated.
    change ((let* ty' := translate (lift amount cutoff (tProd na sA sB A B)) in
        option_map (tUpA ty' s') (translate (lift amount cutoff f))) = Some (lift amount cutoff out)).
    unpack_translation translated. injection translated as <-. cbn [lift].
    match goal with
    | ih : typed_lift_compatible Σ (tProd na sA sB A B),
      arity_at : translate (tProd na sA sB A B) = Some ?arity' |- _ =>
        have arity_lifted := ih ltac:(cbn [compilation_term_size] in *; lia)
          compile_lift amount cutoff arity' arity_at;
        cbn [lift] in arity_lifted; rw arity_lifted
    end.
    typed_lift_children. reflexivity.
Qed.
End TypedLift.

End TypedTermLift.

Import TypedTermLift.

Module EncodingSourceLayout.

Local Fixpoint encoded_application_head (t : term) : bool :=
  match t with
  | tFix _ _ | tLambda _ _ _ _ _ _ => true
  | tApp _ _ _ _ _ f _ => encoded_application_head f
  | _ => false
  end.

Local Lemma apply_arguments_from_type_head ty f values args encoded :
  encoded_application_head f ->
  apply_arguments_from_type ty f values args = Some encoded ->
  encoded_application_head encoded.
Proof.
  induction ty in f, values, args |- *; intros head computed;
    cbn [apply_arguments_from_type] in computed;
    try solve [destruct args; [injection computed as <-; exact head|discriminate computed]].
  - eapply IHty; eassumption.
  - destruct args; [injection computed as <-; exact head|].
    eapply IHty2; [|exact computed]. exact head.
  - eapply IHty3; eassumption.
Qed.

Local Lemma strip_prods_s_assumptions count ty s ctx result r :
  strip_prods_s count ty s = Some (ctx, result, r) ->
  Forall (fun d => d.(decl_body) = None) ctx.
Proof.
  induction count in ty, s, ctx, result, r |- *; cbn [strip_prods_s].
  - intros equal. injection equal as <- <- <-. constructor.
  - destruct (strip_up ty); try discriminate.
    destruct (strip_prods_s count t2 sB) as [[[tele body] sd]|] eqn:strip;
      cbn [obind]; [|discriminate].
    intros equal. injection equal as <- <- <-.
    apply (proj2 (List.Forall_app _ _ _)). split; [now eapply IHcount|now constructor].
Qed.

Local Lemma close_encoded_head (ctx : context) result s body :
  Forall (fun d => d.(decl_body) = None) ctx ->
  encoded_application_head body ->
  encoded_application_head (it_mkLambda_or_LetIn ctx result s body).
Proof.
  induction ctx as [|d ctx ih] in result, s, body |- *; [easy|].
  intros assumptions _. inversion assumptions as [|? ? assumption rest]; subst.
  rw it_mkLambda_or_LetIn_cons. apply ih; [exact rest|].
  destruct d as [na [value|] ty sort]; [discriminate|reflexivity].
Qed.

Lemma encode_fix_application_head Σ defs focus encoded :
  encode_fix Σ defs focus = Some encoded ->
  encoded_application_head encoded.
Proof.
  unfold encode_fix.
  destruct (PCUICFixPremGuard.check_common_result_sort defs); [|discriminate].
  destruct (recover_encoding_inputs _ _) as [[[[[[block mib] u] fixed] uniform] s]|];
    cbn [obind]; [|discriminate].
  destruct (prepare_eliminator _ _ _ _ _ _) as [[params open_methods]|]; cbn [obind]; [|discriminate].
  destruct (map_option_out (map2i _ _ _)) as [sources|]; cbn [obind]; [|discriminate].
  destruct (make_context_subst _ _ _) as [values|]; cbn [obind]; [|discriminate].
  destruct (encode_methods _ _ _ _ _ _) as [methods|]; cbn [obind]; [|discriminate].
  destruct (gen_elim_components_prepared _ _ _ _ _) as [components|];
    cbn [obind]; [|discriminate].
  destruct (nth_error (map (close_component #|mib.(ind_bodies)| s) components) focus)
    as [selected_component|]; cbn [obind]; [|discriminate].
  destruct (apply_arguments_from_type _ _ _ _) as [out|] eqn:applied;
    cbn [obind]; [|discriminate].
  destruct (nth_error defs focus) as [source|]; cbn [bind]; [|discriminate].
  destruct (strip_prods_s _ _ _) as [[[ctx result] rs]|] eqn:strip; cbn [bind]; [|discriminate].
  intros done. injection done as <-.
  apply close_encoded_head; [now eapply strip_prods_s_assumptions|].
  eapply apply_arguments_from_type_head; [|exact applied]. reflexivity.
Qed.

(* Deferred work for preservation of outer recursive calls. This proof
   still uses the former recursive application normalization.

Local Lemma encoded_head_preserves_recursive_spine t :
  encoded_application_head t ->
  (forall depth, PCUICFixPremGuard.raw_field_head depth t = None) /\
  (forall rargs depth, PCUICFixPremGuard.recursive_call_arguments_needed rargs depth t = None).
Proof.
  induction t; cbn [encoded_application_head]; try discriminate;
    intros head; try (split; reflexivity).
  destruct (IHt3 head) as [fields calls]. split; [exact fields|].
  intros rargs depth. cbn [PCUICFixPremGuard.recursive_call_arguments_needed].
  now rw calls.
Qed.

(** Translating nested fixpoints preserves the local head inspected by the
    structural-argument check and the number of pending recursive arguments. *)
Section TranslateRecursiveSpine.
Context (Σ : global_env_ext).
Local Abbreviation translate := (translate_fixpoints encode_fix Σ).

Lemma translate_recursive_spine t translated :
  translate t = Some translated ->
  (forall depth, PCUICFixPremGuard.raw_field_head depth translated =
                 PCUICFixPremGuard.raw_field_head depth t) /\
  (forall rargs depth, PCUICFixPremGuard.recursive_call_arguments_needed rargs depth translated =
                       PCUICFixPremGuard.recursive_call_arguments_needed rargs depth t).
Proof.
  induction t in translated |- *; cbn [translate_fixpoints];
    try (intros success; injection success as <-; split; reflexivity).
  all: repeat
    match goal with
    | |- context [translate ?arg] => destruct (translate arg) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_list translate ?args] => destruct (translate_list translate args); cbn [bind option_map]; try discriminate
    | |- context [translate_predicate translate ?p] => destruct (translate_predicate translate p); cbn [bind option_map]; try discriminate
    | |- context [translate_branches translate ?brs] => destruct (translate_branches translate brs); cbn [bind option_map]; try discriminate
    | |- context [translate_mfixpoint translate ?defs] => destruct (translate_mfixpoint translate defs); cbn [bind option_map]; try discriminate
    | |- context [prim_mapo translate ?p] => destruct (prim_mapo translate p); cbn [bind option_map]; try discriminate
    end.
  all: try solve [intros success; injection success as <-; split; reflexivity].
  - intros success. injection success as <-.
    edestruct IHt3 as [fields calls]; [reflexivity|].
    split.
    + exact fields.
    + intros rargs depth. cbn [PCUICFixPremGuard.recursive_call_arguments_needed].
      now rw calls.
  - intros success.
    apply encoded_head_preserves_recursive_spine.
    now eapply encode_fix_application_head.
  - intros success. injection success as <-.
    split; [reflexivity|].
    intros rargs depth. cbn [PCUICFixPremGuard.recursive_call_arguments_needed].
    exact (proj2 (IHt2 _ eq_refl) rargs depth).
Qed.


(** The encoder cannot create or remove a product on the spine of a stored
    arity. This check is independent of its domain annotations. *)
Lemma translate_check_arity_prefix t translated :
  translate_fixpoints encode_fix Σ t = Some translated ->
  forall needed,
    PCUICFixPremGuard.check_arity_prefix needed translated =
    PCUICFixPremGuard.check_arity_prefix needed t.
Proof.
  induction t in translated |- *; cbn [translate_fixpoints];
    try (intros success; injection success as <-; reflexivity).
  all: repeat
    match goal with
    | |- context [translate ?arg] => destruct (translate arg) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_list translate ?args] => destruct (translate_list translate args); cbn [bind option_map]; try discriminate
    | |- context [translate_predicate translate ?p] => destruct (translate_predicate translate p); cbn [bind option_map]; try discriminate
    | |- context [translate_branches translate ?brs] => destruct (translate_branches translate brs); cbn [bind option_map]; try discriminate
    | |- context [translate_mfixpoint translate ?defs] => destruct (translate_mfixpoint translate defs); cbn [bind option_map]; try discriminate
    | |- context [prim_mapo translate ?p] => destruct (prim_mapo translate p); cbn [bind option_map]; try discriminate
    end.
  all: try solve [intros success; injection success as <-; reflexivity].
  - intros success needed. injection success as <-. cbn [PCUICFixPremGuard.check_arity_prefix].
    now apply IHt2.
  - intros success needed.
    pose proof (encode_fix_application_head _ _ _ _ success) as head.
    now destruct translated.
Qed.

End TranslateRecursiveSpine.

*)

(** Specializing branch binders preserves the head of an application of a
    constructor field when the substitution relocates that field to a variable. *)
Lemma inst_raw_field_head depth new_depth t field new_field σ :
  PCUICFixPremGuard.raw_field_head depth t = Some field ->
  σ field = tRel new_field ->
  new_field < new_depth ->
  PCUICFixPremGuard.raw_field_head new_depth (inst σ t) = Some new_field.
Proof.
  induction t; cbn [PCUICFixPremGuard.raw_field_head inst]; try discriminate.
  - destruct (n <? depth); [|discriminate].
    intros head relocated bounded. injection head as <-.
    rw relocated. cbn [PCUICFixPremGuard.raw_field_head].
    now rw (proj2 (Nat.ltb_lt _ _) bounded).
  - exact IHt3.
Qed.

(* Deferred work for preservation of outer recursive calls.

(** The pending application count of a recursive head is preserved when a
    substitution relocates the recursive block without reordering it. *)
Lemma inst_recursive_call_arguments_needed rargs depth new_depth t σ needed :
  (forall index rarg,
    PCUICFixPremGuard.recursive_argument_position rargs depth index = Some rarg ->
    exists relocated,
      σ index = tRel relocated /\
      PCUICFixPremGuard.recursive_argument_position rargs new_depth relocated = Some rarg) ->
  PCUICFixPremGuard.recursive_call_arguments_needed rargs depth t = Some needed ->
  PCUICFixPremGuard.recursive_call_arguments_needed rargs new_depth (inst σ t) = Some needed.
Proof.
  intros relocate. induction t in needed |- *;
    cbn [PCUICFixPremGuard.recursive_call_arguments_needed inst]; try discriminate.
  - destruct (PCUICFixPremGuard.recursive_argument_position rargs depth n) as [rarg|] eqn:head;
      cbn [option_map]; [|discriminate].
    intros count. destruct (relocate n rarg head) as (index & replaced & position).
    now rw replaced /= position.
  - destruct (PCUICFixPremGuard.recursive_call_arguments_needed rargs depth t3) as [pending|] eqn:head;
      cbn [option_map]; [|discriminate].
    intros count. now rw (IHt3 pending eq_refl).
  - exact (IHt2 needed).
Qed.

*)

Lemma recursive_argument_position_offset rargs depth offset :
  PCUICFixPremGuard.recursive_argument_position rargs depth (depth + offset) =
  if offset <? #|rargs| then nth_error rargs (#|rargs| - 1 - offset) else None.
Proof.
  unfold PCUICFixPremGuard.recursive_argument_position.
  rw (proj2 (Nat.leb_le depth (depth + offset)) ltac:(lia)) /=.
  replace (depth + offset - depth) with offset by lia.
  destruct (Nat.ltb_spec offset #|rargs|) as [inside|outside].
  - now rw (proj2 (Nat.ltb_lt (depth + offset) (depth + #|rargs|)) ltac:(lia)).
  - now rw (proj2 (Nat.ltb_ge (depth + offset) (depth + #|rargs|)) ltac:(lia)).
Qed.

Local Lemma encoded_head_no_structural_view t :
  encoded_application_head t ->
  PCUICFixPremGuard.view_appplied_tInd (strip_lifts t) = None.
Proof.
  induction t; cbn [encoded_application_head strip_lifts]; try discriminate;
    intros head; try reflexivity.
  cbn [PCUICFixPremGuard.view_appplied_tInd].
  have no_view : forall f, encoded_application_head f ->
    PCUICFixPremGuard.view_appplied_tInd (strip_lifts f) = PCUICFixPremGuard.view_appplied_tInd f.
  { destruct f; reflexivity || discriminate. }
  now rw -(no_view _ head) IHt3.
Qed.

Local Lemma encoded_head_not_rel t i :
  encoded_application_head t -> strip_lifts t <> tRel i.
Proof. now destruct t; cbn [encoded_application_head strip_lifts]; try discriminate. Qed.

Section TranslateHead.
Context (Σ : global_env_ext).
Local Abbreviation translate := (translate_fixpoints encode_fix Σ).

Lemma translate_preserves_rel_head t t' i :
  translate t = Some t' ->
  (strip_lifts t = tRel i <-> strip_lifts t' = tRel i).
Proof.
  induction t in t', i |- *; cbn [translate_fixpoints bind strip_lifts];
    try solve [intro translated; injection translated as <-; reflexivity].
  all: repeat
    match goal with
    | |- context [translate ?arg] => destruct (translate arg) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_list translate ?args] => destruct (translate_list translate args); cbn [bind option_map]; try discriminate
    | |- context [translate_predicate translate ?p] => destruct (translate_predicate translate p); cbn [bind option_map]; try discriminate
    | |- context [translate_branches translate ?brs] => destruct (translate_branches translate brs); cbn [bind option_map]; try discriminate
    | |- context [translate_mfixpoint translate ?defs] => destruct (translate_mfixpoint translate defs); cbn [bind option_map]; try discriminate
    | |- context [prim_mapo translate ?p] => destruct (prim_mapo translate p); cbn [bind option_map]; try discriminate
    end.
  all: try solve [intros translated; injection translated as <-; cbn [strip_lifts]; split; discriminate].
  - intros translated. injection translated as <-. cbn [strip_lifts].
    now apply IHt.
  - intros translated. split; [discriminate|].
    intro impossible. exfalso. exact (encoded_head_not_rel _ _ (encode_fix_application_head _ _ _ _ translated) impossible).
  - intros translated. injection translated as <-. cbn [strip_lifts].
    now apply IHt2.
Qed.

End TranslateHead.

Section TranslateInductiveHead.
Context (Σ : global_env_ext).
Local Abbreviation translate := (translate_fixpoints encode_fix Σ).
Local Abbreviation translate_inductive_view :=
  (fun '(ind, u, args) => option_map (fun args' => (ind, u, args')) (translate_list translate args)).

Lemma translate_appplied_tInd_view t t' :
  translate t = Some t' ->
  PCUICFixPremGuard.view_appplied_tInd t' =
    obind (PCUICFixPremGuard.view_appplied_tInd t) translate_inductive_view.
Proof.
  induction t in t' |- *; cbn [translate_fixpoints bind PCUICFixPremGuard.view_appplied_tInd];
    try solve [intro translated; injection translated as <-; reflexivity].
  all: repeat
    match goal with
    | |- context [translate ?arg] => destruct (translate arg) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_list translate ?args] => destruct (translate_list translate args) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_predicate translate ?p] => destruct (translate_predicate translate p); cbn [bind option_map]; try discriminate
    | |- context [translate_branches translate ?brs] => destruct (translate_branches translate brs); cbn [bind option_map]; try discriminate
    | |- context [translate_mfixpoint translate ?defs] => destruct (translate_mfixpoint translate defs); cbn [bind option_map]; try discriminate
    | |- context [prim_mapo translate ?p] => destruct (prim_mapo translate p); cbn [bind option_map]; try discriminate
    end.
  all: try solve [intros translated; injection translated as <-; reflexivity].
  - intros translated. injection translated as <-.
    cbn [PCUICFixPremGuard.view_appplied_tInd].
    rw (IHt3 _ eq_refl).
    destruct (PCUICFixPremGuard.view_appplied_tInd t3) as [[[ind instance] args]|]; cbn [bind]; [|reflexivity].
    cbn [obind].
    destruct (translate_list translate args) as [args'|] eqn:args_at; cbn [obind option_map].
    + have applied : translate_list translate (args ++ [t4]) = Some (args' ++ [t6]).
      { eapply translate_list_app; [exact args_at|].
        cbn [translate_list map map_option_out]. now rw Heqo2. }
      now rw applied.
    + destruct (translate_list translate (args ++ [t4])) as [result|] eqn:applied; [|reflexivity].
      pose proof (prefix := translate_list_firstn _ _ _ #|args| applied).
      rw firstn_app firstn_all Nat.sub_diag /= app_nil_r args_at in prefix.
      discriminate.
  - intros translated. injection translated as <-. cbn [obind PCUICFixPremGuard.view_appplied_tInd]. now rw Heqo.
  - intros translated.
    have encoded := encode_fix_application_head _ _ _ _ translated.
    pose proof (encoded_head_no_structural_view _ encoded) as no_view.
    now destruct t'; try discriminate.
Qed.

Local Lemma translate_strip_lifts t t' :
  translate t = Some t' ->
  translate (strip_lifts t) = Some (strip_lifts t').
Proof.
  induction t in t' |- *; cbn [translate_fixpoints bind strip_lifts].
  all: repeat
    match goal with
    | |- context [translate ?arg] => destruct (translate arg) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_list translate ?args] => destruct (translate_list translate args) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_predicate translate ?p] => destruct (translate_predicate translate p); cbn [bind option_map]; try discriminate
    | |- context [translate_branches translate ?brs] => destruct (translate_branches translate brs); cbn [bind option_map]; try discriminate
    | |- context [translate_mfixpoint translate ?defs] => destruct (translate_mfixpoint translate defs); cbn [bind option_map]; try discriminate
    | |- context [prim_mapo translate ?p] => destruct (prim_mapo translate p); cbn [bind option_map]; try discriminate
    end.
  all: try solve [intro translated; injection translated as <-; reflexivity].
  all: try solve [intro translated; injection translated as <-; cbn [strip_lifts]; first [apply IHt|apply IHt2]; reflexivity].
  intros translated.
  have encoded := encode_fix_application_head _ _ _ _ translated.
  destruct t'; try discriminate; exact translated.
Qed.

Lemma translate_stripped_tInd_view t t' :
  translate t = Some t' ->
  PCUICFixPremGuard.view_appplied_tInd (strip_lifts t') =
    obind (PCUICFixPremGuard.view_appplied_tInd (strip_lifts t)) translate_inductive_view.
Proof.
  intro translated. now apply translate_appplied_tInd_view, translate_strip_lifts.
Qed.

End TranslateInductiveHead.

Section TranslateStructuralArguments.
Context (Σ : global_env_ext).
Local Abbreviation translate := (translate_fixpoints encode_fix Σ).

Local Lemma translate_strip_up t t' :
  translate t = Some t' ->
  translate (strip_up t) = Some (strip_up t').
Proof.
  induction t in t' |- *; cbn [translate_fixpoints bind strip_up].
  all: repeat
    match goal with
    | |- context [translate ?arg] => destruct (translate arg) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_list translate ?args] => destruct (translate_list translate args) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_predicate translate ?p] => destruct (translate_predicate translate p); cbn [bind option_map]; try discriminate
    | |- context [translate_branches translate ?brs] => destruct (translate_branches translate brs); cbn [bind option_map]; try discriminate
    | |- context [translate_mfixpoint translate ?defs] => destruct (translate_mfixpoint translate defs); cbn [bind option_map]; try discriminate
    | |- context [prim_mapo translate ?p] => destruct (prim_mapo translate p); cbn [bind option_map]; try discriminate
    end.
  all: try solve [intro translated; injection translated as <-; reflexivity].
  all: try solve [intro translated; injection translated as <-; cbn [strip_up]; now apply IHt].
  intros translated.
  have encoded := encode_fix_application_head _ _ _ _ translated.
  destruct t'; try discriminate; exact translated.
Qed.

Local Lemma translate_product_inv t na sA sB A' B' :
  translate t = Some (tProd na sA sB A' B') ->
  exists A B, t = tProd na sA sB A B /\
    translate A = Some A' /\ translate B = Some B'.
Proof.
  destruct t; cbn [translate_fixpoints bind].
  all: repeat
    match goal with
    | |- context [translate ?arg] => destruct (translate arg) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_list translate ?args] => destruct (translate_list translate args) as [?|] eqn:?; cbn [bind option_map]; try discriminate
    | |- context [translate_predicate translate ?p] => destruct (translate_predicate translate p); cbn [bind option_map]; try discriminate
    | |- context [translate_branches translate ?brs] => destruct (translate_branches translate brs); cbn [bind option_map]; try discriminate
    | |- context [translate_mfixpoint translate ?defs] => destruct (translate_mfixpoint translate defs); cbn [bind option_map]; try discriminate
    | |- context [prim_mapo translate ?p] => destruct (prim_mapo translate p); cbn [bind option_map]; try discriminate
    end.
  all: try discriminate.
  - intros equal. injection equal as <- <- <- <- <-.
    now exists t1, t2.
  - intro translated. exfalso.
    have impossible := encode_fix_application_head _ _ _ _ translated. discriminate.
Qed.

Lemma translate_strip_prods_inv n t t' Γ' tail' :
  translate t = Some t' ->
  strip_prods n t' = Some (Γ', tail') ->
  exists Γ tail, strip_prods n t = Some (Γ, tail) /\
    translate_context translate Γ = Some Γ' /\ translate tail = Some tail'.
Proof.
  induction n in t, t', Γ', tail' |- *.
  - intros translated found. cbn [strip_prods] in found.
    injection found as <- <-. now exists [], t.
  - intros translated. cbn [strip_prods].
    destruct (strip_up t') as [| | | | |na sA sB A' B'| | | | | | | | | | | | | |] eqn:prod;
      try discriminate.
    have translated_prod := translate_strip_up _ _ translated. rw prod in translated_prod.
    destruct (translate_product_inv _ _ _ _ _ _ translated_prod) as [A [B [prod_source [hA hB]]]].
    rw prod_source.
    destruct (strip_prods n B') as [[ctx' core']|] eqn:strip; cbn [obind]; [|discriminate].
    intros found. injection found as <- <-.
    destruct (IHn _ _ _ _ hB strip) as [ctx [core [hctx [hdecls hcore]]]].
    rw hctx. cbn [obind]. exists (ctx ++ [vass na sA A]), core.
    split; [reflexivity|]. split; [|exact hcore].
    unfold translate_context in *.
    apply translate_list_app; [exact hdecls|].
    cbn [translate_list map map_option_out translate_decl bind translate_optional vass decl_body decl_type].
    unfold translate_decl. cbn [vass decl_type decl_body].
    now rw hA.
Qed.

Lemma translate_structural_arguments_inv rarg t t' args' :
  translate t = Some t' ->
  PCUICFixPremGuard.structural_arguments rarg t' = Some args' ->
  exists args, PCUICFixPremGuard.structural_arguments rarg t = Some args /\
    translate_list translate args = Some args'.
Proof.
  intros translated. unfold PCUICFixPremGuard.structural_arguments.
  destruct (strip_prods rarg t') as [[ctx' tail']|] eqn:strips; cbn [obind]; [|discriminate].
  destruct (translate_strip_prods_inv _ _ _ _ _ translated strips) as [ctx [tail [hctx [_ htail]]]].
  rw hctx. cbn [obind].
  destruct (strip_up tail') as [| | | | |na sA sB A' B'| | | | | | | | | | | | | |] eqn:prod;
    try discriminate.
  have translated_prod := translate_strip_up _ _ htail. rw prod in translated_prod.
  destruct (translate_product_inv _ _ _ _ _ _ translated_prod) as [A [B [prod_source [hA hB]]]].
  rw prod_source.
  rw (translate_stripped_tInd_view Σ _ _ hA).
  destruct (PCUICFixPremGuard.view_appplied_tInd (strip_lifts A)) as [[[ind instance] args]|]; cbn [obind]; [|discriminate].
  destruct (translate_list translate args) as [compiled_args|] eqn:args_at; cbn [obind option_map]; [|discriminate].
  intros found. injection found as <-. now exists args.
Qed.

Definition structural_inductive_view (rarg : nat) (ty : term) :
    option (inductive * Instance.t * list term) :=
  let* (_, tail) := strip_prods rarg ty in
  match strip_up tail with
  | tProd _ _ _ dom _ => PCUICFixPremGuard.view_appplied_tInd (strip_lifts dom)
  | _ => None
  end.

Lemma translate_structural_inductive_view_inv rarg t t' ind instance args' :
  translate t = Some t' ->
  structural_inductive_view rarg t' = Some (ind, instance, args') ->
  exists args, structural_inductive_view rarg t = Some (ind, instance, args) /\
    translate_list translate args = Some args'.
Proof.
  intros translated. unfold structural_inductive_view.
  destruct (strip_prods rarg t') as [[ctx' tail']|] eqn:strips; cbn [obind]; [|discriminate].
  destruct (translate_strip_prods_inv _ _ _ _ _ translated strips) as [ctx [tail [hctx [_ htail]]]].
  rw hctx. cbn [obind].
  destruct (strip_up tail') as [| | | | |na sA sB A' B'| | | | | | | | | | | | | |] eqn:prod;
    try discriminate.
  have translated_prod := translate_strip_up _ _ htail. rw prod in translated_prod.
  destruct (translate_product_inv _ _ _ _ _ _ translated_prod) as [A [B [prod_source [hA hB]]]].
  rw prod_source.
  rw (translate_stripped_tInd_view Σ _ _ hA).
  destruct (PCUICFixPremGuard.view_appplied_tInd (strip_lifts A)) as [[[source_ind source_instance] args]|]; cbn [obind]; [|discriminate].
  destruct (translate_list translate args) as [compiled_args|] eqn:args_at; cbn [obind option_map]; [|discriminate].
  intros found. injection found as <- <- <-. now exists args.
Qed.

End TranslateStructuralArguments.



Local Lemma apply_arguments_from_type_uniform kn ninds npars refs ty f values args t :
  parameter_reference refs f = None ->
  uniform_field kn ninds npars refs f = npars ->
  apply_arguments_from_type ty f values args = Some t ->
  parameter_reference refs t = None /\ uniform_field kn ninds npars refs t = npars.
Proof.
  induction ty in f, values, args |- *; intros reference uniform applied;
    try solve [destruct args; cbn in applied; [injection applied as <-; auto | discriminate]].
  - eapply IHty; eassumption.
  - destruct args as [|a args].
    + injection applied as <-. auto.
    + eapply IHty2; [| |exact applied]; reflexivity.
  - eapply IHty3; eassumption.
Qed.

Local Lemma close_lambdas_uniform kn ninds npars ctx s ty t :
  (forall refs, parameter_reference refs t = None /\ uniform_field kn ninds npars refs t = npars) ->
  forall refs, parameter_reference refs (it_mkLambda_or_LetIn ctx ty s t) = None /\
    uniform_field kn ninds npars refs (it_mkLambda_or_LetIn ctx ty s t) = npars.
Proof.
  induction ctx as [|[na [value|] A sA] ctx ih] in ty, s, t |- *; intros stable refs; [exact (stable refs)| |].
  all: cbn [it_mkLambda_or_LetIn]; apply ih; cbn [mkLambda_or_LetIn].
  - intro refs'. split; [reflexivity|exact (proj2 (stable (None :: refs')))].
  - intro refs'. split; reflexivity.
Qed.

Local Lemma encode_fix_uniform Σ defs focus t kn ninds npars refs :
  encode_fix Σ defs focus = Some t ->
  parameter_reference refs t = None /\ uniform_field kn ninds npars refs t = npars.
Proof.
  unfold encode_fix.
  destruct (PCUICFixPremGuard.check_common_result_sort defs); [|discriminate].
  destruct (recover_encoding_inputs _ _) as [[[[[[block mib] u] fixed] uniform] s]|];
    cbn [obind]; [|discriminate].
  destruct (prepare_eliminator _ _ _ _ _ _) as [[params open_methods]|]; cbn [obind]; [|discriminate].
  destruct (map_option_out (map2i _ _ _)) as [sources|]; cbn [obind]; [|discriminate].
  destruct (make_context_subst _ _ _) as [values|]; cbn [obind]; [|discriminate].
  destruct (encode_methods _ _ _ _ _ _) as [methods|]; cbn [obind]; [|discriminate].
  destruct (gen_elim_components_prepared _ _ _ _ _) as [components|];
    cbn [obind]; [|discriminate].
  destruct (nth_error (map (close_component #|mib.(ind_bodies)| s) components) focus)
    as [selected_component|]; cbn [obind]; [|discriminate].
  destruct (apply_arguments_from_type _ _ _ _) as [compiled|] eqn:applied;
    cbn [obind]; [|discriminate].
  destruct (nth_error defs focus) as [selected|]; cbn [obind]; [|discriminate].
  destruct (strip_prods_s _ _ _) as [[[tel ty] rs]|]; cbn [obind]; [|discriminate].
  intros [= <-]. apply close_lambdas_uniform.
  intro refs'. eapply apply_arguments_from_type_uniform; [| |exact applied]; reflexivity.
Qed.

Local Lemma uniform_prefix_All2 refs next fuel args args' :
  All2 (fun t t' => parameter_reference refs t = parameter_reference refs t') args args' ->
  uniform_prefix refs next fuel args = uniform_prefix refs next fuel args'.
Proof.
  intro related. induction related as [|x y xs ys same tail ih] in next, fuel |- *;
    destruct fuel; cbn [uniform_prefix]; try reflexivity.
  rw same. destruct (parameter_reference refs y); try reflexivity.
  now rw ih.
Qed.

Local Ltac solve_translation_constructor translated :=
  repeat match type of translated with
    | (match ?x with Some _ => _ | None => _ end) = Some _ => destruct x eqn:?; cbn [obind] in translated; try discriminate translated
    | option_map _ ?x = Some _ => destruct x eqn:?; cbn [option_map] in translated; try discriminate translated
  end; injection translated as <-.

Lemma translate_fixpoints_encode_fix_uniform Σ t t' :
  translate_fixpoints encode_fix Σ t = Some t' ->
  forall kn ninds npars refs,
    parameter_reference refs t = parameter_reference refs t' /\
    uniform_field kn ninds npars refs t = uniform_field kn ninds npars refs t'.
Proof.
  induction t using term_forall_list_ind in t' |- *;
    intros translated kn ninds npars refs; cbn [translate_fixpoints] in translated.
  all: try solve [solve_translation_constructor translated; cbn [parameter_reference uniform_field]; auto].
  - solve_translation_constructor translated.
    cbn [parameter_reference uniform_field]. split; [reflexivity|].
    apply (proj2 (IHt2 _ eq_refl kn ninds npars (None :: refs))).
  - solve_translation_constructor translated.
    cbn [parameter_reference uniform_field]. split; [reflexivity|].
    apply (proj2 (IHt3 _ eq_refl kn ninds npars (None :: refs))).
  - destruct (translate_list (translate_fixpoints encode_fix Σ) args) as [args'|] eqn:arguments;
      cbn [option_map] in translated; [|discriminate].
    injection translated as <-. cbn [parameter_reference uniform_field]. split; [reflexivity|].
    destruct (_ && _); [|reflexivity].
    apply uniform_prefix_All2.
    apply translate_list_as_All2 in arguments.
    eapply All2_All_mix_left in arguments; [|exact X].
    eapply All2_impl; [exact arguments|].
    intros x y [ih h]. exact (proj1 (ih _ h kn ninds npars refs)).
  - destruct (translate_mfixpoint (translate_fixpoints encode_fix Σ) m) as [defs'|] eqn:block;
      [|discriminate].
    cbn [uniform_field parameter_reference].
    destruct (encode_fix_uniform _ _ _ _ kn ninds npars refs translated) as [P F].
    now rw P F.
Qed.

Section DeclarationMetadata.
Context (Σ : global_env_ext).
Local Abbreviation translate := (translate_fixpoints encode_fix Σ).

Local Lemma translate_decl_body_shape d d' :
  translate_decl translate d = Some d' ->
  (isSome d.(decl_body) = isSome d'.(decl_body)) /\
  translate d.(decl_type) = Some d'.(decl_type).
Proof.
  unfold translate_decl, translate_optional.
  destruct (translate d.(decl_type)) as [ty'|] eqn:ty; [|discriminate].
  destruct d.(decl_body) as [body|]; [destruct (translate body)|];
    cbn [option_map]; try discriminate;
    intros [= <-]; split; reflexivity.
Qed.

Local Lemma translate_parameter_references params params' next refs :
  translate_context translate params = Some params' ->
  parameter_references params next refs = parameter_references params' next refs.
Proof.
  unfold translate_context. intro translated. apply translate_list_as_All2 in translated.
  induction translated as [|x y xs ys translated rest ih] in next, refs |- *;
    [reflexivity|].
  destruct (translate_decl_body_shape _ _ translated) as [same _].
  cbn [parameter_references].
  destruct x.(decl_body), y.(decl_body); try discriminate; apply ih.
Qed.

Local Lemma translate_uniform_fields kn ninds npars refs fields fields' :
  translate_context translate fields = Some fields' ->
  uniform_fields kn ninds npars refs fields = uniform_fields kn ninds npars refs fields'.
Proof.
  unfold translate_context. intro translated. apply translate_list_as_All2 in translated.
  induction translated as [|x y xs ys translated rest ih] in refs |- *;
    [reflexivity|].
  destruct (translate_decl_body_shape _ _ translated) as [same field].
  cbn [uniform_fields].
  destruct x.(decl_body), y.(decl_body); try discriminate; [apply ih|].
  rw ih. f_equal.
  exact (proj2 (translate_fixpoints_encode_fix_uniform _ _ _ field kn ninds npars refs)).
Qed.

Local Lemma translate_uniform_constructor kn ninds npars refs c c' :
  translate_constructor_body translate c = Some c' ->
  uniform_fields kn ninds npars refs (List.rev c.(cstr_args)) =
  uniform_fields kn ninds npars refs (List.rev c'.(cstr_args)).
Proof.
  unfold translate_constructor_body.
  destruct (translate_context translate c.(cstr_args)) as [args'|] eqn:args;
    [|discriminate].
  destruct (translate_list translate c.(cstr_indices)); [|discriminate].
  destruct (translate c.(cstr_type)); [|discriminate].
  intros [= <-]. cbn [cstr_args]. apply translate_uniform_fields.
  now apply translate_list_rev.
Qed.

Local Lemma translate_uniform_constructors kn ninds npars refs ctors ctors' count :
  translate_list (translate_constructor_body translate) ctors = Some ctors' ->
  fold_left (fun c ctor => Nat.min c (uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args)))) ctors count =
  fold_left (fun c ctor => Nat.min c (uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args)))) ctors' count.
Proof.
  intro translated. apply translate_list_as_All2 in translated.
  induction translated as [|x y xs ys translated rest ih] in count |- *;
    cbn [fold_left]; [reflexivity|].
  rw (translate_uniform_constructor _ _ _ _ _ _ translated). apply ih.
Qed.

Local Lemma translate_uniform_component kn ninds npars refs component component' count :
  translate_one_inductive_body translate component = Some component' ->
  fold_left (fun c ctor => Nat.min c (uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args))))
    component.(ind_ctors) count =
  fold_left (fun c ctor => Nat.min c (uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args))))
    component'.(ind_ctors) count.
Proof.
  unfold translate_one_inductive_body.
  destruct (translate_context translate component.(ind_indices)); [|discriminate].
  destruct (translate component.(ind_type)); [|discriminate].
  destruct (translate_list (translate_constructor_body translate) component.(ind_ctors))
    as [ctors'|] eqn:ctors; [|discriminate].
  destruct (translate_list (translate_projection_body translate) component.(ind_projs)); [|discriminate].
  intros [= <-]. cbn [ind_ctors]. exact (translate_uniform_constructors _ _ _ _ _ _ _ ctors).
Qed.

Lemma translate_count_uniform_parameters kn mib mib' :
  translate_mutual_inductive_body translate mib = Some mib' ->
  count_uniform_parameters kn mib = count_uniform_parameters kn mib'.
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context translate mib.(ind_params)) as [params'|] eqn:params; [|discriminate].
  destruct (translate_list (translate_one_inductive_body translate) mib.(ind_bodies))
    as [bodies'|] eqn:bodies; [|discriminate].
  intros [= <-]. unfold count_uniform_parameters. cbn [ind_params ind_bodies ind_npars].
  rw -(translate_list_length _ _ _ bodies).
  have same_refs : parameter_references (List.rev mib.(ind_params)) 0 [] =
    parameter_references (List.rev params') 0 [].
  { apply translate_parameter_references. now apply translate_list_rev. }
  rw -same_refs.
  set refs := parameter_references (List.rev mib.(ind_params)) 0 [].
  set npars := mib.(ind_npars).
  set ninds := #|mib.(ind_bodies)|.
  have folds : forall left right count,
    All2 (fun a b => translate_one_inductive_body translate a = Some b) left right ->
    fold_left (fun c component =>
      fold_left (fun c ctor => Nat.min c (uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args))))
        component.(ind_ctors) c) left count =
    fold_left (fun c component =>
      fold_left (fun c ctor => Nat.min c (uniform_fields kn ninds npars refs (List.rev ctor.(cstr_args))))
        component.(ind_ctors) c) right count.
  { intros left right count related.
    induction related as [|x y xs ys translated rest ih] in count |- *;
      cbn [fold_left]; [reflexivity|].
    rw (translate_uniform_component _ _ _ _ _ _ _ translated). apply ih. }
  apply folds. now apply translate_list_as_All2.
Qed.

End DeclarationMetadata.

Lemma translate_inductive_layout f mib mib' :
  translate_mutual_inductive_body f mib = Some mib' ->
  mib.(ind_npars) = mib'.(ind_npars) ×
  #|mib.(ind_params)| = #|mib'.(ind_params)| ×
  All2 (fun component component' =>
    context_assumptions component.(ind_indices) = context_assumptions component'.(ind_indices) ×
    #|component.(ind_indices)| = #|component'.(ind_indices)| ×
    All2 (fun ctor ctor' =>
      #|ctor.(cstr_args)| = #|ctor'.(cstr_args)| ×
      #|ctor.(cstr_indices)| = #|ctor'.(cstr_indices)|)
    component.(ind_ctors) component'.(ind_ctors))
    mib.(ind_bodies) mib'.(ind_bodies).
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context f mib.(ind_params)) as [params'|] eqn:params; [|discriminate].
  destruct (translate_list (translate_one_inductive_body f) mib.(ind_bodies))
    as [bodies'|] eqn:bodies; [|discriminate].
  intros [= <-]. cbn [ind_params ind_bodies ind_npars]. split; [reflexivity|].
  split; [now apply (translate_list_length _ _ _ params)|].
  apply translate_list_as_All2 in bodies.
  eapply All2_impl; [exact bodies|]. clear bodies.
  intros component component'. unfold translate_one_inductive_body.
  destruct (translate_context f component.(ind_indices)) as [indices'|] eqn:indices; [|discriminate].
  destruct (f component.(ind_type)); [|discriminate].
  destruct (translate_list (translate_constructor_body f) component.(ind_ctors))
    as [ctors'|] eqn:ctors; [|discriminate].
  destruct (translate_list (translate_projection_body f) component.(ind_projs)); [|discriminate].
  intros [= <-]. cbn [ind_indices ind_ctors].
  split; [now apply (translate_context_assumptions _ _ _ indices)|].
  split; [now apply (translate_list_length _ _ _ indices)|].
  apply translate_list_as_All2 in ctors. eapply All2_impl; [exact ctors|].
  intros c c'. unfold translate_constructor_body.
  destruct (translate_context f c.(cstr_args)) as [args'|] eqn:args; [|discriminate].
  destruct (translate_list f c.(cstr_indices)) as [ctor_indices'|] eqn:ctor_indices; [|discriminate].
  destruct (f c.(cstr_type)); [|discriminate].
  intros [= <-]. cbn [cstr_args cstr_indices]. split; now eapply translate_list_length.
Qed.

Import PCUICFixPremGuard PCUICFixElimGuardRegeneration.

Local Lemma read_prefix_data_layout npars nuniform nindices rarg tele args prefix :
  nuniform <= npars ->
  read_prefix_data npars nuniform nindices rarg tele args = Some prefix ->
  prefix.(prefix_nfixed) + (npars - nuniform + nindices) = rarg /\
  #|prefix.(prefix_uniform)| = nuniform.
Proof.
  intro bound. unfold read_prefix_data.
  destruct (_ && _ && _ && _) eqn:ok; [|discriminate].
  move/andP: ok => [/andP [/andP [varying args_size] _] _].
  apply Nat.leb_le in varying. apply eqb_eq in args_size.
  intros [= <-]. cbn [prefix_nfixed prefix_uniform].
  split; [lia|]. rw !length_map length_firstn. lia.
Qed.

Lemma checked_annotated_block_member Σ defs kn mib u prefix i source component :
  recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn,mib,u,prefix) ->
  check_annotated_block Σ defs ->
  nth_error defs i = Some source ->
  nth_error mib.(ind_bodies) i = Some component ->
  check_fixpoint_prefix mib component kn u prefix i (skeleton_def source) ×
  check_uniform_arguments #|prefix.(prefix_uniform)| prefix.(prefix_nfixed) source ×
  { propositional : bool &
    check_annotated_definition #|defs| defs prefix.(prefix_nfixed) propositional
      Σ (mkInd kn i) [] (S source.(rarg)) source.(dbody) }.
Proof.
  intros recovered checked selected member.
  unfold check_annotated_block in checked.
  have recovery :
    recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs) =
    recover_fixpoint_block Σ (map skeleton_def defs).
  { destruct defs as [|[na ty rs body rarg] defs]; reflexivity. }
  rw recovery recovered in checked.
  move/andP: checked => [_ members].
  have at_i : nth_error (mapi (fun n d => (n,d)) defs) i = Some (i, source)
    by now rw nth_error_mapi selected.
  destruct (All2_nth_error i _ _ (forallb2_All2 members) at_i member) as [source_check].
  move/andP: source_check => [/andP [shape uniform] body].
  split.
  - destruct source. exact shape.
  - split; [exact uniform|].
    destruct (fix_telescope_propositional (S source.(rarg)) source.(dtype)) as [propositional|];
      [now exists propositional|discriminate].
Qed.


Local Lemma guarded_prefix_member_layout Σ defs kn mib u prefix j source component :
  recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ defs ->
  nth_error defs j = Some source ->
  nth_error mib.(ind_bodies) j = Some component ->
  prefix.(prefix_nfixed) + (mib.(ind_npars) - count_uniform_parameters kn mib +
    context_assumptions component.(ind_indices)) = source.(rarg) /\
  #|prefix.(prefix_uniform)| = count_uniform_parameters kn mib.
Proof.
  intros recovered checked selected member.
  destruct (checked_annotated_block_member _ _ _ _ _ _ _ _ _
    recovered checked selected member) as [declared_shape _].
  unfold check_fixpoint_prefix, read_prefix in declared_shape.
  destruct (structural_view (skeleton_def source)) as [[[[tele ind] u'] args]|];
    cbn [obind] in declared_shape; [|discriminate].
  rw PCUICFixElimGuardCorrect.PCUICFixElimGuardRegeneration.count_uniform_parameters_skeleton in declared_shape.
  destruct (read_prefix_data _ _ _ _ _ _) as [actual|] eqn:computed; [|discriminate].
  move/andP: declared_shape => [/andP [/andP [/andP [_ _] fixed] _] uniform].
  apply eqb_eq in fixed. apply eqb_eq in uniform.
  destruct (read_prefix_data_layout _ _ _ _ _ _ _
    (count_uniform_parameters_bound kn mib) computed) as [arity argument_count].
  cbn [skeleton_def map_def_su rarg] in arity.
  rw -fixed -uniform. now split.
Qed.

Lemma translated_guarded_prefix_member_layout Σ_source Σ_target defs defs' kn mib mib' u prefix
    j source' component' :
  recover_fixpoint_block Σ_source (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ_source defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ_target) defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ_target) mib = Some mib' ->
  nth_error defs' j = Some source' ->
  nth_error mib'.(ind_bodies) j = Some component' ->
  prefix.(prefix_nfixed) + (mib'.(ind_npars) - count_uniform_parameters kn mib' +
    context_assumptions component'.(ind_indices)) = source'.(rarg) /\
  #|prefix.(prefix_uniform)| = count_uniform_parameters kn mib'.
Proof.
  intros recovered shape members block selected member.
  pose proof (related := translate_inductive_layout _ _ _ block).
  destruct related as [npars [_ components]].
  destruct (All2_nth_error_Some_r j component' components member)
    as [component [component_at [indices _]]].
  unfold translate_mfixpoint in members. apply translate_list_as_All2 in members.
  destruct (All2_nth_error_Some_r j source' members selected)
    as [source [source_at translates]].
  have rarg_eq : source.(rarg) = source'.(rarg).
  { unfold translate_def in translates.
    destruct (translate_fixpoints encode_fix Σ_target source.(dtype)); [|discriminate].
    destruct (translate_fixpoints encode_fix Σ_target source.(dbody)); [|discriminate].
    now injection translates as <-. }
  destruct (guarded_prefix_member_layout _ _ _ _ _ _ _ _ _ recovered shape source_at component_at)
    as [rarg count].
  have uniform := translate_count_uniform_parameters _ _ _ _ block.
  now rw -npars -uniform -indices -rarg_eq.
Qed.

(** The declared source result is selected by computation. Transport its
    translation proof without eliminating a propositional witness to [Type]. *)
Local Lemma translate_entry_arity_result Σ remaining A A' Δ' result' :
  translate_fixpoints encode_fix Σ A = Some A' ->
  strip_prods remaining A' = Some (Δ', result') ->
  ∑ Δ result, (strip_prods remaining A = Some (Δ, result)) ×
    (translate_fixpoints encode_fix Σ result = Some result').
Proof.
  intros translated read'.
  destruct (strip_prods remaining A) as [[Δ result]|] eqn:read.
  - exists Δ, result. split; [reflexivity|].
    destruct (translate_strip_prods_inv Σ _ _ _ _ _ translated read')
      as [source_context [source_result [source_read [_ result_eq]]]].
    rw read in source_read. injection source_read as _ ->. exact result_eq.
  - exfalso.
    destruct (translate_strip_prods_inv Σ _ _ _ _ _ translated read')
      as [source_context [source_result [source_read _]]].
    now rw read in source_read.
Qed.

Lemma translate_decompose_entry_case_inv Σ count t t'
    sk_ci sk_pred sk_scrutinee sk_branches ci p c branches lifts' :
  strip_lambdas count (annotation_skeleton t) = Some (tCase sk_ci sk_pred sk_scrutinee sk_branches) ->
  translate_fixpoints encode_fix Σ t = Some t' ->
  decompose_entry count t' = Some (tCase ci p c branches, lifts') ->
  ∑ p0 c0 branches0 lifts,
    (sk_ci = ci) ×
    (decompose_entry count t = Some (tCase ci p0 c0 branches0, lifts)) ×
    (translate_predicate (translate_fixpoints encode_fix Σ) p0 = Some p) ×
    (translate_fixpoints encode_fix Σ c0 = Some c) ×
    (translate_branches (translate_fixpoints encode_fix Σ) branches0 = Some branches) ×
    (translate_list (fun '(arity, target) =>
      option_map (fun arity' => (arity', target)) (translate_fixpoints encode_fix Σ arity)) lifts =
      Some lifts').
Proof.
  induction t in count, t', lifts' |- *; destruct count;
    intros shape translated stripped;
    cbn [strip_lambdas annotation_skeleton] in shape; try discriminate.
  all: cbn [translate_fixpoints] in translated.
  all: repeat match type of translated with
    | (match ?x with Some _ => _ | None => _ end) = Some _ =>
        destruct x eqn:?; cbn [obind] in translated; try discriminate translated
    | option_map _ ?x = Some _ =>
        destruct x eqn:?; cbn [option_map] in translated; try discriminate translated
    end.
  all: injection translated as <-; cbn [decompose_entry] in stripped; try discriminate.
  { match type of stripped with
    | context [decompose_entry 0 ?inner] =>
        destruct (decompose_entry 0 inner) as [[entry steps]|] eqn:opened
    end; cbn [obind] in stripped; [|discriminate].
    injection stripped as -> <-.
    destruct (IHt 0 _ _ shape eq_refl opened)
      as [p0 [c0 [branches0 [lifts [equal [read [pred [subject [branches_eq steps_eq]]]]]]]]].
    exists p0, c0, branches0, ((tSort s, s') :: lifts).
    cbn [decompose_entry]; rw read; cbn [obind].
    repeat split; try assumption.
    unfold translate_list. cbn [map translate_fixpoints option_map].
    unfold translate_list in steps_eq. cbn [map_option_out obind]. now rw steps_eq. }
  { exact (IHt3 _ _ _ shape eq_refl stripped). }
  { injection shape as -> _ _ _. injection stripped as <- <- <- <- <-.
    do 4 eexists. repeat split; try assumption; reflexivity. }
  - match type of stripped with
    | context [strip_prods ?remaining ?arity'] =>
        destruct (strip_prods remaining arity') as [[ctx' residual']|] eqn:products'
    end; cbn [obind] in stripped; [|discriminate].
    match type of stripped with
    | context [decompose_entry ?remaining ?inner] =>
        destruct (decompose_entry remaining inner) as [[entry steps]|] eqn:opened
    end; cbn [obind] in stripped; [|discriminate].
    injection stripped as -> <-.
    destruct (translate_entry_arity_result Σ _ _ _ _ _ Heqo products')
      as [ctx [residual [products residual_eq]]].
    destruct (IHt2 0 _ _ shape eq_refl opened)
    as [p0 [c0 [branches0 [lifts [equal [read [pred [subject [branches_eq steps_eq]]]]]]]]].
    exists p0, c0, branches0, ((residual, s') :: lifts).
    cbn [decompose_entry]; rw products; cbn [obind]; rw read; cbn [obind].
    repeat split; try assumption.
    unfold translate_list; cbn [map]; rw residual_eq; cbn [option_map].
    unfold translate_list in steps_eq; cbn [map_option_out obind]; now rw steps_eq.
  - match type of stripped with
    | context [strip_prods ?remaining ?arity'] =>
        destruct (strip_prods remaining arity') as [[ctx' residual']|] eqn:products'
    end; cbn [obind] in stripped; [|discriminate].
    match type of stripped with
    | context [decompose_entry ?remaining ?inner] =>
        destruct (decompose_entry remaining inner) as [[entry steps]|] eqn:opened
    end; cbn [obind] in stripped; [|discriminate].
    injection stripped as -> <-.
    destruct (translate_entry_arity_result Σ _ _ _ _ _ Heqo products')
      as [ctx [residual [products residual_eq]]].
    destruct (IHt2 (S count) _ _ shape eq_refl opened)
    as [p0 [c0 [branches0 [lifts [equal [read [pred [subject [branches_eq steps_eq]]]]]]]]].
    exists p0, c0, branches0, ((residual, s') :: lifts).
    cbn [decompose_entry]; rw products; cbn [obind]; rw read; cbn [obind].
    repeat split; try assumption.
    unfold translate_list; cbn [map]; rw residual_eq; cbn [option_map].
    unfold translate_list in steps_eq; cbn [map_option_out obind]; now rw steps_eq.
Qed.

Local Lemma checked_definition_case_identity Σ nfix defs fixed class ind remaining :
  forall Δ body,
    check_annotated_definition nfix defs fixed class Σ ind Δ remaining body ->
    ∑ ci p branches,
      (ci.(ci_ind) = ind) ×
      (strip_lambdas remaining (annotation_skeleton body) =
        Some (tCase ci p (tRel 0) branches)).
Proof.
  intros Δ body. induction body in remaining, Δ |- *;
    cbn [check_annotated_definition annotation_skeleton]; try discriminate.
  - apply IHbody.
  - destruct remaining; [discriminate|].
    move/andP=> [_ accepted]. now apply IHbody3 in accepted.
  - destruct remaining; [|discriminate].
    destruct body; cbn [check_entry_case]; try discriminate.
    destruct n; try discriminate.
    move/andP=> [/andP [/andP [/andP [/andP [component _] _] _] _] _].
    do 3 eexists. split; [now apply eqb_eq|reflexivity].
  - move/andP=> [_ accepted]. now apply IHbody2 in accepted.
Qed.

Lemma guarded_prefix_member_case Σ defs kn mib u prefix j source component :
  recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ defs ->
  nth_error defs j = Some source ->
  nth_error mib.(ind_bodies) j = Some component ->
  ∑ ci p c brs,
    (ci.(ci_ind) = mkInd kn j) ×
    (strip_lambdas (S source.(rarg)) (annotation_skeleton source.(dbody)) = Some (tCase ci p c brs)).
Proof.
  intros recovered checked source_at comp_at.
  destruct (checked_annotated_block_member _ _ _ _ _ _ _ _ _
    recovered checked source_at comp_at) as [_ [_ [class body]]].
  destruct (checked_definition_case_identity _ _ _ _ _ _ _ _ _ body)
    as (ci & p & branches & identity & entry).
  do 4 eexists. split; eassumption.
Qed.


Section ConstructorLayout.
Context {pc : PositivityCriterion} {pc_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : @GuardCheckerCorrect cf gc}
    {Σ : global_env_ext} (wfΣ : wf Σ).

Local Lemma typed_decompose_entry count Γ t T core lifts :
  typing Σ Γ t T -> decompose_entry count t = Some (core, lifts) ->
  ∑ Δ U, typing Σ Δ core U.
Proof.
  induction t in count, Γ, T, core, lifts |- *; intros typed read;
    cbn [decompose_entry] in read.
  all: try solve [destruct count; [injection read as <- <-; now exists Γ, T|discriminate]].
  - destruct count; [|discriminate].
    destruct (decompose_entry 0 t) as [[entry pending]|] eqn:next;
      cbn [obind] in read; [|discriminate].
    injection read as <- <-.
    destruct (inversion_tUp typed) as [inner _].
    exact (IHt _ _ _ _ _ inner next).
  - destruct count as [|count].
    + injection read as <- <-. now exists Γ, T.
    + destruct (inversion_tLambda (wfΣ := wfΣ) typed) as [_ [_ inner]].
      eapply IHt3; eassumption.
  - destruct (strip_prods count t1) as [[ctx residual]|]; cbn [obind] in read; [|discriminate].
    destruct (decompose_entry count t2) as [[entry pending]|] eqn:next;
      cbn [obind] in read; [|discriminate].
    injection read as <- <-.
    destruct (inversion_tUpA typed) as (? & ? & ? & ? & ? & ? & ? & ? & eq & inner & _).
    exact (IHt2 _ _ _ _ _ inner next).
Qed.

Local Lemma typed_case_constructor_layout Γ T ci p c brs kn mib component ctor br j k :
  ci.(ci_ind) = mkInd kn j ->
  lookup_env Σ.1 kn = Some (InductiveDecl mib) ->
  nth_error mib.(ind_bodies) j = Some component ->
  nth_error component.(ind_ctors) k = Some ctor ->
  nth_error brs k = Some br ->
  typing Σ Γ (tCase ci p c brs) T ->
  #|br.(bcontext)| = #|ctor.(cstr_args)| /\
  #|ctor.(cstr_indices)| = context_assumptions component.(ind_indices).
Proof.
  intros case_ind lookup selected constructor branch typed.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (md & id & indices & ps & declared & ret & scrutinee & side & hbranches & result).
  pose proof (related := declared_inductive_to_gen (wfΣ := wfΣ) declared).
  destruct related as [seen component_at].
  cbn [declared_minductive_gen] in seen. rw case_ind in seen, component_at.
  cbn [inductive_mind inductive_ind] in seen, component_at.
  change (lookup_env Σ.1 kn = Some (InductiveDecl md)) in seen.
  rw lookup in seen. injection seen as <-.
  rw selected in component_at. injection component_at as <-.
  destruct hbranches as [branches_shape _].
  split.
  - apply wf_branch_length. eapply Forall2_nth_error; eassumption.
  - apply (declared_constructor_indices_length (wfΣ := wfΣ) (ind := ci.(ci_ind)) (k := k) (md := mib)).
    split; [exact declared|exact constructor].
Qed.

Local Lemma recovered_shape_block_lookup Σg defs kn mib u prefix :
  recover_fixpoint_block Σg defs = Some (kn, mib, u, prefix) ->
  lookup_env Σg kn = Some (InductiveDecl mib).
Proof.
  unfold recover_fixpoint_block. destruct defs as [|d defs]; [discriminate|].
  destruct (structural_view d) as [[[[tele ind] u'] args]|]; cbn [obind]; [|discriminate].
  destruct (lookup_env Σg ind.(inductive_mind)) as [[constant|found]|] eqn:lookup;
    try discriminate.
  destruct (nth_error found.(ind_bodies) 0) as [first|]; cbn [obind]; [|discriminate].
  destruct first.(ind_kelim); [|discriminate].
  destruct (read_prefix found first ind.(inductive_mind) d) as [[[i v] p]|];
    cbn [obind]; [|discriminate].
  now intros [= <- <- _ _].
Qed.

Lemma translate_def_layout Σ_target d d' :
  translate_def (translate_fixpoints encode_fix Σ_target) d = Some d' ->
  d.(rarg) = d'.(rarg) /\
  translate_fixpoints encode_fix Σ_target d.(dbody) = Some d'.(dbody).
Proof.
  unfold translate_def.
  destruct (translate_fixpoints encode_fix Σ_target d.(dtype)); [|discriminate].
  destruct (translate_fixpoints encode_fix Σ_target d.(dbody)); [|discriminate].
  now intros [= <-].
Qed.

Lemma translated_mfixpoint_recargs Σ_target defs defs' :
  translate_mfixpoint (translate_fixpoints encode_fix Σ_target) defs = Some defs' ->
  map rarg defs' = map rarg defs.
Proof.
  unfold translate_mfixpoint. intros translated. apply translate_list_as_All2 in translated.
  induction translated as [|source compiled defs defs' member _ ih]; [reflexivity|].
  cbn [map]. now rw -(proj1 (translate_def_layout _ _ _ member)) ih.
Qed.

Lemma translated_guarded_constructor_layout Σ_target Γ defs defs' kn mib mib' u prefix
    j source' component' ci p c brs' lifts' k ctor' br' :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ.1 defs ->
  @typed_fixpoint_block cf gc Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ_target) defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ_target) mib = Some mib' ->
  nth_error defs' j = Some source' ->
  nth_error mib'.(ind_bodies) j = Some component' ->
  decompose_entry (S source'.(rarg)) source'.(dbody) = Some (tCase ci p c brs', lifts') ->
  nth_error component'.(ind_ctors) k = Some ctor' ->
  nth_error brs' k = Some br' ->
  (ci.(ci_ind) = mkInd kn j) /\
  (#|br'.(bcontext)| = #|ctor'.(cstr_args)|) /\
  (#|ctor'.(cstr_indices)| = context_assumptions component'.(ind_indices)).
Proof.
  intros recovered shape block_typed members block selected member stripped ctor_at br_at.
  pose proof (related := translate_inductive_layout _ _ _ block).
  destruct related as [npars [_ components]].
  destruct (All2_nth_error_Some_r j component' components member)
    as [component [component_at [indices [_ constructors]]]].
  destruct (All2_nth_error_Some_r k ctor' constructors ctor_at)
    as [ctor [original_ctor_at [ctor_args ctor_indices]]].
  unfold translate_mfixpoint in members. apply translate_list_as_All2 in members.
  destruct (All2_nth_error_Some_r j source' members selected)
    as [source [source_at translates]].
  destruct (translate_def_layout _ _ _ translates) as [rarg body].
  rw -rarg in stripped.
  destruct (guarded_prefix_member_case _ _ _ _ _ _ _ _ _ recovered shape source_at component_at)
    as (sk_ci & sk_pred & sk_c & sk_branches & source_ind & skeleton).
  destruct (translate_decompose_entry_case_inv _ _ _ _ _ _ _ _ _ _ _ _ _
    skeleton body stripped) as (source_p & source_c & source_brs & source_lifts & <- & source_strip & _ & _ & branches & lifts_at).
  split; [exact source_ind|].
  unfold translate_branches in branches. apply translate_list_as_All2 in branches.
  destruct (All2_nth_error_Some_r k br' branches br_at)
    as [br [br_source translated_br]].
  have br_length : #|br.(bcontext)| = #|br'.(bcontext)|.
  { unfold translate_branch in translated_br.
    destruct (translate_context _ br.(bcontext)) as [ctx'|] eqn:ctx; [|discriminate].
    destruct (translate_fixpoints encode_fix Σ_target br.(bbody)); [|discriminate].
    injection translated_br as <-. exact (translate_list_length _ _ _ ctx). }
  pose proof (typing_bodies := @typed_fixpoint_block_bodies _ _ _ _ _ block_typed).
  pose proof (typing_body := nth_error_all source_at (All_def_body_of_c typing_bodies)).
  destruct typing_body as [derivation _].
  unfold on_def_body in derivation. cbn in derivation.
  destruct (typed_decompose_entry _ _ _ _ _ _ derivation source_strip)
    as [Δ [T case_typed]].
  have lookup := recovered_shape_block_lookup _ _ _ _ _ _ recovered.
  destruct (typed_case_constructor_layout _ _ _ _ _ _ _ _ _ _ _ _ _
    source_ind lookup component_at original_ctor_at br_source case_typed) as [context_size indices_size].
  now rw -br_length -ctor_args -ctor_indices -indices.
Qed.

(** The translated branch list stays aligned with the generated methods. *)
Lemma translated_guarded_branch_count Σ_target Γ defs defs' kn mib mib' u prefix
    j source' component' ci p c brs' lifts' :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ.1 defs ->
  @typed_fixpoint_block cf gc Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ_target) defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ_target) mib = Some mib' ->
  nth_error defs' j = Some source' ->
  nth_error mib'.(ind_bodies) j = Some component' ->
  decompose_entry (S source'.(rarg)) source'.(dbody) = Some (tCase ci p c brs', lifts') ->
  #|brs'| = #|component'.(ind_ctors)|.
Proof.
  intros recovered shape block_typed members block selected member stripped.
  destruct (translate_inductive_layout _ _ _ block) as [_ [_ components]].
  destruct (All2_nth_error_Some_r j component' components member)
    as [component [component_at [_ [_ constructors]]]].
  unfold translate_mfixpoint in members. apply translate_list_as_All2 in members.
  destruct (All2_nth_error_Some_r j source' members selected)
    as [source [source_at translates]].
  destruct (translate_def_layout _ _ _ translates) as [rarg body].
  rw -rarg in stripped.
  destruct (guarded_prefix_member_case _ _ _ _ _ _ _ _ _ recovered shape source_at component_at)
    as (sk_ci & sk_pred & sk_c & sk_branches & source_ind & skeleton).
  destruct (translate_decompose_entry_case_inv _ _ _ _ _ _ _ _ _ _ _ _ _
    skeleton body stripped) as (source_p & source_c & source_brs & source_lifts & <- & source_strip & _ & _ & branches & _).
  pose proof (typing_bodies := @typed_fixpoint_block_bodies _ _ _ _ _ block_typed).
  destruct (nth_error_all source_at (All_def_body_of_c typing_bodies)) as [derivation _].
  unfold on_def_body in derivation. cbn in derivation.
  destruct (typed_decompose_entry _ _ _ _ _ _ derivation source_strip)
    as [Δ [T case_typed]].
  destruct (inversion_tCase (wfΣ := wfΣ) case_typed)
    as (md & id & indices & ps & declared & ret & scrutinee & side & hbranches & result).
  destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [seen component_seen].
  cbn [declared_minductive_gen] in seen. rw source_ind in seen, component_seen.
  cbn [inductive_mind inductive_ind] in seen, component_seen.
  change (lookup_env Σ.1 kn = Some (InductiveDecl md)) in seen.
  have lookup := recovered_shape_block_lookup _ _ _ _ _ _ recovered.
  rw lookup in seen. injection seen as <-.
  rw component_at in component_seen. injection component_seen as <-.
  destruct hbranches as [branches_shape _].
  unfold translate_branches in branches.
  rw -(translate_list_length _ _ _ branches) -(All2_length constructors).
  symmetry. exact (Forall2_length branches_shape).
Qed.

Lemma typed_source_branch_of_translation Σ_target Γ defs defs' kn mib mib' u prefix
    j source' component' ci p c brs' lifts' k br' :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ.1 defs ->
  @typed_fixpoint_block cf gc Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ_target) defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ_target) mib = Some mib' ->
  nth_error defs' j = Some source' ->
  nth_error mib'.(ind_bodies) j = Some component' ->
  decompose_entry (S source'.(rarg)) source'.(dbody) = Some (tCase ci p c brs', lifts') ->
  nth_error brs' k = Some br' ->
  ∑ source component p0 c0 source_branches source_branch lifts context_of_branch branch_type,
    (nth_error defs j = Some source) ×
    (nth_error mib.(ind_bodies) j = Some component) ×
    (source.(rarg) = source'.(rarg)) ×
    (decompose_entry (S source.(rarg)) source.(dbody) = Some (tCase ci p0 c0 source_branches, lifts)) ×
    (translate_list (fun '(arity, target) =>
      option_map (fun arity' => (arity', target)) (translate_fixpoints encode_fix Σ_target arity)) lifts =
      Some lifts') ×
    (nth_error source_branches k = Some source_branch) ×
    (translate_branch (translate_fixpoints encode_fix Σ_target) source_branch = Some br') ×
    typing Σ context_of_branch source_branch.(bbody) branch_type.
Proof.
  intros recovered shape block_typed members block selected member stripped br_at.
  destruct (translate_inductive_layout _ _ _ block) as [_ [_ components]].
  destruct (All2_nth_error_Some_r j component' components member)
    as [component [component_at _]].
  unfold translate_mfixpoint in members. apply translate_list_as_All2 in members.
  destruct (All2_nth_error_Some_r j source' members selected)
    as [source [source_at translates]].
  destruct (translate_def_layout _ _ _ translates) as [rarg body].
  rw -rarg in stripped.
  destruct (guarded_prefix_member_case _ _ _ _ _ _ _ _ _ recovered shape source_at component_at)
    as (sk_ci & sk_pred & sk_c & sk_branches & source_ind & skeleton).
  destruct (translate_decompose_entry_case_inv _ _ _ _ _ _ _ _ _ _ _ _ _
    skeleton body stripped) as (source_p & source_c & source_brs & source_lifts & <- & source_strip & _ & _ & branches & lifts_at).
  unfold translate_branches in branches. apply translate_list_as_All2 in branches.
  destruct (All2_nth_error_Some_r k br' branches br_at)
    as [br [br_source translated_br]].
  pose proof (typing_bodies := @typed_fixpoint_block_bodies _ _ _ _ _ block_typed).
  pose proof (typing_body := nth_error_all source_at (All_def_body_of_c typing_bodies)).
  destruct typing_body as [derivation _].
  unfold on_def_body in derivation. cbn in derivation.
  destruct (typed_decompose_entry _ _ _ _ _ _ derivation source_strip)
    as [Δ [T case_typed]].
  destruct (inversion_tCase (wfΣ := wfΣ) case_typed)
    as (md & id & indices & ps & declared & ret & scrutinee & side & hbranches & result).
  destruct hbranches as [_ typed_branches].
  destruct (All2i_nth_error_r _ _ _ _ _ _ typed_branches br_source)
    as [ctor [_ [_ [_ [typed_body _]]]]].
  exists source, component, source_p, source_c, source_brs, br, source_lifts.
  do 2 eexists. repeat split; eassumption.
Qed.

End ConstructorLayout.

Local Abbreviation shape := (fun t => nl (annotation_skeleton t)).

Local Lemma shape_strip_up t : shape (strip_up t) = shape t.
Proof. induction t; cbn [strip_up annotation_skeleton]; auto. Qed.

Local Lemma shape_strip_lifts t : shape (strip_lifts t) = shape t.
Proof. induction t; cbn [strip_lifts annotation_skeleton]; auto. Qed.

Local Lemma shape_applied_ind t ind u args :
  view_appplied_tInd t = Some (ind, u, args) ->
  view_appplied_tInd (shape t) = Some (ind, u, map shape args).
Proof.
  induction t in args |- *; cbn [view_appplied_tInd]; try discriminate.
  - destruct (view_appplied_tInd t3) as [[[ind' u'] args']|] eqn:head;
      cbn [obind]; [|discriminate].
    intros found. injection found as <- <- <-.
    cbn [annotation_skeleton nl view_appplied_tInd].
    rw (IHt3 _ eq_refl) map_app. reflexivity.
  - intros found. injection found as <- <- <-.
    cbn [annotation_skeleton nl view_appplied_tInd]. now rw map_map.
Qed.

Local Lemma shape_strip_prods n t tele tail :
  strip_prods n t = Some (tele, tail) ->
  exists tele', strip_prods n (shape t) = Some (tele', shape tail).
Proof.
  induction n in t, tele, tail |- *; cbn [strip_prods].
  - intros found. injection found as <- <-. now exists [].
  - destruct (strip_up t) eqn:prod; cbn [obind]; try discriminate.
    cbn [obind].
    destruct (strip_prods n t0_2) as [[inner result]|] eqn:next; cbn [obind]; [|discriminate].
    intros found. injection found as <- <-.
    destruct (IHn _ _ _ next) as [inner' strip].
    rw -shape_strip_up prod. cbn [annotation_skeleton nl strip_up].
    rw strip. cbn [obind]. eexists. reflexivity.
Qed.

Local Lemma structural_view_shape d ind u args :
  structural_inductive_view d.(rarg) d.(dtype) = Some (ind, u, args) ->
  exists tele, structural_view (skeleton_def d) = Some (tele, ind, u, map shape args).
Proof.
  unfold structural_inductive_view.
  destruct (strip_prods d.(rarg) d.(dtype)) as [[ctx tail]|] eqn:strips; cbn [obind]; [|discriminate].
  destruct (strip_up tail) eqn:prod; try discriminate.
  intros view.
  destruct (shape_strip_prods _ _ _ _ strips) as [ctx' strips'].
  unfold structural_view, structural_type_view. cbn [skeleton_def map_def_su rarg dtype].
  rw strips'. cbn [obind].
  rw -shape_strip_up prod. cbn [annotation_skeleton nl].
  rw -shape_strip_lifts (shape_applied_ind _ _ _ _ view).
  now exists ctx'.
Qed.

Lemma guard_uniform_scope_at_structural_view Σ Γ d ds ind u args mib component :
  check_fix Σ Γ (d :: ds) ->
  structural_inductive_view d.(rarg) d.(dtype) = Some (ind, u, args) ->
  lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl mib) ->
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
  let nuniform := count_uniform_parameters ind.(inductive_mind) mib in
  let nvarying := mib.(ind_npars) - nuniform + context_assumptions component.(ind_indices) in
  nvarying <= d.(rarg) /\
  forallb (annotation_free_vars true (fun i => nvarying <=? i)) (firstn nuniform args) /\
  nuniform <= #|args| /\
  exists prefix,
    recover_fixpoint_block Σ.1 (map skeleton_def (d :: ds)) =
      Some (ind.(inductive_mind), mib, u, prefix) /\
    prefix.(prefix_nfixed) = d.(rarg) - nvarying.
Proof.
  intros accepted viewed looked component_at. cbn zeta.
  destruct (structural_view_shape _ _ _ _ viewed) as [ctx view_shape].
  unfold check_fix, check_annotated_block in accepted.
  have recovery :
    recover_fixpoint_block Σ.1 (map (map_def annotation_skeleton id) (d :: ds)) =
    recover_fixpoint_block Σ.1 (map skeleton_def (d :: ds)).
  { destruct d. reflexivity. }
  rw recovery in accepted.
  unfold recover_fixpoint_block in accepted. cbn [map] in accepted.
  rw view_shape looked in accepted. cbn [obind] in accepted.
  destruct (nth_error mib.(ind_bodies) 0) as [first|] eqn:first_at;
    cbn [obind] in accepted; [|discriminate].
  destruct first.(ind_kelim) as [permission|] eqn:permission_at;
    cbn [obind] in accepted; [|discriminate].
  unfold read_prefix in accepted.
  rw view_shape count_uniform_parameters_skeleton in accepted.
  cbn [obind rarg skeleton_def map_def_su] in accepted.
  set (nuniform := count_uniform_parameters ind.(inductive_mind) mib) in *.
  set (nvarying := mib.(ind_npars) - nuniform + context_assumptions first.(ind_indices)) in *.
  unfold read_prefix_data in accepted.
  fold nvarying in accepted.
  destruct (nvarying <=? d.(rarg)) eqn:fits; [|discriminate].
  destruct (#|map shape args| == mib.(ind_npars) + context_assumptions first.(ind_indices)) eqn:arity;
    [|discriminate].
  cbn [andb] in accepted.
  destruct ((skipn nuniform (map shape args) == map tRel (List.rev (seq 0 nvarying))) &&
    (map (lift0 nvarying) (map (rename (fun i => i - nvarying)) (firstn nuniform (map shape args))) ==
      firstn nuniform (map shape args))) eqn:params;
    cbn [andb obind] in accepted; [|discriminate].
  move/andP: accepted => [_ checked_members].
  have first_checks :
    check_fixpoint_prefix mib first (inductive_mind ind) u
      {| prefix_nfixed := d.(rarg) - nvarying;
         prefix_fixed := map (map_decl_anon prefix_term) (skipn nvarying ctx);
         prefix_uniform := map prefix_term (map (rename (fun i => i - nvarying)) (firstn nuniform (map shape args))) |}
      0 (skeleton_def d) /\
    check_uniform_arguments
      #|map prefix_term (map (rename (fun i => i - nvarying)) (firstn nuniform (map shape args)))|
      (d.(rarg) - nvarying) d.
  { destruct mib.(ind_bodies) as [|first' rest]; [discriminate first_at|].
    cbn [nth_error] in first_at. injection first_at as <-.
    cbn [mapi mapi_rec forallb2] in checked_members.
    move/andP: checked_members => [/andP [/andP [prefix_ok uniform_ok] _] _].
    split; [destruct d; exact prefix_ok|exact uniform_ok]. }
  destruct first_checks as [prefix_ok head_ok].
  have ind_index : ind.(inductive_ind) = 0.
  { unfold check_fixpoint_prefix, read_prefix in prefix_ok.
    rw view_shape count_uniform_parameters_skeleton in prefix_ok.
    cbn [obind rarg skeleton_def map_def_su] in prefix_ok.
    fold nuniform in prefix_ok.
    unfold read_prefix_data in prefix_ok. fold nvarying in prefix_ok.
    rw fits arity in prefix_ok. cbn [andb] in prefix_ok.
    rw params in prefix_ok. cbn [obind] in prefix_ok.
    move/andP: prefix_ok => [/andP [/andP [/andP [ind_eq _] _] _] _].
    change ((ind == mkInd ind.(inductive_mind) 0) = true) in ind_eq.
    apply eqb_eq in ind_eq. exact (f_equal inductive_ind ind_eq). }
  rw ind_index first_at in component_at. injection component_at as <-.
  split; [now apply Nat.leb_le|].
  have enough_args : nuniform <= #|args|.
  { apply eqb_eq in arity as argument_count. rw length_map in argument_count.
    unfold nuniform. pose proof (count_uniform_parameters_bound ind.(inductive_mind) mib). lia. }
  split; last split; [|exact enough_args|].
  2: { unfold recover_fixpoint_block. cbn [map].
       rw view_shape looked. cbn [obind]. rw first_at permission_at. cbn [obind].
       unfold read_prefix. rw view_shape count_uniform_parameters_skeleton. cbn [obind].
       fold nuniform. unfold read_prefix_data. fold nvarying.
       rw fits arity. cbn [andb]. rw params. cbn [obind].
       eexists. split; reflexivity. }
  unfold check_uniform_arguments, structural_arguments in head_ok.
  unfold structural_inductive_view in viewed.
  destruct (strip_prods d.(rarg) d.(dtype)) as [[tele ty]|]; cbn [obind] in viewed, head_ok; [|discriminate].
  destruct (strip_up ty); try discriminate.
  destruct (view_appplied_tInd (strip_lifts t1)) as [[[ind' u'] source_args]|]; cbn [obind] in viewed, head_ok;
    [|discriminate].
  injection viewed as <- <- <-.
  rw !length_map length_firstn length_map in head_ok.
  apply eqb_eq in arity. rw length_map in arity.
  have nbound : nuniform <= #|source_args|.
  { unfold nuniform. pose proof (count_uniform_parameters_bound ind'.(inductive_mind) mib). lia. }
  rw (Nat.min_l _ _ nbound) in head_ok.
  apply Nat.leb_le in fits.
  replace (d.(rarg) - (d.(rarg) - nvarying)) with nvarying in head_ok by lia.
  exact head_ok.
Qed.

Local Lemma translate_context_assumptions f ctx ctx' :
  translate_context f ctx = Some ctx' ->
  context_assumptions ctx' = context_assumptions ctx.
Proof.
  intro translated. apply translate_list_as_All2 in translated.
  induction translated as [|d d' ctx ctx' decl_at _ ih]; [reflexivity|].
  unfold translate_decl in decl_at.
  destruct (f d.(decl_type)); cbn [bind] in decl_at; [|discriminate].
  destruct d.(decl_body) as [value|] eqn:body_at.
  - cbn [translate_optional] in decl_at. destruct (f value);
    cbn [bind option_map] in decl_at; [|discriminate].
    injection decl_at as <-. cbn [context_assumptions decl_body]. now rw body_at ih.
  - cbn [translate_optional bind] in decl_at. injection decl_at as <-.
    cbn [context_assumptions decl_body]. now rw body_at ih.
Qed.

Local Lemma translated_inductive_metadata f mib mib' focus component' :
  translate_mutual_inductive_body f mib = Some mib' ->
  nth_error mib'.(ind_bodies) focus = Some component' ->
  exists component, nth_error mib.(ind_bodies) focus = Some component /\
    mib'.(ind_npars) = mib.(ind_npars) /\
    context_assumptions component'.(ind_indices) = context_assumptions component.(ind_indices).
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context f mib.(ind_params)); cbn [bind]; [|discriminate].
  destruct (translate_list (translate_one_inductive_body f) mib.(ind_bodies))
    as [bodies'|] eqn:bodies_at; cbn [bind]; [|discriminate].
  intros generated. injection generated as <-. cbn [ind_bodies ind_npars].
  intro found.
  apply translate_list_as_All2 in bodies_at.
  induction bodies_at as [|c c' bodies bodies' translated _ ih] in focus, found |- *.
  - now destruct focus.
  - destruct focus as [|focus]; [|now apply ih].
    cbn [nth_error] in found. injection found as <-.
    exists c. cbn [nth_error]. split; [reflexivity|]. split; [reflexivity|].
    unfold translate_one_inductive_body in translated.
    destruct (translate_context f c.(ind_indices)) as [indices'|] eqn:indices_at; cbn [bind] in translated; [|discriminate].
    destruct (f c.(ind_type)); cbn [bind] in translated; [|discriminate].
    destruct (translate_list (translate_constructor_body f) c.(ind_ctors)); cbn [bind] in translated; [|discriminate].
    destruct (translate_list (translate_projection_body f) c.(ind_projs)); cbn [bind] in translated; [|discriminate].
    injection translated as <-. cbn [ind_indices].
    now apply translate_context_assumptions in indices_at.
Qed.

Lemma guard_uniform_scope_translated Σ Σ' Γ source source_tail target ind u target_args target_mib target_component :
  translated_declarations (translate_fixpoints encode_fix) Σ Σ' ->
  check_fix Σ Γ (source :: source_tail) ->
  translate_def (translate_fixpoints encode_fix Σ') source = Some target ->
  structural_inductive_view target.(rarg) target.(dtype) = Some (ind, u, target_args) ->
  lookup_env Σ'.1 ind.(inductive_mind) = Some (InductiveDecl target_mib) ->
  nth_error target_mib.(ind_bodies) ind.(inductive_ind) = Some target_component ->
  let nuniform := count_uniform_parameters ind.(inductive_mind) target_mib in
  let nvarying := target_mib.(ind_npars) - nuniform + context_assumptions target_component.(ind_indices) in
  exists source_uniform,
    nvarying <= target.(rarg) /\
    forallb (annotation_free_vars true (fun i => nvarying <=? i)) source_uniform /\
    translate_list (translate_fixpoints encode_fix Σ') source_uniform =
      Some (firstn nuniform target_args) /\
    (exists source_args,
      structural_inductive_view source.(rarg) source.(dtype) = Some (ind, u, source_args) /\
      forall arg, In arg source_uniform -> In arg source_args) /\
    exists source_mib prefix,
      recover_fixpoint_block Σ.1 (map skeleton_def (source :: source_tail)) =
        Some (ind.(inductive_mind), source_mib, u, prefix) /\
      translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') source_mib = Some target_mib /\
      prefix.(prefix_nfixed) = target.(rarg) - nvarying /\
      nuniform <= #|target_args|.
Proof.
  intros env guarded translated viewed target_lookup target_component_at.
  cbn zeta.
  destruct (translate_def_inv _ _ _ translated) as [ty_at [_ [_ [_ rarg_eq]]]].
  rw -rarg_eq in viewed.
  destruct (translate_structural_inductive_view_inv Σ' _ _ _ _ _ _ ty_at viewed) as [source_args [source_viewed args_at]].
  destruct (structural_view_shape _ _ _ _ source_viewed) as [ctx source_skeleton].
  have lookup_exists :
    exists source_mib, lookup_env Σ.1 ind.(inductive_mind) = Some (InductiveDecl source_mib).
  { have shape_ok := guarded.
    change (check_annotated_block Σ.1 (source :: source_tail) = true) in shape_ok.
    unfold check_annotated_block, recover_fixpoint_block in shape_ok.
    have structural : structural_view (map_def annotation_skeleton id source) =
      structural_view (skeleton_def source) by destruct source.
    cbn [map] in shape_ok. rewrite structural in shape_ok.
    cbn [map] in shape_ok. rw source_skeleton in shape_ok. cbn [obind] in shape_ok.
    destruct (lookup_env Σ.1 ind.(inductive_mind)) as [[c|mib]|]; cbn [obind] in shape_ok;
      try discriminate. now exists mib. }
  destruct lookup_exists as [source_mib source_lookup].
  destruct (compilation_lookup _ _ _ env _ _ source_lookup) as [translated_mib [target_at translated_decl]].
  rw target_lookup in target_at. injection target_at as <-.
  cbn [translate_global_decl bind] in translated_decl.
  destruct (translate_mutual_inductive_body _ _) as [mib'|] eqn:mib_at; cbn [bind] in translated_decl; [|discriminate].
  injection translated_decl as <-.
  destruct (translated_inductive_metadata _ _ _ _ _ mib_at target_component_at)
    as [source_component [source_at [npars_eq indices_eq]]].
  pose proof (uniform_eq := translate_count_uniform_parameters Σ' ind.(inductive_mind) _ _ mib_at).
  rw npars_eq indices_eq -uniform_eq -rarg_eq.
  destruct (guard_uniform_scope_at_structural_view _ _ _ _ _ _ _ _ _
    guarded source_viewed source_lookup source_at) as [fits [scoped [enough [prefix [recovery fixed]]]]].
  exists (firstn (count_uniform_parameters ind.(inductive_mind) source_mib) source_args).
  split; [exact fits|]. split; [exact scoped|].
  split; [now apply translate_list_firstn|].
  split.
  { exists source_args. split; [exact source_viewed|].
    intros arg member. rw -(firstn_skipn (count_uniform_parameters ind.(inductive_mind) source_mib) source_args).
    apply in_or_app. now left. }
  exists source_mib, prefix. split; [exact recovery|].
  split; [exact mib_at|]. split; [exact fixed|].
  now rw -(translate_list_length _ _ _ args_at).
Qed.

Lemma structural_argument_size rarg t ind u args arg :
  structural_inductive_view rarg t = Some (ind, u, args) ->
  In arg args -> compilation_term_size arg < compilation_term_size t.
Proof.
  have view_size : forall dom i v xs a,
      PCUICFixPremGuard.view_appplied_tInd dom = Some (i, v, xs) ->
      In a xs -> compilation_term_size a < compilation_term_size dom.
  { intros dom. induction dom; cbn [PCUICFixPremGuard.view_appplied_tInd]; intros hd_ind hd_inst xs elem view member;
      try discriminate.
    - destruct (PCUICFixPremGuard.view_appplied_tInd dom3) as [[[j w] ys]|] eqn:head;
        cbn [obind] in view; [|discriminate].
      injection view as <- <- <-. apply in_app_or in member.
      destruct member as [inside|[<-|[]]]; cbn [compilation_term_size]; [|lia].
      specialize (IHdom3 _ _ _ _ eq_refl inside). lia.
    - injection view as <- <- <-. apply In_nth_error in member. destruct member as [j at_j].
      pose proof (nth_error_size compilation_term_size at_j). cbn [compilation_term_size]. lia. }
  have strip_lifts_size : forall dom, compilation_term_size (strip_lifts dom) <= compilation_term_size dom.
  { intro dom. induction dom; cbn [strip_lifts compilation_term_size]; lia. }
  have strip_up_size : forall ty, compilation_term_size (strip_up ty) <= compilation_term_size ty.
  { intro ty. induction ty; cbn [strip_up compilation_term_size]; lia. }
  have strip_prods_size : forall count ty ctx tail,
    strip_prods count ty = Some (ctx, tail) -> compilation_term_size tail <= compilation_term_size ty.
  { induction count; intros ty ctx tail read.
    - cbn [strip_prods] in read. now injection read as _ <-.
    - cbn [strip_prods] in read.
      pose proof (strip_up_size ty) as bound.
      destruct (strip_up ty); try discriminate.
      match type of read with context [strip_prods count ?cod] =>
        destruct (strip_prods count cod) as [[ctx' tail']|] eqn:rec;
          [pose proof (IHcount cod _ _ rec)|discriminate]
      end.
      cbn [obind] in read. injection read as _ <-. cbn [compilation_term_size] in bound. lia. }
  unfold structural_inductive_view.
  destruct (strip_prods rarg t) as [[ctx tail]|] eqn:read; cbn [obind]; [|discriminate].
  have tail_size := strip_prods_size _ _ _ _ read.
  have cutoff_size := strip_up_size tail.
  destruct (strip_up tail); try discriminate.
  intros view member.
  match type of view with context [strip_lifts ?dom] =>
    pose proof (strip_lifts_size dom); pose proof (view_size _ _ _ _ _ view member)
  end.
  cbn [compilation_term_size] in cutoff_size. lia.
Qed.

Section StructuralArgumentTyping.
Context {pc : PositivityCriterion} {pc_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : @GuardCheckerCorrect cf gc}
    {Σ : global_env_ext} (wfΣ : wf Σ).

Local Lemma typed_applied_inductive_arguments Γ t T ind u args :
  typing Σ Γ t T ->
  PCUICFixPremGuard.view_appplied_tInd t = Some (ind, u, args) ->
  All (fun a => ∑ A, typing Σ Γ a A) args.
Proof.
  induction t in T, args |- *; cbn [PCUICFixPremGuard.view_appplied_tInd];
    intros typed view; try discriminate.
  - destruct (PCUICFixPremGuard.view_appplied_tInd t3) as [[[i v] xs]|]; cbn [obind] in view;
      [|discriminate].
    injection view as <- <- <-.
    destruct (inversion_tApp typed) as [_ [_ [head arg]]].
    apply All_app_inv; [now eapply IHt3|]. constructor; [now exists t1|constructor].
  - injection view as <- <- <-.
    destruct (inversion_tInd typed) as [mib [component [_ [_ [_ inst]]]]].
    exact (ctx_inst_All inst).
Qed.

Local Lemma typed_strip_lift_arguments Γ t T ind u args :
  typing Σ Γ t T ->
  PCUICFixPremGuard.view_appplied_tInd (strip_lifts t) = Some (ind, u, args) ->
  All (fun a => ∑ A, typing Σ Γ a A) args.
Proof.
  induction t in T |- *; cbn [strip_lifts]; intros typed view;
    try solve [eapply typed_applied_inductive_arguments; eassumption].
  - destruct (inversion_tUp typed) as [inner _]. now eapply IHt.
  - destruct (inversion_tUpA typed) as (na & sA & sB & A & B & s & sT & sU & eq & inner & _).
    now eapply IHt2.
Qed.

Local Lemma typing_strip_up Γ t T :
  typing Σ Γ t T -> ∑ U, typing Σ Γ (strip_up t) U.
Proof.
  induction t in T |- *; intro typed; cbn [strip_up];
    try solve [now exists T].
  destruct (inversion_tUp typed) as [inner _]. now apply (IHt _ inner).
Qed.

Lemma typed_structural_arguments Γ t T rarg ind u args :
  typing Σ Γ t T ->
  structural_inductive_view rarg t = Some (ind, u, args) ->
  ∑ Δ, All (fun a => ∑ A, typing Σ Δ a A) args.
Proof.
  unfold structural_inductive_view.
  induction rarg in Γ, t, T |- *; intros typed view; cbn [strip_prods obind] in view.
  - destruct (typing_strip_up _ _ _ typed) as [U stripped].
    destruct (strip_up t); try discriminate.
    destruct (inversion_tProd stripped) as [[_ [sd [domain _]]] _].
    exists Γ. now eapply typed_strip_lift_arguments.
  - destruct (typing_strip_up _ _ _ typed) as [U stripped].
    destruct (strip_up t); try discriminate.
    destruct (inversion_tProd stripped) as [_ codomain].
    match type of view with context [strip_prods rarg ?cod] =>
      destruct (strip_prods rarg cod) as [[ctx tail]|] eqn:prefix
    end; cbn [obind] in view; [|discriminate].
    eapply IHrarg; [exact codomain|]. now rw prefix.
Qed.
End StructuralArgumentTyping.

End EncodingSourceLayout.

Module RecursiveCallScope.

Import PCUICFixPremGuard.

Import PCUICFixPremGuardLemmas.AnnotationScopes.

#[local] Instance annotation_vars_respects_scope mode :
  Morphisms.Proper (`≐1` ==> Logic.eq ==> Logic.eq) (annotation_free_vars mode).
Proof. intros P Q same t _ <-. now apply annotation_vars_ext. Qed.


Local Definition annotation_vars_annot P (arg : app_annot) : bool :=
  [&& annotation_free_vars true P arg.(aa_dom),
      annotation_free_vars true (shiftnP 1 P) arg.(aa_cod) &
      annotation_free_vars true P arg.(aa_arg)].

Local Lemma annotation_vars_mkApps P f args :
  annotation_free_vars true P (mkApps f args) =
  annotation_free_vars true P f && forallb (annotation_vars_annot P) args.
Proof.
  induction args in f |- * => /=.
  - now rw andb_true_r.
  - rw IHargs /= /annotation_vars_annot /=. ring.
Qed.

Local Lemma annotation_vars_ignore_free P t :
  annotation_free_vars true P t -> annotation_free_vars false P t.
Proof.
  induction t in P |- * using term_forall_list_ind;
    cbn [annotation_free_vars]; intros scoped; try reflexivity; try assumption;
    try solve [solve_all].
  all: unfold test_def in *; solve_all.
Qed.

Local Lemma annotation_vars_subst_binders P k values t :
  forallb (annotation_free_vars true P) values ->
  annotation_free_vars true (shiftnP (k + #|values|) P) t ->
  annotation_free_vars true (shiftnP k P) (subst values k t).
Proof.
  intros scoped_values scoped_term.
  rw subst_inst_aux.
  eapply annotation_vars_inst with (Q := shiftnP k (shiftnP #|values| P)).
  2: { erewrite annotation_vars_ext; [exact scoped_term|apply shiftnP_add]. }
  apply annotation_vars_up.
  intros mode index accepted.
  unfold subst_fn. destruct (nth_error values index) as [value|] eqn:at_value.
  - have scoped_value : annotation_free_vars true P value.
    { eapply (nth_error_all (P := fun x => is_true (annotation_free_vars true P x)) at_value); now apply forallb_All. }
    destruct mode; [exact scoped_value|now apply annotation_vars_ignore_free].
  - apply nth_error_None in at_value.
    destruct mode; [|reflexivity].
    cbn [annotation_free_vars]. unfold shiftnP in accepted.
    now rw (proj2 (Nat.ltb_ge _ _) at_value) /= in accepted.
Qed.

Local Lemma annotation_vars_subst0 P values t :
  forallb (annotation_free_vars true P) values ->
  annotation_free_vars true (shiftnP #|values| P) t ->
  annotation_free_vars true P (subst0 values t).
Proof.
  intros scoped_values scoped_term.
  have scoped := annotation_vars_subst_binders P 0 values t scoped_values scoped_term.
  now rw (annotation_vars_ext _ _ _ _ (shiftnP0 P)) in scoped.
Qed.

Lemma apply_hypothesis_arguments_scoped P ty f values args :
  annotation_free_vars true (shiftnP #|values| P) ty ->
  annotation_free_vars true P f ->
  forallb (annotation_free_vars true P) values ->
  forallb (annotation_vars_annot P) args ->
  annotation_free_vars true P (apply_hypothesis_arguments ty f values args).
Proof.
  induction ty in f, values, args |- *; cbn [apply_hypothesis_arguments];
    intros scoped_ty scoped_f scoped_values scoped_args;
    try now rw annotation_vars_mkApps scoped_f scoped_args.
  - now apply IHty.
  - destruct args as [|a args]; [exact scoped_f|].
    move/andP: scoped_args => [/and3P [dom cod arg] rest].
    move/andP: scoped_ty => [hty1 hty2].
    have cod_scope : annotation_free_vars true (shiftnP (S #|values|) P) ty2.
    { erewrite annotation_vars_ext; [eassumption|symmetry; apply shiftnP_add]. }
    apply IHty2.
    + exact cod_scope.
    + cbn [annotation_free_vars]. apply/and4P. split.
      * now apply annotation_vars_subst0.
      * exact (annotation_vars_subst_binders P 1 _ _ scoped_values cod_scope).
      * exact scoped_f.
      * exact arg.
    + change (is_true (annotation_free_vars true P a.(aa_arg) && forallb (annotation_free_vars true P) values)). now rw arg scoped_values.
    + exact rest.
  - move/and4P: scoped_ty => [hvalue htype hbody hann].
    apply IHty3.
    + erewrite annotation_vars_ext; [eassumption|symmetry; apply shiftnP_add].
    + exact scoped_f.
    + change (is_true (annotation_free_vars true P (subst values 0 ty1) && forallb (annotation_free_vars true P) values)).
      now rw (annotation_vars_subst0 P _ _ scoped_values hvalue) scoped_values.
    + exact scoped_args.
Qed.

Lemma decompose_app_scoped P t head args :
  decompose_app t = (head, args) ->
  annotation_free_vars true P t ->
  annotation_free_vars true P head && forallb (annotation_vars_annot P) args.
Proof.
  intros view scoped.
  pose proof (decompose_app_inv view) as rebuilt.
  now rw -annotation_vars_mkApps -rebuilt.
Qed.

Lemma apply_hypothesis_scoped P rarg ctx depth spine result :
  forallb (annotation_vars_annot P) spine ->
  (forall arg decl,
    P arg ->
    nth_error ctx (arg - depth - 1) = Some decl ->
    P (arg - 1) && annotation_free_vars true P (lift0 (depth + S (arg - depth - 1)) decl.(decl_type))) ->
  apply_hypothesis rarg ctx depth spine = Some result ->
  annotation_free_vars true P result.
Proof.
  intros scoped_spine scoped_ih hresult.
  unfold apply_hypothesis in hresult.
  destruct (nth_error spine rarg) as [a|] eqn:a_at; cbn [bind] in hresult; [|discriminate].
  destruct (decompose_app a.(aa_arg)) as [head args] eqn:head_at.
  destruct head; try discriminate.
  destruct (nth_error ctx (n - depth - 1)) as [decl|] eqn:decl_at;
    cbn [bind] in hresult; [|discriminate].
  inversion hresult; subst result.
  have scoped_a : annotation_vars_annot P a.
  { eapply (nth_error_all (P := fun a => is_true (annotation_vars_annot P a)) a_at); now apply forallb_All. }
  move/and3P: scoped_a => [_ _ scoped_arg].
  move/andP: (decompose_app_scoped _ _ _ _ head_at scoped_arg) => [hn hargs].
  move/andP: (scoped_ih _ _ hn decl_at) => [hind hty].
  rw annotation_vars_mkApps. apply/andP. split.
  - apply apply_hypothesis_arguments_scoped.
    + change (annotation_free_vars true (shiftnP 0 P) (lift0 (depth + S (n - depth - 1)) (decl_type decl))).
      erewrite annotation_vars_ext; [exact hty|].
      intros i. unfold shiftnP. now rw Nat.sub_0_r.
    + exact hind.
    + reflexivity.
    + exact hargs.
  - apply forallb_skipn. exact scoped_spine.
Qed.

Lemma apply_hypothesis_avoids_block rarg ctx depth spine count result :
  let outside := fun i => (i <? depth + #|ctx|) || (depth + #|ctx| + count <=? i) in
  forallb (annotation_vars_annot outside) spine ->
  apply_hypothesis rarg (PCUICEnvironment.lift_context count 0 ctx) depth spine = Some result ->
  annotation_free_vars true outside result.
Proof.
  cbn zeta. intros scoped_spine applied.
  eapply apply_hypothesis_scoped; [exact scoped_spine| |exact applied].
  intros arg decl outside found.
  rw nth_error_lift_context in found.
  destruct (nth_error ctx (arg - depth - 1)) as [original|] eqn:original_at;
    cbn [option_map] in found; [|discriminate].
  inversion found; subst decl; clear found.
  have hindex := nth_error_Some_length original_at.
  apply/andP. split.
  - apply/orP. left. apply Nat.ltb_lt. lia.
  - cbn [decl_type map_decl].
    rw (permute_lift _ count _ (depth + S (arg - depth - 1)) 0); [lia|].
    replace (#|ctx| - S (arg - depth - 1) + (depth + S (arg - depth - 1))) with
      (depth + #|ctx|) by lia.
    rw !lift_rename !annotation_vars_rename.
    erewrite annotation_vars_ext with (q := xpredT).
    + apply annotation_vars_all.
    + intro i. unfold Basics.compose, lift_renaming.
      repeat nat_compare_specs => //.
Qed.

Lemma apply_hypothesis_at rarg ctx count depth spine recursive position args :
  nth_error spine rarg = Some recursive ->
  decompose_app recursive.(aa_arg) = (tRel (depth + position), args) ->
  position < #|ctx| ->
  exists result,
    apply_hypothesis rarg (PCUICEnvironment.lift_context count 0 ctx) depth spine = Some result.
Proof.
  intros arg_at head_at pos.
  unfold apply_hypothesis.
  rw arg_at. cbn [bind]. rw head_at nth_error_lift_context.
  replace (depth + position - depth - 1) with (position - 1) by lia.
  destruct (nth_error ctx (position - 1)) eqn:decl_at.
  - now eexists.
  - apply nth_error_None in decl_at. lia.
Qed.

Fixpoint list_scope {A : Type} (P : A -> Type) (xs : list A) : Type :=
  match xs with [] => unit | x :: xs => P x × list_scope P xs end.

Definition outside_recursive_block count cutoff : nat -> bool :=
  fun i => (i <? cutoff) || (cutoff + count <=? i).

(** The branch contains sufficiently applied recursive calls whose structural
    arguments still designate constructor fields after processing the spine.
    Each universe lift starts a fresh application spine. *)
Fixpoint recursive_calls_exposed (ctx : context) (count : nat)
    (rargs : list (nat * nat)) (depth : nat)
    (t : term) (spine : list app_annot) {struct t} : Type :=
  let check := recursive_calls_exposed ctx count rargs depth in
  let check_under k := recursive_calls_exposed ctx count
    (lift_rargs k rargs) (k + depth) in
  let replace := substitute_reccall rargs
    (PCUICEnvironment.lift_context count 0 ctx) depth in
  let replace_under k := substitute_reccall (lift_rargs k rargs)
    (PCUICEnvironment.lift_context count 0 ctx) (k + depth) in
  match t with
  | tRel index =>
    if outside_recursive_block count (depth + #|ctx|) index then True else
      exists rarg recursive position args,
        lookup_recarg index rargs = Some rarg /\
        nth_error spine rarg = Some recursive /\
        decompose_app recursive.(aa_arg) = (tRel (depth + position), args) /\
        position < #|ctx|
  | tApp na sA sB A B f arg =>
    check A [] × check_under 1 B [] × check arg [] ×
    check f (mk_app_annot na sA sB (replace A []) (replace_under 1 B []) (replace arg []) :: spine)
  | tUp _ _ A => check A []
  | tUpA arity _ f => check arity [] × check f []
  | tProd _ _ _ A B => check A [] × check_under 1 B []
  | tLambda _ _ _ A B b => check A [] × check_under 1 B [] × check_under 1 b []
  | tLetIn _ _ v A b B => check v [] × check A [] × check_under 1 b [] × check_under 1 B []
  | tCase _ p discr brs =>
    list_scope (fun t => check t []) p.(pparams) ×
    list_scope (fun t => check t []) p.(pindices) ×
    check_under #|p.(pcontext)| p.(preturn) [] × check discr [] ×
    list_scope (fun br =>
      match br with {| bcontext := brctx; bbody := body |} =>
        check_under #|brctx| body []
      end) brs
  | tProj _ _ pars _ discr => list_scope (fun t => check t []) pars × check discr []
  | tInd _ _ args | tConstruct _ _ _ args | tEvar _ args =>
      list_scope (fun t => check t []) args
  | tFix defs _ | tCoFix defs _ =>
      list_scope (fun d =>
        match d with {| dtype := ty; dbody := body |} =>
          check ty [] × check_under #|defs| body []
        end) defs
  | tPrim p =>
    match p.π2 return Type with
    | primArrayModel a =>
      match a with
      | {| array_type := ty; array_default := default; array_value := entries |} =>
        check ty [] × check default [] ×
        list_scope (fun t => check t []) entries
      end
    | _ => unit
    end
  | tStr _ _ e => check e []
  | tNat _ _ | tVar _ | tSort _ | tConst _ _ => True
  end.

Lemma list_scope_All {A} (P : A -> Type) (xs : list A) : list_scope P xs -> All P xs.
Proof.
  induction xs as [|x xs ih]; cbn [list_scope]; intros scope; [constructor|].
  destruct scope as [head tail]. constructor; [exact head|now apply ih].
Qed.

Lemma forallb_map_of_scope {A B} (P : A -> Type) (Q : B -> bool) (f : A -> B) l :
  All (fun t => P t -> is_true (Q (f t))) l ->
  list_scope P l ->
  forallb Q (map f l).
Proof.
  induction 1 as [|x xs hx hxs ih]; cbn [map forallb list_scope]; intros scope;
    [reflexivity|].
  destruct scope as [head tail]. now rw (hx head) (ih tail).
Qed.

Lemma outside_recursive_block_under count depth extra :
  shiftnP extra (outside_recursive_block count depth) ≐1
  outside_recursive_block count (extra + depth).
Proof.
  intro index. unfold shiftnP, outside_recursive_block.
  repeat nat_compare_specs => //.
Qed.

Lemma substitute_reccall_avoids_block ctx count rargs depth t spine :
  forallb (annotation_vars_annot (outside_recursive_block count (depth + #|ctx|))) spine ->
  recursive_calls_exposed ctx count rargs depth t spine ->
  annotation_free_vars true (outside_recursive_block count (depth + #|ctx|))
    (substitute_reccall rargs (PCUICEnvironment.lift_context count 0 ctx) depth t spine).
Proof.
  induction t in rargs, depth, spine |- * using term_forall_list_ind;
    intros scoped_spine exposed;
    cbn [recursive_calls_exposed substitute_reccall] in *.
  { destruct (outside_recursive_block count (depth + #|ctx|) n) eqn:outside.
    - destruct (lookup_recarg n rargs) as [rarg|]; cbn [bind].
      + destruct (apply_hypothesis rarg _ depth spine) eqn:replaced;
          [eapply apply_hypothesis_avoids_block; eassumption|].
        now rw annotation_vars_mkApps /= outside scoped_spine.
      + now rw annotation_vars_mkApps /= outside scoped_spine.
    - destruct exposed as [rarg [recursive [position [args [found [nth [head bound]]]]]]].
      rw found. cbn [bind].
      destruct (apply_hypothesis_at rarg ctx count depth spine recursive position args nth head bound)
        as [body replaced].
      rw replaced. eapply apply_hypothesis_avoids_block; eassumption. }
  all: try solve [rw annotation_vars_mkApps /= scoped_spine; reflexivity].
  all: try rw annotation_vars_mkApps scoped_spine andb_true_r.
  all: try (cbn [annotation_free_vars]; repeat rw outside_recursive_block_under).
  all: repeat match goal with
    | |- context [?extra + (?dep + #|?context|)] =>
      replace (extra + (dep + #|context|)) with (extra + dep + #|context|) by lia
    end.
  all: try solve [apply IHt; [reflexivity|exact exposed]].
  all: try solve [
    destruct exposed as [? ?]; apply/andP; split;
      solve [eapply IHt1; [reflexivity|eassumption] | eapply IHt2; [reflexivity|eassumption]]
  ].
  all: try solve [
    destruct exposed as [? [? ?]]; apply/and3P; split;
      solve [eapply IHt1; [reflexivity|eassumption] | eapply IHt2; [reflexivity|eassumption]
            | eapply IHt3; [reflexivity|eassumption]]
  ].
  all: try solve [
    destruct exposed as [? [? [? ?]]]; apply/and4P; split;
      solve [eapply IHt1; [reflexivity|eassumption] | eapply IHt2; [reflexivity|eassumption]
            | eapply IHt3; [reflexivity|eassumption] | eapply IHt4; [reflexivity|eassumption]]
  ].
  all: try solve [
    eapply forallb_map_of_scope; [eapply All_impl; [exact X|]|exact exposed];
    intros node ih cert; exact (ih _ _ [] eq_refl cert)
  ].
  { destruct exposed as [hA [hB [harg hf]]].
    apply IHt3; [|exact hf].
    cbn [forallb annotation_vars_annot aa_dom aa_cod aa_arg].
    apply/andP; split; [|exact scoped_spine].
    unfold annotation_vars_annot. cbn [aa_dom aa_cod aa_arg].
    rw outside_recursive_block_under.
    replace (1 + (depth + #|ctx|)) with (1 + depth + #|ctx|) by lia.
    apply/and3P. split.
    - exact (IHt1 _ _ [] eq_refl hA).
    - exact (IHt2 _ _ [] eq_refl hB).
    - exact (IHt4 _ _ [] eq_refl harg). }
  { destruct X as [pars [indices [_ ret]]].
    destruct exposed as [hpars [hindices [hret [hdiscr hbranches]]]].
    cbn [pparams pindices pcontext preturn].
    apply/and4P. split.
    - apply/andP. split.
      + eapply forallb_map_of_scope; [eapply All_impl; [exact pars|]|exact hpars].
        intros node ih cert. exact (ih _ _ [] eq_refl cert).
      + eapply forallb_map_of_scope; [eapply All_impl; [exact indices|]|exact hindices].
        intros node ih cert. exact (ih _ _ [] eq_refl cert).
    - replace (#|pcontext p| + (depth + #|ctx|)) with (#|pcontext p| + depth + #|ctx|) by lia.
      exact (ret _ _ [] eq_refl hret).
    - exact (IHt _ _ [] eq_refl hdiscr).
    - eapply forallb_map_of_scope; [eapply All_impl; [exact X0|]|exact hbranches].
      intros [brctx body] [_ ih] hbody.
      cbn [bcontext bbody].
      rw outside_recursive_block_under.
      replace (#|brctx| + (depth + #|ctx|)) with (#|brctx| + depth + #|ctx|) by lia.
      exact (ih _ _ [] eq_refl hbody). }
  { destruct exposed as [hpars hdiscr]. apply/andP. split.
    - eapply forallb_map_of_scope; [eapply All_impl; [exact X|]|exact hpars].
      intros node ih cert. exact (ih _ _ [] eq_refl cert).
    - exact (IHt _ _ [] eq_refl hdiscr). }
  1-2: rw length_map;
    eapply forallb_map_of_scope; [eapply All_impl; [exact X|]|exact exposed];
    intros [name ty sort body rarg] [ihty ihbody] [hty hbody];
    cbn [test_def map_def map_def_su dtype dbody]; apply/andP; split;
    [exact (ihty _ _ [] eq_refl hty) |
     rw outside_recursive_block_under;
     replace (#|m| + (depth + #|ctx|)) with (#|m| + depth + #|ctx|) by lia;
     exact (ihbody _ _ [] eq_refl hbody)].
  { destruct p as [tag model]; destruct model; try reflexivity.
    destruct a; cbn in X, exposed.
    destruct X as [ihty [ihdefault ihentries]].
    destruct exposed as [hty [hdefault hentries]].
    cbn [PCUICPrimitive.mapu_prim PCUICPrimitive.mapu_array_model PCUICPrimitive.test_prim].
    apply/andP. split; [|exact (ihty _ _ [] eq_refl hty)].
    apply/andP. split; [|exact (ihdefault _ _ [] eq_refl hdefault)].
    eapply forallb_map_of_scope; [eapply All_impl; [exact ihentries|]|exact hentries].
    intros node ih cert. exact (ih _ _ [] eq_refl cert). }
Qed.

Lemma list_scope_of_All {A} (P : A -> Type) (xs : list A) : All P xs -> list_scope P xs.
Proof.
  induction 1; cbn [list_scope]; [exact tt|auto].
Qed.

Lemma recursive_calls_exposed_of_scoped ctx count rargs depth t spine :
  annotation_free_vars true (outside_recursive_block count (depth + #|ctx|)) t ->
  recursive_calls_exposed ctx count rargs depth t spine.
Proof.
  induction t in rargs, depth, spine |- * using term_forall_list_ind;
    cbn [annotation_free_vars recursive_calls_exposed] in *; intros scoped.
  { now rw scoped. }
  all: try solve [exact I | now apply IHt].
  all: try solve [
    apply list_scope_of_All;
    eapply All_impl; [eapply All_prod; [exact X|now apply forallb_All]|];
    intros node [ih cert]; now apply ih
  ].
  { move/andP: scoped => [hA hB]. split; [now apply IHt1|].
    rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) 1)) in hB. now apply IHt2. }
  { move/and3P: scoped => [hA hB hb].
    rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) 1)) in hB.
    rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) 1)) in hb.
    split; [now apply IHt1|]. split; [exact (IHt2 (lift_rargs 1 rargs) (1 + depth) [] hB)|exact (IHt3 (lift_rargs 1 rargs) (1 + depth) [] hb)]. }
  { move/and4P: scoped => [hv hA hb hB].
    rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) 1)) in hb.
    rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) 1)) in hB.
    split; [now apply IHt1|]. split; [now apply IHt2|].
    split; [now apply IHt3|now apply IHt4]. }
  { move/and4P: scoped => [hA hB hf harg].
    rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) 1)) in hB.
    split; [now apply IHt1|]. split; [now apply IHt2|].
    split; [now apply IHt4|now apply IHt3]. }
  { destruct X as [pars [indices [_ ret]]].
    move/and4P: scoped => [/andP [hspars hsindices] hsret hsdiscr hsbranches].
    repeat split.
    - apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact pars|now apply forallb_All]|].
      intros node [ih cert]. now apply ih.
    - apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact indices|now apply forallb_All]|].
      intros node [ih cert]. now apply ih.
    - rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) #|pcontext p|)) in hsret.
      replace (#|pcontext p| + (depth + #|ctx|)) with (#|pcontext p| + depth + #|ctx|) in hsret by lia.
      now apply ret.
    - now apply IHt.
    - apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact X0|now apply forallb_All]|].
      intros [brctx body] [[_ ih] test].
      rename test into hbody.
      rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) #|brctx|)) in hbody.
      replace (#|brctx| + (depth + #|ctx|)) with (#|brctx| + depth + #|ctx|) in hbody by lia.
      now apply ih. }
  { move/andP: scoped => [hspars hdiscr]. split; [|now apply IHt].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|now apply forallb_All]|].
    intros node [ih cert]. now apply ih. }
  1-2: apply list_scope_of_All;
    eapply All_impl; [eapply All_prod; [exact X|now apply forallb_All]|];
    intros [name ty sort body rarg] [[ihty ihbody] test];
    move/andP: test => [hty hbody];
    rw (annotation_vars_ext true _ _ _ (outside_recursive_block_under count (depth + #|ctx|) #|m|)) in hbody;
    replace (#|m| + (depth + #|ctx|)) with (#|m| + depth + #|ctx|) in hbody by lia;
    split; [now apply ihty|now apply ihbody].
  { destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, scoped |- *.
    destruct X as [ihty [ihdefault ihentries]].
    move/andP: scoped => [/andP [hsentries hsdefault] hsty].
    split; [now apply ihty|]. split; [now apply ihdefault|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact ihentries|now apply forallb_All]|].
    intros node ihcert. destruct ihcert as [ih cert]. now apply ih. }
  { move/andP: scoped => [hT hf].
    split; [now apply IHt1|now apply IHt2]. }
Qed.

Definition method_recursive_arguments (rargs : list nat) depth :=
  mapi (fun i rarg => (depth + (#|rargs| - S i), rarg)) rargs.

Import EncodingSourceLayout.

Local Lemma decompose_entry_annotated_tags Σ nfix defs fixed class expected Δ
    count t ci p scrutinee branches lifts :
  check_annotated_definition nfix defs fixed class Σ expected Δ count t ->
  decompose_entry count t = Some (tCase ci p scrutinee branches, lifts) ->
  ∑ tags, (#|tags| = count) ×
    (forall i d, nth_error tags i <> Some (d, StrictSubterm)) ×
    check_entry_case nfix defs fixed class Σ expected (tags ++ Δ)
      (tCase ci p scrutinee branches).
Proof.
  induction t in Δ, count, lifts |- *; intros checked read;
    cbn [check_annotated_definition decompose_entry] in *; try discriminate checked.
  - destruct count; [|discriminate read].
    destruct (decompose_entry 0 t) as [[entry pending]|] eqn:next;
      cbn [obind] in read; [|discriminate].
    injection read as entry_eq lifts_eq. subst entry. now eapply IHt.
  - destruct count as [|count]; [discriminate checked|].
    move/andP: checked => [_ checked].
    set (tag := (vass na sA t1, match count with 0 => LargeSubterm | S _ => NotSubterm end)).
    destruct (IHt3 (Δ ,, tag) _ _ checked read) as (tags & size & strict & accepted).
    exists (tags ++ [tag]). split.
    + rewrite length_app size. cbn. lia.
    + split.
      * intros i d. destruct (Nat.lt_ge_cases i #|tags|) as [before|after].
        -- rewrite (nth_error_app1 _ _ before). apply strict.
        -- rewrite (nth_error_app2 _ _ after). unfold tag.
           destruct (i - #|tags|) as [|[|j]], count; discriminate.
      * now rewrite -app_assoc.
  - destruct count; [|discriminate checked].
    injection read as ci_eq p_eq scrutinee_eq branches_eq lifts_eq. subst.
    exists []. repeat split; [intros [|i] d; discriminate|exact checked].
  - destruct (strip_prods count t1) as [[ctx residual]|]; cbn [obind] in read; [|discriminate].
    destruct (decompose_entry count t2) as [[entry pending]|] eqn:next;
      cbn [obind] in read; [|discriminate].
    injection read as entry_eq lifts_eq. subst entry.
    move/andP: checked => [_ checked]. now eapply IHt2.
Qed.

(** The strict tags at the entry match belong to constructor fields. *)
Local Lemma tag_selected_context_strict_selected selection ctx index decl :
  nth_error (tag_selected_context selection StrictSubterm ctx) index = Some (decl, StrictSubterm) ->
  nth_error selection index = Some true.
Proof.
  induction ctx as [|d ctx ih] in selection, index |- *.
  - now destruct index.
  - destruct selection as [|selected selection]; destruct index; cbn [tag_selected_context nth_error hd tl].
    + discriminate.
    + intro at_index. specialize (ih [] index at_index). now destruct index.
    + now destruct selected.
    + exact (ih selection index).
Qed.

Local Lemma tag_branch_context_strict_selected Σ ci branch ctx index decl :
  nth_error (tag_branch_context Σ ci branch StrictSubterm ctx) index = Some (decl, StrictSubterm) ->
  nth_error (recursive_branch_selection Σ ci branch) index = Some true.
Proof.
  unfold tag_branch_context.
  destruct (#|recursive_branch_selection Σ ci branch| == #|ctx|).
  - apply tag_selected_context_strict_selected.
  - intro strict.
    pose proof (selected := tag_selected_context_strict_selected _ _ _ _ strict).
    now destruct index.
Qed.


Lemma guarded_source_branch_context Σ defs kn mib u prefix i source component
    ci p c brs lifts k br :
  recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn,mib,u,prefix) ->
  check_annotated_block Σ defs ->
  nth_error defs i = Some source ->
  nth_error mib.(ind_bodies) i = Some component ->
  decompose_entry (S source.(rarg)) source.(dbody) = Some (tCase ci p c brs, lifts) ->
  nth_error brs k = Some br ->
  ∑ tags class,
    (#|tags| = (#|br.(bcontext)| + S source.(rarg))%nat) ×
    (forall j decl, nth_error tags j = Some (decl, StrictSubterm) ->
      nth_error (recursive_branch_selection Σ ci k) j = Some true) ×
    check_annotated_body #|defs| defs prefix.(prefix_nfixed) class tags br.(bbody) [].
Proof.
  intros recovered checked source_at comp_at entry_at branch_at.
  destruct (checked_annotated_block_member _ _ _ _ _ _ _ _ _
    recovered checked source_at comp_at) as [_ [_ [class body]]].
  destruct (decompose_entry_annotated_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _
    body entry_at) as (prefix_tags & prefix_length & no_strict & entry).
  rewrite app_nil_r in entry.
  unfold check_entry_case in entry. destruct c; try discriminate. destruct n; try discriminate.
  move/andP: entry => [_ branches].
  set (field_tags := tag_branch_context Σ ci k StrictSubterm br.(bcontext)).
  have fields_length : #|field_tags| = #|br.(bcontext)|
    by apply PCUICFixPremGuardLemmas.Descent.tag_branch_context_length.
  have chosen : nth_error
      (mapi (check_branch (fun tags body => check_annotated_body #|defs| defs
        prefix.(prefix_nfixed) class tags body []) Σ prefix_tags ci StrictSubterm) brs) k =
      Some (check_annotated_body #|defs| defs prefix.(prefix_nfixed) class
        (field_tags ++ prefix_tags) br.(bbody) []).
  { now rewrite nth_error_mapi branch_at. }
  exists (field_tags ++ prefix_tags), class. split.
  - now rewrite length_app fields_length prefix_length.
  - split.
    + intros index decl tagged.
      destruct (Nat.lt_ge_cases index #|br.(bcontext)|) as [field|past_fields].
      { have before : index < #|field_tags| by lia.
        rw (nth_error_app1 field_tags _ before) in tagged.
        exact (tag_branch_context_strict_selected _ _ _ _ _ _ tagged). }
      have after : #|field_tags| <= index by now rewrite fields_length.
      exfalso. eapply no_strict.
      now rewrite (nth_error_app2 field_tags prefix_tags after) in tagged.
    + exact (proj1 (forallb_forall _ _) branches _ (nth_error_In _ _ chosen)).
Qed.



(** A method body retains the mutual block and relocates its original strict
    constructor fields. Other substitutions leave the mutual block unused. *)
Record recursive_binder_relocation (count old_depth new_depth : nat)
    (σ : nat -> term) : Prop := {
  relocate_recursion : forall i, old_depth <= i < old_depth + count ->
    σ i = tRel (new_depth + (i - old_depth));
  no_extra_recursion : forall i, outside_recursive_block count old_depth i ->
    annotation_free_vars true (outside_recursive_block count new_depth) (σ i)
}.

Record constructor_field_relocation (Δ : subterm_context) (ctx : context)
    (depth : nat) (σ : nat -> term) : Prop := {
  relocate_field : forall i decl, nth_error Δ i = Some (decl, StrictSubterm) ->
    exists j, σ i = tRel j /\ depth <= j < depth + #|ctx|
}.

Local Abbreviation method_args defs ctx depth :=
  (method_recursive_arguments (map rarg defs) (depth + List.length ctx)).

Local Abbreviation certificate defs ctx depth :=
  (recursive_calls_exposed ctx #|defs| (method_args defs ctx depth) depth).

Lemma relocated_annotation_scoped count old_depth new_depth σ t :
  recursive_binder_relocation count old_depth new_depth σ ->
  annotation_free_vars true (outside_recursive_block count old_depth) t ->
  annotation_free_vars true (outside_recursive_block count new_depth) (inst σ t).
Proof.
  intros moved scope. apply (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_inst _ (outside_recursive_block count old_depth));
    [|exact scope].
  intros [|] i allowed.
  - exact (no_extra_recursion _ _ _ _ moved _ allowed).
  - destruct (outside_recursive_block count old_depth i) eqn:outside.
    + eapply annotation_vars_ignore_free.
      exact (no_extra_recursion _ _ _ _ moved _ outside).
    + unfold outside_recursive_block in outside.
      apply orb_false_iff in outside as [lower upper].
      apply Nat.ltb_ge in lower. apply Nat.leb_gt in upper.
      now rw (relocate_recursion _ _ _ _ moved i (conj lower upper)).
Qed.

Lemma relocated_annotation_certificate (defs : mfixpoint) (Δ : subterm_context) (ctx : context) depth σ t :
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  annotation_free_vars true (outside_recursive_block #|defs| #|Δ|) t ->
  certificate defs ctx depth (inst σ t) [].
Proof.
  intros moved scoped. apply recursive_calls_exposed_of_scoped.
  now eapply relocated_annotation_scoped.
Qed.

(** Additional trailing arguments do not invalidate an exposed recursive call. *)
Lemma recursive_calls_exposed_append ctx count rargs depth t spine extra :
  recursive_calls_exposed ctx count rargs depth t spine ->
  recursive_calls_exposed ctx count rargs depth t (spine ++ extra).
Proof.
  induction t in spine, extra |- *; cbn [recursive_calls_exposed]; try easy.
  - destruct (outside_recursive_block _ _ _); [exact (fun _ => I)|].
    intros (rarg & field & position & args & recursive & argument & head & bound).
    exists rarg, field, position, args. repeat split; try assumption.
    now rw (nth_error_app1 _ _ (nth_error_Some_length argument)).
  - intros [dom [cod [arg fn]]]. split; [exact dom|].
    split; [exact cod|]. split; [exact arg|].
    exact (IHt3 (_ :: spine) extra fn).
Qed.

Lemma recursive_calls_exposed_app ctx count rargs depth na sA sB A B f arg :
  recursive_calls_exposed ctx count rargs depth A [] ->
  recursive_calls_exposed ctx count (lift_rargs 1 rargs) (1 + depth) B [] ->
  recursive_calls_exposed ctx count rargs depth f [] ->
  recursive_calls_exposed ctx count rargs depth arg [] ->
  recursive_calls_exposed ctx count rargs depth (tApp na sA sB A B f arg) [].
Proof.
  intros hA hB hf harg. cbn [recursive_calls_exposed].
  split; [exact hA|]. split; [exact hB|]. split; [exact harg|].
  change [_] with ([] ++ [mk_app_annot na sA sB
    (substitute_reccall rargs (lift_context count 0 ctx) depth A [])
    (substitute_reccall (lift_rargs 1 rargs) (lift_context count 0 ctx) (1 + depth) B [])
    (substitute_reccall rargs (lift_context count 0 ctx) depth arg [])]).
  now apply recursive_calls_exposed_append.
Qed.

(* Earlier work on preserving outer recursive calls across nested fixpoint compilation.
   This proof still uses the former treatment of universe lifts.

Lemma lookup_recarg_absent i rargs :
  (forall j rarg, In (j, rarg) rargs -> j <> i) ->
  lookup_recarg i rargs = None.
Proof.
  induction rargs as [|[found rarg] rargs ih]; cbn [lookup_recarg]; intros absent.
  - reflexivity.
  - destruct (i == found) eqn:test.
    + apply eqb_eq in test. subst found.
      exfalso. apply (absent i rarg); [left|]; reflexivity.
    + apply ih. intros j key hk. apply (absent j key). now right.
Qed.

Lemma lookup_recarg_at i rargs position rarg :
  nth_error rargs position = Some (i, rarg) ->
  (forall earlier rarg', earlier < position ->
    nth_error rargs earlier <> Some (i, rarg')) ->
  lookup_recarg i rargs = Some rarg.
Proof.
  induction rargs as [|[found arg] rest ih] in position |- *.
  - destruct position; discriminate.
  - destruct position as [|position]; cbn [lookup_recarg nth_error].
    + intros pair _. inversion pair; subst. now rw eqb_refl.
    + intros success unique.
      destruct (i == found) eqn:test.
      * apply eqb_eq in test. subst found.
        exfalso. apply (unique 0 arg); [lia|reflexivity].
      * apply (ih position); [exact success|].
        intros earlier arg' lt. apply (unique (S earlier) arg'). lia.
Qed.

Lemma lookup_method_recursive_arguments (defs : list nat) depth index :
  lookup_recarg index
    (method_recursive_arguments defs depth) =
  recursive_argument_position defs depth index.
Proof.
  unfold recursive_argument_position, method_recursive_arguments.
  destruct ((depth <=? index) && (index <? depth + #|defs|)) eqn:window.
  - move/andP: window => [/Nat.leb_le above /Nat.ltb_lt below].
    set (position := #|defs| - 1 - (index - depth)).
    assert (hposition : position < #|defs|) by (unfold position; lia).
    destruct (nth_error defs position) eqn:found; [|apply nth_error_None in found; lia].
    cbn [option_map]. eapply lookup_recarg_at with (position := position).
    + rw nth_error_mapi found. cbn [option_map]. f_equal. f_equal.
      unfold position. lia.
    + intros earlier arg' lt. rw nth_error_mapi.
      destruct (nth_error defs earlier) eqn:earlier_at; [|discriminate].
      intros pair. injection pair as same _. unfold position in *. lia.
  - apply lookup_recarg_absent. intros j rarg' hin same; subst j.
    destruct (In_nth_error _ _ hin) as [position found].
    rw nth_error_mapi in found.
    destruct (nth_error defs position) eqn:pos_at; [|discriminate].
    cbn [option_map] in found.
    injection found as hj _.
    have pos := nth_error_Some_length pos_at.
    assert ((depth <=? index) && (index <? depth + #|defs|) = true) as inside.
    2: congruence.
    apply/andP. split; [apply Nat.leb_le; lia|].
    apply/Nat.ltb_lt. lia.
Qed.


Lemma substitute_reccall_nonrecursive_head rargs ctx depth t spine index :
  lookup_recarg index rargs = None ->
  (decompose_app t).1 = tRel index ->
  (decompose_app (substitute_reccall rargs ctx depth t spine)).1 = tRel index.
Proof.
  induction t in spine |- *; intros nonrecursive head;
    try discriminate head.
  - cbn [decompose_app decompose_app_rec fst] in head.
    inversion head; subst n.
    cbn [substitute_reccall]. rw nonrecursive. cbn [bind].
    now rw decompose_app_mkApps.
  - eapply IHt3; [exact nonrecursive|].
    unfold decompose_app in head |- *.
    cbn [decompose_app_rec] in head.
    now rw fst_decompose_app_rec in head.
Qed.


Lemma lift_method_recursive_arguments rargs depth n :
  lift_rargs n (method_recursive_arguments rargs depth) =
  method_recursive_arguments rargs (n + depth).
Proof.
  unfold lift_rargs, method_recursive_arguments.
  rw map_mapi. apply mapi_ext. cbn. intros i rarg. f_equal. lia.
Qed.

Lemma recursive_arguments_needed_method_arguments rargs depth t :
  recursive_arguments_needed (method_recursive_arguments rargs depth) t =
  recursive_call_arguments_needed rargs depth t.
Proof.
  induction t; cbn [recursive_arguments_needed recursive_call_arguments_needed];
    try reflexivity.
  - now rw lookup_method_recursive_arguments.
  - now rw IHt3.
  - exact IHt2.
Qed.

Lemma raw_field_head_decompose d t i :
  raw_field_head d t = Some i ->
  (decompose_app t).1 = tRel i /\ i < d.
Proof.
  induction t; cbn [raw_field_head]; intros head; try discriminate.
  - destruct (n <? d) eqn:below; [|discriminate].
    injection head as <-. split; [reflexivity|now apply Nat.ltb_lt].
  - unfold decompose_app. cbn [decompose_app_rec].
    rw fst_decompose_app_rec. now apply IHt3.
Qed.

Lemma raw_field_head_replace rargs ctx depth d t i :
  raw_field_head d t = Some i ->
  lookup_recarg i rargs = None ->
  exists args,
    decompose_app (substitute_reccall rargs ctx depth t []) = (tRel i, args).
Proof.
  intros field local.
  destruct (raw_field_head_decompose _ _ _ field) as [head _].
  have preserved := substitute_reccall_nonrecursive_head rargs ctx depth t [] i local head.
  destruct (decompose_app (substitute_reccall rargs ctx depth t [])) as [f args].
  cbn in preserved. subst f. now exists args.
Qed.

Lemma check_arity_prefix_replace rargs ctx depth needed arity :
  check_arity_prefix needed (substitute_reccall rargs ctx depth arity []) =
  check_arity_prefix needed arity
  \/ check_arity_prefix needed arity = false.
Proof.
  induction arity in rargs, depth, needed |- *; cbn [check_arity_prefix]; try (right; reflexivity).
  - left. reflexivity.
  - cbn [substitute_reccall mkApps check_arity_prefix].
    apply IHarity2.
Qed.

Lemma raw_field_head_tag d (Δ : subterm_context) t i :
  raw_field_head d t = Some i ->
  direct_subterm_spec Δ (annotation_skeleton t) =
  match nth_error Δ i with
  | Some (_, tag) => tag
  | None => NotSubterm
  end.
Proof.
  induction t; cbn [raw_field_head]; intros head; try discriminate.
  - destruct (n <? d); [|discriminate]. injection head as <-. reflexivity.
  - cbn [annotation_skeleton direct_subterm_spec]. now apply IHt3.
Qed.

Lemma recursive_argument_position_none_below rargs depth i :
  i < depth ->
  recursive_argument_position rargs depth i = None.
Proof.
  intro below. unfold recursive_argument_position.
  now rw (proj2 (Nat.leb_gt _ _) below).
Qed.

Lemma recursive_argument_position_some_inside rargs depth i :
  outside_recursive_block #|rargs| depth i = false ->
  exists position, recursive_argument_position rargs depth i = Some position.
Proof.
  unfold outside_recursive_block, recursive_argument_position.
  intros outside.
  apply orb_false_iff in outside as [lower upper].
  apply Nat.ltb_ge in lower.
  apply Nat.leb_gt in upper.
  rw (proj2 (Nat.leb_le _ _) lower) (proj2 (Nat.ltb_lt _ _) upper).
  cbn [andb].
  destruct (nth_error rargs (#|rargs| - 1 - (i - depth))) eqn:at_arg.
  - now eexists.
  - apply nth_error_None in at_arg. lia.
Qed.

(** Connect the original arguments seen by the guard to the processed
    arguments from which the encoder selects induction hypotheses. *)
Definition recursive_spine_agreement depth (original : list term) (transformed : list app_annot) : Prop :=
  #|original| = #|transformed| /\
  forall slot source index,
    nth_error original slot = Some source ->
    raw_field_head depth source = Some index ->
    exists annotation arguments,
      nth_error transformed slot = Some annotation /\
      decompose_app annotation.(aa_arg) = (tRel index, arguments).

Lemma recursive_spine_agreement_empty depth : recursive_spine_agreement depth [] [].
Proof. split; [reflexivity|]. intros slot; now destruct slot. Qed.

Local Lemma nth_error_firstn_below {A} (xs : list A) n i :
  i < n -> nth_error (firstn n xs) i = nth_error xs i.
Proof.
  induction n in xs, i |- *; [lia|].
  destruct xs, i; cbn [firstn nth_error]; intros bound; try reflexivity.
  apply IHn. lia.
Qed.

Lemma recursive_spine_agreement_firstn depth original transformed n :
  recursive_spine_agreement depth original transformed ->
  recursive_spine_agreement depth (firstn n original) (firstn n transformed).
Proof.
  intros [same agree]. split; [now rw !length_firstn same|].
  intros slot source index found field.
  have below := nth_error_Some_length found.
  rw length_firstn in below.
  have before : slot < n by lia.
  rw (nth_error_firstn_below _ _ _ before) in found.
  destruct (agree _ _ _ found field) as (annotation & args & found' & head).
  exists annotation, args. split; [|exact head].
  now rw (nth_error_firstn_below _ _ _ before).
Qed.

Lemma recursive_spine_agreement_push rargs ctx count depth source original transformed annotation :
  recursive_spine_agreement (depth + #|ctx|) original transformed ->
  annotation.(aa_arg) =
    substitute_reccall (method_recursive_arguments rargs (depth + #|ctx|)) (lift_context count 0 ctx) depth source [] ->
  recursive_spine_agreement (depth + #|ctx|) (source :: original) (annotation :: transformed).
Proof.
  intros [len previous] processed. split; [cbn; now rw len|].
  intros [|slot] source' index found field.
  - cbn [nth_error] in found. injection found as <-.
    have above := proj2 (raw_field_head_decompose _ _ _ field).
    have not_recursive : lookup_recarg index (method_recursive_arguments rargs (depth + #|ctx|)) = None.
    { rw lookup_method_recursive_arguments. now apply recursive_argument_position_none_below. }
    destruct (raw_field_head_replace _ (lift_context count 0 ctx) depth _ _ _ field not_recursive) as [args head].
    exists annotation, args. split; [reflexivity|]. now rw processed.
  - cbn [nth_error] in found.
    destruct (previous _ _ _ found field) as (other & args & other_at & head).
    now exists other, args.
Qed.

Lemma recursive_call_exposed_at_rel (defs : mfixpoint) Δ ctx depth index
    original trailing transformed :
  #|Δ| = depth + #|ctx| ->
  (forall j decl, nth_error Δ j = Some (decl, StrictSubterm) -> depth <= j) ->
  guard_fix_body_spine #|defs| defs 0 Δ (tRel index)
    (map annotation_skeleton (original ++ trailing)) ->
  check_recursive_app_syntax_spine (map rarg defs) (depth + #|ctx|) (tRel index)
    (map (raw_field_head (depth + #|ctx|)) original) ->
  recursive_spine_agreement (depth + #|ctx|) original transformed ->
  recursive_calls_exposed ctx #|defs| (method_recursive_arguments (map rarg defs) (depth + #|ctx|))
    depth (tRel index) transformed.
Proof.
  intros len strict shape raw [same agrees].
  cbn [recursive_calls_exposed].
  destruct (outside_recursive_block _ _ _) eqn:outside; [exact I|].
  have inside : outside_recursive_block #|map rarg defs| (depth + #|ctx|) index = false
    by now rw length_map.
  destruct (recursive_argument_position_some_inside _ _ _ inside) as [selected selected_at].
  cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
  rw selected_at in raw.
  cbn [seq forallb andb] in raw.
  cbn [guard_fix_body_spine] in shape.
  assert (same_selected : is_fix_struct #|defs| defs Δ index = Some selected).
  { unfold is_fix_struct, recursive_argument_position in *. rw !length_map in selected_at. rw len.
    destruct (((depth + #|ctx|) <=? index) && (index <? depth + #|ctx| + #|defs|)); [|discriminate selected_at].
    now rw nth_error_map in selected_at; destruct (nth_error defs _). }
  rw same_selected in shape. cbn [check_fixed_prefix seq andb] in shape.
  rw nth_error_map in raw. rw nth_error_map in shape.
  destruct (nth_error original selected) as [source|] eqn:at_source; [|discriminate].
  have source_prefix := nth_error_Some_length at_source.
  rw (nth_error_app1 _ trailing source_prefix) at_source in shape.
  cbn [option_map] in raw, shape.
  destruct (raw_field_head (depth + #|ctx|) source) as [field_index|] eqn:field; [|discriminate].
  rw (raw_field_head_tag _ _ _ _ field) in shape.
  destruct (nth_error Δ field_index) as [[d tag]|] eqn:field_tag; [|discriminate].
  destruct tag; try discriminate.
  have behind := strict _ _ field_tag.
  have bound := proj2 (raw_field_head_decompose _ _ _ field).
  have [selected_annotation [arguments [found head]]] := agrees _ _ _ at_source field.
  exists selected, selected_annotation, (field_index - depth), arguments.
  repeat split.
  - now rw lookup_method_recursive_arguments.
  - exact found.
  - replace (depth + (field_index - depth)) with field_index by lia. exact head.
  - lia.
Qed.

Fixpoint recursive_application_subterms ctx count rargs depth (t : term) : Type :=
  let check := recursive_calls_exposed ctx count rargs depth in
  match t with
  | tRel _ => True
  | tApp _ _ _ dom cod head arg =>
    check dom [] × recursive_calls_exposed ctx count (lift_rargs 1 rargs) (1 + depth) cod [] ×
    check arg [] × recursive_application_subterms ctx count rargs depth head
  | tUp _ _ t => recursive_application_subterms ctx count rargs depth t
  | tUpA arity _ t => check arity [] × recursive_application_subterms ctx count rargs depth t
  | _ => check t []
  end.

(** The guard supplies the application shape along the function spine.
    Subterm certificates account for the arguments and annotations visited
    during recursive-call replacement. *)
Lemma recursive_application_exposed (defs : mfixpoint) Δ ctx depth t
    original trailing transformed :
  #|Δ| = depth + #|ctx| ->
  (forall j decl, nth_error Δ j = Some (decl, StrictSubterm) -> depth <= j) ->
  guard_fix_body_spine #|defs| defs 0 Δ (annotation_skeleton t)
    (map annotation_skeleton (original ++ trailing)) ->
  check_recursive_app_syntax_spine (map rarg defs) (depth + #|ctx|) t
    (map (raw_field_head (depth + #|ctx|)) original) ->
  recursive_spine_agreement (depth + #|ctx|) original transformed ->
  recursive_application_subterms ctx #|defs|
    (method_recursive_arguments (map rarg defs) (depth + #|ctx|)) depth t ->
  recursive_calls_exposed ctx #|defs| (method_recursive_arguments (map rarg defs) (depth + #|ctx|))
    depth t transformed.
Proof.
  intros len strict.
  induction t in original, trailing, transformed |- *;
    intros shaped raw agrees subterms;
    try solve [exact subterms].
  { eapply recursive_call_exposed_at_rel; eassumption. }
  { cbn [recursive_calls_exposed].
    apply (IHt [] (original ++ trailing) []); try eassumption.
    apply recursive_spine_agreement_empty. }
  { cbn [recursive_application_subterms] in subterms.
    destruct subterms as [dom [cod [arg head]]].
    cbn [recursive_calls_exposed]. split; [exact dom|].
    split; [exact cod|]. split; [exact arg|].
    cbn [annotation_skeleton guard_fix_body_spine] in shaped.
    cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
    move/andP: shaped => [_ f_shape]. move/andP: raw => [_ f_raw].
    apply (IHt3 (t4 :: original) trailing); try eassumption.
    eapply recursive_spine_agreement_push; [|reflexivity].
    exact agrees. }
  { cbn [recursive_application_subterms] in subterms.
    destruct subterms as [arity fn].
    cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
    destruct (recursive_call_arguments_needed (map rarg defs) (depth + #|ctx|) t2)
      as [[|needed]|] eqn:pending.
    1,3: cbn [recursive_calls_exposed]; rw recursive_arguments_needed_method_arguments pending;
      split; [exact arity|]; eapply (IHt2 [] (original ++ trailing) []);
      [exact shaped|exact raw|apply recursive_spine_agreement_empty|exact fn].
    move/andP: raw => [/andP [shape_arity enough] f_raw].
    rw length_map in enough. apply Nat.leb_le in enough.
    have enough_args : S needed <= #|transformed| by
      (destruct agrees as [size _]; lia).
    pose (rargs := method_recursive_arguments (map rarg defs) (depth + #|ctx|)).
    have normalize : recursive_arguments_needed rargs t2 = Some (S needed)
      by (unfold rargs; now rw recursive_arguments_needed_method_arguments).
    set replaced := substitute_reccall rargs (lift_context #|defs| 0 ctx) depth t1 [].
    have shape_replaced : check_arity_prefix (S needed) replaced.
    { destruct (check_arity_prefix_replace rargs (lift_context #|defs| 0 ctx) depth (S needed) t1)
        as [same|invalid]; [unfold replaced; now rw same|congruence]. }
    destruct (PCUICFixPremGuardLemmas.RecursiveApplicationSyntax.check_arity_prefix_spec _ _ shape_replaced) as [conclusion [arity_concl enough_products]].
    eapply recursively_applied_arity_lift_exposes_calls;
      [exact arity|exact normalize|exact arity_concl|exact enough_products|exact enough_args|].
    apply (IHt2 (firstn (S needed) original) (skipn (S needed) original ++ trailing)).
    - rw List.app_assoc firstn_skipn. exact shaped.
    - now rw firstn_map in f_raw.
    - now apply recursive_spine_agreement_firstn.
    - exact fn. }
Qed.

Lemma pending_arguments_of_scoped rargs depth t :
  annotation_free_vars true (outside_recursive_block #|rargs| depth) t ->
  recursive_call_arguments_needed rargs depth t = None.
Proof.
  induction t; cbn [annotation_free_vars recursive_call_arguments_needed];
    try reflexivity.
  - intros outside. unfold outside_recursive_block in outside.
    move/orP: outside => [before|after].
    + now rw (recursive_argument_position_none_below _ _ _ (proj1 (Nat.ltb_lt _ _) before)).
    + unfold recursive_argument_position.
      rw (proj2 (Nat.ltb_ge _ _) (proj1 (Nat.leb_le _ _) after)) andb_false_r.
      reflexivity.
  - move/and4P => [_ _ scoped _]. now rw (IHt3 scoped).
  - move/andP => [_ scoped]. exact (IHt2 scoped).
Qed.

Lemma recursive_argument_position_outside_iff rargs depth i :
  recursive_argument_position rargs depth i = None <->
  outside_recursive_block #|rargs| depth i.
Proof.
  split.
  - intros not_recursive.
    destruct (outside_recursive_block #|rargs| depth i) eqn:outside; [reflexivity|].
    destruct (recursive_argument_position_some_inside _ _ _ outside) as [? position].
    congruence.
  - unfold recursive_argument_position, outside_recursive_block.
    move/orP => [before|after].
    + now rw (proj2 (Nat.leb_gt _ _) (proj1 (Nat.ltb_lt _ _) before)).
    + now rw (proj2 (Nat.ltb_ge _ _) (proj1 (Nat.leb_le _ _) after)) andb_false_r.
Qed.

Lemma relocated_pending_arguments rargs old_depth new_depth t σ :
  recursive_binder_relocation #|rargs| old_depth new_depth σ ->
  recursive_call_arguments_needed rargs new_depth (inst σ t) =
  recursive_call_arguments_needed rargs old_depth t.
Proof.
  intros moved. induction t; cbn [recursive_call_arguments_needed inst]; try reflexivity.
  - destruct (recursive_argument_position rargs old_depth n) as [rarg|] eqn:position.
    + have inside : old_depth <= n < old_depth + #|rargs|.
      { unfold recursive_argument_position in position.
        destruct (_ && _) eqn:window; [|discriminate].
        move/andP: window => [lo hi].
        split; [now apply Nat.leb_le|now apply Nat.ltb_lt]. }
      rw (relocate_recursion _ _ _ _ moved n inside) /=.
      have offset := recursive_argument_position_offset rargs old_depth (n - old_depth).
      replace (old_depth + (n - old_depth)) with n in offset by lia.
      now rw recursive_argument_position_offset -offset position.
    + cbn [option_map]. apply pending_arguments_of_scoped.
      eapply no_extra_recursion; [exact moved|].
      now apply recursive_argument_position_outside_iff.
  - now rw IHt3.
  - exact IHt2.
Qed.

Lemma check_arity_prefix_instantiated needed σ arity :
  check_arity_prefix needed arity ->
  check_arity_prefix needed (inst σ arity).
Proof.
  induction arity in needed, σ |- *; cbn [inst check_arity_prefix]; try discriminate; auto.
Qed.

(** A processed argument retains its relocated constructor field at the head.
    Forming the certificate only requires that for fields tagged strict. *)
Definition relocated_spine_agreement (Δ : subterm_context) (ctx : context) depth σ (original : list term)
    (transformed : list app_annot) : Prop :=
  #|original| = #|transformed| /\
  forall slot source index decl,
    nth_error original slot = Some source ->
    raw_field_head #|Δ| source = Some index ->
    nth_error Δ index = Some (decl, StrictSubterm) ->
    exists annotation arguments relocated,
      nth_error transformed slot = Some annotation /\
      σ index = tRel relocated /\
      depth <= relocated < depth + #|ctx| /\
      decompose_app annotation.(aa_arg) = (tRel relocated, arguments).

Lemma relocated_spine_empty Δ ctx depth σ :
  relocated_spine_agreement Δ ctx depth σ [] [].
Proof. split; [reflexivity|]. intros slot; now destruct slot. Qed.

Lemma relocated_spine_firstn Δ ctx depth σ original transformed n :
  relocated_spine_agreement Δ ctx depth σ original transformed ->
  relocated_spine_agreement Δ ctx depth σ (firstn n original) (firstn n transformed).
Proof.
  intros [same agree]. split; [now rw !length_firstn same|].
  intros slot source index decl found field strict.
  have below := nth_error_Some_length found.
  rw length_firstn in below.
  have before : slot < n by lia.
  rw (nth_error_firstn_below _ _ _ before) in found.
  destruct (agree _ _ _ _ found field strict) as (annotation & args & relocated & found' & rel & bound & head).
  exists annotation, args, relocated. split; [|exact (conj rel (conj bound head))].
  now rw (nth_error_firstn_below _ _ _ before).
Qed.

Lemma relocated_spine_push Δ ctx count (rargs : list nat) depth σ source translated_source original transformed annotation :
  constructor_field_relocation Δ ctx depth σ ->
  relocated_spine_agreement Δ ctx depth σ original transformed ->
  raw_field_head #|Δ| translated_source = raw_field_head #|Δ| source ->
  annotation.(aa_arg) =
    substitute_reccall (method_recursive_arguments rargs (depth + #|ctx|))
      (lift_context count 0 ctx) depth (inst σ translated_source) [] ->
  relocated_spine_agreement Δ ctx depth σ (source :: original) (annotation :: transformed).
Proof.
  intros fields [len previous] same_field processed. split; [cbn; now rw len|].
  intros [|slot] source' index decl found field strict;
    cbn [nth_error] in found.
  - injection found as <-.
    destruct (relocate_field _ _ _ _ fields _ _ strict) as (relocated & idx & within).
    have relocated_head := inst_raw_field_head #|Δ| (depth + #|ctx|) translated_source index relocated σ
      ltac:(now rw same_field) idx (proj2 within).
    have not_recursive : lookup_recarg relocated (method_recursive_arguments rargs (depth + #|ctx|)) = None.
    { rw lookup_method_recursive_arguments. now apply recursive_argument_position_none_below. }
    destruct (raw_field_head_replace _ (lift_context count 0 ctx) depth _ _ _ relocated_head not_recursive) as [args head].
    exists annotation, args, relocated. repeat split; try lia; try assumption.
    now rw processed.
  - destruct (previous _ _ _ _ found field strict) as (other & args & relocated & other_at & rel & within & head).
    now exists other, args, relocated.
Qed.

Lemma relocated_recursive_call_exposed_at_rel (defs : mfixpoint) Δ ctx depth index
    σ original trailing transformed :
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  guard_fix_body_spine #|defs| defs 0 Δ (tRel index)
    (map annotation_skeleton (original ++ trailing)) ->
  check_recursive_app_syntax_spine (map rarg defs) #|Δ| (tRel index)
    (map (raw_field_head #|Δ|) original) ->
  relocated_spine_agreement Δ ctx depth σ original transformed ->
  recursive_calls_exposed ctx #|defs| (method_recursive_arguments (map rarg defs) (depth + #|ctx|))
    depth (σ index) transformed.
Proof.
  intros move_binders shape raw [same agrees].
  destruct (outside_recursive_block #|defs| #|Δ| index) eqn:outside.
  { apply recursive_calls_exposed_of_scoped.
    exact (no_extra_recursion _ _ _ _ move_binders _ outside). }
  have outside_count := outside. unfold outside_recursive_block in outside_count.
  apply orb_false_iff in outside_count as [lower upper].
  apply Nat.ltb_ge in lower. apply Nat.leb_gt in upper.
  have rec := relocate_recursion _ _ _ _ move_binders index (conj lower upper).
  rw rec. cbn [recursive_calls_exposed].
  unfold outside_recursive_block.
  set cutoff := depth + #|ctx|.
  rw (proj2 (Nat.ltb_ge (cutoff + (index - #|Δ|)) cutoff) ltac:(lia))
    (proj2 (Nat.leb_gt (cutoff + #|defs|) (cutoff + (index - #|Δ|))) ltac:(lia)) /=.
  have inside : outside_recursive_block #|map rarg defs| #|Δ| index = false by now rw length_map.
  destruct (recursive_argument_position_some_inside _ _ _ inside) as [selected selected_at].
  cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
  rw selected_at in raw.
  cbn [seq forallb andb] in raw.
  cbn [guard_fix_body_spine] in shape.
  assert (same_selected : is_fix_struct #|defs| defs Δ index = Some selected).
  { unfold is_fix_struct, recursive_argument_position in *. rw !length_map in selected_at.
    destruct ((#|Δ| <=? index) && (index <? #|Δ| + #|defs|)); [|discriminate selected_at].
    now rw nth_error_map in selected_at; destruct (nth_error defs _). }
  rw same_selected in shape. cbn [check_fixed_prefix seq andb] in shape.
  rw nth_error_map in raw. rw nth_error_map in shape.
  destruct (nth_error original selected) as [source|] eqn:at_source; [|discriminate].
  have source_prefix := nth_error_Some_length at_source.
  rw (nth_error_app1 _ trailing source_prefix) at_source in shape.
  cbn [option_map] in raw, shape.
  destruct (raw_field_head #|Δ| source) as [field_index|] eqn:field; [|discriminate].
  rw (raw_field_head_tag _ _ _ _ field) in shape.
  destruct (nth_error Δ field_index) as [[d tag]|] eqn:field_tag; [|discriminate].
  destruct tag; try discriminate.
  have [selected_annotation [arguments [relocated [found [_ [[behind bound] head]]]]]] :=
    agrees _ _ _ _ at_source field field_tag.
  exists selected, selected_annotation, (relocated - depth), arguments.
  repeat split.
  - rw lookup_method_recursive_arguments recursive_argument_position_offset.
    have old := recursive_argument_position_offset (map rarg defs) #|Δ| (index - #|Δ|).
    replace (#|Δ| + (index - #|Δ|)) with index in old by lia.
    now rw -old selected_at.
  - exact found.
  - replace (depth + (relocated - depth)) with relocated by lia. exact head.
  - lia.
Qed.

Fixpoint relocated_application_subterms (defs : mfixpoint) (ctx : context) depth σ (t : term) : Type :=
  match t with
  | tRel _ => True
  | tApp _ _ _ dom cod head arg =>
    certificate defs ctx depth (inst σ dom) [] ×
    recursive_calls_exposed ctx #|defs| (lift_rargs 1 (method_args defs ctx depth))
      (1 + depth) (inst (up 1 σ) cod) [] ×
    certificate defs ctx depth (inst σ arg) [] ×
    relocated_application_subterms defs ctx depth σ head
  | tUp _ _ t => relocated_application_subterms defs ctx depth σ t
  | tUpA arity _ t =>
    certificate defs ctx depth (inst σ arity) [] ×
    relocated_application_subterms defs ctx depth σ t
  | _ => certificate defs ctx depth (inst σ t) []
  end.

(** Specialization and IH relocation preserve the recursive-call certificate
    when both source guards agree on the structural argument. *)
Lemma recursive_application_exposed_inst (defs : mfixpoint) Δ ctx depth σ t
    original trailing transformed :
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  constructor_field_relocation Δ ctx depth σ ->
  guard_fix_body_spine #|defs| defs 0 Δ (annotation_skeleton t)
    (map annotation_skeleton (original ++ trailing)) ->
  check_recursive_app_syntax_spine (map rarg defs) #|Δ| t
    (map (raw_field_head #|Δ|) original) ->
  relocated_spine_agreement Δ ctx depth σ original transformed ->
  relocated_application_subterms defs ctx depth σ t ->
  certificate defs ctx depth (inst σ t) transformed.
Proof.
  intros move_binders move_fields.
  induction t in original, trailing, transformed |- *;
    intros shaped raw agrees subterms;
    try solve [exact subterms].
  { eapply relocated_recursive_call_exposed_at_rel; eassumption. }
  { cbn [inst recursive_calls_exposed].
    apply (IHt [] (original ++ trailing) []); try eassumption.
    apply relocated_spine_empty. }
  { cbn [relocated_application_subterms] in subterms.
    destruct subterms as [dom [cod [arg head]]].
    cbn [inst recursive_calls_exposed]. split; [exact dom|].
    split; [exact cod|]. split; [exact arg|].
    cbn [annotation_skeleton guard_fix_body_spine] in shaped.
    cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
    move/andP: shaped => [_ f_shape]. move/andP: raw => [_ f_raw].
    apply (IHt3 (t4 :: original) trailing); try eassumption.
    eapply relocated_spine_push; [exact move_fields|exact agrees|reflexivity|reflexivity]. }
  { cbn [relocated_application_subterms] in subterms.
    destruct subterms as [arity fn].
    cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
    have pending_same := relocated_pending_arguments (map rarg defs) #|Δ| (depth + #|ctx|) t2 σ
      ltac:(now rw length_map).
    destruct (recursive_call_arguments_needed (map rarg defs) #|Δ| t2)
      as [[|needed]|] eqn:pending.
    1,3: cbn [inst recursive_calls_exposed]; rw recursive_arguments_needed_method_arguments pending_same;
      split; [exact arity|]; eapply (IHt2 [] (original ++ trailing) []);
      [exact shaped|exact raw|apply relocated_spine_empty|exact fn].
    move/andP: raw => [/andP [shape_arity enough] f_raw].
    rw length_map in enough. apply Nat.leb_le in enough.
    have enough_args : S needed <= #|transformed| by
      (destruct agrees as [size _]; lia).
    pose (rargs := method_args defs ctx depth).
    have normalize : recursive_arguments_needed rargs (inst σ t2) = Some (S needed)
      by (unfold rargs; now rw recursive_arguments_needed_method_arguments pending_same).
    set replaced := substitute_reccall rargs (lift_context #|defs| 0 ctx) depth (inst σ t1) [].
    have instantiated_arity := check_arity_prefix_instantiated _ σ _ shape_arity.
    have shape_replaced : check_arity_prefix (S needed) replaced.
    { destruct (check_arity_prefix_replace rargs (lift_context #|defs| 0 ctx) depth (S needed) (inst σ t1))
        as [same|invalid]; [unfold replaced; now rw same|congruence]. }
    destruct (PCUICFixPremGuardLemmas.RecursiveApplicationSyntax.check_arity_prefix_spec _ _ shape_replaced)
      as [conclusion [arity_concl enough_products]].
    eapply (recursively_applied_arity_lift_exposes_calls _ _ _ _ (inst σ t1) _ (inst σ t2));
      [exact arity|exact normalize|exact arity_concl|exact enough_products|exact enough_args|].
    apply (IHt2 (firstn (S needed) original) (skipn (S needed) original ++ trailing)).
    - rw List.app_assoc firstn_skipn. exact shaped.
    - now rw firstn_map in f_raw.
    - now apply relocated_spine_firstn.
    - exact fn. }
Qed.

(** Evars have no typing rule. Inspect the ambient term fields and leave cached
    case contexts to their declaration schemas. *)
Fixpoint evar_free (t : term) : bool :=
  match t with
  | tEvar _ _ => false
  | tUp _ _ t | tStr _ _ t => evar_free t
  | tProd _ _ _ a b | tUpA a _ b => evar_free a && evar_free b
  | tLambda _ _ _ a b t => evar_free a && evar_free b && evar_free t
  | tApp _ _ _ a b f v | tLetIn _ _ a b f v =>
      evar_free a && evar_free b && evar_free f && evar_free v
  | tCase _ p c brs =>
      forallb evar_free p.(pparams) && forallb evar_free p.(pindices) &&
      evar_free p.(preturn) && evar_free c && forallb (fun br => evar_free br.(bbody)) brs
  | tProj _ _ pars _ c => forallb evar_free pars && evar_free c
  | tInd _ _ args | tConstruct _ _ _ args => forallb evar_free args
  | tFix defs _ | tCoFix defs _ => forallb (test_def evar_free evar_free) defs
  | tPrim p => test_prim evar_free p
  | _ => true
  end.

Section EvarFreeTyping.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.

Local Lemma ctx_inst_evar_free Σ Γ args Δ :
  ctx_inst (Prop_conj typing (fun _ _ t _ => is_true (evar_free t)) Σ) Γ args Δ ->
  All (fun t => is_true (evar_free t)) args.
Proof.
  intro h; induction h as [|na s t i args Δ [typed ih] inst tail|na s b t args Δ inst tail].
  - constructor.
  - now constructor.
  - exact tail.
Qed.

Lemma typed_evar_free : forall Σ, wf Σ.1 ->
  forall Γ t T, @typing cf gc Σ Γ t T -> evar_free t.
Proof.
  apply (typing_ind_env
    (fun Σ _ t _ => is_true (evar_free t))
    (fun Σ _ => lift_wf_term (fun t => is_true (evar_free t)))
    (fun _ _ => unit)).
  1: { intros Σ wfΣ Γ [tm ty su rel] [tm_ih [s [[ty_ty ty_ih] _]]].
    cbn [lift_wf_term j_term j_typ]. split; [|exact ty_ih].
    destruct tm as [tm|]; [exact tm_ih.2|exact tt]. }
  1: intros; exact tt.
  all: repeat lazymatch goal with |- is_true (evar_free _) => idtac | |- forall _, _ => intro | |- let _ := _ in _ => intro end.
  all: repeat match goal with
    | h : lift_wf_term _ _ |- _ => destruct h as [term_ih type_ih]; cbn [j_term j_typ option_default] in term_ih, type_ih
    | h : PCUICTyping.ctx_inst _ _ _ _ |- _ => apply ctx_inst_evar_free in h
    end.
  all: try solve [assumption | reflexivity | cbn [evar_free]; repeat (apply/andP; split); assumption].
  all: try solve [cbn [evar_free]; apply All_forallb; assumption].
  all: try solve [cbn [evar_free]; apply/andP; split; [apply All_forallb|]; assumption].
  - rw -H11 in X2.
    destruct (All_app X2) as [params indices_ih].
    have branches : All (fun br => is_true (evar_free br.(bbody))) brs.
    { eapply All2i_All_right; [exact X4|]. intros i ctor br [_ [_ [[_ ih] _]]]. exact ih. }
    cbn [evar_free].
    repeat (apply/andP; split); try (apply All_forallb); assumption.
  - cbn [evar_free]. apply All_forallb. apply In_All. intros d member.
    destruct (In_nth_error _ _ member) as [i at_i].
    destruct (nth_error_all at_i X0) as [_ hty].
    destruct (nth_error_all at_i X2) as [hb _].
    change (is_true (evar_free d.(dtype) && evar_free d.(dbody))).
    apply/andP. split; assumption.
  - cbn [evar_free]. apply All_forallb. apply In_All. intros d member.
    destruct (In_nth_error _ _ member) as [i at_i].
    destruct (nth_error_all at_i X0) as [_ hty].
    destruct (nth_error_all at_i X2) as [hb _].
    change (is_true (evar_free d.(dtype) && evar_free d.(dbody))).
    apply/andP. split; assumption.
  - destruct p as [tag []]; try reflexivity.
    destruct a as [level default ty values].
    match goal with
    | hyp : primitive_typing_hyps _ _ _ _ |- _ => inversion hyp; subst; clear hyp
    end.
    cbn [array_type array_default array_value] in *.
    cbn [evar_free test_prim]. repeat (apply/andP; split); try assumption.
    now apply All_forallb.
  - change (is_true (evar_free (tProd na sA sB A B) && evar_free f)).
    now rw H1 H0.
Qed.
End EvarFreeTyping.

Lemma evar_free_rename f t : evar_free (rename f t) = evar_free t.
Proof.
  induction t in f |- * using term_forall_list_ind; cbn; try reflexivity.
  all: try solve [now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4].
  all: try solve [rw forallb_map; eapply All_forallb_eq_forallb; [exact X|]; intros x ih; apply ih].
  - destruct X as [params [indices [_ ret]]].
    rw IHt ret !forallb_map.
    have hp : forallb (fun t => evar_free (rename f t)) p.(pparams) = forallb evar_free p.(pparams).
    { eapply All_forallb_eq_forallb; [exact params|]. intros x ih. apply ih. }
    have hi : forallb (fun t => evar_free (rename f t)) p.(pindices) = forallb evar_free p.(pindices).
    { eapply All_forallb_eq_forallb; [exact indices|]. intros x ih. apply ih. }
    rw hp hi. f_equal. eapply All_forallb_eq_forallb; [exact X0|].
    intros br [_ ih]. apply ih.
  - rw IHt forallb_map. f_equal. eapply All_forallb_eq_forallb; [exact X|].
    intros x ih. apply ih.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|].
    intros d [ty body]. unfold test_def. cbn. now rw ty body.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|].
    intros d [ty body]. unfold test_def. cbn. now rw ty body.
  - solve_all.
Qed.

Local Lemma evar_free_up depth σ :
  (forall i, evar_free (σ i)) -> forall i, evar_free (up depth σ i).
Proof.
  intros scoped i. unfold up. destruct (depth <=? i); [|reflexivity].
  change (is_true (evar_free (rename (rshiftk depth) (σ (i - depth))))).
  now rw evar_free_rename.
Qed.

Lemma evar_free_inst σ t :
  (forall i, evar_free (σ i)) -> evar_free t -> evar_free (inst σ t).
Proof.
  intros scoped. induction t in σ, scoped |- * using term_forall_list_ind;
    intros original; cbn in *; try easy.
  all: unfold test_def in original |- *.
  all: solve [apply scoped | solve_all; eauto using evar_free_up].
Qed.

Lemma recursive_binder_relocation_under count old_depth new_depth σ extra :
  recursive_binder_relocation count old_depth new_depth σ ->
  recursive_binder_relocation count (extra + old_depth) (extra + new_depth) (up extra σ).
Proof.
  intros moved. constructor.
  - intros i inside. unfold up.
    rw (proj2 (Nat.leb_le extra i) ltac:(lia))
      (relocate_recursion _ _ _ _ moved (i - extra) ltac:(lia)).
    cbn [rename]. f_equal. lia.
  - intros i outside. unfold up.
    destruct (Nat.leb_spec extra i) as [above|below].
    + rw PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_rename.
      have previous : outside_recursive_block count old_depth (i - extra).
      { rw -(outside_recursive_block_under count old_depth extra) in outside.
        unfold shiftnP in outside. now rw (proj2 (Nat.ltb_ge _ _) above) /= in outside. }
      have agreement : outside_recursive_block count (extra + new_depth) ∘ Nat.add extra ≐1
          outside_recursive_block count new_depth.
      { intros j. unfold Basics.compose.
        rw -(outside_recursive_block_under count new_depth extra).
        unfold shiftnP. rw (proj2 (Nat.ltb_ge (extra + j) extra) ltac:(lia)).
        now rw Nat.add_comm Nat.add_sub. }
      rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext _ _ _ _ agreement).
      exact (no_extra_recursion _ _ _ _ moved _ previous).
    + cbn [annotation_free_vars]. unfold outside_recursive_block.
      now rw (proj2 (Nat.ltb_lt i (extra + new_depth)) ltac:(lia)).
Qed.

Lemma constructor_field_relocation_under Δ ctx depth σ extra_ctx :
  constructor_field_relocation Δ ctx depth σ ->
  constructor_field_relocation (tag_context NotSubterm extra_ctx ++ Δ) ctx
    (#|extra_ctx| + depth) (up #|extra_ctx| σ).
Proof.
  intros fields. constructor. intros i d strict.
  have tag_len := PCUICFixPremGuardLemmas.Descent.tag_context_length NotSubterm extra_ctx.
  destruct (lt_dec i #|extra_ctx|) as [below|above].
  - assert (before : i < #|tag_context NotSubterm extra_ctx|) by lia.
    rw (nth_error_app1 _ _ before) in strict.
    unfold tag_context in strict. rw nth_error_map in strict.
    destruct (nth_error extra_ctx i) as [[? [value|] ? ?]|];
      discriminate strict.
  - have after : #|tag_context NotSubterm extra_ctx| <= i by lia.
    rw (nth_error_app2 _ _ after) tag_len in strict.
    destruct (relocate_field _ _ _ _ fields _ _ strict) as (relocated & mapped & in_ctx).
    exists (#|extra_ctx| + relocated). split; [|lia].
    unfold up. rw (proj2 (Nat.leb_le _ _) (proj1 (Nat.nlt_ge _ _) above)) mapped. reflexivity.
Qed.

Lemma recursive_binder_relocation_under_context count Δ (ctx : context) depth σ extra_ctx :
  recursive_binder_relocation count #|Δ| (depth + #|ctx|) σ ->
  recursive_binder_relocation count #|tag_context NotSubterm extra_ctx ++ Δ|
    ((#|extra_ctx| + depth) + #|ctx|) (up #|extra_ctx| σ).
Proof.
  rw length_app PCUICFixPremGuardLemmas.Descent.tag_context_length -Nat.add_assoc.
  apply recursive_binder_relocation_under.
Qed.

Lemma relocated_under_annotation_certificate (defs : mfixpoint) (Δ : subterm_context) (ctx : context) depth σ extra t :
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  annotation_free_vars true (shiftnP extra (outside_recursive_block #|defs| #|Δ|)) t ->
  recursive_calls_exposed ctx #|defs| (lift_rargs extra (method_args defs ctx depth))
    (extra + depth) (inst (up extra σ) t) [].
Proof.
  intros moved scoped. apply recursive_calls_exposed_of_scoped.
  rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext _ _ _ _ (outside_recursive_block_under _ _ _)) in scoped.
  replace (extra + depth + #|ctx|) with (extra + (depth + #|ctx|)) by lia.
  apply (relocated_annotation_scoped _ (extra + #|Δ|)).
  - now apply recursive_binder_relocation_under.
  - exact scoped.
Qed.

Lemma scope_map_checks {A B} (f : A -> B) (IH : A -> Type)
    (Q : B -> Type) (p1 p2 p3 p4 : A -> bool) xs :
  All IH xs ->
  forallb p1 xs -> forallb p2 xs -> forallb p3 xs -> forallb p4 xs ->
  (forall x, IH x -> p1 x -> p2 x -> p3 x -> p4 x -> Q (f x)) ->
  list_scope Q (map f xs).
Proof.
  induction 1 as [|x xs hx hxs ih]; cbn [map list_scope forallb]; [exact (fun _ _ _ _ _ => tt)|].
  move/andP=> [h1 l1] /andP [h2 l2] /andP [h3 l3] /andP [h4 l4] check.
  split; [now apply check|now apply ih].
Qed.

Local Ltac certify_list ih shape raw scopes no_evars :=
  let shape' := fresh "term_shapes" in
  pose proof shape as shape';
  try rw forallb_map in shape';
  eapply scope_map_checks;
  [exact ih|exact shape'|exact raw|exact scopes|exact no_evars|].

Local Ltac solve_certificate ih :=
  eapply recursive_application_exposed_inst with (original := []) (trailing := []) ;
  [ eassumption | eassumption | cbn; eassumption | cbn; eassumption | apply relocated_spine_empty
  | eapply ih with (original := []) (trailing := []); eassumption ].

(** The syntax traversals check the same computational positions. Stored
    annotations instead use the source annotation scope check. *)
Lemma relocated_subterm_certificates (defs : mfixpoint) ctx t :
  forall Δ depth σ original trailing,
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  constructor_field_relocation Δ ctx depth σ ->
  guard_fix_body_spine #|defs| defs 0 Δ (annotation_skeleton t)
    (map annotation_skeleton (original ++ trailing)) ->
  check_recursive_app_syntax_spine (map rarg defs) #|Δ| t
    (map (raw_field_head #|Δ|) original) ->
  annotation_free_vars false (outside_recursive_block #|defs| #|Δ|) t ->
  evar_free t ->
  relocated_application_subterms defs ctx depth σ t.
Proof.
  induction t using term_forall_list_ind;
    intros Δ depth σ original trailing moved fields shaped raw scopes no_evars;
    cbn [relocated_application_subterms inst recursive_calls_exposed]; try exact I;
    cbn [annotation_skeleton guard_fix_body_spine check_recursive_app_syntax_spine
      check_recursive_app_syntax_spine_with_fixed
      annotation_free_vars evar_free] in shaped, raw, scopes, no_evars; try discriminate.
  { move/andP: shaped => [hA hB]. move/andP: raw => [hA' hB'].
    move/andP: scopes => [scA scB]. move/andP: no_evars => [noA noB].
    split; [solve_certificate IHt1|].
    rw lift_method_recursive_arguments Nat.add_assoc.
    set extra := [vass n Sort.type0 (annotation_skeleton t1)].
    have moved' := recursive_binder_relocation_under_context #|defs| Δ ctx depth σ extra moved.
    have fields' := constructor_field_relocation_under Δ ctx depth σ extra fields.
    rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext _ _ _ _ (outside_recursive_block_under _ _ _)) in scB.
    solve_certificate IHt2. }
  { move/andP: shaped => [hA hb]. move/andP: raw => [hA' hb'].
    move/and3P: scopes => [scA scB scb]. move/andP: no_evars => [/andP [noA noB] nob].
    split; [solve_certificate IHt1|]. split.
    { eapply relocated_under_annotation_certificate; eassumption. }
    rw lift_method_recursive_arguments Nat.add_assoc.
    set extra := [vass n Sort.type0 (annotation_skeleton t1)].
    have moved' := recursive_binder_relocation_under_context #|defs| Δ ctx depth σ extra moved.
    have fields' := constructor_field_relocation_under Δ ctx depth σ extra fields.
    rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext _ _ _ _ (outside_recursive_block_under _ _ _)) in scb.
    solve_certificate IHt3. }
  { move/andP: shaped => [/andP [hv hA] hb].
    move/andP: raw => [/andP [hv' hA'] hb'].
    move/and4P: scopes => [scv scA scb scB]. move/andP: no_evars => [/andP [/andP [nov noA] nob] noB].
    split; [solve_certificate IHt1|]. split; [solve_certificate IHt2|]. split.
    - rw lift_method_recursive_arguments Nat.add_assoc.
      set extra := [vdef n Sort.type0 (annotation_skeleton t1) (annotation_skeleton t2)].
      have moved' := recursive_binder_relocation_under_context #|defs| Δ ctx depth σ extra moved.
      have fields' := constructor_field_relocation_under Δ ctx depth σ extra fields.
      rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext _ _ _ _ (outside_recursive_block_under _ _ _)) in scb.
      solve_certificate IHt3.
    - eapply relocated_under_annotation_certificate; eassumption. }
  { move/andP: shaped => [ha hf]. move/andP: raw => [ha' hf'].
    move/and4P: scopes => [scA scB scf sca]. move/andP: no_evars => [/andP [/andP [noA noB] nof] noa].
    split; [eapply relocated_annotation_certificate; eassumption|].
    split; [eapply relocated_under_annotation_certificate; eassumption|].
    split; [solve_certificate IHt4|].
    eapply (IHt3 Δ depth σ (t4 :: original) trailing); eassumption. }
  1,2: certify_list X shaped raw scopes no_evars;
    intros x ih hs hr ha he; solve_certificate ih.
  { destruct X as [pars [indices [_ ret]]].
    cbn [pparams pindices pcontext preturn] in shaped.
    move/andP: shaped => [/andP [/andP [/andP [hspars hsidx] hsd] hsret] hsbrs].
    move/andP: raw => [/andP [/andP [/andP [hrpars hridx] hrret] hrd] hrbrs].
    move/and4P: scopes => [/andP [hapars haidx] haret had habrs].
    move/andP: no_evars => [/andP [/andP [/andP [hepars heidx] heret] hed] hebrs].
    cbn [map_predicate_shift pparams pindices preturn pcontext].
    split.
    { certify_list pars hspars hrpars hapars hepars.
      intros node ih hs hr ha he. solve_certificate ih. }
    split.
    { certify_list indices hsidx hridx haidx heidx.
      intros node ih hs hr ha he. solve_certificate ih. }
    split.
    { set extra := erased_context p.(pcontext) in hsret.
      have extra_len : #|extra| = #|p.(pcontext)| by apply length_map.
      have blocks := recursive_binder_relocation_under_context #|defs| Δ ctx depth σ extra moved.
      have strict := constructor_field_relocation_under Δ ctx depth σ extra fields.
      rw extra_len in blocks, strict.
      rw lift_method_recursive_arguments Nat.add_assoc.
      have raw_ret : check_recursive_app_syntax_spine (map rarg defs)
        #|tag_context NotSubterm extra ++ Δ| p.(preturn) [].
      { now rw length_app PCUICFixPremGuardLemmas.Descent.tag_context_length extra_len Nat.add_comm. }
      have ret_scope : annotation_free_vars false (outside_recursive_block #|defs|
          #|tag_context NotSubterm extra ++ Δ|) p.(preturn).
      { rw length_app PCUICFixPremGuardLemmas.Descent.tag_context_length extra_len.
        now rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext false _ _ _
          (outside_recursive_block_under _ _ _)) in haret. }
      solve_certificate ret. }
    split; [solve_certificate IHt|].
    certify_list X0 hsbrs hrbrs habrs hebrs.
    intros br [_ ih] hs hr ha he.
    destruct br as [bctx branch_term].
    cbn [map_branch_shift bcontext bbody] in hs, hr, ha, he |- *.
    set extra := erased_context bctx in hs.
    have extra_len : #|extra| = #|bctx| by apply length_map.
    have blocks := recursive_binder_relocation_under_context #|defs| Δ ctx depth σ extra moved.
    have strict := constructor_field_relocation_under Δ ctx depth σ extra fields.
    rw extra_len in blocks, strict.
    rw lift_method_recursive_arguments Nat.add_assoc.
    have raw_branch : check_recursive_app_syntax_spine (map rarg defs)
      #|tag_context NotSubterm extra ++ Δ| branch_term [].
    { now rw length_app PCUICFixPremGuardLemmas.Descent.tag_context_length extra_len Nat.add_comm. }
    have branch_scope : annotation_free_vars false (outside_recursive_block #|defs|
        #|tag_context NotSubterm extra ++ Δ|) branch_term.
    { rw length_app PCUICFixPremGuardLemmas.Descent.tag_context_length extra_len.
      now rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext false _ _ _
        (outside_recursive_block_under _ _ _)) in ha. }
    solve_certificate ih. }
  { move/andP: scopes => [hapars had].
    move/andP: no_evars => [_ hed].
    split; [|solve_certificate IHt].
    apply list_scope_of_All. apply All_map. apply forallb_All in hapars.
    eapply All_impl; [exact hapars|].
    intros node scoped. eapply relocated_annotation_certificate; eassumption. }
  1,2: (
    rw length_map;
    certify_list X shaped raw scopes no_evars;
    intros [na ty body recursion_position result_sort] [ihty ihbody] hs hr ha he;
    cbn [map_def map_def_su dtype dbody test_def] in hs, hr, ha, he |- *;
    move/andP: hs => [hs_ty hs_body];
    move/andP: hr => [hr_ty hr_body];
    move/andP: ha => [ha_ty ha_body];
    move/andP: he => [he_ty he_body];
    split; [solve_certificate ihty|];
    set extra := fix_context (map (map_def_su (fun _ : sort => Sort.type0)
      annotation_skeleton annotation_skeleton) m) in hs_body;
    assert (#|extra| = #|m|) as extra_len by (now rw /extra fix_context_length length_map);
    pose proof (recursive_binder_relocation_under_context #|defs| Δ ctx depth σ extra moved) as blocks;
    pose proof (constructor_field_relocation_under Δ ctx depth σ extra fields) as strict;
    rw extra_len in blocks, strict;
    rw lift_method_recursive_arguments Nat.add_assoc;
    assert (check_recursive_app_syntax_spine (map rarg defs)
      #|tag_context NotSubterm extra ++ Δ| body []) as raw_body
      by (now rw length_app PCUICFixPremGuardLemmas.Descent.tag_context_length extra_len Nat.add_comm);
    assert (annotation_free_vars false (outside_recursive_block #|defs|
        #|tag_context NotSubterm extra ++ Δ|) body) as body_scope
      by (rw length_app PCUICFixPremGuardLemmas.Descent.tag_context_length extra_len;
          now rw (PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext false _ _ _
            (outside_recursive_block_under _ _ _)) in ha_body);
    solve_certificate ihbody).
  { destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, shaped, raw, scopes, no_evars |- *.
    destruct X as [ihty [ihdefault ihentries]].
    move/andP: shaped => [/andP [hs_entries hs_default] hs_ty].
    move/andP: raw => [/andP [hr_entries hr_default] hr_ty].
    move/andP: scopes => [/andP [ha_entries ha_default] ha_ty].
    move/andP: no_evars => [/andP [he_entries he_default] he_ty].
    split; [solve_certificate ihty|].
    split; [solve_certificate ihdefault|].
    certify_list ihentries hs_entries hr_entries ha_entries he_entries.
    intros node ih hs hr ha he. solve_certificate ih. }
  { eapply (IHt Δ depth σ [] (original ++ trailing)); eassumption. }
  { move/andP: scopes => [haT haf].
    move/andP: no_evars => [_ hef].
    split; [eapply relocated_annotation_certificate; eassumption|].
    destruct (recursive_call_arguments_needed (map rarg defs) #|Δ| t2)
      as [[|needed]|]; try (eapply (IHt2 Δ depth σ [] (original ++ trailing)); eassumption).
    move/andP: raw => [_ raw].
    eapply (IHt2 Δ depth σ (firstn (S needed) original) (skipn (S needed) original ++ trailing));
      try eassumption.
    - now rw List.app_assoc firstn_skipn.
    - now rw firstn_map in raw. }
  solve_certificate IHt.
Qed.

Lemma recursive_calls_exposed_after_relocation defs Δ ctx depth σ t :
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  constructor_field_relocation Δ ctx depth σ ->
  guard_fix_body_spine #|defs| defs 0 Δ (annotation_skeleton t) [] ->
  check_recursive_app_syntax_spine (map rarg defs) #|Δ| t [] ->
  annotation_free_vars false (outside_recursive_block #|defs| #|Δ|) t ->
  evar_free t ->
  certificate defs ctx depth (inst σ t) [].
Proof.
  intros moved fields shape syntax annots no_evars.
  solve_certificate (relocated_subterm_certificates defs ctx t).
Qed.

(** Payloads and annotations can themselves contain translated fixpoints.
    The outer application spine still carries the original source checks. *)
Fixpoint relocated_translated_spine_subterms (defs : mfixpoint) (ctx : context)
    depth σ (t translated : term) : Type :=
  match t, translated with
  | tRel _, tRel _ => True
  | tApp _ _ _ _ _ fn _, tApp _ _ _ dom cod compiled arg =>
    certificate defs ctx depth (inst σ dom) [] ×
    recursive_calls_exposed ctx #|defs| (lift_rargs 1 (method_args defs ctx depth))
      (1 + depth) (inst (up 1 σ) cod) [] ×
    certificate defs ctx depth (inst σ arg) [] ×
    relocated_translated_spine_subterms defs ctx depth σ fn compiled
  | tUp _ _ fn, tUp _ _ compiled => relocated_translated_spine_subterms defs ctx depth σ fn compiled
  | tUpA _ _ fn, tUpA arity _ compiled =>
    certificate defs ctx depth (inst σ arity) [] ×
    relocated_translated_spine_subterms defs ctx depth σ fn compiled
  | _, _ => certificate defs ctx depth (inst σ translated) []
  end.

Lemma recursive_application_exposed_after_translation Σ (defs : mfixpoint) Δ ctx depth σ t translated
    original trailing transformed :
  translate_fixpoints encode_fix Σ t = Some translated ->
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  constructor_field_relocation Δ ctx depth σ ->
  guard_fix_body_spine #|defs| defs 0 Δ (annotation_skeleton t)
    (map annotation_skeleton (original ++ trailing)) ->
  check_recursive_app_syntax_spine (map rarg defs) #|Δ| t
    (map (raw_field_head #|Δ|) original) ->
  relocated_spine_agreement Δ ctx depth σ original transformed ->
  relocated_translated_spine_subterms defs ctx depth σ t translated ->
  certificate defs ctx depth (inst σ translated) transformed.
Proof.
  intros translated_term moved fields shaped raw agrees parts.
  revert translated original trailing transformed translated_term shaped raw agrees parts.
  induction t; intros translated original trailing transformed translated_term shaped raw agrees parts;
    try solve [apply (recursive_calls_exposed_append _ _ _ _ _ [] transformed); exact parts].
  { cbn [translate_fixpoints] in translated_term. injection translated_term as <-.
    eapply relocated_recursive_call_exposed_at_rel; eassumption. }
  { cbn [translate_fixpoints] in translated_term.
    destruct (translate_fixpoints encode_fix Σ t) as [compiled|] eqn:compiled_at;
      cbn [option_map obind] in translated_term; [|discriminate].
    injection translated_term as <-. cbn [inst recursive_calls_exposed].
    apply (IHt compiled [] (original ++ trailing) []); try eassumption; try reflexivity.
    apply relocated_spine_empty. }
  { cbn [translate_fixpoints] in translated_term.
    destruct (translate_fixpoints encode_fix Σ t1) as [dom|] eqn:dom_at; [|discriminate].
    destruct (translate_fixpoints encode_fix Σ t2) as [cod|] eqn:cod_at; [|discriminate].
    destruct (translate_fixpoints encode_fix Σ t3) as [compiled|] eqn:fn_at; [|discriminate].
    destruct (translate_fixpoints encode_fix Σ t4) as [arg|] eqn:arg_at; [|discriminate].
    injection translated_term as <-. cbn [relocated_translated_spine_subterms] in parts.
    destruct parts as [dom_exposed [cod_exposed [arg_exposed fn_exposed]]].
    cbn [inst recursive_calls_exposed]. split; [exact dom_exposed|].
    split; [exact cod_exposed|]. split; [exact arg_exposed|].
    cbn [annotation_skeleton guard_fix_body_spine] in shaped.
    cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
    move/andP: shaped => [_ fn_shape]. move/andP: raw => [_ fn_raw].
    apply (IHt3 compiled (t4 :: original) trailing); try eassumption; try reflexivity.
    eapply relocated_spine_push; [exact fields|exact agrees| |reflexivity].
    exact (proj1 (translate_recursive_spine _ _ _ arg_at) _). }
  { cbn [translate_fixpoints] in translated_term.
    destruct (translate_fixpoints encode_fix Σ t1) as [compiled_arity|] eqn:arity_at; [|discriminate].
    destruct (translate_fixpoints encode_fix Σ t2) as [compiled|] eqn:fn_at; [|discriminate].
    injection translated_term as <-. cbn [relocated_translated_spine_subterms] in parts.
    destruct parts as [arity_exposed fn_exposed].
    cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
    have pending_same := relocated_pending_arguments (map rarg defs) #|Δ| (depth + #|ctx|) compiled σ
      ltac:(now rw length_map).
    rw (proj2 (translate_recursive_spine _ _ _ fn_at)) in pending_same.
    destruct (recursive_call_arguments_needed (map rarg defs) #|Δ| t2)
      as [[|needed]|] eqn:pending.
    1,3: cbn [inst recursive_calls_exposed]; rw recursive_arguments_needed_method_arguments pending_same;
      split; [exact arity_exposed|]; eapply (IHt2 compiled [] (original ++ trailing) []);
      [first [exact fn_at|reflexivity]|exact shaped|exact raw|apply relocated_spine_empty|exact fn_exposed].
    move/andP: raw => [/andP [shape_arity enough] fn_raw].
    rw length_map in enough. apply Nat.leb_le in enough.
    have enough_args : S needed <= #|transformed| by
      (destruct agrees as [size _]; lia).
    pose (rargs := method_args defs ctx depth).
    have normalize : recursive_arguments_needed rargs (inst σ compiled) = Some (S needed)
      by (unfold rargs; now rw recursive_arguments_needed_method_arguments pending_same).
    set replaced := substitute_reccall rargs (lift_context #|defs| 0 ctx) depth (inst σ compiled_arity) [].
    have compiled_arity_shape : check_arity_prefix (S needed) compiled_arity by
      now rw (translate_check_arity_prefix _ _ _ arity_at).
    have instantiated_arity := check_arity_prefix_instantiated _ σ _ compiled_arity_shape.
    have shape_replaced : check_arity_prefix (S needed) replaced.
    { destruct (check_arity_prefix_replace rargs (lift_context #|defs| 0 ctx) depth (S needed) (inst σ compiled_arity))
        as [same|invalid]; [unfold replaced; now rw same|congruence]. }
    destruct (PCUICFixPremGuardLemmas.RecursiveApplicationSyntax.check_arity_prefix_spec _ _ shape_replaced)
      as [conclusion [arity_concl enough_products]].
    eapply (recursively_applied_arity_lift_exposes_calls _ _ _ _ (inst σ compiled_arity) _ (inst σ compiled));
      [exact arity_exposed|exact normalize|exact arity_concl|exact enough_products|exact enough_args|].
    apply (IHt2 compiled (firstn (S needed) original) (skipn (S needed) original ++ trailing)).
    - first [exact fn_at|reflexivity].
    - rw List.app_assoc firstn_skipn. exact shaped.
    - now rw firstn_map in fn_raw.
    - now apply relocated_spine_firstn.
    - exact fn_exposed. }
Qed.

(** Raw structural field provenance for applications of the recursive block.
    While pushing an arity lift, only the argument values and their order
    matter for this check. Cached case contexts do not contain ambient terms. *)
Fixpoint recursive_calls_use_fields (fields count : nat) (rargs : list (nat * nat))
    (depth : nat) (t : term) (spine : list term) {struct t} : Type :=
  let check := recursive_calls_use_fields fields count rargs depth in
  let under k := recursive_calls_use_fields fields count (lift_rargs k rargs) (k + depth) in
  match t with
  | tRel index =>
      if outside_recursive_block count (depth + fields) index then True else
        exists rarg structural field,
          lookup_recarg index rargs = Some rarg /\
          nth_error spine rarg = Some structural /\
          raw_field_head (depth + fields) structural = Some field /\ depth <= field
  | tApp _ _ _ a b f x => check a [] × under 1 b [] × check x [] × check f (x :: spine)
  | tUp _ _ a => check a []
  | tUpA arity _ f =>
      check arity [] ×
      match recursive_arguments_needed rargs f with
      | Some (S _ as needed) =>
          is_true (check_arity_prefix needed arity) ×
          (needed <= #|spine|) × check f (firstn needed spine)
      | _ => check f []
      end
  | tProd _ _ _ a b => check a [] × under 1 b []
  | tLambda _ _ _ a b f => check a [] × under 1 b [] × under 1 f []
  | tLetIn _ _ v a f b => check v [] × check a [] × under 1 f [] × under 1 b []
  | tCase _ p c branches =>
      list_scope (fun t => check t []) p.(pparams) ×
      list_scope (fun t => check t []) p.(pindices) ×
      under #|p.(pcontext)| p.(preturn) [] × check c [] ×
      list_scope (fun br =>
        match br with {| bcontext := ctx; bbody := body |} => under #|ctx| body [] end) branches
  | tProj _ _ pars _ c => list_scope (fun t => check t []) pars × check c []
  | tInd _ _ args | tConstruct _ _ _ args | tEvar _ args => list_scope (fun t => check t []) args
  | tFix defs _ | tCoFix defs _ =>
      list_scope (fun d =>
        match d with {| dtype := ty; dbody := body |} => check ty [] × under #|defs| body [] end) defs
  | tPrim p =>
      match p.π2 return Type with
      | primArrayModel a =>
          match a with {| array_type := ty; array_default := d; array_value := entries |} =>
            check ty [] × check d [] × list_scope (fun t => check t []) entries
          end
      | _ => unit
      end
  | tStr _ _ t => check t []
  | tNat _ _ | tVar _ | tSort _ | tConst _ _ => True
  end.

Lemma raw_recursive_leaf_relocated (defs : mfixpoint) Δ ctx depth index new_index
    σ original trailing translated :
  recursive_binder_relocation #|defs| #|Δ| (depth + #|ctx|) σ ->
  constructor_field_relocation Δ ctx depth σ ->
  σ index = tRel new_index ->
  guard_fix_body_spine #|defs| defs 0 Δ (tRel index)
    (map annotation_skeleton (original ++ trailing)) ->
  check_recursive_app_syntax_spine (map rarg defs) #|Δ| (tRel index)
    (map (raw_field_head #|Δ|) original) ->
  map (raw_field_head #|Δ|) original = map (raw_field_head #|Δ|) translated ->
  recursive_calls_use_fields #|ctx| #|defs| (method_recursive_arguments (map rarg defs) (depth + #|ctx|))
    depth (tRel new_index) (map (inst σ) translated).
Proof.
  intros relocation fields new_at shape raw heads.
  cbn [recursive_calls_use_fields].
  destruct (outside_recursive_block _ _ _) eqn:new_inside; [exact I|].
  destruct relocation as [inside_image outside_image].
  have old_inside : outside_recursive_block #|defs| #|Δ| index = false.
  { destruct (outside_recursive_block #|defs| #|Δ| index) eqn:old; [|reflexivity].
    have impossible := outside_image _ old.
    rw new_at in impossible. cbn [annotation_free_vars] in impossible.
    now rw new_inside in impossible. }
  have old_in_map : outside_recursive_block #|map rarg defs| #|Δ| index = false by now rw length_map.
  destruct (recursive_argument_position_some_inside _ _ _ old_in_map) as [selected selected_at].
  cbn [check_recursive_app_syntax_spine check_recursive_app_syntax_spine_with_fixed] in raw.
  rw selected_at in raw.
  cbn [seq forallb andb] in raw. rw nth_error_map in raw.
  destruct (nth_error original selected) as [source|] eqn:source_at; [|discriminate].
  cbn [option_map] in raw.
  destruct (raw_field_head #|Δ| source) as [field_index|] eqn:field; [|discriminate raw].
  have selected_struct : is_fix_struct #|defs| defs Δ index = Some selected.
  { unfold is_fix_struct, recursive_argument_position in *. rw length_map in selected_at.
    destruct ((_ <=? index) && (index <? _)); [|discriminate selected_at].
    now rw nth_error_map in selected_at; destruct (nth_error defs _). }
  cbn [guard_fix_body_spine] in shape. rw selected_struct in shape.
  cbn [check_fixed_prefix seq andb] in shape.
  rw nth_error_map (nth_error_app1 _ trailing (nth_error_Some_length source_at)) source_at /= in shape.
  rw (raw_field_head_tag _ _ _ _ field) in shape.
  destruct (nth_error Δ field_index) as [[d tag]|] eqn:field_at; [|discriminate shape].
  destruct tag; try discriminate shape.
  destruct (relocate_field _ _ _ _ fields _ _ field_at) as (field' & moved_field & bound).
  have mapped := f_equal (fun l => nth_error l selected) heads.
  cbn beta in mapped. rw !nth_error_map source_at /= field in mapped.
  destruct (nth_error translated selected) as [target|] eqn:target_at; [|discriminate].
  cbn [option_map] in mapped.
  have target_head : raw_field_head #|Δ| target = Some field_index by congruence.
  exists selected, (inst σ target), field'. repeat split; try lia.
  - rw lookup_method_recursive_arguments.
    have bounds : #|Δ| <= index < #|Δ| + #|defs|.
    { unfold outside_recursive_block in old_inside.
      destruct (Nat.ltb_spec index #|Δ|); [discriminate|].
      destruct (Nat.leb_spec (#|Δ| + #|defs|) index); [discriminate|lia]. }
    have located := inside_image _ bounds. rw new_at in located. injection located as ->.
    replace index with (#|Δ| + (index - #|Δ|)) in selected_at at 1 by lia.
    now rw !recursive_argument_position_offset in selected_at |- *.
  - now rw nth_error_map target_at.
  - exact (inst_raw_field_head _ _ _ _ _ _ target_head moved_field (proj2 bound)).
Qed.

*)

(* Earlier proof fragments for preserving outer calls during nested fixpoint
   encoding. These cover binder removal, field relocation, and construction of
   the recursive-call certificate. The arity-lift cases still use the former
   encoder and need to be adapted.

(** Lowering past an inner block preserves references into the ambient
    recursive block. A surviving reference to the removed block can only
    reach the tracked window if there are no intervening binders. *)
Lemma lower_recursive_binders_outer_position inner local between offset :
  shiftn local (fun i => i - inner) (local + inner + between + offset) =
  local + between + offset.
Proof.
  unfold shiftn. rw (proj2 (Nat.ltb_ge (local + inner + between + offset) local) ltac:(lia)). lia.
Qed.

Lemma lower_recursive_binders_preserves_outer_scope inner local between outer i :
  (0 < between \/ outside_recursive_block inner local i) ->
  outside_recursive_block outer (local + inner + between) i ->
  outside_recursive_block outer (local + between) (shiftn local (fun j => j - inner) i).
Proof.
  unfold outside_recursive_block, shiftn.
  destruct (Nat.ltb_spec i local) as [below|above].
  - intros _ _. apply/orP; left; apply Nat.ltb_lt; lia.
  - move=> safe /orP [before|after]; apply/orP.
    + left. apply Nat.ltb_lt in before. apply Nat.ltb_lt.
      move: safe => [positive|/orP [impossible|over]].
      * lia.
      * discriminate impossible.
      * apply Nat.leb_le in over. lia.
    + right. apply Nat.leb_le in after. apply Nat.leb_le. lia.
Qed.

Definition raw_field_renaming count fields depth fields' depth' f : Prop :=
  recursive_binder_relocation count (depth + fields) (depth' + fields') (ren f) /\
  forall i, depth <= i < depth + fields -> depth' <= f i < depth' + fields'.

Local Lemma raw_field_renaming_under count fields depth fields' depth' f extra :
  raw_field_renaming count fields depth fields' depth' f ->
  raw_field_renaming count fields (extra + depth) fields' (extra + depth') (shiftn extra f).
Proof.
  intros [recursion fields_preserved]. split.
  - rw -!Nat.add_assoc.
    destruct (recursive_binder_relocation_under _ _ _ _ extra recursion) as [relocate outside].
    constructor; intros i condition; rw -(ren_shiftn extra f i); eauto.
  - intros i field. unfold shiftn.
    rw (proj2 (Nat.ltb_ge i extra) ltac:(lia)).
    pose proof (fields_preserved (i - extra) ltac:(lia)). lia.
Qed.

Local Lemma raw_field_head_rename_at fields depth fields' depth' t index f :
  (forall i, depth <= i < depth + fields -> depth' <= f i < depth' + fields') ->
  raw_field_head (depth + fields) t = Some index -> depth <= index ->
  raw_field_head (depth' + fields') (rename f t) = Some (f index) /\ depth' <= f index.
Proof.
  intros preserves. induction t; cbn [rename raw_field_head]; try discriminate.
  - destruct (Nat.ltb_spec n (depth + fields)) as [inside|outside]; [|discriminate].
    intros [= <-] field.
    destruct (preserves _ (conj field inside)) as [below above].
    now rw (proj2 (Nat.ltb_lt _ _) above).
  - exact IHt3.
Qed.

Lemma recursive_calls_use_fields_rename rargs fields depth fields' depth' f t spine :
  raw_field_renaming #|rargs| fields depth fields' depth' f ->
  recursive_calls_use_fields fields #|rargs| (method_recursive_arguments rargs (depth + fields)) depth t spine ->
  recursive_calls_use_fields fields' #|rargs| (method_recursive_arguments rargs (depth' + fields')) depth'
    (rename f t) (map (rename f) spine).
Proof.
  induction t in fields, depth, fields', depth', f, spine |- * using term_forall_list_ind;
    intros moves cert; cbn [rename recursive_calls_use_fields] in cert |- *.
  all: try solve [exact cert | eapply IHt; eassumption].
  all: try solve [exact (IHt _ _ _ _ f [] moves cert)].
  all: rw ?lift_method_recursive_arguments ?Nat.add_assoc in cert |- *.
  all: try solve [
    repeat match goal with h : _ × _ |- _ => destruct h end;
    repeat split;
    first [eapply IHt1 | eapply IHt2 | eapply IHt3 | eapply IHt4];
    first [exact moves | eapply raw_field_renaming_under; exact moves | assumption]].
  all: try solve [apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros a [ih ha]; exact (ih _ _ _ _ _ [] moves ha)].
  - destruct moves as [moves field_moves].
    destruct (outside_recursive_block #|rargs| (depth + fields) n) eqn:outside.
    + pose proof (no_extra_recursion _ _ _ _ moves n outside) as moved_scope.
      cbn [ren annotation_free_vars] in moved_scope. now rw moved_scope.
    + destruct cert as (rarg & structural & field & lookup & at_arg & raw & field_bound).
      destruct (raw_field_head_rename_at _ _ _ _ _ _ _ field_moves raw field_bound) as [new_field lower].
      rw lookup_method_recursive_arguments in lookup.
      have same_position : recursive_argument_position rargs (depth' + fields') (f n) =
          recursive_argument_position rargs (depth + fields) n.
      { have same := relocated_pending_arguments _ _ _ (tRel n) _ moves.
        cbn [inst recursive_call_arguments_needed ren] in same.
        rw lookup in same. destruct (recursive_argument_position rargs (depth' + fields') (f n)) as [r|] eqn:pos.
        all: cbn [option_map] in same; congruence. }
      have inside : outside_recursive_block #|rargs| (depth' + fields') (f n) = false.
      { destruct (outside_recursive_block #|rargs| (depth' + fields') (f n)) eqn:new_scope; [|reflexivity].
        apply recursive_argument_position_outside_iff in new_scope.
        now rw same_position lookup in new_scope. }
      rw inside. exists rarg, (rename f structural), (f field).
      rw lookup_method_recursive_arguments same_position lookup nth_error_map at_arg.
      now repeat split.
  - destruct cert as [a b]. split.
    + exact (IHt1 _ _ _ _ f [] moves a).
    + exact (IHt2 _ _ _ _ _ [] (raw_field_renaming_under _ _ _ _ _ _ 1 moves) b).
  - destruct cert as [a [b body]]. split.
    + exact (IHt1 _ _ _ _ f [] moves a).
    + have moved := raw_field_renaming_under _ _ _ _ _ _ 1 moves.
      split; [exact (IHt2 _ _ _ _ _ [] moved b)|exact (IHt3 _ _ _ _ _ [] moved body)].
  - destruct cert as [v [a [b ty]]].
    have moved := raw_field_renaming_under _ _ _ _ _ _ 1 moves.
    split; [exact (IHt1 _ _ _ _ f [] moves v)|]. split; [exact (IHt2 _ _ _ _ f [] moves a)|].
    split; [exact (IHt3 _ _ _ _ _ [] moved b)|exact (IHt4 _ _ _ _ _ [] moved ty)].
  - destruct cert as [a [b [x h]]]. split; [exact (IHt1 _ _ _ _ f [] moves a)|].
    split; [exact (IHt2 _ _ _ _ _ [] (raw_field_renaming_under _ _ _ _ _ _ 1 moves) b)|].
    split; [exact (IHt4 _ _ _ _ f [] moves x)|]. exact (IHt3 _ _ _ _ _ (_ :: spine) moves h).
  - destruct X as [params [indices [_ ret]]].
    destruct cert as [params_cert [indices_cert [ret_cert [discr_cert branches_cert]]]].
    cbn [map_predicate_shift pparams pindices pcontext preturn].
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact params|exact (list_scope_All _ _ params_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert). }
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact indices|exact (list_scope_All _ _ indices_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert). }
    split; [exact (ret _ _ _ _ _ [] (raw_field_renaming_under _ _ _ _ _ _ _ moves) ret_cert)|].
    split; [exact (IHt _ _ _ _ f [] moves discr_cert)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X0|exact (list_scope_All _ _ branches_cert)]|].
    intros [ctx body] [[_ ih] body_cert].
    cbn [map_branch_shift bcontext bbody] in *.
    rw !lift_method_recursive_arguments !Nat.add_assoc in body_cert |- *.
    exact (ih _ _ _ _ _ [] (raw_field_renaming_under _ _ _ _ _ _ _ moves) body_cert).
  - destruct cert as [params_cert discr]. split; [|exact (IHt _ _ _ _ f [] moves discr)].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ params_cert)]|].
    intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert).
  - rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    rw ?lift_method_recursive_arguments ?Nat.add_assoc in cb |- *;
    split; [exact (ihty _ _ _ _ f [] moves ct)|
      exact (ihbody _ _ _ _ _ [] (raw_field_renaming_under _ _ _ _ _ _ _ moves) cb)].
  - rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    rw ?lift_method_recursive_arguments ?Nat.add_assoc in cb |- *;
    split; [exact (ihty _ _ _ _ f [] moves ct)|
      exact (ihbody _ _ _ _ _ [] (raw_field_renaming_under _ _ _ _ _ _ _ moves) cb)].
  - destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, cert |- *.
    destruct X as [ihty [ihdefault ihentries]].
    destruct cert as [ct [cd ce]].
    split; [exact (ihty _ _ _ _ f [] moves ct)|].
    split; [exact (ihdefault _ _ _ _ f [] moves cd)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact ihentries|exact (list_scope_All _ _ ce)]|].
    intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert).
  - destruct cert as [arity fn].
    split; [exact (IHt1 _ _ _ _ f [] moves arity)|].
    have [recursion _] := moves.
    have pending := relocated_pending_arguments _ _ _ t2 _ recursion.
    rw -rename_inst in pending.
    rw !recursive_arguments_needed_method_arguments in fn |- *.
    rw pending. destruct (recursive_call_arguments_needed rargs (depth + fields) t2)
      as [[|needed]|]; try exact (IHt2 _ _ _ _ f [] moves fn).
    destruct fn as [shape [length enough]].
    split.
    + rw rename_inst. now apply check_arity_prefix_instantiated.
    + split; [now rw length_map|].
      rw firstn_map. exact (IHt2 _ _ _ _ f _ moves enough).
Qed.

Lemma lower_recursive_binders_raw_fields outer fields inner local between :
  0 < between + fields ->
  raw_field_renaming outer fields (local + inner + between) fields (local + between)
    (shiftn local (fun i => i - inner)).
Proof.
  intro intervening. split.
  - constructor.
    + intros i within.
      unfold ren, shiftn.
      rw (proj2 (Nat.ltb_ge i local) ltac:(lia)).
      f_equal. lia.
    + intros i outside. cbn [ren annotation_free_vars].
      replace (local + between + fields) with (local + (between + fields)) by lia.
      apply lower_recursive_binders_preserves_outer_scope; [now left|].
      now replace (local + inner + (between + fields)) with (local + inner + between + fields) by lia.
  - intros i field. unfold shiftn.
    rw (proj2 (Nat.ltb_ge i local) ltac:(lia)). lia.
Qed.

Lemma recursive_calls_use_fields_expose (ctx : context) rargs depth t values spine :
  let keys := method_recursive_arguments rargs (depth + #|ctx|) in
  map aa_arg spine =
    map (fun t => substitute_reccall keys (lift_context #|rargs| 0 ctx) depth t []) values ->
  recursive_calls_use_fields #|ctx| #|rargs| keys depth t values ->
  recursive_calls_exposed ctx #|rargs| keys depth t spine.
Proof.
  cbn zeta.
  induction t in depth, values, spine |- * using term_forall_list_ind;
    intros aligned cert; cbn [recursive_calls_use_fields recursive_calls_exposed] in cert |- *;
    try solve [exact cert | exact (IHt _ [] [] eq_refl cert)].
  all: rw ?lift_method_recursive_arguments ?Nat.add_assoc in cert |- *.
  all: try solve [apply list_scope_of_All;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros node [ih cert_node]; exact (ih _ [] [] eq_refl cert_node)].
  - destruct (outside_recursive_block _ _ _); [exact I|].
    destruct cert as (rarg & field_arg & field & lookup & arg_at & raw & lower).
    have upper : field < depth + #|ctx| by exact (proj2 (raw_field_head_decompose _ _ _ raw)).
    have not_recursive : lookup_recarg field (method_recursive_arguments rargs (depth + #|ctx|)) = None.
    { rw lookup_method_recursive_arguments. now apply recursive_argument_position_none_below. }
    destruct (raw_field_head_replace _ (lift_context #|rargs| 0 ctx) depth _ _ _ raw not_recursive)
      as [args rebuilt].
    have spine_args := f_equal (fun l => nth_error l rarg) aligned.
    cbn beta in spine_args. rw !nth_error_map arg_at in spine_args.
    destruct (nth_error spine rarg) as [arg|] eqn:processed; [|discriminate].
    cbn [option_map] in spine_args.
    exists rarg, arg, (field - depth), args. repeat split; try lia; try assumption.
    replace (depth + (field - depth)) with field by lia.
    injection spine_args as arg_eq. now rw arg_eq.
  - destruct cert as [a b]. split; [exact (IHt1 _ [] [] eq_refl a)|exact (IHt2 _ [] [] eq_refl b)].
  - destruct cert as [a [b body]]. split; [exact (IHt1 _ [] [] eq_refl a)|].
    split; [exact (IHt2 _ [] [] eq_refl b)|exact (IHt3 _ [] [] eq_refl body)].
  - destruct cert as [v [a [b ty]]]. split; [exact (IHt1 _ [] [] eq_refl v)|].
    split; [exact (IHt2 _ [] [] eq_refl a)|].
    split; [exact (IHt3 _ [] [] eq_refl b)|exact (IHt4 _ [] [] eq_refl ty)].
  - destruct cert as [a [b [x h]]]. split; [exact (IHt1 _ [] [] eq_refl a)|].
    split; [exact (IHt2 _ [] [] eq_refl b)|]. split; [exact (IHt4 _ [] [] eq_refl x)|].
    apply (IHt3 _ (t4 :: values)); [cbn [map aa_arg]; now rw aligned|exact h].
  - destruct X as [params [indices [_ ret]]].
    destruct cert as [params_cert [indices_cert [ret_cert [discr_cert branches_cert]]]].
    split.
    { apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact params|exact (list_scope_All _ _ params_cert)]|].
      intros node [ih cert_node]. exact (ih _ [] [] eq_refl cert_node). }
    split.
    { apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact indices|exact (list_scope_All _ _ indices_cert)]|].
      intros node [ih cert_node]. exact (ih _ [] [] eq_refl cert_node). }
    split; [exact (ret _ [] [] eq_refl ret_cert)|].
    split; [exact (IHt _ [] [] eq_refl discr_cert)|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X0|exact (list_scope_All _ _ branches_cert)]|].
    intros [ctx' body] [[_ ih] body_cert].
    cbn beta. rw !lift_method_recursive_arguments !Nat.add_assoc in body_cert |- *.
    exact (ih _ [] [] eq_refl body_cert).
  - destruct cert as [params discr]. split; [|exact (IHt _ [] [] eq_refl discr)].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ params)]|].
    intros node [ih cert_node]. exact (ih _ [] [] eq_refl cert_node).
  - apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|].
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]].
    cbn beta. rw ?lift_method_recursive_arguments ?Nat.add_assoc in cb |- *.
    split; [exact (ihty _ [] [] eq_refl ct)|exact (ihbody _ [] [] eq_refl cb)].
  - apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|].
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]].
    cbn beta. rw ?lift_method_recursive_arguments ?Nat.add_assoc in cb |- *.
    split; [exact (ihty _ [] [] eq_refl ct)|exact (ihbody _ [] [] eq_refl cb)].
  - destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, cert |- *.
    destruct X as [ihty [ihdefault ihentries]].
    destruct cert as [ct [cd ce]].
    split; [exact (ihty _ [] [] eq_refl ct)|]. split; [exact (ihdefault _ [] [] eq_refl cd)|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact ihentries|exact (list_scope_All _ _ ce)]|].
    intros node [ih cert_node]. exact (ih _ [] [] eq_refl cert_node).
  - destruct cert as [arity fn].
    split; [exact (IHt1 _ [] [] eq_refl arity)|].
    destruct (recursive_arguments_needed _ t2) as [[|needed]|];
      try exact (IHt2 _ [] [] eq_refl fn).
    destruct fn as [shape [arity_length f]].
    have enough : S needed <= #|spine|.
    { have length_eq := f_equal (@length term) aligned. now rw !length_map in length_eq; lia. }
    set (arity' := substitute_reccall _ _ _ t1 []).
    have shape' : check_arity_prefix (S needed) arity'.
    { destruct (check_arity_prefix_replace (method_recursive_arguments rargs (depth + #|ctx|))
        (lift_context #|rargs| 0 ctx) depth (S needed) t1) as [same|invalid].
      - unfold arity'. now rw same.
      - congruence. }
    destruct (PCUICFixPremGuardLemmas.RecursiveApplicationSyntax.check_arity_prefix_spec _ _ shape')
      as [conclusion [arity_concl products]].
    destruct (consume_arity_arguments_exposes_prefix _ _ _ _ arity_concl products enough)
      as (prefix & residual & trailing & normalized & prefix_values & _).
    rewrite normalized. apply (IHt2 _ (firstn (S needed) values) prefix); [|exact f].
    now rw prefix_values -firstn_map aligned firstn_map.
Qed.
*)

(** Lift a map of recursive variables or structural fields under binders. *)
Definition under_call_binders {A : Type} (k : nat) (missing : A) (m : nat -> A)
    : nat -> A :=
  fun i => if i <? k then missing else m (i - k).

Fixpoint recursive_field_head (t : term) : option nat :=
  match t with
  | tRel i => Some i
  | tApp _ _ _ _ _ f _ => recursive_field_head f
  | _ => None
  end.

(** The applications of tracked recursive functions supply their structural
    arguments, with the original field variables at the heads of those arguments. *)
Fixpoint recursive_calls_use_fields (rarg_of : nat -> option nat)
    (is_field : nat -> bool) (t : term) (spine : list term) {struct t} : Type :=
  let check := recursive_calls_use_fields rarg_of is_field in
  let under k := recursive_calls_use_fields
    (under_call_binders k None rarg_of) (under_call_binders k false is_field) in
  match t with
  | tRel index =>
      match rarg_of index with
      | None => True
      | Some rarg =>
          exists structural field,
            nth_error spine rarg = Some structural /\
            recursive_field_head structural = Some field /\ is_field field
      end
  | tApp _ _ _ a b f x => check a [] × under 1 b [] × check x [] × check f (x :: spine)
  | tUp _ _ a => check a []
  | tUpA arity _ f => check arity [] × check f []
  | tProd _ _ _ a b => check a [] × under 1 b []
  | tLambda _ _ _ a b f => check a [] × under 1 b [] × under 1 f []
  | tLetIn _ _ v a f b => check v [] × check a [] × under 1 f [] × under 1 b []
  | tCase _ p c branches =>
      list_scope (fun t => check t []) p.(pparams) ×
      list_scope (fun t => check t []) p.(pindices) ×
      under #|p.(pcontext)| p.(preturn) [] × check c [] ×
      list_scope (fun br =>
        match br with {| bcontext := ctx; bbody := body |} => under #|ctx| body [] end) branches
  | tProj _ _ pars _ c => list_scope (fun t => check t []) pars × check c []
  | tInd _ _ args | tConstruct _ _ _ args | tEvar _ args => list_scope (fun t => check t []) args
  | tFix defs _ | tCoFix defs _ =>
      list_scope (fun d =>
        match d with {| dtype := ty; dbody := body |} => check ty [] × under #|defs| body [] end) defs
  | tPrim p =>
      match p.π2 return Type with
      | primArrayModel a =>
          match a with {| array_type := ty; array_default := d; array_value := entries |} =>
            check ty [] × check d [] × list_scope (fun t => check t []) entries
          end
      | _ => unit
      end
  | tStr _ _ t => check t []
  | tNat _ _ | tVar _ | tSort _ | tConst _ _ => True
  end.

Lemma lookup_recarg_absent i rargs :
  (forall j rarg, In (j, rarg) rargs -> j <> i) ->
  lookup_recarg i rargs = None.
Proof.
  induction rargs as [|[found rarg] rargs ih]; cbn [lookup_recarg]; intros absent.
  - reflexivity.
  - destruct (i == found) eqn:test.
    + apply eqb_eq in test. subst found.
      exfalso. apply (absent i rarg); [left|]; reflexivity.
    + apply ih. intros j key hk. apply (absent j key). now right.
Qed.

Lemma lookup_recarg_at i rargs position rarg :
  nth_error rargs position = Some (i, rarg) ->
  (forall earlier rarg', earlier < position ->
    nth_error rargs earlier <> Some (i, rarg')) ->
  lookup_recarg i rargs = Some rarg.
Proof.
  induction rargs as [|[found arg] rest ih] in position |- *.
  - destruct position; discriminate.
  - destruct position as [|position]; cbn [lookup_recarg nth_error].
    + intros pair _. inversion pair; subst. now rw eqb_refl.
    + intros success unique.
      destruct (i == found) eqn:test.
      * apply eqb_eq in test. subst found.
        exfalso. apply (unique 0 arg); [lia|reflexivity].
      * apply (ih position); [exact success|].
        intros earlier arg' lt. apply (unique (S earlier) arg'). lia.
Qed.

Lemma lookup_method_recursive_arguments (defs : list nat) depth index :
  lookup_recarg index
    (method_recursive_arguments defs depth) =
  recursive_argument_position defs depth index.
Proof.
  unfold recursive_argument_position, method_recursive_arguments.
  destruct ((depth <=? index) && (index <? depth + #|defs|)) eqn:window.
  - move/andP: window => [/Nat.leb_le above /Nat.ltb_lt below].
    set (position := #|defs| - 1 - (index - depth)).
    assert (hposition : position < #|defs|) by (unfold position; lia).
    destruct (nth_error defs position) eqn:found; [|apply nth_error_None in found; lia].
    cbn [option_map]. eapply lookup_recarg_at with (position := position).
    + rw nth_error_mapi found. cbn [option_map]. f_equal. f_equal.
      unfold position. lia.
    + intros earlier arg' lt. rw nth_error_mapi.
      destruct (nth_error defs earlier) eqn:earlier_at; [|discriminate].
      intros pair. injection pair as same _. unfold position in *. lia.
  - apply lookup_recarg_absent. intros j rarg' hin same; subst j.
    destruct (In_nth_error _ _ hin) as [position found].
    rw nth_error_mapi in found.
    destruct (nth_error defs position) eqn:pos_at; [|discriminate].
    cbn [option_map] in found.
    injection found as hj _.
    have pos := nth_error_Some_length pos_at.
    assert ((depth <=? index) && (index <? depth + #|defs|) = true) as inside.
    2: congruence.
    apply/andP. split; [apply Nat.leb_le; lia|].
    apply/Nat.ltb_lt. lia.
Qed.


Lemma substitute_reccall_nonrecursive_head rargs ctx depth t spine index :
  lookup_recarg index rargs = None ->
  (decompose_app t).1 = tRel index ->
  (decompose_app (substitute_reccall rargs ctx depth t spine)).1 = tRel index.
Proof.
  induction t in spine |- *; intros nonrecursive head;
    try discriminate head.
  - cbn [decompose_app decompose_app_rec fst] in head.
    inversion head; subst n.
    cbn [substitute_reccall]. rw nonrecursive. cbn [bind].
    now rw decompose_app_mkApps.
  - eapply IHt3; [exact nonrecursive|].
    unfold decompose_app in head |- *.
    cbn [decompose_app_rec] in head.
    now rw fst_decompose_app_rec in head.
Qed.


Lemma lift_method_recursive_arguments rargs depth n :
  lift_rargs n (method_recursive_arguments rargs depth) =
  method_recursive_arguments rargs (n + depth).
Proof.
  unfold lift_rargs, method_recursive_arguments.
  rw map_mapi. apply mapi_ext. cbn. intros i rarg. f_equal. lia.
Qed.

Lemma raw_field_head_decompose d t i :
  raw_field_head d t = Some i ->
  (decompose_app t).1 = tRel i /\ i < d.
Proof.
  induction t; cbn [raw_field_head]; intros head; try discriminate.
  - destruct (n <? d) eqn:below; [|discriminate].
    injection head as <-. split; [reflexivity|now apply Nat.ltb_lt].
  - unfold decompose_app. cbn [decompose_app_rec].
    rw fst_decompose_app_rec. now apply IHt3.
Qed.

Lemma raw_field_head_replace rargs ctx depth d t i :
  raw_field_head d t = Some i ->
  lookup_recarg i rargs = None ->
  exists args,
    decompose_app (substitute_reccall rargs ctx depth t []) = (tRel i, args).
Proof.
  intros field local.
  destruct (raw_field_head_decompose _ _ _ field) as [head _].
  have preserved := substitute_reccall_nonrecursive_head rargs ctx depth t [] i local head.
  destruct (decompose_app (substitute_reccall rargs ctx depth t [])) as [f args].
  cbn in preserved. subst f. now exists args.
Qed.

Lemma raw_field_head_tag d (Δ : subterm_context) t i :
  raw_field_head d t = Some i ->
  direct_subterm_spec Δ (annotation_skeleton t) =
  match nth_error Δ i with
  | Some (_, tag) => tag
  | None => NotSubterm
  end.
Proof.
  induction t; cbn [raw_field_head]; intros head; try discriminate.
  - destruct (n <? d); [|discriminate]. injection head as <-. reflexivity.
  - cbn [annotation_skeleton direct_subterm_spec]. now apply IHt3.
Qed.

Lemma recursive_argument_position_none_below rargs depth i :
  i < depth ->
  recursive_argument_position rargs depth i = None.
Proof.
  intro below. unfold recursive_argument_position.
  now rw (proj2 (Nat.leb_gt _ _) below).
Qed.

Lemma recursive_argument_position_some_inside rargs depth i :
  outside_recursive_block #|rargs| depth i = false ->
  exists position, recursive_argument_position rargs depth i = Some position.
Proof.
  unfold outside_recursive_block, recursive_argument_position.
  intros outside.
  apply orb_false_iff in outside as [lower upper].
  apply Nat.ltb_ge in lower.
  apply Nat.leb_gt in upper.
  rw (proj2 (Nat.leb_le _ _) lower) (proj2 (Nat.ltb_lt _ _) upper).
  cbn [andb].
  destruct (nth_error rargs (#|rargs| - 1 - (i - depth))) eqn:at_arg.
  - now eexists.
  - apply nth_error_None in at_arg. lia.
Qed.


Lemma recursive_field_head_bounded depth t i :
  raw_field_head depth t = Some i -> recursive_field_head t = Some i.
Proof.
  induction t; cbn [raw_field_head recursive_field_head]; try discriminate.
  - now destruct (n <? depth).
  - exact IHt3.
Qed.

Lemma recursive_field_head_to_raw depth t i :
  recursive_field_head t = Some i -> i < depth -> raw_field_head depth t = Some i.
Proof.
  induction t; cbn [raw_field_head recursive_field_head]; try discriminate.
  - intros [= <-] range. now rw (proj2 (Nat.ltb_lt _ _) range).
  - exact IHt3.
Qed.

Lemma recursive_argument_position_under rargs depth k i :
  under_call_binders k None (recursive_argument_position rargs depth) i =
  recursive_argument_position rargs (k + depth) i.
Proof.
  unfold under_call_binders, recursive_argument_position.
  destruct (Nat.ltb_spec i k) as [below|above].
  - now rw (proj2 (Nat.leb_gt (k + depth) i) ltac:(lia)).
  - destruct (Nat.leb_spec depth (i - k)), (Nat.ltb_spec (i - k) (depth + #|rargs|)),
      (Nat.leb_spec (k + depth) i), (Nat.ltb_spec i (k + depth + #|rargs|));
      cbn; try reflexivity; try lia.
    replace (i - k - depth) with (i - (k + depth)) by lia. reflexivity.
Qed.

Lemma recursive_calls_use_fields_append rarg_of is_field t spine trailing :
  recursive_calls_use_fields rarg_of is_field t spine ->
  recursive_calls_use_fields rarg_of is_field t (spine ++ trailing).
Proof.
  induction t in spine, trailing |- *; cbn [recursive_calls_use_fields]; try easy.
  - destruct (rarg_of n); [|easy].
    intros (structural & field & at_arg & rest).
    exists structural, field. split; [|exact rest].
    now rw (nth_error_app1 _ _ (nth_error_Some_length at_arg)).
  - intros [a [b [x f]]]. split; [exact a|].
    split; [exact b|]. split; [exact x|].
    exact (IHt3 (_ :: spine) trailing f).
Qed.
Definition no_recursive_call (rarg_of : nat -> option nat) (i : nat) : bool :=
  match rarg_of i with None => true | Some _ => false end.

Lemma no_recursive_call_under rarg_of k :
  shiftnP k (no_recursive_call rarg_of) ≐1
    no_recursive_call (under_call_binders k None rarg_of).
Proof. intros i. unfold shiftnP, no_recursive_call, under_call_binders. now destruct (i <? k). Qed.

Lemma recursive_calls_use_fields_of_scoped rarg_of is_field t spine :
  annotation_free_vars true (no_recursive_call rarg_of) t ->
  recursive_calls_use_fields rarg_of is_field t spine.
Proof.
  induction t in rarg_of, is_field, spine |- * using term_forall_list_ind;
    cbn [annotation_free_vars recursive_calls_use_fields] in *; intros scoped.
  { unfold no_recursive_call in scoped. destruct (rarg_of n); [discriminate|exact I]. }
  all: try solve [exact I | now apply IHt].
  all: try solve [
    apply list_scope_of_All;
    eapply All_impl; [eapply All_prod; [exact X|now apply forallb_All]|];
    intros node [ih cert]; now apply ih
  ].
  { move/andP: scoped => [hA hB]. split; [now apply IHt1|].
    rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hB. now apply IHt2. }
  { move/and3P: scoped => [hA hB hb].
    rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hB.
    rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hb.
    split; [now apply IHt1|]. split; [now apply IHt2|now apply IHt3]. }
  { move/and4P: scoped => [hv hA hb hB].
    rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hb.
    rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hB.
    split; [now apply IHt1|]. split; [now apply IHt2|].
    split; [now apply IHt3|now apply IHt4]. }
  { move/and4P: scoped => [hA hB hf harg].
    rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hB.
    split; [now apply IHt1|]. split; [now apply IHt2|].
    split; [now apply IHt4|now apply IHt3]. }
  { destruct X as [pars [indices [_ ret]]].
    move/and4P: scoped => [/andP [hspars hsindices] hsret hsdiscr hsbranches].
    repeat split.
    - apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact pars|now apply forallb_All]|].
      intros node [ih cert]. now apply ih.
    - apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact indices|now apply forallb_All]|].
      intros node [ih cert]. now apply ih.
    - rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hsret.
      now apply ret.
    - now apply IHt.
    - apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact X0|now apply forallb_All]|].
      intros [brctx body] [[_ ih] test].
      rename test into hbody.
      rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hbody.
      now apply ih. }
  { move/andP: scoped => [hspars hdiscr]. split; [|now apply IHt].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|now apply forallb_All]|].
    intros node [ih cert]. now apply ih. }
  1-2: apply list_scope_of_All;
    eapply All_impl; [eapply All_prod; [exact X|now apply forallb_All]|];
    intros [name ty sort body rarg] [[ihty ihbody] test];
    move/andP: test => [hty hbody];
    rw (annotation_vars_ext true _ _ _ (no_recursive_call_under _ _)) in hbody;
    split; [now apply ihty|now apply ihbody].
  { destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, scoped |- *.
    destruct X as [ihty [ihdefault ihentries]].
    move/andP: scoped => [/andP [hsentries hsdefault] hsty].
    split; [now apply ihty|]. split; [now apply ihdefault|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact ihentries|now apply forallb_All]|].
    intros node ihcert. destruct ihcert as [ih cert]. now apply ih. }
  { move/andP: scoped => [hT hf].
    split; [now apply IHt1|now apply IHt2]. }
Qed.



(** Evars have no typing rule. Inspect the ambient term fields and leave cached
    case contexts to their declaration schemas. *)
Fixpoint evar_free (t : term) : bool :=
  match t with
  | tEvar _ _ => false
  | tUp _ _ t | tStr _ _ t => evar_free t
  | tProd _ _ _ a b | tUpA a _ b => evar_free a && evar_free b
  | tLambda _ _ _ a b t => evar_free a && evar_free b && evar_free t
  | tApp _ _ _ a b f v | tLetIn _ _ a b f v =>
      evar_free a && evar_free b && evar_free f && evar_free v
  | tCase _ p c brs =>
      forallb evar_free p.(pparams) && forallb evar_free p.(pindices) &&
      evar_free p.(preturn) && evar_free c && forallb (fun br => evar_free br.(bbody)) brs
  | tProj _ _ pars _ c => forallb evar_free pars && evar_free c
  | tInd _ _ args | tConstruct _ _ _ args => forallb evar_free args
  | tFix defs _ | tCoFix defs _ => forallb (test_def evar_free evar_free) defs
  | tPrim p => test_prim evar_free p
  | _ => true
  end.

Section EvarFreeTyping.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.

Local Lemma ctx_inst_evar_free Σ Γ args Δ :
  ctx_inst (Prop_conj typing (fun _ _ t _ => is_true (evar_free t)) Σ) Γ args Δ ->
  All (fun t => is_true (evar_free t)) args.
Proof.
  intro h; induction h as [|na s t i args Δ [typed ih] inst tail|na s b t args Δ inst tail].
  - constructor.
  - now constructor.
  - exact tail.
Qed.

Lemma typed_evar_free : forall Σ, wf Σ.1 ->
  forall Γ t T, @typing cf gc Σ Γ t T -> evar_free t.
Proof.
  apply (typing_ind_env
    (fun Σ _ t _ => is_true (evar_free t))
    (fun Σ _ => lift_wf_term (fun t => is_true (evar_free t)))
    (fun _ _ => unit)).
  1: { intros Σ wfΣ Γ [tm ty su rel] [tm_ih [s [[ty_ty ty_ih] _]]].
    cbn [lift_wf_term j_term j_typ]. split; [|exact ty_ih].
    destruct tm as [tm|]; [exact tm_ih.2|exact tt]. }
  1: intros; exact tt.
  all: repeat lazymatch goal with |- is_true (evar_free _) => idtac | |- forall _, _ => intro | |- let _ := _ in _ => intro end.
  all: repeat match goal with
    | h : lift_wf_term _ _ |- _ => destruct h as [term_ih type_ih]; cbn [j_term j_typ option_default] in term_ih, type_ih
    | h : PCUICTyping.ctx_inst _ _ _ _ |- _ => apply ctx_inst_evar_free in h
    end.
  all: try solve [assumption | reflexivity | cbn [evar_free]; repeat (apply/andP; split); assumption].
  all: try solve [cbn [evar_free]; apply All_forallb; assumption].
  all: try solve [cbn [evar_free]; apply/andP; split; [apply All_forallb|]; assumption].
  - rw -H11 in X2.
    destruct (All_app X2) as [params indices_ih].
    have branches : All (fun br => is_true (evar_free br.(bbody))) brs.
    { eapply All2i_All_right; [exact X4|]. intros i ctor br [_ [_ [[_ ih] _]]]. exact ih. }
    cbn [evar_free].
    repeat (apply/andP; split); try (apply All_forallb); assumption.
  - cbn [evar_free]. apply All_forallb. apply In_All. intros d member.
    destruct (In_nth_error _ _ member) as [i at_i].
    destruct (nth_error_all at_i X0) as [_ hty].
    destruct (nth_error_all at_i X2) as [hb _].
    change (is_true (evar_free d.(dtype) && evar_free d.(dbody))).
    apply/andP. split; assumption.
  - cbn [evar_free]. apply All_forallb. apply In_All. intros d member.
    destruct (In_nth_error _ _ member) as [i at_i].
    destruct (nth_error_all at_i X0) as [_ hty].
    destruct (nth_error_all at_i X2) as [hb _].
    change (is_true (evar_free d.(dtype) && evar_free d.(dbody))).
    apply/andP. split; assumption.
  - destruct p as [tag []]; try reflexivity.
    destruct a as [level default ty values].
    match goal with
    | hyp : primitive_typing_hyps _ _ _ _ |- _ => inversion hyp; subst; clear hyp
    end.
    cbn [array_type array_default array_value] in *.
    cbn [evar_free test_prim]. repeat (apply/andP; split); try assumption.
    now apply All_forallb.
  - change (is_true (evar_free (tProd na sA sB A B) && evar_free f)).
    apply/andP. split; assumption.
Qed.
End EvarFreeTyping.

Lemma evar_free_rename f t : evar_free (rename f t) = evar_free t.
Proof.
  induction t in f |- * using term_forall_list_ind; cbn; try reflexivity.
  all: try solve [now rw ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4].
  all: try solve [rw forallb_map; eapply All_forallb_eq_forallb; [exact X|]; intros x ih; apply ih].
  - destruct X as [params [indices [_ ret]]].
    rw IHt ret !forallb_map.
    have hp : forallb (fun t => evar_free (rename f t)) p.(pparams) = forallb evar_free p.(pparams).
    { eapply All_forallb_eq_forallb; [exact params|]. intros x ih. apply ih. }
    have hi : forallb (fun t => evar_free (rename f t)) p.(pindices) = forallb evar_free p.(pindices).
    { eapply All_forallb_eq_forallb; [exact indices|]. intros x ih. apply ih. }
    rw hp hi. f_equal. eapply All_forallb_eq_forallb; [exact X0|].
    intros br [_ ih]. apply ih.
  - rw IHt forallb_map. f_equal. eapply All_forallb_eq_forallb; [exact X|].
    intros x ih. apply ih.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|].
    intros d [ty body]. unfold test_def. cbn. now rw ty body.
  - rw forallb_map. eapply All_forallb_eq_forallb; [exact X|].
    intros d [ty body]. unfold test_def. cbn. now rw ty body.
  - solve_all.
Qed.

Local Lemma evar_free_up depth σ :
  (forall i, evar_free (σ i)) -> forall i, evar_free (up depth σ i).
Proof.
  intros scoped i. unfold up. destruct (depth <=? i); [|reflexivity].
  change (is_true (evar_free (rename (rshiftk depth) (σ (i - depth))))).
  now rw evar_free_rename.
Qed.

Lemma evar_free_inst σ t :
  (forall i, evar_free (σ i)) -> evar_free t -> evar_free (inst σ t).
Proof.
  intros scoped. induction t in σ, scoped |- * using term_forall_list_ind;
    intros original; cbn in *; try easy.
  all: unfold test_def in original |- *.
  all: solve [apply scoped | solve_all; eauto using evar_free_up].
Qed.


Lemma is_fix_struct_recursive_argument_position defs (tags : subterm_context) i :
  is_fix_struct #|defs| defs tags i =
  recursive_argument_position (map rarg defs) #|tags| i.
Proof.
  unfold is_fix_struct, recursive_argument_position. rw length_map.
  destruct ((_ <=? _) && (_ <? _)); [|reflexivity].
  now rw nth_error_map; destruct (nth_error defs _).
Qed.

Lemma no_recursive_call_position rargs depth :
  no_recursive_call (recursive_argument_position rargs depth) ≐1
    outside_recursive_block #|rargs| depth.
Proof.
  intros i. destruct (outside_recursive_block _ _ _) eqn:outside.
  - unfold no_recursive_call, recursive_argument_position, outside_recursive_block in *.
    move/orP: outside => [/Nat.ltb_lt before|/Nat.leb_le after].
    + now rw (proj2 (Nat.leb_gt _ _) before).
    + now rw (proj2 (Nat.ltb_ge _ _) after) andb_false_r.
  - destruct (recursive_argument_position_some_inside _ _ _ outside) as [rarg at_i].
    now unfold no_recursive_call; rw at_i.
Qed.

Lemma tag_context_not_strict ctx i d :
  nth_error (tag_context NotSubterm ctx) i <> Some (d, StrictSubterm).
Proof.
  unfold tag_context. rw nth_error_map.
  destruct (nth_error ctx i) as [[na [body|] ty sort]|]; discriminate.
Qed.

Lemma track_source_calls_under (defs : mfixpoint) (tags before : subterm_context)
    k (rarg_of : nat -> option nat) (is_field : nat -> bool) :
  #|before| = k ->
  (forall j d, nth_error before j <> Some (d, StrictSubterm)) ->
  (forall j, rarg_of j = recursive_argument_position (map rarg defs) #|tags| j) ->
  (forall j d, nth_error tags j = Some (d, StrictSubterm) -> is_field j) ->
  (forall j, under_call_binders k None rarg_of j =
     recursive_argument_position (map rarg defs) #|before ++ tags| j) /\
  (forall j d, nth_error (before ++ tags) j = Some (d, StrictSubterm) ->
     under_call_binders k false is_field j).
Proof.
  intros len no_strict keys fields. split.
  - intro j. rw length_app len -recursive_argument_position_under.
    unfold under_call_binders. destruct (j <? k); [reflexivity|apply keys].
  - intros j d lookup. unfold under_call_binders.
    destruct (Nat.ltb_spec j k) as [below|after].
    + have eq := nth_error_app1 before tags (n := j) ltac:(lia).
      rw eq in lookup. exact (False_rect _ (no_strict _ _ lookup)).
    + have eq := nth_error_app2 before tags (n := j) ltac:(lia).
      rw eq len in lookup. now eapply fields.
Qed.

Local Lemma direct_strict_subterm_field tags t :
  is_spec_strictly_smaller (direct_subterm_spec tags t) ->
  exists field decl,
    recursive_field_head t = Some field /\
    nth_error tags field = Some (decl, StrictSubterm).
Proof.
  induction t; cbn [direct_subterm_spec recursive_field_head]; try discriminate.
  - destruct (nth_error tags n) as [[d spec]|] eqn:lookup; [|discriminate].
    destruct spec; try discriminate. intros _. now exists n, d.
  - exact IHt3.
Qed.

Local Lemma use_annotated_subterms {A : Type} {P Q : A -> Type} {xs : list A}
    (IH : All P xs) (c1 c2 : A -> bool) :
  forallb c1 xs -> forallb c2 xs ->
  (forall x, P x -> c1 x -> c2 x -> Q x) ->
  list_scope Q xs.
Proof.
  induction IH; cbn [list_scope forallb]; intros h1 h2 use; [exact tt|].
  move/andP: h1 => [h1 t1]. move/andP: h2 => [h2 t2].
  split; [now apply use|now apply IHIH].
Qed.

Lemma recursive_calls_use_fields_of_annotated_body (defs : mfixpoint) fixed propositional t tags spine
    (rarg_of : nat -> option nat) (is_field : nat -> bool) :
  (forall j, rarg_of j = recursive_argument_position (map rarg defs) #|tags| j) ->
  (forall j d, nth_error tags j = Some (d, StrictSubterm) -> is_field j) ->
  check_annotated_body #|defs| defs fixed propositional tags t spine ->
  evar_free t ->
  recursive_calls_use_fields rarg_of is_field t (map fst spine).
Proof.
  induction t in tags, spine, rarg_of, is_field |- * using term_forall_list_ind;
    intros keys strict checked free;
    cbn [check_annotated_body recursive_calls_use_fields evar_free] in checked, free |- *;
    try solve [exact I|discriminate free].
  Local Ltac track_annotation_binders keys strict ctx :=
    let binders := constr:(tag_context NotSubterm ctx) in
    destruct (track_source_calls_under _ _ binders _ _ _
      (PCUICFixPremGuardLemmas.Descent.tag_context_length _ _)
      (tag_context_not_strict _) keys strict) as [inner_keys inner_strict].
  { rewrite keys -is_fix_struct_recursive_argument_position.
    destruct (is_fix_struct #|defs| defs tags n) as [pos|]; [|exact I].
    unfold check_recursive_call in checked.
    destruct (nth_error spine pos) as [[argument annotation]|] eqn:at_arg; [|discriminate].
    move/andP: checked => [/andP [_ smaller] _].
    destruct (direct_strict_subterm_field _ _ smaller) as (field & d & head & tagged).
    exists argument, field. split; [now rewrite nth_error_map at_arg|].
    exact (conj head (strict _ _ tagged)). }
  { move/andP: checked => [domain codomain].
    move/andP: free => [free_domain free_codomain].
    track_annotation_binders keys strict [vass n sA t1].
    split.
    + exact (IHt1 _ [] _ _ keys strict domain free_domain).
    + exact (IHt2 _ [] _ _ inner_keys inner_strict codomain free_codomain). }
  { move/andP: checked => [/andP [domain codomain] body].
    move/andP: free => [/andP [free_domain free_codomain] free_body].
    track_annotation_binders keys strict [vass n sA t1].
    split; [exact (IHt1 _ [] _ _ keys strict domain free_domain)|].
    split.
    + exact (IHt2 _ [] _ _ inner_keys inner_strict codomain free_codomain).
    + exact (IHt3 _ [] _ _ inner_keys inner_strict body free_body). }
  { move/andP: checked => [/andP [/andP [value domain] codomain] body].
    move/andP: free => [/andP [/andP [free_value free_domain] free_body] free_codomain].
    lazymatch type of codomain with
    | context [vdef ?name ?domain_sort t1 t2] =>
      track_annotation_binders keys strict [vdef name domain_sort t1 t2]
    end.
    split; [exact (IHt1 _ [] _ _ keys strict value free_value)|].
    split; [exact (IHt2 _ [] _ _ keys strict domain free_domain)|].
    split.
    + exact (IHt3 _ [] _ _ inner_keys inner_strict body free_body).
    + exact (IHt4 _ [] _ _ inner_keys inner_strict codomain free_codomain). }
  { move/andP: checked => [/andP [/andP [domain codomain] argument] fn].
    move/andP: free => [/andP [/andP [free_domain free_codomain] free_fn] free_argument].
    track_annotation_binders keys strict [vass n sA t1].
    split; [exact (IHt1 _ [] _ _ keys strict domain free_domain)|].
    split; [exact (IHt2 _ [] _ _ inner_keys inner_strict codomain free_codomain)|].
    split; [exact (IHt4 _ [] _ _ keys strict argument free_argument)|].
    exact (IHt3 _ ((t4, sB) :: spine) _ _ keys strict fn free_fn). }
  1-2: (eapply use_annotated_subterms; [exact X|exact checked|exact free|];
    intros subterm ih check_at free_at;
    exact (ih _ [] _ _ keys strict check_at free_at)).
  { destruct X as [params [indices [_ ret]]].
    move/andP: checked => [/andP [/andP [/andP [checked_params checked_indices] checked_c] checked_ret] checked_branches].
    move/andP: free => [/andP [/andP [/andP [free_params free_indices] free_ret] free_c] free_branches].
    split.
    { eapply use_annotated_subterms; [exact params|exact checked_params|exact free_params|].
      intros node ih check_at free_at. exact (ih _ [] _ _ keys strict check_at free_at). }
    split.
    { eapply use_annotated_subterms; [exact indices|exact checked_indices|exact free_indices|].
      intros node ih check_at free_at. exact (ih _ [] _ _ keys strict check_at free_at). }
    split.
    { track_annotation_binders keys strict p.(pcontext).
      exact (ret _ [] _ _ inner_keys inner_strict checked_ret free_ret). }
    split; [exact (IHt _ [] _ _ keys strict checked_c free_c)|].
    eapply use_annotated_subterms; [exact X0|exact checked_branches|exact free_branches|].
    intros [ctx body] [_ ih] check_at free_at.
    track_annotation_binders keys strict ctx.
    exact (ih _ [] _ _ inner_keys inner_strict check_at free_at). }
  { move/andP: checked => [params scrutinee].
    move/andP: free => [free_params free_scrutinee].
    split.
    { eapply use_annotated_subterms; [exact X|exact params|exact free_params|].
      intros node ih check_at free_at. exact (ih _ [] _ _ keys strict check_at free_at). }
    exact (IHt _ [] _ _ keys strict scrutinee free_scrutinee). }
  1-2: (eapply use_annotated_subterms; [exact X|exact checked|exact free|];
    intros [na ty rs body rarg] [ihty ihbody] check_at free_at;
    cbn [test_def dtype dbody] in check_at, free_at;
    move/andP: check_at => [ty_at body_at];
    move/andP: free_at => [free_ty free_body];
    track_annotation_binders keys strict (fix_context m);
    rw fix_context_length in inner_keys, inner_strict;
    split; [exact (ihty _ [] _ _ keys strict ty_at free_ty)|];
    exact (ihbody _ [] _ _ inner_keys inner_strict body_at free_body)).
  { destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, checked, free |- *.
    destruct X as [ihty [ihdefault ihentries]].
    move/andP: checked => [/andP [values default] ty].
    move/andP: free => [/andP [free_values free_default] free_ty].
    split; [exact (ihty _ [] _ _ keys strict ty free_ty)|].
    split; [exact (ihdefault _ [] _ _ keys strict default free_default)|].
    eapply use_annotated_subterms; [exact ihentries|exact values|exact free_values|].
    intros node ih check_at free_at. exact (ih _ [] _ _ keys strict check_at free_at). }
  { exact (IHt _ [] _ _ keys strict checked free). }
  { move/andP: checked => [arity fn].
    move/andP: free => [free_arity free_fn].
    split.
    + exact (IHt1 _ [] _ _ keys strict arity free_arity).
    + exact (IHt2 _ [] _ _ keys strict fn free_fn). }
  { exact (IHt _ [] _ _ keys strict checked free). }
Qed.

Lemma recursive_calls_use_fields_expose (ctx : context) rargs depth t values spine rarg_of (is_field : nat -> bool) :
  let keys := method_recursive_arguments rargs (depth + #|ctx|) in
  (forall i, rarg_of i = recursive_argument_position rargs (depth + #|ctx|) i) ->
  (forall i, is_field i -> depth <= i < depth + #|ctx|) ->
  map aa_arg spine =
    map (fun t => substitute_reccall keys (lift_context #|rargs| 0 ctx) depth t []) values ->
  recursive_calls_use_fields rarg_of is_field t values ->
  recursive_calls_exposed ctx #|rargs| keys depth t spine.
Proof.
  cbn zeta.
  Local Ltac track_under keys_agree field_bound :=
    first [assumption |
      lazymatch goal with
      | |- forall i : nat, under_call_binders ?k None ?keys i =
          recursive_argument_position ?rargs (?k + ?d + ?sz) i =>
        intro i; replace (k + d + sz) with (k + (d + sz)) by lia;
        rw -recursive_argument_position_under;
        unfold under_call_binders; destruct (i <? k); [reflexivity|apply keys_agree]
      | |- forall i : nat, is_true (under_call_binders ?k false ?fields i) -> _ =>
        intro i; unfold under_call_binders;
        destruct (Nat.ltb_spec i k); [discriminate|];
        let selected := fresh "selected" in intro selected; specialize (field_bound _ selected); lia
      end].
  induction t in depth, values, spine, rarg_of, is_field |- * using term_forall_list_ind;
    intros keys_agree field_bound aligned cert; cbn [recursive_calls_use_fields recursive_calls_exposed] in cert |- *;
    try solve [exact cert | exact (IHt _ [] [] _ _ keys_agree field_bound eq_refl cert)].
  all: rw ?lift_method_recursive_arguments ?Nat.add_assoc in cert |- *.
  all: try solve [apply list_scope_of_All;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros node [ih cert_node]; exact (ih _ [] [] _ _ keys_agree field_bound eq_refl cert_node)].
  - destruct (outside_recursive_block _ _ _) eqn:outside; [exact I|].
    destruct (recursive_argument_position_some_inside _ _ _ outside) as [rarg at_rarg].
    rw keys_agree at_rarg in cert.
    destruct cert as (field_arg & field & arg_at & raw & selected).
    destruct (field_bound _ selected) as [lower upper].
    have lookup : lookup_recarg n (method_recursive_arguments rargs (depth + #|ctx|)) = Some rarg.
    { now rw lookup_method_recursive_arguments. }
    have not_recursive : lookup_recarg field (method_recursive_arguments rargs (depth + #|ctx|)) = None.
    { rw lookup_method_recursive_arguments. now apply recursive_argument_position_none_below. }
    destruct (raw_field_head_replace _ (lift_context #|rargs| 0 ctx) depth _ _ _
       (recursive_field_head_to_raw _ _ _ raw upper) not_recursive) as [args rebuilt].
    have spine_args := f_equal (fun l => nth_error l rarg) aligned.
    cbn beta in spine_args. rw !nth_error_map arg_at in spine_args.
    destruct (nth_error spine rarg) as [arg|] eqn:processed; [|discriminate].
    cbn [option_map] in spine_args.
    exists rarg, arg, (field - depth), args. repeat split; try lia; try assumption.
    replace (depth + (field - depth)) with field by lia.
    injection spine_args as arg_eq. exact (eq_trans (f_equal decompose_app arg_eq) rebuilt).
  - destruct cert as [a b]. split; [refine (IHt1 _ [] [] _ _ _ _ eq_refl a); track_under keys_agree field_bound|refine (IHt2 _ [] [] _ _ _ _ eq_refl b); track_under keys_agree field_bound].
  - destruct cert as [a [b body]]. split; [refine (IHt1 _ [] [] _ _ _ _ eq_refl a); track_under keys_agree field_bound|].
    split; [refine (IHt2 _ [] [] _ _ _ _ eq_refl b); track_under keys_agree field_bound|refine (IHt3 _ [] [] _ _ _ _ eq_refl body); track_under keys_agree field_bound].
  - destruct cert as [v [a [b ty]]]. split; [refine (IHt1 _ [] [] _ _ _ _ eq_refl v); track_under keys_agree field_bound|].
    split; [refine (IHt2 _ [] [] _ _ _ _ eq_refl a); track_under keys_agree field_bound|].
    split; [refine (IHt3 _ [] [] _ _ _ _ eq_refl b); track_under keys_agree field_bound|refine (IHt4 _ [] [] _ _ _ _ eq_refl ty); track_under keys_agree field_bound].
  - destruct cert as [a [b [x h]]]. split; [refine (IHt1 _ [] [] _ _ _ _ eq_refl a); track_under keys_agree field_bound|].
    split; [refine (IHt2 _ [] [] _ _ _ _ eq_refl b); track_under keys_agree field_bound|]. split; [refine (IHt4 _ [] [] _ _ _ _ eq_refl x); track_under keys_agree field_bound|].
    refine (IHt3 _ (t4 :: values) _ _ _ keys_agree field_bound _ h). cbn [map aa_arg]. now rw aligned.
  - destruct X as [params [indices [_ ret]]].
    destruct cert as [params_cert [indices_cert [ret_cert [discr_cert branches_cert]]]].
    split.
    { apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact params|exact (list_scope_All _ _ params_cert)]|].
      intros node [ih cert_node]. refine (ih _ [] [] _ _ _ _ eq_refl cert_node); track_under keys_agree field_bound. }
    split.
    { apply list_scope_of_All.
      eapply All_impl; [eapply All_prod; [exact indices|exact (list_scope_All _ _ indices_cert)]|].
      intros node [ih cert_node]. refine (ih _ [] [] _ _ _ _ eq_refl cert_node); track_under keys_agree field_bound. }
    split; [refine (ret _ [] [] _ _ _ _ eq_refl ret_cert); track_under keys_agree field_bound|].
    split; [refine (IHt _ [] [] _ _ _ _ eq_refl discr_cert); track_under keys_agree field_bound|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X0|exact (list_scope_All _ _ branches_cert)]|].
    intros [ctx' body] [[_ ih] body_cert].
    cbn beta. rw !lift_method_recursive_arguments !Nat.add_assoc in body_cert |- *.
    refine (ih _ [] [] _ _ _ _ eq_refl body_cert); track_under keys_agree field_bound.
  - destruct cert as [params discr]. split; [|refine (IHt _ [] [] _ _ _ _ eq_refl discr); track_under keys_agree field_bound].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ params)]|].
    intros node [ih cert_node]. refine (ih _ [] [] _ _ _ _ eq_refl cert_node); track_under keys_agree field_bound.
  - apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|].
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]].
    cbn beta. rw ?lift_method_recursive_arguments ?Nat.add_assoc in cb |- *.
    split; [refine (ihty _ [] [] _ _ _ _ eq_refl ct); track_under keys_agree field_bound|refine (ihbody _ [] [] _ _ _ _ eq_refl cb); track_under keys_agree field_bound].
  - apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|].
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]].
    cbn beta. rw ?lift_method_recursive_arguments ?Nat.add_assoc in cb |- *.
    split; [refine (ihty _ [] [] _ _ _ _ eq_refl ct); track_under keys_agree field_bound|refine (ihbody _ [] [] _ _ _ _ eq_refl cb); track_under keys_agree field_bound].
  - destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, cert |- *.
    destruct X as [ihty [ihdefault ihentries]].
    destruct cert as [ct [cd ce]].
    split; [refine (ihty _ [] [] _ _ _ _ eq_refl ct); track_under keys_agree field_bound|]. split; [refine (ihdefault _ [] [] _ _ _ _ eq_refl cd); track_under keys_agree field_bound|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact ihentries|exact (list_scope_All _ _ ce)]|].
    intros node [ih cert_node]. refine (ih _ [] [] _ _ _ _ eq_refl cert_node); track_under keys_agree field_bound.
  - destruct cert as [arity fn].
    split; [refine (IHt1 _ [] [] _ _ _ _ eq_refl arity); track_under keys_agree field_bound|].
    exact (IHt2 _ [] [] _ _ keys_agree field_bound eq_refl fn).
Qed.


(** A renaming preserves recursive argument positions and the identity of
    tracked fields. Ordinary variables must stay outside the recursive keys. *)
Definition transports_recursive_fields
    (rarg_of rarg_of' : nat -> option nat) (field field' : nat -> bool)
    (f : nat -> nat) : Prop :=
  (forall i, rarg_of' (f i) = rarg_of i) /\
  (forall i, field i -> field' (f i)).

Lemma transports_recursive_fields_under r r' field field' f k :
  transports_recursive_fields r r' field field' f ->
  transports_recursive_fields (under_call_binders k None r)
    (under_call_binders k None r') (under_call_binders k false field)
    (under_call_binders k false field') (shiftn k f).
Proof.
  intros [rec fld]. split; unfold under_call_binders, shiftn; intro i;
    destruct (Nat.ltb_spec i k) as [inside|outside].
  - now rw (proj2 (Nat.ltb_lt _ _) inside).
  - rw (proj2 (Nat.ltb_ge (k + f (i - k)) k) ltac:(lia)).
    now replace (k + f (i - k) - k) with (f (i - k)) by lia.
  - discriminate.
  - rw (proj2 (Nat.ltb_ge (k + f (i - k)) k) ltac:(lia)).
    replace (k + f (i - k) - k) with (f (i - k)) by lia.
    apply fld.
Qed.

Lemma recursive_field_head_rename f t :
  recursive_field_head (rename f t) = option_map f (recursive_field_head t).
Proof.
  induction t; cbn [rename recursive_field_head]; auto.
Qed.

Lemma recursive_calls_transport_rename r r' field field' f t spine :
  transports_recursive_fields r r' field field' f ->
  recursive_calls_use_fields r field t spine ->
  recursive_calls_use_fields r' field' (rename f t) (map (rename f) spine).
Proof.
  induction t in r, r', field, field', f, spine |- * using term_forall_list_ind;
    intros moves cert; cbn [rename recursive_calls_use_fields] in cert |- *.
  all: try solve [exact cert | exact (IHt _ _ _ _ f [] moves cert)].
  all: try solve [apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros node [ih cert_node]; exact (ih _ _ _ _ f [] moves cert_node)].
  - destruct moves as [rec fld]. rw rec. destruct (r n) as [rarg|]; [|exact I].
    destruct cert as (structural & index & arg_at & head & isfield).
    exists (rename f structural), (f index); split; [now rw nth_error_map arg_at|].
    split; [now rw recursive_field_head_rename head|now apply fld].
  - destruct cert as [a b]. split; [exact (IHt1 _ _ _ _ f [] moves a)|].
    exact (IHt2 _ _ _ _ _ [] (transports_recursive_fields_under _ _ _ _ _ 1 moves) b).
  - destruct cert as [a [b body]]. split; [exact (IHt1 _ _ _ _ f [] moves a)|].
    have moved := transports_recursive_fields_under _ _ _ _ _ 1 moves.
    split; [exact (IHt2 _ _ _ _ _ [] moved b)|exact (IHt3 _ _ _ _ _ [] moved body)].
  - destruct cert as [v [a [b ty]]].
    have moved := transports_recursive_fields_under _ _ _ _ _ 1 moves.
    split; [exact (IHt1 _ _ _ _ f [] moves v)|]. split; [exact (IHt2 _ _ _ _ f [] moves a)|].
    split; [exact (IHt3 _ _ _ _ _ [] moved b)|exact (IHt4 _ _ _ _ _ [] moved ty)].
  - destruct cert as [a [b [x h]]]. split; [exact (IHt1 _ _ _ _ f [] moves a)|].
    split; [exact (IHt2 _ _ _ _ _ [] (transports_recursive_fields_under _ _ _ _ _ 1 moves) b)|].
    split; [exact (IHt4 _ _ _ _ f [] moves x)|]. exact (IHt3 _ _ _ _ f (_ :: spine) moves h).
  - destruct X as [params [indices [_ ret]]].
    destruct cert as [params_cert [indices_cert [ret_cert [discr_cert branches_cert]]]].
    cbn [map_predicate_shift pparams pindices pcontext preturn].
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact params|exact (list_scope_All _ _ params_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert). }
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact indices|exact (list_scope_All _ _ indices_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert). }
    split; [exact (ret _ _ _ _ _ [] (transports_recursive_fields_under _ _ _ _ _ _ moves) ret_cert)|].
    split; [exact (IHt _ _ _ _ f [] moves discr_cert)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X0|exact (list_scope_All _ _ branches_cert)]|].
    intros [ctx body] [[_ ih] body_cert].
    cbn [map_branch_shift bcontext bbody] in *.
    exact (ih _ _ _ _ _ [] (transports_recursive_fields_under _ _ _ _ _ _ moves) body_cert).
  - destruct cert as [params_cert discr]. split; [|exact (IHt _ _ _ _ f [] moves discr)].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ params_cert)]|].
    intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert).
  - rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    split; [exact (ihty _ _ _ _ f [] moves ct)|
      exact (ihbody _ _ _ _ _ [] (transports_recursive_fields_under _ _ _ _ _ _ moves) cb)].
  - rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    split; [exact (ihty _ _ _ _ f [] moves ct)|
      exact (ihbody _ _ _ _ _ [] (transports_recursive_fields_under _ _ _ _ _ _ moves) cb)].
  - destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, cert |- *.
    destruct X as [ihty [ihdefault ihentries]].
    destruct cert as [ct [cd ce]].
    split; [exact (ihty _ _ _ _ f [] moves ct)|].
    split; [exact (ihdefault _ _ _ _ f [] moves cd)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact ihentries|exact (list_scope_All _ _ ce)]|].
    intros node [ih cert]. exact (ih _ _ _ _ f [] moves cert).
  - destruct cert as [arity fn].
    split; [exact (IHt1 _ _ _ _ f [] moves arity)|exact (IHt2 _ _ _ _ f [] moves fn)].
Qed.


(** Recursive and field variables remain variables after instantiation.
    Inserted terms must already expose all calls to the tracked block. *)
Definition instantiates_recursive_fields
    (r r' : nat -> option nat) (field field' : nat -> bool)
    (σ : nat -> term) : Type :=
  (forall i rarg, r i = Some rarg ->
    ∑ i', σ i = tRel i' /\ r' i' = Some rarg) ×
  (forall i, field i ->
    ∑ i', σ i = tRel i' /\ field' i') ×
  (forall i, r i = None -> recursive_calls_use_fields r' field' (σ i) []).

Lemma recursive_calls_shift r field k t :
  recursive_calls_use_fields r field t [] ->
  recursive_calls_use_fields (under_call_binders k None r)
    (under_call_binders k false field) (rename (Nat.add k) t) [].
Proof.
  intro cert.
  refine (recursive_calls_transport_rename _ _ _ _ _ t [] _ cert).
  split; unfold under_call_binders; intros i;
    rw (proj2 (Nat.ltb_ge (k + i) k) ltac:(lia));
    now replace (k + i - k) with i by lia.
Qed.

Lemma instantiates_recursive_fields_under r r' field field' σ k :
  instantiates_recursive_fields r r' field field' σ ->
  instantiates_recursive_fields (under_call_binders k None r)
    (under_call_binders k None r') (under_call_binders k false field)
    (under_call_binders k false field') (up k σ).
Proof.
  intros [rec [fld ordinary]]. repeat split.
  - intros i rarg.
    unfold under_call_binders at 1. destruct (i <? k) eqn:below; [discriminate|].
    have outside := proj1 (Nat.ltb_ge _ _) below.
    intro hi. destruct (rec _ _ hi) as [j [image key]].
    exists (k+j). unfold up, under_call_binders.
    rw (proj2 (Nat.leb_le _ _) outside) image /=.
    rw (proj2 (Nat.ltb_ge (k+j) k) ltac:(lia)).
    now replace (k+j-k) with j by lia.
  - intros i.
    unfold under_call_binders at 1. destruct (i <? k) eqn:below; [discriminate|].
    have outside := proj1 (Nat.ltb_ge _ _) below.
    intro hi. destruct (fld _ hi) as [j [image key]].
    exists (k+j). unfold up, under_call_binders.
    rw (proj2 (Nat.leb_le _ _) outside) image /=.
    rw (proj2 (Nat.ltb_ge (k+j) k) ltac:(lia)).
    now replace (k+j-k) with j by lia.
  - intro i. unfold under_call_binders at 1.
    destruct (i <? k) eqn:below; intros key; unfold up.
    + have inside := proj1 (Nat.ltb_lt _ _) below.
      rw (proj2 (Nat.leb_gt _ _) inside). cbn [recursive_calls_use_fields].
      unfold under_call_binders. now rw (proj2 (Nat.ltb_lt _ _) inside).
    + have outside := proj1 (Nat.ltb_ge _ _) below.
      rw (proj2 (Nat.leb_le _ _) outside).
      apply recursive_calls_shift. now apply ordinary.
Qed.

Lemma recursive_field_head_inst σ t i j :
  recursive_field_head t = Some i -> σ i = tRel j ->
  recursive_field_head (inst σ t) = Some j.
Proof.
  induction t; cbn [recursive_field_head inst]; try discriminate.
  - intros [= <-] ->. reflexivity.
  - exact IHt3.
Qed.

Lemma recursive_calls_transport_inst r r' field field' σ t spine :
  instantiates_recursive_fields r r' field field' σ ->
  recursive_calls_use_fields r field t spine ->
  recursive_calls_use_fields r' field' (inst σ t) (map (inst σ) spine).
Proof.
  induction t in r, r', field, field', σ, spine |- * using term_forall_list_ind;
    intros moves cert; cbn [inst recursive_calls_use_fields] in cert |- *.
  all: try solve [exact cert | exact (IHt _ _ _ _ σ [] moves cert)].
  all: try solve [apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros node [ih cert_node]; exact (ih _ _ _ _ σ [] moves cert_node)].
  - destruct moves as [rec [fld ordinary]]. destruct (r n) as [rarg|] eqn:key.
    + destruct (rec _ _ key) as (n' & image & target).
      rw image. cbn [recursive_calls_use_fields]. rw target.
      destruct cert as (structural & index & arg_at & head & isfield).
      destruct (fld _ isfield) as (index' & field_image & target_field).
      exists (inst σ structural), index'; split; [now rw nth_error_map arg_at|].
      split; [exact (recursive_field_head_inst _ _ _ _ head field_image)|exact target_field].
    + change (map (inst σ) spine) with ([] ++ map (inst σ) spine).
      exact (recursive_calls_use_fields_append _ _ _ [] _ (ordinary _ key)).
  - destruct cert as [a b]. split; [exact (IHt1 _ _ _ _ σ [] moves a)|].
    exact (IHt2 _ _ _ _ _ [] (instantiates_recursive_fields_under _ _ _ _ _ 1 moves) b).
  - destruct cert as [a [b body]]. split; [exact (IHt1 _ _ _ _ σ [] moves a)|].
    have moved := instantiates_recursive_fields_under _ _ _ _ _ 1 moves.
    split; [exact (IHt2 _ _ _ _ _ [] moved b)|exact (IHt3 _ _ _ _ _ [] moved body)].
  - destruct cert as [v [a [b ty]]].
    have moved := instantiates_recursive_fields_under _ _ _ _ _ 1 moves.
    split; [exact (IHt1 _ _ _ _ σ [] moves v)|]. split; [exact (IHt2 _ _ _ _ σ [] moves a)|].
    split; [exact (IHt3 _ _ _ _ _ [] moved b)|exact (IHt4 _ _ _ _ _ [] moved ty)].
  - destruct cert as [a [b [x h]]]. split; [exact (IHt1 _ _ _ _ σ [] moves a)|].
    split; [exact (IHt2 _ _ _ _ _ [] (instantiates_recursive_fields_under _ _ _ _ _ 1 moves) b)|].
    split; [exact (IHt4 _ _ _ _ σ [] moves x)|]. exact (IHt3 _ _ _ _ σ (_ :: spine) moves h).
  - destruct X as [params [indices [_ ret]]].
    destruct cert as [params_cert [indices_cert [ret_cert [discr_cert branches_cert]]]].
    cbn [map_predicate_shift pparams pindices pcontext preturn].
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact params|exact (list_scope_All _ _ params_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ σ [] moves cert). }
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact indices|exact (list_scope_All _ _ indices_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ σ [] moves cert). }
    split; [exact (ret _ _ _ _ _ [] (instantiates_recursive_fields_under _ _ _ _ _ _ moves) ret_cert)|].
    split; [exact (IHt _ _ _ _ σ [] moves discr_cert)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X0|exact (list_scope_All _ _ branches_cert)]|].
    intros [ctx body] [[_ ih] body_cert].
    cbn [map_branch_shift bcontext bbody] in *.
    exact (ih _ _ _ _ _ [] (instantiates_recursive_fields_under _ _ _ _ _ _ moves) body_cert).
  - destruct cert as [params_cert discr]. split; [|exact (IHt _ _ _ _ σ [] moves discr)].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ params_cert)]|].
    intros node [ih cert]. exact (ih _ _ _ _ σ [] moves cert).
  - rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    split; [exact (ihty _ _ _ _ σ [] moves ct)|
      exact (ihbody _ _ _ _ _ [] (instantiates_recursive_fields_under _ _ _ _ _ _ moves) cb)].
  - rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    split; [exact (ihty _ _ _ _ σ [] moves ct)|
      exact (ihbody _ _ _ _ _ [] (instantiates_recursive_fields_under _ _ _ _ _ _ moves) cb)].
  - destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, cert |- *.
    destruct X as [ihty [ihdefault ihentries]].
    destruct cert as [ct [cd ce]].
    split; [exact (ihty _ _ _ _ σ [] moves ct)|].
    split; [exact (ihdefault _ _ _ _ σ [] moves cd)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact ihentries|exact (list_scope_All _ _ ce)]|].
    intros node [ih cert]. exact (ih _ _ _ _ σ [] moves cert).
  - destruct cert as [arity fn].
    split; [exact (IHt1 _ _ _ _ σ [] moves arity)|exact (IHt2 _ _ _ _ σ [] moves fn)].
Qed.


Lemma recursive_calls_transport_lower r field local removed t :
  r 0 = None ->
  recursive_calls_use_fields (under_call_binders (local + removed) None r)
    (under_call_binders (local + removed) false field) t [] ->
  recursive_calls_use_fields (under_call_binders local None r)
    (under_call_binders local false field) (rename (shiftn local (fun i => i - removed)) t) [].
Proof.
  intros gap cert.
  refine (recursive_calls_transport_rename _ _ _ _ _ t [] _ cert).
  split; unfold under_call_binders, shiftn; intro i.
  - destruct (Nat.ltb_spec i local) as [inside|outside].
    + rw (proj2 (Nat.ltb_lt i local) inside).
      now rw (proj2 (Nat.ltb_lt i (local + removed)) ltac:(lia)).
    + rw (proj2 (Nat.ltb_ge (local + (i - local - removed)) local) ltac:(lia)).
      replace (local + (i - local - removed) - local) with (i - local - removed) by lia.
      destruct (Nat.ltb_spec i (local + removed)) as [inside|after].
      * now replace (i - local - removed) with 0 by lia.
      * now replace (i - local - removed) with (i - (local + removed)) by lia.
  - destruct (Nat.ltb_spec i local) as [inside|outside].
    + rw (proj2 (Nat.ltb_lt i (local + removed)) ltac:(lia)). discriminate.
    + destruct (Nat.ltb_spec i (local + removed)) as [inside|after]; [discriminate|].
      rw (proj2 (Nat.ltb_ge (local + (i - local - removed)) local) ltac:(lia)).
      now replace (local + (i - local - removed) - local) with (i - (local + removed)) by lia.
Qed.


Lemma recursive_field_head_spine t spine :
  recursive_field_head (mkApps t spine) = recursive_field_head t.
Proof.
  induction spine as [|a spine ih] in t |- *; [reflexivity|].
  destruct a. cbn [mkApps]. now rw ih.
Qed.

Lemma inner_replacement_preserves_field inner ctx depth t spine index :
  recursive_field_head t = Some index ->
  lookup_recarg index inner = None ->
  recursive_field_head (substitute_reccall inner ctx depth t spine) = Some index.
Proof.
  induction t in spine |- *; cbn [recursive_field_head]; try discriminate.
  - intros [= <-] not_inner.
    cbn [substitute_reccall]. rw not_inner. cbn [bind].
    now rw recursive_field_head_spine.
  - exact (IHt3 _).
Qed.

Definition recursive_application_annotation r field (a : app_annot) : Type :=
  recursive_calls_use_fields r field a.(aa_dom) [] ×
  recursive_calls_use_fields (under_call_binders 1 None r)
    (under_call_binders 1 false field) a.(aa_cod) [] ×
  recursive_calls_use_fields r field a.(aa_arg) [].

Lemma recursive_calls_append_annotation r field t a :
  recursive_calls_use_fields r field t [] ->
  recursive_application_annotation r field a ->
  recursive_calls_use_fields r field (mkApps t [a]) [].
Proof.
  destruct a. intros t_cert [dom [cod arg]].
  cbn [recursive_calls_use_fields]. repeat split; try assumption.
  exact (recursive_calls_use_fields_append _ _ _ [] [_] t_cert).
Qed.

Lemma recursive_calls_mkApps r field t spine :
  recursive_calls_use_fields r field t [] ->
  All (recursive_application_annotation r field) spine ->
  recursive_calls_use_fields r field (mkApps t spine) [].
Proof.
  intros t_cert cert. induction cert as [|a spine head tail ih] in t, t_cert |- *; [exact t_cert|].
  destruct a. cbn [mkApps]. apply ih.
  exact (recursive_calls_append_annotation _ _ _ _ t_cert head).
Qed.

Lemma recursive_calls_mkApps_spine r field t spine trailing :
  recursive_calls_use_fields r field t (map aa_arg spine ++ trailing) ->
  All (recursive_application_annotation r field) spine ->
  recursive_calls_use_fields r field (mkApps t spine) trailing.
Proof.
  intros t_cert cert. induction cert as [|a spine head tail ih] in t, t_cert |- *;
    [exact t_cert|].
  destruct a. cbn [mkApps]. apply ih.
  cbn [recursive_application_annotation] in head.
  destruct head as [dom [cod arg]]. repeat split; assumption.
Qed.

Lemma recursive_calls_decompose_app_rec_annotations r field t spine :
  recursive_calls_use_fields r field t (map aa_arg spine) ->
  All (recursive_application_annotation r field) spine ->
  All (recursive_application_annotation r field) (decompose_app_rec t spine).2.
Proof.
  induction t in spine |- *; cbn [decompose_app_rec recursive_calls_use_fields]; intros cert ann;
    try exact ann.
  destruct cert as [dom [cod [arg fn]]]. apply IHt3.
  - exact fn.
  - constructor; [repeat split; assumption|exact ann].
Qed.


Lemma recursive_calls_map_impl r r' (field field' : nat -> bool) t spine :
  r ≐1 r' -> (forall i, field i -> field' i) ->
  recursive_calls_use_fields r field t spine ->
  recursive_calls_use_fields r' field' t spine.
Proof.
  intros rec fields cert.
  have transfer : transports_recursive_fields r r' field field' id.
  { split; intro i; cbn [id]; [symmetry; apply rec|apply fields]. }
  have transported := recursive_calls_transport_rename _ _ _ _ _ t spine transfer cert.
  have rename_id t0 : rename id t0 = t0.
  { change (rename (rshiftk 0) t0 = t0). now rw -lift0_rename lift0_id. }
  rw rename_id in transported.
  have unchanged : map (rename id) spine = spine.
  { clear cert transported. induction spine as [|a rest ih]; [reflexivity|]. cbn. now rw rename_id ih. }
  now rw unchanged in transported.
Qed.

Lemma recursive_calls_map_ext r r' field field' t spine :
  r ≐1 r' -> field ≐1 field' ->
  recursive_calls_use_fields r field t spine ->
  recursive_calls_use_fields r' field' t spine.
Proof.
  intros keys fields. apply recursive_calls_map_impl; [exact keys|].
  intros i inside. now rewrite -fields.
Qed.

Lemma recursive_call_binders_add {A : Type} k j (missing : A) (m : nat -> A) :
  under_call_binders k missing (under_call_binders j missing m) ≐1
  under_call_binders (k + j) missing m.
Proof.
  intro i. unfold under_call_binders.
  repeat nat_compare_specs => //.
  now replace (i-k-j) with (i-(k+j)) by lia.
Qed.

Lemma recursive_calls_subst_values r field values k t :
  All (fun t => recursive_calls_use_fields r field t []) values ->
  recursive_calls_use_fields (under_call_binders (k + #|values|) None r)
    (under_call_binders (k + #|values|) false field) t [] ->
  recursive_calls_use_fields (under_call_binders k None r)
    (under_call_binders k false field) (subst values k t) [].
Proof.
  intros vals scoped. rw subst_inst_aux.
  refine (recursive_calls_transport_inst (under_call_binders k None (under_call_binders #|values| None r)) _ (under_call_binders k false (under_call_binders #|values| false field)) _ _ t [] _ _).
  - apply instantiates_recursive_fields_under.
    unfold subst_fn. repeat split.
    + intro i. unfold under_call_binders.
      destruct (i <? #|values|) eqn:below; [intros; discriminate|].
      intros rarg key. exists (i - #|values|).
      have above := proj1 (Nat.ltb_ge _ _) below.
      now rw (proj2 (nth_error_None _ _) above).
    + intro i. unfold under_call_binders.
      destruct (i <? #|values|) eqn:below; [intros; discriminate|].
      intro key. exists (i - #|values|).
      have above := proj1 (Nat.ltb_ge _ _) below.
      now rw (proj2 (nth_error_None _ _) above).
    + intro i. unfold under_call_binders. intros absent.
      destruct (nth_error values i) as [v|] eqn:found.
      * exact (nth_error_all found vals).
      * apply nth_error_None in found.
        cbn [recursive_calls_use_fields].
        rw (proj2 (Nat.ltb_ge _ _) found) in absent. now rw absent.
  - eapply recursive_calls_map_ext; [ | | exact scoped];
      intro i; symmetry; apply recursive_call_binders_add.
Qed.

Lemma recursive_call_binders_zero {A : Type} (missing : A) (m : nat -> A) :
  under_call_binders 0 missing m ≐1 m.
Proof.
  intro i. unfold under_call_binders.
  now destruct i.
Qed.

Lemma recursive_calls_subst_values_zero r field values t :
  All (fun t => recursive_calls_use_fields r field t []) values ->
  recursive_calls_use_fields (under_call_binders #|values| None r)
    (under_call_binders #|values| false field) t [] ->
  recursive_calls_use_fields r field (subst values 0 t) [].
Proof.
  intros vals cert. have h := recursive_calls_subst_values r field values 0 t vals cert.
  eapply recursive_calls_map_ext; [apply recursive_call_binders_zero|apply recursive_call_binders_zero|exact h].
Qed.

Lemma apply_hypothesis_arguments_preserves_fields r field ty f values args :
  recursive_calls_use_fields (under_call_binders #|values| None r)
    (under_call_binders #|values| false field) ty [] ->
  recursive_calls_use_fields r field f [] ->
  All (fun t => recursive_calls_use_fields r field t []) values ->
  All (recursive_application_annotation r field) args ->
  recursive_calls_use_fields r field (apply_hypothesis_arguments ty f values args) [].
Proof.
  induction ty in f, values, args |- *; cbn [apply_hypothesis_arguments];
    intros ty_cert fn vals spine;
    try solve [exact (recursive_calls_mkApps _ _ _ _ fn spine)].
  - now apply IHty.
  - destruct args as [|a args]; [exact fn|].
    inversion spine as [|? ? [dom [cod arg]] rest]; subst.
    cbn [recursive_calls_use_fields] in ty_cert. destruct ty_cert as [tyA tyB].
    have codomain : recursive_calls_use_fields
      (under_call_binders (S #|values|) None r)
      (under_call_binders (S #|values|) false field) ty2 [].
    { eapply recursive_calls_map_ext; [ | | exact tyB]; apply (recursive_call_binders_add 1). }
    apply IHty2.
    + exact codomain.
    + cbn [recursive_calls_use_fields].
      split; [now apply recursive_calls_subst_values_zero|].
      split; [exact (recursive_calls_subst_values _ _ _ 1 _ vals codomain)|].
      split; [exact arg|].
      exact (recursive_calls_use_fields_append _ _ _ [] [_] fn).
    + now constructor.
    + exact rest.
  - cbn [recursive_calls_use_fields] in ty_cert. destruct ty_cert as [value [value_type [body result_type]]].
    apply IHty3.
    + eapply recursive_calls_map_ext; [ | | exact body]; apply (recursive_call_binders_add 1).
    + exact fn.
    + constructor; [now apply recursive_calls_subst_values_zero|exact vals].
    + exact spine.
Qed.


Lemma apply_hypothesis_preserves_fields r field rarg ctx depth spine term :
  (forall i, i < depth + #|ctx| -> r i = None) ->
  (forall j decl, nth_error ctx j = Some decl ->
    recursive_calls_use_fields r field (lift0 (depth + S j) decl.(decl_type)) []) ->
  All (recursive_application_annotation r field) spine ->
  apply_hypothesis rarg ctx depth spine = Some term ->
  recursive_calls_use_fields r field term [].
Proof.
  intros prefix types spine_cert. unfold apply_hypothesis.
  destruct (nth_error spine rarg) as [recursive|] eqn:found; cbn [bind]; [|discriminate].
  destruct (decompose_app recursive.(aa_arg)) as [head args] eqn:decomposed.
  destruct head; try discriminate.
  destruct (nth_error ctx (n - depth - 1)) as [decl|] eqn:entry; cbn [bind]; [|discriminate].
  intro res. injection res as <-.
  apply recursive_calls_mkApps; [|exact (All_skipn spine_cert)].
  eapply apply_hypothesis_arguments_preserves_fields with (values := []).
  - cbn [length]. eapply recursive_calls_map_ext; [intro i; symmetry; apply recursive_call_binders_zero|intro i; symmetry; apply recursive_call_binders_zero|].
    exact (types _ _ entry).
  - cbn [recursive_calls_use_fields].
    have bound : n - depth - 1 < #|ctx| by
      (apply nth_error_Some; rewrite entry; discriminate).
    now rw (prefix (n-1) ltac:(lia)).
  - constructor.
  - destruct (nth_error_all found spine_cert) as [_ [_ arg]].
    have decomposition := recursive_calls_decompose_app_rec_annotations r field
      recursive.(aa_arg) [] arg (All_nil).
    unfold decompose_app in decomposed. now rw decomposed in decomposition.
Qed.

Lemma recursive_calls_below_weakening r field t offset :
  recursive_calls_use_fields r field t [] ->
  recursive_calls_use_fields (under_call_binders offset None r)
    (under_call_binders offset false field) (lift0 offset t) [].
Proof. rw lift0_rename. exact (recursive_calls_shift r field offset t). Qed.

Lemma lookup_recarg_lift_under inner k i :
  lookup_recarg i (lift_rargs k inner) =
  under_call_binders k None (fun n => lookup_recarg n inner) i.
Proof.
  induction inner as [|[key rarg] inner ih]; cbn [lift_rargs map lookup_recarg].
  - unfold under_call_binders. now destruct (i <? k).
  - unfold under_call_binders in *.
    destruct (Nat.ltb_spec i k) as [below|above].
    + have different : (i == k + key) = false by (apply Nat.eqb_neq; lia).
      now rw different ih.
    + destruct (i == k + key) eqn:comparison.
      * move/Nat.eqb_eq: comparison => same.
        have equal : (i-k == key) = true by (apply Nat.eqb_eq; lia).
        now rw equal.
      * move/Nat.eqb_neq: comparison => different.
        have unequal : (i-k == key) = false by (apply Nat.eqb_neq; lia).
        now rw unequal ih.
Qed.

Record ambient_replacement (r : nat -> option nat) (field : nat -> bool)
    (inner : list (nat * nat)) (ctx : context) (depth : nat) : Type := {
  ambient_calls_disjoint : forall i,
    r i <> None \/ field i -> lookup_recarg i inner = None;
  ambient_calls_outside_context : forall i, i < depth + #|ctx| -> r i = None;
  ambient_calls_in_hypotheses : forall j decl, nth_error ctx j = Some decl ->
    recursive_calls_use_fields r field (lift0 (depth + S j) decl.(decl_type)) []
}.

Lemma ambient_replacement_under r field inner ctx depth k :
  ambient_replacement r field inner ctx depth ->
  ambient_replacement (under_call_binders k None r)
    (under_call_binders k false field) (lift_rargs k inner) ctx (k + depth).
Proof.
  intros [disjoint outside ih_types]. constructor.
  - intros i protected. rw lookup_recarg_lift_under.
    unfold under_call_binders in *. destruct (i <? k); [reflexivity|now apply disjoint].
  - intros i bound. unfold under_call_binders. destruct (Nat.ltb_spec i k); [reflexivity|].
    apply outside. lia.
  - intros j decl found. replace (k + depth + S j) with (k + (depth + S j)) by lia.
    rw -(simpl_lift decl.(decl_type) (depth + S j) 0 k 0 ltac:(lia) ltac:(lia)).
    apply recursive_calls_below_weakening. now apply ih_types.
Qed.


Lemma recursive_calls_replace_inner r field inner ctx depth t spine values :
  ambient_replacement r field inner ctx depth ->
  recursive_calls_use_fields r field t values ->
  All (recursive_application_annotation r field) spine ->
  All2 (fun t a => forall i, field i -> recursive_field_head t = Some i ->
    recursive_field_head a.(aa_arg) = Some i) values spine ->
  recursive_calls_use_fields r field (substitute_reccall inner ctx depth t spine) [].
Proof.
  induction t in r, field, inner, depth, spine, values |- * using term_forall_list_ind;
    intros ambient scoped ann aligned;
    cbn [substitute_reccall] in *;
    cbn [recursive_calls_use_fields] in scoped.
  all: try solve [apply recursive_calls_mkApps; [exact scoped|exact ann]].
  all: try solve [
    apply recursive_calls_mkApps; [|exact ann]; cbn [recursive_calls_use_fields];
    apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ scoped)]|];
    intros node [ih cert_node]; exact (ih _ _ _ _ [] [] ambient cert_node All_nil All2_nil)].
  - destruct (r n) as [rarg|] eqn:tracked.
    + have different : lookup_recarg n inner = None.
      { eapply ambient_calls_disjoint; [exact ambient|]. left. congruence. }
      rw different. cbn [bind]. apply recursive_calls_mkApps_spine with (trailing := []); [|exact ann].
      rw app_nil_r. cbn [recursive_calls_use_fields]. rw tracked.
      destruct scoped as (structural & index & arg_at & head & isfield).
      destruct (All2_nth_error_Some _ _ aligned arg_at) as [a [annot_at field_preserved]].
      exists a.(aa_arg), index. split; [now rw nth_error_map annot_at|].
      split; [now apply field_preserved|exact isfield].
    + destruct (lookup_recarg n inner) as [rarg|]; cbn [bind].
      * destruct (apply_hypothesis rarg ctx depth spine) as [out|] eqn:replaced.
        -- eapply apply_hypothesis_preserves_fields; try exact ann; try exact replaced.
           ++ exact (ambient_calls_outside_context _ _ _ _ _ ambient).
           ++ exact (ambient_calls_in_hypotheses _ _ _ _ _ ambient).
        -- apply recursive_calls_mkApps; [|exact ann].
           now cbn [recursive_calls_use_fields]; rw tracked.
      * apply recursive_calls_mkApps; [|exact ann].
        now cbn [recursive_calls_use_fields]; rw tracked.
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    destruct scoped as [a b]. split.
    + exact (IHt1 _ _ _ _ [] [] ambient a All_nil All2_nil).
    + exact (IHt2 _ _ _ _ [] [] (ambient_replacement_under _ _ _ _ _ 1 ambient) b All_nil All2_nil).
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    destruct scoped as [a [b body]]. split; [exact (IHt1 _ _ _ _ [] [] ambient a All_nil All2_nil)|].
    have shifted := ambient_replacement_under _ _ _ _ _ 1 ambient.
    split; [exact (IHt2 _ _ _ _ [] [] shifted b All_nil All2_nil)|
      exact (IHt3 _ _ _ _ [] [] shifted body All_nil All2_nil)].
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    destruct scoped as [v [a [b ty]]].
    have shifted := ambient_replacement_under _ _ _ _ _ 1 ambient.
    split; [exact (IHt1 _ _ _ _ [] [] ambient v All_nil All2_nil)|].
    split; [exact (IHt2 _ _ _ _ [] [] ambient a All_nil All2_nil)|].
    split; [exact (IHt3 _ _ _ _ [] [] shifted b All_nil All2_nil)|
      exact (IHt4 _ _ _ _ [] [] shifted ty All_nil All2_nil)].
  - destruct scoped as [a [b [x fn]]].
    have shifted := ambient_replacement_under _ _ _ _ _ 1 ambient.
    eapply IHt3; [exact ambient|exact fn| |].
    + constructor; [|exact ann]. cbn [recursive_application_annotation].
      split; [exact (IHt1 _ _ _ _ [] [] ambient a All_nil All2_nil)|].
      split; [exact (IHt2 _ _ _ _ [] [] shifted b All_nil All2_nil)|].
      exact (IHt4 _ _ _ _ [] [] ambient x All_nil All2_nil).
    + constructor; [|exact aligned]. intros i field_at head.
      eapply inner_replacement_preserves_field; [exact head|].
      exact (ambient_calls_disjoint _ _ _ _ _ ambient i (or_intror field_at)).
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    destruct X as [params [indices [_ ret]]].
    destruct scoped as [params_cert [indices_cert [ret_cert [discr_cert branches_cert]]]].
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact params|exact (list_scope_All _ _ params_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ [] [] ambient cert All_nil All2_nil). }
    split.
    { apply list_scope_of_All. apply All_map.
      eapply All_impl; [eapply All_prod; [exact indices|exact (list_scope_All _ _ indices_cert)]|].
      intros node [ih cert]. exact (ih _ _ _ _ [] [] ambient cert All_nil All2_nil). }
    split; [exact (ret _ _ _ _ [] [] (ambient_replacement_under _ _ _ _ _ _ ambient)
      ret_cert All_nil All2_nil)|].
    split; [exact (IHt _ _ _ _ [] [] ambient discr_cert All_nil All2_nil)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X0|exact (list_scope_All _ _ branches_cert)]|].
    intros [bctx body] [[_ ih] body_cert].
    cbn [bcontext bbody] in *.
    exact (ih _ _ _ _ [] [] (ambient_replacement_under _ _ _ _ _ _ ambient) body_cert All_nil All2_nil).
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    destruct scoped as [params_cert discr]. split; [|exact (IHt _ _ _ _ [] [] ambient discr All_nil All2_nil)].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ params_cert)]|].
    intros node [ih cert]. exact (ih _ _ _ _ [] [] ambient cert All_nil All2_nil).
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ scoped)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    split; [exact (ihty _ _ _ _ [] [] ambient ct All_nil All2_nil)|
      exact (ihbody _ _ _ _ [] [] (ambient_replacement_under _ _ _ _ _ _ ambient) cb All_nil All2_nil)].
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    rw length_map; apply list_scope_of_All; apply All_map;
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ scoped)]|];
    intros [name ty sort body rarg] [[ihty ihbody] [ct cb]];
    cbn [map_def dtype dbody] in *;
    split; [exact (ihty _ _ _ _ [] [] ambient ct All_nil All2_nil)|
      exact (ihbody _ _ _ _ [] [] (ambient_replacement_under _ _ _ _ _ _ ambient) cb All_nil All2_nil)].
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    destruct p as [tag model]; destruct model; try exact tt.
    destruct a; cbn in X, scoped |- *.
    destruct X as [ihty [ihdefault ihentries]].
    destruct scoped as [ct [cd ce]].
    split; [exact (ihty _ _ _ _ [] [] ambient ct All_nil All2_nil)|].
    split; [exact (ihdefault _ _ _ _ [] [] ambient cd All_nil All2_nil)|].
    apply list_scope_of_All. apply All_map.
    eapply All_impl; [eapply All_prod; [exact ihentries|exact (list_scope_All _ _ ce)]|].
    intros node [ih cert]. exact (ih _ _ _ _ [] [] ambient cert All_nil All2_nil).
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    exact (IHt _ _ _ _ [] [] ambient scoped All_nil All2_nil).
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    destruct scoped as [arity fn].
    split; [exact (IHt1 _ _ _ _ [] [] ambient arity All_nil All2_nil)|
      exact (IHt2 _ _ _ _ [] [] ambient fn All_nil All2_nil)].
  - apply recursive_calls_mkApps; [|exact ann]. cbn [recursive_calls_use_fields].
    exact (IHt _ _ _ _ [] [] ambient scoped All_nil All2_nil).
Qed.


Lemma recursive_fields_shift_prefix r field cutoff cutoff' f :
  (forall i, i < cutoff -> f i < cutoff') ->
  (forall i, f (cutoff + i) = cutoff' + i) ->
  transports_recursive_fields (under_call_binders cutoff None r)
    (under_call_binders cutoff' None r) (under_call_binders cutoff false field)
    (under_call_binders cutoff' false field) f.
Proof.
  intros earlier ambient. split; intro i; unfold under_call_binders;
    destruct (Nat.ltb_spec i cutoff) as [below|outside].
  - now rw (proj2 (Nat.ltb_lt _ _) (earlier _ below)).
  - have moved : f i = cutoff' + (i-cutoff).
    { replace i with (cutoff+(i-cutoff)) at 1 by lia. apply ambient. }
    rw moved (proj2 (Nat.ltb_ge (cutoff' + (i-cutoff)) cutoff') ltac:(lia)).
    now replace (cutoff' + (i-cutoff) - cutoff') with (i-cutoff) by lia.
  - discriminate.
  - have moved : f i = cutoff' + (i-cutoff).
    { replace i with (cutoff+(i-cutoff)) at 1 by lia. apply ambient. }
    rw moved (proj2 (Nat.ltb_ge (cutoff' + (i-cutoff)) cutoff') ltac:(lia)).
    now replace (cutoff' + (i-cutoff) - cutoff') with (i-cutoff) by lia.
Qed.

Lemma recursive_calls_rename_prefix r field cutoff cutoff' f t :
   (forall i, i < cutoff -> f i < cutoff') ->
   (forall i, f (cutoff + i) = cutoff' + i) ->
   recursive_calls_use_fields (under_call_binders cutoff None r)
     (under_call_binders cutoff false field) t [] ->
   recursive_calls_use_fields (under_call_binders cutoff' None r)
     (under_call_binders cutoff' false field) (rename f t) [].
Proof.
  intros local ambient cert.
  exact (recursive_calls_transport_rename _ _ _ _ _ t []
    (recursive_fields_shift_prefix r field cutoff cutoff' f local ambient) cert).
Qed.

Lemma recursive_calls_inst_prefix r field cutoff cutoff' σ t :
  (forall i, i < cutoff ->
    recursive_calls_use_fields (under_call_binders cutoff' None r)
      (under_call_binders cutoff' false field) (σ i) []) ->
  (forall i, σ (cutoff + i) = tRel (cutoff' + i)) ->
  recursive_calls_use_fields (under_call_binders cutoff None r)
    (under_call_binders cutoff false field) t [] ->
  recursive_calls_use_fields (under_call_binders cutoff' None r)
    (under_call_binders cutoff' false field) (inst σ t) [].
Proof.
  intros earlier ambient cert.
  refine (recursive_calls_transport_inst _ _ _ _ _ t [] _ cert).
  repeat split.
  - intros i pos. unfold under_call_binders at 1.
    destruct (i <? cutoff) eqn:below; [discriminate|]. intro hi.
    have above := proj1 (Nat.ltb_ge _ _) below.
    exists (cutoff' + (i-cutoff)).
    have moved := ambient (i-cutoff).
    replace (cutoff+(i-cutoff)) with i in moved by lia.
    split; [exact moved|].
    unfold under_call_binders.
    rw (proj2 (Nat.ltb_ge (cutoff' + (i-cutoff)) cutoff') ltac:(lia)).
    now replace (cutoff'+(i-cutoff)-cutoff') with (i-cutoff) by lia.
  - intro i. unfold under_call_binders at 1.
    destruct (i <? cutoff) eqn:below; [discriminate|]. intro hi.
    have above := proj1 (Nat.ltb_ge _ _) below.
    exists (cutoff' + (i-cutoff)).
    have moved := ambient (i-cutoff).
    replace (cutoff+(i-cutoff)) with i in moved by lia.
    split; [exact moved|].
    unfold under_call_binders.
    rw (proj2 (Nat.ltb_ge (cutoff' + (i-cutoff)) cutoff') ltac:(lia)).
    now replace (cutoff'+(i-cutoff)-cutoff') with (i-cutoff) by lia.
  - intro i. unfold under_call_binders at 1.
    destruct (i <? cutoff) eqn:below; intros absent.
    + exact (earlier i (proj1 (Nat.ltb_lt _ _) below)).
    + have above := proj1 (Nat.ltb_ge _ _) below.
      have moved := ambient (i-cutoff).
      replace (cutoff+(i-cutoff)) with i in moved by lia.
      rw moved. cbn [recursive_calls_use_fields]. unfold under_call_binders.
      rw (proj2 (Nat.ltb_ge (cutoff' + (i-cutoff)) cutoff') ltac:(lia)).
      now replace (cutoff'+(i-cutoff)-cutoff') with (i-cutoff) by lia; rewrite absent.
Qed.


Lemma recursive_calls_lift_prefix r field k amount t :
  recursive_calls_use_fields (under_call_binders k None r)
    (under_call_binders k false field) t [] ->
  recursive_calls_use_fields (under_call_binders (k + amount) None r)
    (under_call_binders (k + amount) false field) (lift amount k t) [].
Proof.
  intro cert. rw lift_rename.
  apply recursive_calls_rename_prefix with (cutoff := k); [ | | exact cert].
  - intros i local. unfold lift_renaming.
    rw (proj2 (Nat.leb_gt _ _) local). lia.
  - intro i. unfold lift_renaming.
    rw (proj2 (Nat.leb_le k (k+i)) ltac:(lia)). lia.
Qed.

Definition recursive_declaration_fields r field (d : context_decl) : Type :=
  recursive_calls_use_fields r field d.(decl_type) [] ×
  match d.(decl_body) with
  | Some t => recursive_calls_use_fields r field t []
  | None => unit
  end.

Fixpoint recursive_context_fields r field (ctx : context) : Type :=
  match ctx with
  | [] => unit
  | d :: tail =>
    recursive_declaration_fields
      (under_call_binders #|tail| None r)
      (under_call_binders #|tail| false field) d ×
    recursive_context_fields r field tail
  end.

Lemma recursive_context_fields_type r field ctx index d :
  nth_error ctx index = Some d ->
  recursive_context_fields r field ctx ->
  recursive_calls_use_fields (under_call_binders (#|ctx| - S index) None r)
    (under_call_binders (#|ctx| - S index) false field) d.(decl_type) [].
Proof.
  induction ctx as [|decl tail ih] in index, d |- *.
  - destruct index; discriminate.
  - destruct index as [|index]; cbn [nth_error length recursive_context_fields].
    + intros [= <-] [[ty _] _]. now replace (S #|tail| - 1) with #|tail| by lia.
    + intros found [_ cert]. exact (ih _ _ found cert).
Qed.

Lemma recursive_context_fields_lift_type r field ctx index d :
  nth_error ctx index = Some d ->
  recursive_context_fields r field ctx ->
  recursive_calls_use_fields (under_call_binders #|ctx| None r)
    (under_call_binders #|ctx| false field) (lift0 (S index) d.(decl_type)) [].
Proof.
  intros found cert.
  have local := recursive_context_fields_type _ _ _ _ _ found cert.

  have shifted := recursive_calls_below_weakening _ _ _ (S index) local.
  have bound : index < #|ctx| by
    (apply nth_error_Some; rewrite found; discriminate).
  eapply recursive_calls_map_ext; [ | | exact shifted]; intro i;
    rw recursive_call_binders_add;
    now replace (S index + (#|ctx| - S index)) with #|ctx| by lia.
Qed.

Local Lemma ambient_strip_up_fields recursive_argument is_field t :
  recursive_calls_use_fields recursive_argument is_field t [] ->
  recursive_calls_use_fields recursive_argument is_field (strip_up t) [].
Proof. induction t; cbn [strip_up recursive_calls_use_fields]; auto. Qed.

Local Lemma ambient_strip_lifts_fields recursive_argument is_field t :
  recursive_calls_use_fields recursive_argument is_field t [] ->
  recursive_calls_use_fields recursive_argument is_field (strip_lifts t) [].
Proof.
  induction t; cbn [strip_lifts recursive_calls_use_fields]; auto.
  intros [_ inner]. now apply IHt2.
Qed.

Local Lemma recursive_context_fields_outer_vass r field ctx na s ty :
  recursive_calls_use_fields r field ty [] ->
  recursive_context_fields (under_call_binders 1 None r) (under_call_binders 1 false field) ctx ->
  recursive_context_fields r field (ctx ++ [vass na s ty]).
Proof.
  induction ctx as [|[name [value|] A sort] ctx IH]; cbn [app recursive_context_fields recursive_declaration_fields decl_body decl_type];
    intros hty cert.
  - split; [|exact tt]. split; [|exact tt].
    exact (recursive_calls_map_ext _ _ _ _ ty []
      (fun i => eq_sym (recursive_call_binders_zero None r i))
      (fun i => eq_sym (recursive_call_binders_zero false field i)) hty).
  - destruct cert as [[cert_A cert_value] rest]. split; [|now apply IH].
    split.
    + rewrite length_app. cbn [length].
      eapply recursive_calls_map_ext; [ | |exact cert_A]; intro i; now rw recursive_call_binders_add.
    + rewrite length_app. cbn [length].
      eapply recursive_calls_map_ext; [ | |exact cert_value]; intro i; now rw recursive_call_binders_add.
  - destruct cert as [[cert_A _] rest]. split; [|now apply IH].
    split; [|exact tt]. rewrite length_app; cbn [length].
    eapply recursive_calls_map_ext; [ | |exact cert_A]; intro i; now rw recursive_call_binders_add.
Qed.

Lemma recursive_calls_strip_prods r field count ty ctx residual :
  recursive_calls_use_fields r field ty [] ->
  strip_prods count ty = Some (ctx, residual) ->
  (#|ctx| = count) ×
  recursive_context_fields r field ctx ×
  recursive_calls_use_fields (under_call_binders count None r) (under_call_binders count false field) residual [].
Proof.
  induction count in r, field, ty, ctx, residual |- *.
  - cbn [strip_prods]. intros cert [= <- <-].
    split; [reflexivity|]. split; [exact tt|].
    exact (recursive_calls_map_ext _ _ _ _ ty []
      (fun i => eq_sym (recursive_call_binders_zero None r i))
      (fun i => eq_sym (recursive_call_binders_zero false field i)) cert).
  - cbn [strip_prods]. intros ty_cert.
    have parsed_cert := ambient_strip_up_fields _ _ _ ty_cert.
    destruct (strip_up ty) eqn:product; try discriminate.
    cbn [recursive_calls_use_fields] in parsed_cert.
    destruct parsed_cert as [dom cod].
    destruct (strip_prods count t2) as [[inner result]|] eqn:parsed; cbn [bind]; [|discriminate].
    intros [= <- <-].
    destruct (IHcount _ _ _ _ _ cod parsed) as [size [inner_cert result_cert]].
    split; [rewrite length_app size /=; lia|]. split.
    + now apply recursive_context_fields_outer_vass.
    + eapply recursive_calls_map_ext; [ | |exact result_cert]; intro i;
      rw recursive_call_binders_add; now replace (count + 1) with (S count) by lia.
Qed.

(** Before the entry match, no binder is a strict subterm. The checked
    operand types of the entry lifts therefore have no recursive call
    justified by such a binder. Stripping their leading products leaves
    the residual operands at the depth of the entry case. *)
Lemma checked_entry_residual_fields (defs : mfixpoint) fixed propositional Σ expected
    tags count body core lifts :
  (forall j decl, nth_error tags j <> Some (decl, StrictSubterm)) ->
  check_annotated_definition #|defs| defs fixed propositional Σ expected tags count body ->
  evar_free body ->
  decompose_entry count body = Some (core, lifts) ->
  list_scope (fun entry => recursive_calls_use_fields
    (recursive_argument_position (map rarg defs) (count + #|tags|))
    (fun _ => false) entry.1 []) lifts.
Proof.
  induction body in tags, count, core, lifts |- *; intros no_strict checked free parsed;
    destruct count; cbn [check_annotated_definition decompose_entry evar_free] in checked, free, parsed;
    try discriminate; try solve [injection parsed as <- <-; exact tt].
  { destruct (decompose_entry 0 body) as [[entry inner]|] eqn:found;
      cbn [obind] in parsed; [|discriminate].
    injection parsed as <- <-.
    exact (I, IHbody _ _ _ _ no_strict checked free found). }
  { move/andP: checked => [_ checked].
    move/andP: free => [_ free].
    have no_inner j decl :
      nth_error ((vass na sA body1, match count with 0 => LargeSubterm | S _ => NotSubterm end) :: tags) j <>
      Some (decl, StrictSubterm).
    { destruct j; [destruct count; discriminate|exact (no_strict _ _)]. }
    have inner := IHbody3 _ _ _ _ no_inner checked free parsed.
    cbn [length] in inner.
    now replace (S count + #|tags|) with (count + S #|tags|) by lia. }
  all: move/andP: checked => [checked_arity checked_body];
    move/andP: free => [free_arity free_body];
    destruct (strip_prods _ body1) as [[ctx arity]|] eqn:strip; cbn [obind] in parsed; [|discriminate];
    destruct (decompose_entry _ body2) as [[entry inner]|] eqn:found; cbn [obind] in parsed; [|discriminate];
    injection parsed as <- <-;
    have arity_scope := recursive_calls_use_fields_of_annotated_body defs fixed propositional
      body1 tags [] (recursive_argument_position (map rarg defs) #|tags|) (fun _ => false)
      (fun _ => eq_refl) (fun i decl tagged => False_rect _ (no_strict i decl tagged)) checked_arity free_arity;
    destruct (recursive_calls_strip_prods _ _ _ _ _ _ arity_scope strip) as [_ [_ residual_scope]];
    split;
      [refine (recursive_calls_map_ext _ _ _ _ _ _ _ _ residual_scope);
        [intro j; apply recursive_argument_position_under
        |intro j; unfold under_call_binders; now destruct (j <? _) ]
      |exact (IHbody2 _ _ _ _ no_strict checked_body free_body found)].
Qed.



Lemma strip_prods_s_to_strip_prods count ty s ctx residual result_sort :
  strip_prods_s count ty s = Some (ctx, residual, result_sort) ->
  strip_prods count ty = Some (ctx, residual).
Proof.
  induction count in ty, s, ctx, residual, result_sort |- *.
  - cbn [strip_prods strip_prods_s]. now intros [= <- <- <-].
  - cbn [strip_prods strip_prods_s].
    destruct (strip_up ty); try discriminate.
    destruct (strip_prods_s count t2 sB) as [[[inner tail] sort]|] eqn:parsed;
      cbn [bind]; [|discriminate].
    intros [= <- <- <-]. now rw (IHcount _ _ _ _ _ parsed).
Qed.

Lemma recursive_calls_strip_prods_s r field count ty s ctx residual result_sort :
  recursive_calls_use_fields r field ty [] ->
  strip_prods_s count ty s = Some (ctx, residual, result_sort) ->
  (#|ctx| = count) ×
  recursive_context_fields r field ctx ×
  recursive_calls_use_fields (under_call_binders count None r) (under_call_binders count false field) residual [].
Proof.
  intros cert parsed. exact (recursive_calls_strip_prods _ _ _ _ _ _ cert
    (strip_prods_s_to_strip_prods _ _ _ _ _ _ parsed)).
Qed.

Lemma appplied_inductive_arguments_fields r field head ind u args spine :
  PCUICFixPremGuard.view_appplied_tInd head = Some (ind, u, args) ->
  recursive_calls_use_fields r field head spine ->
  All (fun t => recursive_calls_use_fields r field t []) args.
Proof.
  induction head in args, spine |- *; cbn [PCUICFixPremGuard.view_appplied_tInd]; try discriminate.
  - destruct (PCUICFixPremGuard.view_appplied_tInd head3) as [[[i v] xs]|] eqn:rec; cbn [bind]; [|discriminate].
    intros [= <- <- <-] [_ [_ [arg fn]]].
    apply All_app_inv; [exact (IHhead3 _ _ eq_refl fn)|now constructor].
  - intros [= <- <- <-] fields. exact (list_scope_All _ _ fields).
Qed.

Local Lemma all_fields_firstn {A} (P : A -> Type) n xs :
  All P xs -> All P (firstn n xs).
Proof. induction 1 in n |- *; destruct n; cbn [firstn]; now constructor. Qed.

(** The fixed prefix and uniform parameters are scoped in the enclosing
    block. The recovered inductive layout supplies the bound for lowering. *)
Lemma recover_encoding_inputs_preserves_fields r field Σ defs source kn mib u fixed uniform result_sort :
  nth_error defs 0 = Some source ->
  recursive_calls_use_fields r field source.(dtype) [] ->
  r 0 = None ->
  (forall ind instance args component,
    structural_inductive_view source.(rarg) source.(dtype) = Some (ind, instance, args) ->
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
    nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
    mib.(ind_npars) - count_uniform_parameters ind.(inductive_mind) mib +
      context_assumptions component.(ind_indices) <= source.(rarg)) ->
  recover_encoding_inputs Σ defs = Some (kn, mib, u, fixed, uniform, result_sort) ->
  recursive_context_fields r field fixed ×
  All (fun arg => recursive_calls_use_fields
    (under_call_binders #|fixed| None r) (under_call_binders #|fixed| false field) arg []) uniform.
Proof.
  intros selected dtype_cert gap layout.
  unfold recover_encoding_inputs. rw selected. cbn [bind].
  destruct (strip_prods source.(rarg) source.(dtype)) as [[ctx ty]|] eqn:parsed; cbn [bind]; [|discriminate].
  destruct (strip_up ty) eqn:product; try discriminate.
  destruct (PCUICFixPremGuard.view_appplied_tInd (strip_lifts t1)) as [[[ind instance] args]|]
    eqn:view; cbn [bind]; [|discriminate].
  destruct (lookup_env Σ ind.(inductive_mind)) as [[|block]|] eqn:looked; try discriminate.
  destruct (nth_error block.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected_component;
    cbn [bind]; [|discriminate].
  set (nuniform := count_uniform_parameters ind.(inductive_mind) block).
  set (nvarying := block.(ind_npars) - nuniform + context_assumptions component.(ind_indices)).
  destruct (strip_prods (source.(rarg) - nvarying) source.(dtype)) as [[prefix tail]|] eqn:fixed_at;
    cbn [bind]; [|discriminate].
  intros [= <- <- <- <- <- <-].
  destruct (recursive_calls_strip_prods _ _ _ _ _ _ dtype_cert fixed_at) as [fixed_count [fixed_cert _]].
  split; [exact fixed_cert|].
  have structural : structural_inductive_view source.(rarg) source.(dtype) = Some (ind, instance, args).
  { unfold structural_inductive_view. rw parsed. cbn [obind]. now rw product view. }
  have fits := layout _ _ _ _ structural looked selected_component.
  fold nuniform nvarying in fits.
  destruct (recursive_calls_strip_prods _ _ _ _ _ _ dtype_cert parsed) as [_ [_ ty_cert]].
  have product_cert := ambient_strip_up_fields _ _ _ ty_cert. rw product in product_cert.
  destruct product_cert as [dom_cert _].
  have args_cert := appplied_inductive_arguments_fields _ _ _ _ _ _ []
    view (ambient_strip_lifts_fields _ _ _ dom_cert).
  apply All_map. eapply All_impl; [exact (all_fields_firstn _ _ _ args_cert)|].
  intros arg cert.
  refine (recursive_calls_transport_rename _ _ _ _ _ arg [] _ cert).
  rewrite fixed_count.
  split; unfold under_call_binders; intros i.
  - destruct (Nat.ltb_spec i source.(rarg)) as [before|after].
    + destruct (Nat.ltb_spec (i - nvarying) (source.(rarg) - nvarying)); [reflexivity|].
      have zero : i - nvarying - (source.(rarg) - nvarying) = 0 by lia.
      now rw zero gap.
    + rw (proj2 (Nat.ltb_ge (i - nvarying) (source.(rarg) - nvarying)) ltac:(lia)).
      now replace (i - nvarying - (source.(rarg) - nvarying)) with (i - source.(rarg)) by lia.
  - destruct (Nat.ltb_spec i source.(rarg)); [discriminate|].
    rw (proj2 (Nat.ltb_ge (i - nvarying) (source.(rarg) - nvarying)) ltac:(lia)).
    now replace (i - nvarying - (source.(rarg) - nvarying)) with (i - source.(rarg)) by lia.
Qed.



Definition strict_constructor_field (tags : subterm_context) (i : nat) : bool :=
  match nth_error tags i with
  | Some (_, StrictSubterm) => true
  | _ => false
  end.

Lemma strict_constructor_field_at tags i decl :
  nth_error tags i = Some (decl, StrictSubterm) ->
  strict_constructor_field tags i.
Proof. unfold strict_constructor_field. now intros ->. Qed.

Lemma relocated_branch_calls_use_fields (defs : mfixpoint) (tags : subterm_context)
    (ctx : context) assignment translated (method_field : nat -> bool) :
  recursive_binder_relocation #|defs| #|tags| #|ctx| assignment ->
  (forall i decl, nth_error tags i = Some (decl, StrictSubterm) ->
    exists j, assignment i = tRel j /\ method_field j) ->
  recursive_calls_use_fields (recursive_argument_position (map rarg defs) #|tags|)
    (strict_constructor_field tags) translated [] ->
  recursive_calls_use_fields (recursive_argument_position (map rarg defs) #|ctx|)
    method_field (inst assignment translated) [].
Proof.
  intros moved_recursion moved_fields cert.
  set (source_keys := recursive_argument_position (map rarg defs) #|tags|).
  set (method_keys := recursive_argument_position (map rarg defs) #|ctx|).
  have transport : instantiates_recursive_fields source_keys method_keys
      (strict_constructor_field tags) method_field assignment.
  { split.
    - intros i pos key. unfold source_keys in key.
      have inside : #|tags| <= i < #|tags| + #|defs|.
      { unfold recursive_argument_position in key. rw length_map in key.
        destruct ((#|tags| <=? i) && (i <? #|tags| + #|defs|)) eqn:window;
          [|discriminate].
        move/andP: window => [/Nat.leb_le lo /Nat.ltb_lt hi]. now split. }
      exists (#|ctx| + (i - #|tags|)). split.
      + exact (relocate_recursion _ _ _ _ moved_recursion i inside).
      + unfold method_keys. rw recursive_argument_position_offset.
        replace i with (#|tags| + (i - #|tags|)) in key at 1 by lia.
        now rw recursive_argument_position_offset in key.
    - split.
      + intros i. unfold strict_constructor_field. destruct (nth_error tags i) as [[d spec]|]
          eqn:field_at; [|discriminate].
        destruct spec; try discriminate. intros _.
        have field_image := moved_fields _ _ field_at.
        destruct (assignment i) eqn:image; try solve [exfalso; destruct field_image as [j [im _]]; discriminate].
        exists n. split; [reflexivity|].
        now destruct field_image as [j [[= <-] selected]].
      + intros i missing. apply recursive_calls_use_fields_of_scoped.
        have outside : outside_recursive_block #|defs| #|tags| i.
        { have no_call := no_recursive_call_position (map rarg defs) #|tags| i.
          rw length_map in no_call. rw -no_call. unfold no_recursive_call. now rw -/source_keys missing. }
        have scoped := no_extra_recursion _ _ _ _ moved_recursion i outside.
        unfold method_keys.
        erewrite annotation_vars_ext; [exact scoped|].
        intros j. now rw no_recursive_call_position length_map. }
  have raw := recursive_calls_transport_inst _ _ _ _ _ _ [] transport cert.
  exact raw.
Qed.

(** Fixpoint occurrences visited by the recursive-call predicate. The case
    contexts contain declaration-local schemas. *)
Fixpoint ambient_fixpoint_nodes (P : mfixpoint -> nat -> Type) (t : term) : Type :=
  let check := ambient_fixpoint_nodes P in
  match t with
  | tFix defs focus =>
      P defs focus × list_scope (fun d => check d.(dtype) × check d.(dbody)) defs
  | tCoFix defs _ => list_scope (fun d => check d.(dtype) × check d.(dbody)) defs
  | tApp _ _ _ a b f x => check a × check b × check x × check f
  | tProd _ _ _ a b | tUpA a _ b => check a × check b
  | tLambda _ _ _ a b f => check a × check b × check f
  | tLetIn _ _ v a f b => check v × check a × check f × check b
  | tCase _ p c branches =>
      list_scope check p.(pparams) × list_scope check p.(pindices) ×
      check p.(preturn) × check c × list_scope (fun br => check br.(bbody)) branches
  | tProj _ _ pars _ c => list_scope check pars × check c
  | tInd _ _ args | tConstruct _ _ _ args | tEvar _ args => list_scope check args
  | tPrim p =>
      match p.π2 return Type with
      | primArrayModel a => check a.(array_type) × check a.(array_default) ×
          list_scope check a.(array_value)
      | _ => unit
      end
  | tUp _ _ t | tStr _ _ t => check t
  | tNat _ _ | tVar _ | tSort _ | tConst _ _ | tRel _ => True
  end.

Local Lemma translate_ambient_All2 {A B} (f : A -> option B) xs ys
    (P Q : A -> Type) (R : B -> Type) :
  All (fun x => forall y, f x = Some y -> P x -> Q x -> R y) xs ->
  list_scope P xs -> list_scope Q xs ->
  translate_list f xs = Some ys ->
  list_scope R ys.
Proof.
  intros ih px qx translated. apply translate_list_as_All2 in translated.
  induction translated; cbn in *; [exact tt|].
  destruct px as [p ps], qx as [q qs].
  inversion ih as [|? ? step rest]; subst.
  split; [eauto|now apply IHtranslated].
Qed.

Local Ltac ambient_unpack translated :=
  repeat lazymatch type of translated with
    | (let* x := ?u in _) = Some _ =>
        let at_u := fresh "translation" in
        destruct u eqn:at_u; cbn [bind obind option_map] in translated; try discriminate
    | option_map _ ?u = Some _ =>
        let at_u := fresh "translation" in
        destruct u eqn:at_u; cbn [bind obind option_map] in translated; try discriminate
    end.

Section AmbientTranslation.
Context (Σ : global_env_ext).
Local Abbreviation translate := (translate_fixpoints encode_fix Σ).

Local Fixpoint ambient_encoded_head (t : term) : bool :=
  match t with
  | tFix _ _ | tLambda _ _ _ _ _ _ => true
  | tApp _ _ _ _ _ f _ => ambient_encoded_head f
  | _ => false
  end.

Local Lemma encoded_head_no_recursive_field t :
  ambient_encoded_head t -> recursive_field_head t = None.
Proof.
  induction t; cbn in *; try discriminate; auto.
Qed.

Lemma translate_recursive_field_head t translated :
  translate t = Some translated ->
  recursive_field_head translated = recursive_field_head t.
Proof.
  induction t in translated |- *; cbn [translate_fixpoints] in *; intros translated_at;
    ambient_unpack translated_at; try solve [injection translated_at as <-; reflexivity].
  - injection translated_at as <-. cbn. now eapply IHt3.
  - eapply encoded_head_no_recursive_field.
    exact (EncodingSourceLayout.encode_fix_application_head _ _ _ _ translated_at).
Qed.

Definition ambient_block_fields rarg_of is_field (defs : mfixpoint) : Type :=
  list_scope (fun d => match d with {| dtype := ty; dbody := body |} =>
    recursive_calls_use_fields rarg_of is_field ty [] ×
    recursive_calls_use_fields (under_call_binders #|defs| None rarg_of)
      (under_call_binders #|defs| false is_field) body [] end) defs.

Definition ambient_fixpoint_translation (defs : mfixpoint) (focus : nat) : Type :=
  forall defs' compiled rarg_of is_field,
    translate_mfixpoint translate defs = Some defs' ->
    encode_fix Σ defs' focus = Some compiled ->
    rarg_of 0 = None ->
    ambient_block_fields rarg_of is_field defs ->
    ambient_block_fields rarg_of is_field defs' ->
    recursive_calls_use_fields rarg_of is_field compiled [].

Local Definition ambient_translation_property t : Type :=
  forall t' rarg_of is_field spine spine',
    translate t = Some t' ->
    translate_list translate spine = Some spine' ->
    rarg_of 0 = None ->
    ambient_fixpoint_nodes ambient_fixpoint_translation t ->
    recursive_calls_use_fields rarg_of is_field t spine ->
    recursive_calls_use_fields rarg_of is_field t' spine'.

Local Lemma ambient_under_gap k (rarg_of : nat -> option nat) :
  rarg_of 0 = None -> under_call_binders k None rarg_of 0 = None.
Proof. now destruct k. Qed.

Local Lemma translate_ambient_list xs ys rarg_of is_field :
  rarg_of 0 = None ->
  All ambient_translation_property xs ->
  list_scope (ambient_fixpoint_nodes ambient_fixpoint_translation) xs ->
  list_scope (fun t => recursive_calls_use_fields rarg_of is_field t []) xs ->
  translate_list translate xs = Some ys ->
  list_scope (fun t => recursive_calls_use_fields rarg_of is_field t []) ys.
Proof.
  intros gap hall. eapply translate_ambient_All2.
  eapply All_impl; [exact hall|].
  intros t ih u ok supports exposed.
  exact (ih u rarg_of is_field [] [] ok eq_refl gap supports exposed).
Qed.

Local Lemma translate_ambient_block defs defs' rarg_of is_field :
  rarg_of 0 = None ->
  tFixProp ambient_translation_property ambient_translation_property defs ->
  list_scope (fun d => ambient_fixpoint_nodes ambient_fixpoint_translation d.(dtype) ×
    ambient_fixpoint_nodes ambient_fixpoint_translation d.(dbody)) defs ->
  ambient_block_fields rarg_of is_field defs ->
  translate_mfixpoint translate defs = Some defs' ->
  ambient_block_fields rarg_of is_field defs'.
Proof.
  intros gap hall supports exposed members.
  unfold ambient_block_fields in *.
  rw -(translate_list_length _ _ _ members).
  eapply translate_ambient_All2; [|exact supports|exact exposed|exact members].
  eapply All_impl; [exact hall|].
  intros [na ty body rec_arg sort] [ihty ihbody] e ok [supports_ty supports_body] [exposed_ty exposed_body].
  unfold translate_def in ok. cbn [dtype dbody] in ok.
  destruct (translate ty) as [t|] eqn:ty_at; [|discriminate].
  destruct (translate body) as [b|] eqn:body_at; [|discriminate].
  injection ok as <-. cbn.
  split.
  - exact (ihty _ rarg_of is_field [] [] ty_at eq_refl gap supports_ty exposed_ty).
  - exact (ihbody _ (under_call_binders #|defs| None rarg_of) _ [] [] body_at eq_refl (ambient_under_gap _ _ gap) supports_body exposed_body).
Qed.

Local Lemma translate_ambient_branches branches branches' rarg_of is_field :
  rarg_of 0 = None ->
  tCaseBrsProp ambient_translation_property branches ->
  list_scope (fun br => ambient_fixpoint_nodes ambient_fixpoint_translation br.(bbody)) branches ->
  list_scope (fun br => match br with {| bcontext := ctx; bbody := body |} =>
    recursive_calls_use_fields (under_call_binders #|ctx| None rarg_of)
      (under_call_binders #|ctx| false is_field) body [] end) branches ->
  translate_branches translate branches = Some branches' ->
  list_scope (fun br => match br with {| bcontext := ctx; bbody := body |} =>
    recursive_calls_use_fields (under_call_binders #|ctx| None rarg_of)
      (under_call_binders #|ctx| false is_field) body [] end) branches'.
Proof.
  intros gap hall. eapply translate_ambient_All2.
  eapply All_impl; [exact hall|].
  intros br [_ ih] br' branch_at supports exposed.
  destruct br as [source_ctx source_body]. cbn in ih, supports, exposed.
  unfold translate_branch in branch_at. cbn [bcontext bbody] in branch_at.
  ambient_unpack branch_at.
  injection branch_at as <-. cbn.
  match goal with
  | H : translate_context translate source_ctx = Some _ |- _ =>
      rw -(translate_list_length _ _ _ H)
  end.
  exact (ih _ (under_call_binders #|source_ctx| None rarg_of)
    (under_call_binders #|source_ctx| false is_field) [] [] ltac:(eassumption)
    eq_refl (ambient_under_gap _ _ gap) supports exposed).
Qed.

Lemma translate_ambient_calls t : ambient_translation_property t.
Proof.
  induction t using term_forall_list_ind; unfold ambient_translation_property in |- *;
    intros translated rarg_of is_field spine spine' result spine_result gap callbacks raw;
    cbn [translate_fixpoints] in result;
    cbn [ambient_fixpoint_nodes recursive_calls_use_fields] in callbacks, raw;
    ambient_unpack result.
  - injection result as <-. cbn [recursive_calls_use_fields].
    destruct (rarg_of n); [|exact I].
    destruct raw as [arg [field [at_arg [head is_elem]]]].
    apply translate_list_as_All2 in spine_result.
    destruct (All2_nth_error_Some _ _ spine_result at_arg) as [arg' [at_arg' translated_arg]].
    exists arg', field. repeat split; try assumption.
    now rw (translate_recursive_field_head _ _ translated_arg).
  - injection result as <-. exact I.
  - injection result as <-. cbn [recursive_calls_use_fields].
    eapply translate_ambient_list; eassumption.
  - injection result as <-. exact I.
  - injection result as <-. cbn [recursive_calls_use_fields].
    destruct callbacks as [ca cb], raw as [ha hb]. split.
    + exact (IHt1 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap ca ha).
    + exact (IHt2 _ (under_call_binders 1 None rarg_of) (under_call_binders 1 false is_field) [] [] ltac:(eassumption) eq_refl eq_refl cb hb).
  - injection result as <-. cbn [recursive_calls_use_fields].
    destruct callbacks as [ca [cb cf]], raw as [ha [hb hf]]. split; [|split].
    + exact (IHt1 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap ca ha).
    + exact (IHt2 _ (under_call_binders 1 None rarg_of) (under_call_binders 1 false is_field) [] [] ltac:(eassumption) eq_refl eq_refl cb hb).
    + exact (IHt3 _ (under_call_binders 1 None rarg_of) (under_call_binders 1 false is_field) [] [] ltac:(eassumption) eq_refl eq_refl cf hf).
  - injection result as <-. cbn [recursive_calls_use_fields].
    destruct callbacks as [cv [ca [cf cb]]], raw as [hv [ha [hf hb]]].
    repeat split.
    + exact (IHt1 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap cv hv).
    + exact (IHt2 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap ca ha).
    + exact (IHt3 _ (under_call_binders 1 None rarg_of) (under_call_binders 1 false is_field) [] [] ltac:(eassumption) eq_refl eq_refl cf hf).
    + exact (IHt4 _ (under_call_binders 1 None rarg_of) (under_call_binders 1 false is_field) [] [] ltac:(eassumption) eq_refl eq_refl cb hb).
  - injection result as <-. cbn [recursive_calls_use_fields].
    destruct callbacks as [ca [cb [cx cf]]], raw as [ha [hb [hx hf]]].
    repeat split.
    + exact (IHt1 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap ca ha).
    + exact (IHt2 _ (under_call_binders 1 None rarg_of) (under_call_binders 1 false is_field) [] [] ltac:(eassumption) eq_refl eq_refl cb hb).
    + exact (IHt4 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap cx hx).
    + eapply (IHt3 _ rarg_of is_field (_ :: spine) (_ :: spine')); [eassumption| |exact gap|exact cf|exact hf].
      apply translate_list_as_All2. constructor; [eassumption|].
      now apply translate_list_as_All2.
  - injection result as <-. exact I.
  - injection result as <-. cbn [recursive_calls_use_fields].
    eapply translate_ambient_list; eassumption.
  - injection result as <-. cbn [recursive_calls_use_fields].
    eapply translate_ambient_list; eassumption.
  - injection result as <-.
    destruct X as [param_ih [index_ih [_ ret_ih]]].
    destruct callbacks as [cp [ci [cr [cc cb]]]], raw as [hp [hi [hr [hc hb]]]].
    match goal with
    | H : translate_predicate translate p = Some _ |- _ =>
        unfold translate_predicate in H; ambient_unpack H; injection H as <-
    end.
    cbn [recursive_calls_use_fields pparams pindices pcontext preturn].
    repeat split.
    + eapply (translate_ambient_list p.(pparams)); eassumption.
    + eapply (translate_ambient_list p.(pindices)); eassumption.
    + match goal with
      | H : translate_context translate (pcontext p) = Some _ |- _ =>
          rw -(translate_list_length _ _ _ H)
      end.
      exact (ret_ih _ (under_call_binders #|p.(pcontext)| None rarg_of)
        (under_call_binders #|p.(pcontext)| false is_field)
        [] [] ltac:(eassumption) eq_refl (ambient_under_gap _ _ gap) cr hr).
    + exact (IHt _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap cc hc).
    + eapply translate_ambient_branches; eassumption.
  - injection result as <-. cbn [recursive_calls_use_fields].
    destruct callbacks as [cp ct], raw as [hp ht]. split.
    + eapply translate_ambient_list; eassumption.
    + exact (IHt _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap ct ht).
  - destruct callbacks as [fix_ih children].
    match goal with
    | H : translate_mfixpoint translate ?source_defs = Some ?defs' |- _ =>
        have exposed := translate_ambient_block source_defs _ _ _ gap X children raw H;
        have root := fix_ih defs' translated rarg_of is_field H result gap raw exposed
    end.
    change (recursive_calls_use_fields rarg_of is_field translated ([] ++ spine')).
    now apply recursive_calls_use_fields_append.
  - injection result as <-.
    eapply translate_ambient_block; eassumption.
  - destruct p as [tag []];
      try solve [cbn [RecursionSyntax.prim_mapo] in translation;
        injection translation as <-; injection result as <-; exact tt].
    destruct a as [level ty default values].
    cbn [array_type array_default array_value] in *.
    match goal with
    | H : RecursionSyntax.prim_mapo translate _ = Some _ |- _ =>
        cbn in H; unfold RecursionSyntax.obind in H;
        change (map_option_out (map translate values)) with (translate_list translate values) in H;
        destruct (translate default) eqn:ed, (translate ty) eqn:et,
          (translate_list translate values) eqn:ev; try discriminate;
        injection H as <-
    end.
    injection result as <-.
    destruct X as [iht [ihd ihv]].
    destruct callbacks as [ct [cd cv]], raw as [ht [hd hv]].
    cbn [recursive_calls_use_fields array_type array_default array_value].
    repeat split.
    + exact (iht _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap ct ht).
    + exact (ihd _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap cd hd).
    + eapply translate_ambient_list; eassumption.
  - injection result as <-. exact (IHt _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap callbacks raw).
  - injection result as <-. cbn [recursive_calls_use_fields].
    destruct callbacks as [cT cf], raw as [hT hf].
    split.
    + exact (IHt1 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap cT hT).
    + exact (IHt2 _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap cf hf).
  - injection result as <-. exact I.
  - injection result as <-. exact (IHt _ rarg_of is_field [] [] ltac:(eassumption) eq_refl gap callbacks raw).
Qed.

End AmbientTranslation.


Lemma ambient_fixpoint_nodes_map (P Q : mfixpoint -> nat -> Type) t :
  (forall defs focus, P defs focus -> Q defs focus) ->
  ambient_fixpoint_nodes P t -> ambient_fixpoint_nodes Q t.
Proof.
  intro step. induction t using term_forall_list_ind;
    cbn [ambient_fixpoint_nodes]; intro nodes;
    try solve [exact nodes | auto | intuition].
  Local Ltac map_ambient_list ih nodes :=
    apply list_scope_of_All;
    eapply All_impl; [eapply All_prod; [exact ih|exact (list_scope_All _ _ nodes)]|];
    intros node [convert cert]; exact (convert cert).
  all: try solve [map_ambient_list X nodes].
  - destruct X as [ps [indices [_ rt]]].
    destruct nodes as [ns [ni [nr [nc nb]]]].
    split; [map_ambient_list ps ns|].
    split; [map_ambient_list indices ni|].
    split; [exact (rt nr)|]. split; [exact (IHt nc)|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X0|exact (list_scope_All _ _ nb)]|].
    intros br [[_ convert] cert]. exact (convert cert).
  - destruct nodes as [np nc].
    split; [map_ambient_list X np|exact (IHt nc)].
  - destruct nodes as [node members]. split; [exact (step _ _ node)|].
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ members)]|].
    intros d [[ct cb] [nt nb]]. exact (ct nt, cb nb).
  - apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X|exact (list_scope_All _ _ nodes)]|].
    intros d [[ct cb] [nt nb]]. exact (ct nt, cb nb).
  - destruct p as [tag []]; try exact tt.
    destruct a; cbn in X, nodes |- *.
    destruct X as [ct [cd cv]], nodes as [nt [nd nv]].
    split; [exact (ct nt)|]. split; [exact (cd nd)|].
    map_ambient_list cv nv.
Qed.


Section TypedAmbientNodes.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.

Local Definition typed_ambient_block (Σ : global_env_ext) (defs : mfixpoint) (_ : nat) :=
  ∑ Γ, @typed_fixpoint_block cf gc Σ Γ defs.

Local Abbreviation typed_nodes Σ := (ambient_fixpoint_nodes (typed_ambient_block Σ)).

Local Lemma ctx_inst_typed_nodes Σ Γ args Δ :
  ctx_inst (Prop_conj typing (fun _ _ t _ => typed_nodes Σ t) Σ) Γ args Δ ->
  list_scope (typed_nodes Σ) args.
Proof.
  induction 1 as [|na s t i args Δ [typed ih] inst tail|na s b t args Δ inst tail].
  - exact tt.
  - exact (ih, tail).
  - exact tail.
Qed.

Lemma typing_ambient_nodes : forall Σ, wf Σ.1 ->
  forall Γ t T, @typing cf gc Σ Γ t T -> typed_nodes Σ t.
Proof.
  apply (typing_ind_env
    (fun Σ _ t _ => typed_nodes Σ t)
    (fun Σ _ => lift_wf_term (typed_nodes Σ))
    (fun _ _ => unit)).
  1: { intros Σ wfΣ Γ [tm ty su rel] [tm_ih [s [[ty_ty ty_ih] _]]].
    cbn [lift_wf_term j_term j_typ]. split; [|exact ty_ih].
    destruct tm as [tm|]; [exact tm_ih.2|exact tt]. }
  1: intros; exact tt.
  all: repeat lazymatch goal with |- typed_nodes _ _ => idtac | |- forall _, _ => intro | |- let _ := _ in _ => intro end.
  all: repeat match goal with
    | h : lift_wf_term _ _ |- _ => destruct h as [term_ih type_ih]; cbn [j_term j_typ option_default] in term_ih, type_ih
    | h : PCUICTyping.ctx_inst _ _ _ _ |- _ => apply ctx_inst_typed_nodes in h
    end.
  all: try solve [assumption | exact I | exact tt | cbn [ambient_fixpoint_nodes]; repeat split; assumption].
  - have actuals := list_scope_All _ _ X3.
    rw -H9 in actuals.
    destruct (All_app actuals) as [params indices_ih].
    have branches : All (fun br => typed_nodes Σ br.(bbody)) brs.
    { eapply All2i_All_right; [exact X6|]. intros i ctor br [_ [_ [[_ ih] _]]]. exact ih. }
    cbn [ambient_fixpoint_nodes].
    split; [now apply list_scope_of_All|].
    split; [now apply list_scope_of_All|].
    split; [exact X2|]. split; [exact X5|now apply list_scope_of_All].
  - cbn [ambient_fixpoint_nodes]. split.
    { exists Γ. constructor; [exact wfΓ|exact H|now apply All_def_type_c_of|now apply All_def_body_c_of|exact H2]. }
    apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X0|exact X2]|].
    intros d [[_ hty] [hb _]]. exact (hty, hb).
  - cbn [ambient_fixpoint_nodes]. apply list_scope_of_All.
    eapply All_impl; [eapply All_prod; [exact X0|exact X2]|].
    intros d [[_ hty] [hb _]]. exact (hty, hb).
  - destruct p as [tag []]; try exact tt.
    destruct a as [level default ty values].
    match goal with
    | hyp : primitive_typing_hyps _ _ _ _ |- _ => inversion hyp; subst; clear hyp
    end.
    cbn [array_type array_default array_value] in *.
    cbn [ambient_fixpoint_nodes]. repeat split; try assumption.
    now apply list_scope_of_All.
  - exact (X2, X0).
Qed.
End TypedAmbientNodes.

Local Lemma ambient_nodes_strip_up P t :
  ambient_fixpoint_nodes P t -> ambient_fixpoint_nodes P (strip_up t).
Proof. induction t; cbn [strip_up ambient_fixpoint_nodes]; auto. Qed.

Local Lemma ambient_nodes_strip_prods P count t products residual :
  ambient_fixpoint_nodes P t ->
  strip_prods count t = Some (products, residual) ->
  ambient_fixpoint_nodes P residual.
Proof.
  induction count in t, products, residual |- *.
  - intros nodes read. injection read as <- <-. exact nodes.
  - intros nodes read. cbn [strip_prods] in read.
    have unwrapped := ambient_nodes_strip_up P t nodes.
    destruct (strip_up t); try discriminate.
    cbn [ambient_fixpoint_nodes] in unwrapped.
    destruct (strip_prods count t0_2) as [[remaining tail]|] eqn:next;
      cbn [obind] in read; [|discriminate].
    injection read as <- <-. exact (IHcount _ _ _ unwrapped.2 next).
Qed.

(** Extract the certificates of the entry and its cached lift operands
    from the certificates of the original fixpoint body. *)
Local Lemma ambient_nodes_decompose_entry P count body entry lifts :
  ambient_fixpoint_nodes P body ->
  decompose_entry count body = Some (entry, lifts) ->
  ambient_fixpoint_nodes P entry ×
    list_scope (fun lift => ambient_fixpoint_nodes P lift.1) lifts.
Proof.
  induction body in count, entry, lifts |- *; intros nodes read;
    try solve [destruct count; cbn [decompose_entry] in read;
      [injection read as <- <-; exact (nodes, tt)|discriminate]].
  - destruct count; [|discriminate].
    cbn [decompose_entry] in read.
    destruct (decompose_entry 0 body) as [[core steps]|] eqn:opened;
      cbn [obind] in read; [|discriminate].
    injection read as <- <-.
    destruct (IHbody _ _ _ nodes opened) as [entry_nodes steps_nodes].
    exact (entry_nodes, (I, steps_nodes)).
  - destruct count; [injection read as <- <-; exact (nodes, tt)|].
    exact (IHbody3 _ _ _ nodes.2.2 read).
  - cbn [decompose_entry] in read.
    destruct (strip_prods count body1) as [[products residual]|] eqn:arity;
      cbn [obind] in read; [|discriminate].
    destruct (decompose_entry count body2) as [[core steps]|] eqn:opened;
      cbn [obind] in read; [|discriminate].
    injection read as <- <-.
    destruct (IHbody2 _ _ _ nodes.2 opened) as [entry_nodes steps_nodes].
    exact (entry_nodes, (ambient_nodes_strip_prods _ _ _ _ _ nodes.1 arity, steps_nodes)).
Qed.

Section TypedEntryNodes.
Context {pc : PositivityCriterion} {cf : checker_flags} {gc : GuardChecker}.

Lemma typing_entry_ambient_nodes Σ (wfΣ : wf Σ.1) Γ body T count entry lifts :
  @typing cf gc Σ Γ body T ->
  decompose_entry count body = Some (entry, lifts) ->
  ambient_fixpoint_nodes
    (fun defs _ => ∑ Δ, @typed_fixpoint_block cf gc Σ Δ defs) entry ×
  list_scope (fun lift => ambient_fixpoint_nodes
    (fun defs _ => ∑ Δ, @typed_fixpoint_block cf gc Σ Δ defs) lift.1) lifts.
Proof.
  intros typed read. eapply ambient_nodes_decompose_entry;
    [exact (typing_ambient_nodes Σ wfΣ Γ body T typed)|exact read].
Qed.

End TypedEntryNodes.



(** Combine certificates for successful entries of a paired traversal. *)
Local Lemma map_option_out_map2i_rec_All {A B C}
    (translate_pair : nat -> A -> B -> option C) (P : C -> Type)
    (xs : list A) (ys : list B) start outputs :
  (forall j x y output,
    nth_error xs j = Some x ->
    nth_error ys j = Some y ->
    translate_pair (start + j) x y = Some output -> P output) ->
  map_option_out (map2i_rec translate_pair start xs ys) = Some outputs ->
  All P outputs.
Proof.
  induction xs as [|x xs ih] in ys, start, outputs |- *;
    destruct ys as [|y ys]; intros certify translated; cbn [map2i_rec map_option_out] in translated;
    try solve [injection translated as <-; constructor].
  destruct (translate_pair start x y) as [output|] eqn:first; [|discriminate].
  destruct (map_option_out (map2i_rec translate_pair (S start) xs ys))
    as [tail|] eqn:rest; [|discriminate].
  injection translated as <-. constructor.
  - apply (certify 0 x y); [reflexivity|reflexivity|now rw Nat.add_0_r].
  - apply (ih ys (S start) tail); [|exact rest].
    intros j x' y' out hx hy pair.
    apply (certify (S j) x' y'); [exact hx|exact hy|].
    now replace (start + S j) with (S start + j) by lia.
Qed.

Lemma on_free_vars_ambient_annotation P t :
  on_free_vars P t -> annotation_free_vars true P t.
Proof.
  induction t in P |- * using term_forall_list_ind; intros scoped; cbn in *;
    try (solve [exact scoped | solve_all; eauto]).
  all: unfold test_def in scoped |- *; solve_all; eauto.
Qed.

Section EncoderApplications.
Context (recursive_argument : nat -> option nat) (is_field : nat -> bool).

Local Abbreviation exposed := (recursive_calls_use_fields recursive_argument is_field).
Local Abbreviation under n := (recursive_calls_use_fields
  (under_call_binders n None recursive_argument)
  (under_call_binders n false is_field)).

Local Lemma raw_scope_under_one depth t :
  recursive_calls_use_fields
    (under_call_binders 1 None (under_call_binders depth None recursive_argument))
    (under_call_binders 1 false (under_call_binders depth false is_field)) t [] ->
  under (S depth) t [].
Proof.
  intro scoped. exact (recursive_calls_map_ext _ _ _ _ t []
    (recursive_call_binders_add 1 depth None recursive_argument)
    (recursive_call_binders_add 1 depth false is_field) scoped).
Qed.

Lemma recursive_calls_apply_arguments ty fn values args term :
  under #|values| ty [] ->
  exposed fn [] ->
  All (fun t => exposed t []) values ->
  All (fun t => exposed t []) args ->
  apply_arguments_from_type ty fn values args = Some term ->
  exposed term [].
Proof.
  induction ty in fn, values, args |- *; cbn [apply_arguments_from_type];
    intros hty hfn hvalues hargs calculated;
    try solve [destruct args; [injection calculated as <-; exact hfn|discriminate]].
  - eapply IHty; eassumption.
  - destruct args as [|arg args]; [now injection calculated as <-|].
    inversion hargs as [|? ? harg hrest]; subst.
    destruct hty as [domain codomain].
    have dom := recursive_calls_subst_values_zero _ _ _ _ hvalues domain.
    have cod := recursive_calls_subst_values _ _ _ 1 _ hvalues
      (raw_scope_under_one _ _ codomain).
    eapply (IHty2 _ (arg :: values) args); [now apply raw_scope_under_one| |now constructor|exact hrest|exact calculated].
    cbn [recursive_calls_use_fields].
    split; [exact dom|]. split; [exact cod|]. split; [exact harg|].
    exact (recursive_calls_use_fields_append _ _ _ [] [arg] hfn).
  - destruct hty as [value [domain [body annotation]]].
    have instantiated := recursive_calls_subst_values_zero _ _ _ _ hvalues value.
    eapply (IHty3 fn (subst values 0 ty1 :: values) args); [now apply raw_scope_under_one|exact hfn|now constructor|exact hargs|exact calculated].
Qed.

Local Lemma use_fields_under_succ_inv depth t :
  under (S depth) t [] ->
  recursive_calls_use_fields
    (under_call_binders 1 None (under_call_binders depth None recursive_argument))
    (under_call_binders 1 false (under_call_binders depth false is_field)) t [].
Proof.
  intro scoped. exact (recursive_calls_map_ext _ _ _ _ t []
    (fun i => eq_sym (recursive_call_binders_add 1 depth None recursive_argument i))
    (fun i => eq_sym (recursive_call_binders_add 1 depth false is_field i)) scoped).
Qed.

Lemma abstract_recursive_calls ctx ty sort term :
  recursive_context_fields recursive_argument is_field ctx ->
  under #|ctx| ty [] ->
  under #|ctx| term [] ->
  exposed (it_mkLambda_or_LetIn ctx ty sort term) [].
Proof.
  induction ctx as [|[name [value|] domain universe] ctx ih] in ty, sort, term |- *.
  - intros _ _ scoped. exact (recursive_calls_map_ext _ _ _ _ term []
      (recursive_call_binders_zero None recursive_argument)
      (recursive_call_binders_zero false is_field) scoped).
  - intros [[ht hv] telescope] ty_cert term_cert.
    rw it_mkLambda_or_LetIn_cons. apply ih; [exact telescope| |].
    + cbn [type_of_lambda_or_LetIn decl_body fst].
      refine (recursive_calls_subst_values_zero _ _ [value] ty _ _).
      * constructor; [exact hv|constructor].
      * now apply use_fields_under_succ_inv.
    + cbn [mkLambda_or_LetIn recursive_calls_use_fields decl_body decl_name decl_type decl_sort].
      repeat split; try assumption; now apply use_fields_under_succ_inv.
  - intros [[ht _] telescope] ty_cert term_cert.
    rw it_mkLambda_or_LetIn_cons. apply ih; [exact telescope| |];
      cbn [type_of_lambda_or_LetIn mkLambda_or_LetIn recursive_calls_use_fields decl_body decl_name decl_type decl_sort fst snd];
      repeat split; try assumption; now apply use_fields_under_succ_inv.
Qed.

Lemma closed_term_uses_no_fields t : closedn 0 t -> exposed t [].
Proof.
  intro closed. apply recursive_calls_use_fields_of_scoped.
  apply on_free_vars_ambient_annotation.
  pose proof (closedn_on_free_vars (P := xpred0) closed) as free.
  eapply on_free_vars_impl; [|exact free].
  intros i. unfold shiftnP. destruct i; discriminate.
Qed.

Lemma fields_at_zero t : exposed t [] -> under 0 t [].
Proof.
  exact (recursive_calls_map_ext _ _ _ _ t []
    (fun i => eq_sym (recursive_call_binders_zero None recursive_argument i))
    (fun i => eq_sym (recursive_call_binders_zero false is_field i))).
Qed.

Lemma split_recursive_calls_under n m t :
  under (n + m) t [] ->
  recursive_calls_use_fields
    (under_call_binders n None (under_call_binders m None recursive_argument))
    (under_call_binders n false (under_call_binders m false is_field)) t [].
Proof.
  exact (recursive_calls_map_ext _ _ _ _ t []
    (fun i => eq_sym (recursive_call_binders_add n m None recursive_argument i))
    (fun i => eq_sym (recursive_call_binders_add n m false is_field i))).
Qed.

Lemma recursive_context_fields_firstn ctx n :
  recursive_context_fields recursive_argument is_field ctx ->
  recursive_context_fields
    (under_call_binders #|skipn n ctx| None recursive_argument)
    (under_call_binders #|skipn n ctx| false is_field) (firstn n ctx).
Proof.
  induction ctx as [|[name [value|] ty sort] ctx ih] in n |- *;
    destruct n as [|n]; cbn [firstn skipn recursive_context_fields recursive_declaration_fields];
    intros scoped; try exact tt.
  - destruct scoped as [[ht hv] ctx_scope]. split; [|now apply ih].
    split; cbn [decl_type decl_body]; apply split_recursive_calls_under;
      replace (#|firstn n ctx| + #|skipn n ctx|) with #|ctx| by (rw length_firstn List.length_skipn; lia);
      assumption.
  - destruct scoped as [[ht _] ctx_scope]. split; [|now apply ih].
    split; [|exact tt]. cbn [decl_type].
    apply split_recursive_calls_under.
    rewrite length_firstn List.length_skipn. replace (Nat.min n #|ctx| + (#|ctx| - n)) with #|ctx| by lia.
    exact ht.
Qed.

End EncoderApplications.

Section EncoderMotives.
Context (recursive_argument : nat -> option nat) (is_field : nat -> bool).
Local Abbreviation exposed := (recursive_calls_use_fields recursive_argument is_field).
Local Abbreviation under n := (recursive_calls_use_fields
  (under_call_binders n None recursive_argument)
  (under_call_binders n false is_field)).

Lemma recursive_calls_motive nfixed source ctx residual sort :
  nfixed <= S source.(rarg) ->
  exposed source.(dtype) [] ->
  read_source_type source = Some (ctx, residual, sort) ->
  under nfixed (make_motive (firstn (S source.(rarg) - nfixed) ctx) residual sort) [].
Proof.
  intros bound raw stripped. unfold read_source_type in stripped.
  unfold make_motive.
  destruct (recursive_calls_strip_prods_s _ _ _ _ _ _ _ _ raw stripped)
    as [size [ctx_scope residual_scope]].
  set (varying := S source.(rarg) - nfixed).
  have kept : #|firstn varying ctx| = varying.
  { rewrite length_firstn size. apply Nat.min_l. unfold varying. lia. }
  have removed : #|skipn varying ctx| = nfixed.
  { rewrite List.length_skipn size. unfold varying. lia. }
  apply (abstract_recursive_calls (under_call_binders nfixed None recursive_argument)
    (under_call_binders nfixed false is_field)).
  - rewrite -removed. now apply recursive_context_fields_firstn.
  - exact I.
  - rewrite kept. apply (split_recursive_calls_under recursive_argument is_field).
    replace (varying + nfixed) with (S source.(rarg)) by (unfold varying; lia).
    exact residual_scope.
Qed.

End EncoderMotives.


(** Both the entry case and the residual operand types of its lifts live
    below the leading lambdas. *)
Lemma recursive_calls_decompose_entry r field count t core lifts :
  recursive_calls_use_fields r field t [] ->
  decompose_entry count t = Some (core, lifts) ->
  recursive_calls_use_fields (under_call_binders count None r)
    (under_call_binders count false field) core [] ×
  list_scope (fun entry => recursive_calls_use_fields (under_call_binders count None r)
    (under_call_binders count false field) entry.1 []) lifts.
Proof.
  induction t in r, field, count, core, lifts |- *; intros scoped parsed;
    destruct count; cbn [decompose_entry] in parsed; try discriminate;
    try solve [injection parsed as <- <-; split; [now apply fields_at_zero|exact tt]].
  { destruct (decompose_entry 0 t) as [[entry inner]|] eqn:found; cbn [obind] in parsed; [|discriminate].
    injection parsed as <- <-.
    destruct (IHt _ _ _ _ _ scoped found) as [core_scope lifts_scope].
    split; [exact core_scope|]. exact (I, lifts_scope). }
  { destruct scoped as [_ [_ body]].
    destruct (IHt3 _ _ _ _ _ body parsed) as [core_scope lifts_scope].
    split.
    + eapply recursive_calls_map_ext; [ | |exact core_scope];
        intro i; now rewrite recursive_call_binders_add Nat.add_comm.
    + apply list_scope_of_All. eapply All_impl; [exact (list_scope_All _ _ lifts_scope)|].
      intros [arity target] cert. eapply recursive_calls_map_ext; [ | |exact cert];
        intro i; now rewrite recursive_call_binders_add Nat.add_comm. }
  all: destruct scoped as [arity_scope body_scope];
    destruct (strip_prods _ t1) as [[ctx arity]|] eqn:strip; cbn [obind] in parsed; [|discriminate];
    destruct (decompose_entry _ t2) as [[entry inner]|] eqn:found; cbn [obind] in parsed; [|discriminate];
    injection parsed as <- <-;
    destruct (recursive_calls_strip_prods _ _ _ _ _ _ arity_scope strip) as [_ [_ residual_scope]];
    destruct (IHt2 _ _ _ _ _ body_scope found) as [core_scope lifts_scope];
    split; [exact core_scope|exact (residual_scope, lifts_scope)].
Qed.

Lemma recursive_calls_apply_entry_lifts_with_fields r (field branch_field : nat -> bool) depth lifts body :
  (forall i, under_call_binders depth false field i -> branch_field i) ->
  list_scope (fun entry => recursive_calls_use_fields r field entry.1 []) lifts ->
  recursive_calls_use_fields (under_call_binders depth None r) branch_field body [] ->
  recursive_calls_use_fields (under_call_binders depth None r) branch_field
    (apply_entry_lifts depth lifts body) [].
Proof.
  intros fields. induction lifts as [|[arity target] lifts ih];
    intros lifts_scope body_scope; [exact body_scope|].
  destruct lifts_scope as [arity_scope rest].
  have arity_lifted := recursive_calls_lift_prefix r field 0 depth arity
    (fields_at_zero _ _ _ arity_scope).
  have arity_scoped := recursive_calls_map_impl _ _ _ _ _ _
    (fun _ => eq_refl) fields arity_lifted.
  have body_lifted := ih rest body_scope.
  change (recursive_calls_use_fields (under_call_binders depth None r) branch_field
    (up_at (lift0 depth arity) target (apply_entry_lifts depth lifts body)) []).
  unfold up_at. destruct (lift0 depth arity); try exact (arity_scoped, body_lifted).
  exact body_lifted.
Qed.

Lemma recursive_calls_apply_entry_lifts r field depth lifts body :
  list_scope (fun entry => recursive_calls_use_fields r field entry.1 []) lifts ->
  recursive_calls_use_fields (under_call_binders depth None r)
    (under_call_binders depth false field) body [] ->
  recursive_calls_use_fields (under_call_binders depth None r)
    (under_call_binders depth false field) (apply_entry_lifts depth lifts body) [].
Proof. apply recursive_calls_apply_entry_lifts_with_fields. auto. Qed.

Lemma recursive_calls_inner_branch r field defs i source ci p branches lifts j br :
  ambient_block_fields r field defs ->
  nth_error defs i = Some source ->
  decompose_entry (S source.(rarg)) source.(dbody) =
    Some (tCase ci p (tRel 0) branches, lifts) ->
  nth_error branches j = Some br ->
  recursive_calls_use_fields
    (under_call_binders (#|br.(bcontext)| + S source.(rarg) + #|defs|) None r)
    (under_call_binders (#|br.(bcontext)| + S source.(rarg) + #|defs|) false field)
    (apply_entry_lifts #|br.(bcontext)| lifts br.(bbody)) [].
Proof.
  intros scoped member stripped branch.
  have body : recursive_calls_use_fields (under_call_binders #|defs| None r)
    (under_call_binders #|defs| false field) source.(dbody) [].
  { destruct source. exact (snd (nth_error_all member (list_scope_All _ _ scoped))). }
  destruct (recursive_calls_decompose_entry _ _ _ _ _ _ body stripped) as [opened lifts_scope].
  cbn [recursive_calls_use_fields] in opened.
  destruct opened as [_ [_ [_ [_ branches_cert]]]].
  destruct br as [brctx brbody].
  have node := nth_error_all branch (list_scope_All _ _ branches_cert).
  have wrapped := recursive_calls_apply_entry_lifts _ _ _ _ _ lifts_scope node.
  eapply recursive_calls_map_ext; [ | |exact wrapped]; intro k;
    rewrite !recursive_call_binders_add; reflexivity.
Qed.


End RecursiveCallScope.

Section EncodingLift.

Local Lemma strip_up_lift n k t :
  strip_up (lift n k t) = lift n k (strip_up t).
Proof. induction t; cbn [strip_up lift]; auto; now destruct (k <=? n0). Qed.

Lemma strip_prods_s_lift count ty s n k :
  strip_prods_s count (lift n k ty) s =
  option_map (fun '(ctx, result, rs) =>
    (lift_context n k ctx, lift n (#|ctx| + k) result, rs)) (strip_prods_s count ty s).
Proof.
  induction count in ty, s, k |- *; [reflexivity|].
  cbn [strip_prods_s]. rw strip_up_lift.
  destruct (strip_up ty); cbn [lift obind]; try reflexivity.
  - rw IHcount.
    destruct (strip_prods_s count t2 sB) as [[[ctx result] rs]|];
      cbn [obind option_map]; [|reflexivity].
    change (ctx ++ [vass na sA t1]) with ([vass na sA t1] ,,, ctx).
    rw lift_context_app.
    replace (#|[vass na sA t1] ,,, ctx| + k) with (#|ctx| + S k).
    + reflexivity.
    + unfold app_context. rw length_app. cbn. lia.
Qed.





Lemma apply_arguments_from_type_lift ty f values args n k :
  apply_arguments_from_type (lift n (#|values| + k) ty) (lift n k f)
    (map (lift n k) values) (map (lift n k) args) =
  option_map (lift n k) (apply_arguments_from_type ty f values args).
Proof.
  induction ty in f, values, args |- *; try solve [destruct args; reflexivity].
  - apply IHty.
  - destruct args as [|a args]; [reflexivity|].
    cbn [apply_arguments_from_type lift map option_map].
    rw -distr_lift_subst -(distr_lift_subst_rec ty2 values n 1 k).
    exact (IHty2 (tApp na sA sB (subst values 0 ty1) (subst values 1 ty2) f a)
      (a :: values) args).
  - cbn [apply_arguments_from_type lift map option_map].
    rw -distr_lift_subst.
    exact (IHty3 f (subst0 values ty1 :: values) args).
Qed.

Lemma strip_prods_s_length count ty s ctx result rs :
  strip_prods_s count ty s = Some (ctx, result, rs) -> #|ctx| = count.
Proof.
  induction count in ty, s, ctx, result, rs |- *.
  - cbn. intros [= <-]. reflexivity.
  - cbn [strip_prods_s]. destruct (strip_up ty); try discriminate.
    destruct (strip_prods_s count t2 sB) as [[[tail residual] tail_sort]|] eqn:strip;
      cbn [obind]; try discriminate.
    intros [= <- _ _]. rw length_app (IHcount _ _ _ _ _ strip). cbn. lia.
Qed.


Local Lemma lift_context_firstn_at count n k (ctx : context) :
  firstn count (lift_context n k ctx) =
  lift_context n (#|ctx| - count + k) (firstn count ctx).
Proof.
  induction count in ctx |- *; destruct ctx as [|decl ctx]; try reflexivity.
  cbn [firstn length]. rw !lift_context_snoc0. cbn [firstn snoc].
  rw IHcount. f_equal.
  unfold snoc. rw length_firstn. replace (S #|ctx| - S count) with (#|ctx| - count) by lia.
  now replace (Init.Nat.min count #|ctx| + (#|ctx| - count + k)) with (#|ctx| + k) by lia.
Qed.

Local Lemma exchange_fixed_arguments_lift nfix nfixed depth body n k :
  exchange_fixed_arguments nfix nfixed depth (lift n (depth + nfix + nfixed + k) body) =
  lift n (depth + nfix + nfixed + k) (exchange_fixed_arguments nfix nfixed depth body).
Proof.
  unfold exchange_fixed_arguments. destruct (nfixed == 0); [reflexivity|].
  rw !lift_rename !(rename_compose _ _ _).
  apply rename_ext. intro i. unfold Basics.compose, shiftn, lift_renaming.
  repeat nat_compare_specs; lia.
Qed.



Local Lemma instantiate_branch_binders_lift n k depth nfix replacements body :
  let assign (replacements : list term) i :=
    match nth_error replacements i with
    | Some value => lift nfix depth value
    | None => tRel (depth + (i - #|replacements|))
    end in
  inst (assign (map (lift n (depth + k)) replacements))
    (lift n (#|replacements| + nfix + k) body) =
  lift n (depth + nfix + k) (inst (assign replacements) body).
Proof.
  cbn zeta. rw !lift_rename !rename_inst rename_inst_assoc inst_rename_assoc.
  apply inst_ext. intro i. cbn; unfold lift_renaming.
  destruct (Nat.leb_spec (#|replacements| + nfix + k) i) as [ambient|local_index].
  - rw nth_error_map.
    have hi : nth_error replacements i = None by apply nth_error_None; lia.
    have shifted : nth_error replacements (n + i) = None by apply nth_error_None; lia.
    rw hi shifted length_map. cbn [rename].
    rw -rename_inst. unfold lift_renaming.
    cbn [rename option_map]. unfold lift_renaming.
    destruct (Nat.leb_spec (depth + nfix + k) (depth + (i - #|replacements|))); f_equal; lia.
  - rw nth_error_map length_map.
    destruct (nth_error replacements i) as [value|] eqn:entry; cbn [option_map].
    + rw -rename_inst -lift_rename.
      have bound : depth <= depth + k by lia.
      rw (permute_lift value n (depth + k) nfix depth bound).
      f_equal. lia.
    + rw -rename_inst. cbn [rename]. unfold lift_renaming.
      apply nth_error_None in entry.
      destruct (Nat.leb_spec (depth + nfix + k) (depth + (i - #|replacements|))); f_equal; lia.
Qed.

Local Lemma strip_prods_erase_sort count t s :
  strip_prods count t =
    option_map (fun '(ctx, result, _) => (ctx, result)) (strip_prods_s count t s).
Proof.
  induction count in t, s |- *; [reflexivity|].
  cbn [strip_prods strip_prods_s]. destruct (strip_up t); cbn [option_map]; try reflexivity.
  rw (IHcount t0_2 sB).
  now destruct (strip_prods_s count t0_2 sB) as [[[ctx result] rs]|].
Qed.

Local Lemma strip_prods_lift count t n k :
  strip_prods count (lift n k t) =
  option_map (fun '(ctx, result) => (lift_context n k ctx, lift n (#|ctx| + k) result))
    (strip_prods count t).
Proof.
  rw !(strip_prods_erase_sort _ _ Sort.type0) strip_prods_s_lift.
  now destruct (strip_prods_s count t Sort.type0) as [[[ctx result] rs]|].
Qed.

Local Lemma strip_lifts_lift t n k :
  strip_lifts (lift n k t) = lift n k (strip_lifts t).
Proof.
  induction t; cbn [lift PCUICInductiveRenaming.strip_lifts]; auto.
Qed.

Local Lemma strip_prods_length count ty ctx result :
  strip_prods count ty = Some (ctx, result) -> #|ctx| = count.
Proof.
  rw (strip_prods_erase_sort _ _ Sort.type0).
  destruct (strip_prods_s count ty Sort.type0) as [[[tel residual] rs]|] eqn:strip;
    cbn [option_map]; [|discriminate].
  intros [= <- _]. exact (strip_prods_s_length _ _ _ _ _ _ strip).
Qed.

Local Lemma decompose_entry_lift remaining body n k :
  decompose_entry remaining (lift n k body) =
  option_map (fun '(entry, lifts) =>
    (lift n (remaining + k) entry,
      map (fun '(arity, target) => (lift n (remaining + k) arity, target)) lifts))
    (decompose_entry remaining body).
Proof.
  induction body in remaining, k |- *; destruct remaining;
    cbn [lift decompose_entry option_map Nat.add]; try reflexivity;
    try solve [destruct (k <=? n0); reflexivity].
  - rw IHbody.
    now destruct (decompose_entry 0 body) as [[entry lifts]|].
  - rw IHbody3.
    now replace (remaining + S k) with (S (remaining + k)) by lia.
  - rw strip_prods_lift.
    destruct (strip_prods 0 body1) as [[Δ result]|] eqn:strip; cbn [obind option_map]; [|reflexivity].
    rw (strip_prods_length _ _ _ _ strip) IHbody2.
    now destruct (decompose_entry 0 body2) as [[entry lifts]|].
  - rw strip_prods_lift.
    destruct (strip_prods (S remaining) body1) as [[Δ result]|] eqn:strip;
      cbn [obind option_map]; [|reflexivity].
    rw (strip_prods_length _ _ _ _ strip) IHbody2.
    now destruct (decompose_entry (S remaining) body2) as [[entry lifts]|].
Qed.

Local Lemma lift_up_at n k arity target body :
  lift n k (up_at arity target body) =
  up_at (lift n k arity) target (lift n k body).
Proof. now destruct arity. Qed.

Local Lemma apply_entry_lifts_lift depth lifts body n k :
  lift n (depth + k) (apply_entry_lifts depth lifts body) =
  apply_entry_lifts depth (map (fun '(arity, target) => (lift n k arity, target)) lifts)
    (lift n (depth + k) body).
Proof.
  induction lifts as [|[arity target] lifts ih]; cbn [apply_entry_lifts map fold_right];
    [reflexivity|].
  rw lift_up_at ih.
  rw (permute_lift arity n k depth 0 ltac:(lia)) (Nat.add_comm k depth).
  reflexivity.
Qed.

Local Lemma map_branch_apply_entry_lifts_lift lifts (br : branch term) n k :
  map_branch
    (apply_entry_lifts #|br.(bcontext)| (map (fun '(arity, target) => (lift n k arity, target)) lifts))
    id (map_branch_k (lift n) id k br) =
  map_branch_k (lift n) id k (map_branch (apply_entry_lifts #|br.(bcontext)| lifts) id br).
Proof.
  destruct br as [branch_context branch_body]. unfold map_branch, map_branch_k. cbn.
  f_equal. symmetry. apply apply_entry_lifts_lift.
Qed.


Local Lemma view_appplied_tInd_lift n k t :
  PCUICFixPremGuard.view_appplied_tInd (lift n k t) =
  option_map (fun '(ind, u, args) => (ind, u, map (lift n k) args))
    (PCUICFixPremGuard.view_appplied_tInd t).
Proof.
  induction t; cbn [PCUICFixPremGuard.view_appplied_tInd lift]; try reflexivity.
  - rw IHt3.
    destruct (PCUICFixPremGuard.view_appplied_tInd t3) as [[[ind u] args]|];
      cbn [option_map obind]; [|reflexivity].
    now rw map_app.
Qed.

Local Lemma rename_ext_annotation_scope (P : nat -> bool) f g t :
  (forall i, P i -> f i = g i) ->
  PCUICFixPremGuard.annotation_free_vars true P t ->
  rename f t = rename g t.
Proof.
  induction t in P, f, g |- * using term_forall_list_ind;
    cbn [rename PCUICFixPremGuard.annotation_free_vars] in *; intros agree scope; try reflexivity.
  all: try solve [f_equal; solve_all; eauto using shiftn_ext_cond].
  - f_equal; solve_all.
    + eapply map_predicate_shift_eq_spec; solve_all; eauto using shiftn_ext_cond.
    + apply map_branch_shift_eq_spec; solve_all; eauto using shiftn_ext_cond.
  - f_equal. unfold test_def in scope. solve_all; eauto using shiftn_ext_cond.
  - f_equal. unfold test_def in scope. solve_all; eauto using shiftn_ext_cond.
Qed.

Import PCUICFixPremGuardLemmas.AnnotationScopes.

Local Lemma renaming_agreement_under f g n :
  (fun i => shiftn n f i == shiftn n g i) ≐1 shiftnP n (fun i => f i == g i).
Proof.
  intro i. unfold shiftn, shiftnP.
  destruct (Nat.ltb_spec i n); [now rw eqb_refl|].
  destruct (eqb_spec (n + f (i - n)) (n + g (i - n)));
    destruct (eqb_spec (f (i - n)) (g (i - n))); try congruence; lia.
Qed.

Local Lemma allb_of_map_agreement {A B} (f g : A -> B) p xs :
  All (fun a => f a = g a -> is_true (p a)) xs ->
  map f xs = map g xs -> forallb p xs.
Proof.
  induction 1 as [|a xs ha hs ih]; intro equal; [reflexivity|].
  injection equal as head tail. cbn. now rw (ha head) (ih tail).
Qed.

Lemma annotation_scope_from_rename t f g :
  rename f t = rename g t ->
  PCUICFixPremGuard.annotation_free_vars true (fun i => f i == g i) t.
Proof.
  induction t in f, g |- * using term_forall_list_ind;
    cbn [rename PCUICFixPremGuard.annotation_free_vars]; intro same; try reflexivity.
  { injection same as same. now rw same eqb_refl. }
  all: try solve [injection same; intros; auto].
  all: try solve [
    injection same; intros;
    repeat (apply /andP; split);
    try rw -(annotation_vars_ext true _ _ _ (renaming_agreement_under _ _ _));
    solve [eauto]
  ].
  all: try solve [injection same as equal; eapply allb_of_map_agreement; [|exact equal]; solve_all].
  - injection same as same_pars same_indices same_ret discr branches.
    destruct X as [pars [indices [_ ret]]].
    apply /and4P. split.
    + apply /andP. split; eapply allb_of_map_agreement; eauto; solve_all.
    + rw -(annotation_vars_ext true _ _ _ (renaming_agreement_under _ _ _)). now apply ret.
    + now apply IHt.
    + unfold rename_branches, map_branches_k in branches.
      eapply allb_of_map_agreement; [|exact branches].
      eapply All_impl; [exact X0|]. clear.
      intros br [_ ih] equal.
      have same_body := f_equal bbody equal.
      cbn [map_branch_k bbody] in same_body.
      rw -(annotation_vars_ext true _ _ _ (renaming_agreement_under _ _ _)). now apply ih.
  - injection same as eq_pars eq_discr. apply /andP. split; [|now apply IHt].
    eapply allb_of_map_agreement; [|exact eq_pars]. solve_all.
  - injection same as equal. eapply allb_of_map_agreement; [|exact equal].
    eapply All_impl; [exact X|]. clear - f g m. intros d [ht hb] de.
    have eq_ty := f_equal dtype de. have eq_b := f_equal dbody de.
    cbn [map_def map_def_su dtype dbody test_def] in *.
    apply /andP. split; [now apply ht|].
    rw -(annotation_vars_ext true _ _ _ (renaming_agreement_under _ _ _)). now apply hb.
  - injection same as equal. eapply allb_of_map_agreement; [|exact equal].
    eapply All_impl; [exact X|]. clear - f g m. intros d [ht hb] de.
    have eq_ty := f_equal dtype de. have eq_b := f_equal dbody de.
    cbn [map_def map_def_su dtype dbody test_def] in *.
    apply /andP. split; [now apply ht|].
    rw -(annotation_vars_ext true _ _ _ (renaming_agreement_under _ _ _)). now apply hb.
  - destruct p as [tag []]; try reflexivity.
    destruct a as [level default ty entries].
    cbn in X, same |- *.
    destruct X as [hd [ht he]].
    injection same as eqd eqty eqentries.
    rw (ht _ _ eqty) (hd _ _ eqd) !andb_true_r.
    eapply allb_of_map_agreement; [|exact eqentries]. solve_all.
Qed.

Lemma annotation_scope_lift_interval t depth count :
  (lift 1 depth t = lift 1 (depth + count) t) <->
  PCUICFixPremGuard.annotation_free_vars true (fun i => (i <? depth) || (depth + count <=? i)) t.
Proof.
  rw !lift_rename.
  have test : forall i,
    (lift_renaming 1 depth i == lift_renaming 1 (depth + count) i) =
    ((i <? depth) || (depth + count <=? i)).
  { intros i. unfold lift_renaming.
    repeat nat_compare_specs; cbn [orb Nat.add]; try now rw eqb_refl.
    destruct (eqb_spec (S i) i); [lia|reflexivity]. }
  split.
  - intros equal.
    have scoped := annotation_scope_from_rename _ _ _ equal.
    now rw (annotation_vars_ext true _ _ _ test) in scoped.
  - intro scope. eapply rename_ext_annotation_scope; [|exact scope].
    intros i valid. apply eqb_eq. now rw test.
Qed.

Lemma translate_annotation_scope_lift_interval
    (compile : term -> option term) t t' depth count :
  compile t = Some t' ->
  (forall k, compile (lift 1 k t) = Some (lift 1 k t')) ->
  PCUICFixPremGuard.annotation_free_vars true (fun i => (i <? depth) || (depth + count <=? i)) t ->
  PCUICFixPremGuard.annotation_free_vars true (fun i => (i <? depth) || (depth + count <=? i)) t'.
Proof.
  intros _ commutes scope. apply annotation_scope_lift_interval.
  apply annotation_scope_lift_interval in scope.
  pose proof (commutes depth) as lifted. rw scope commutes in lifted.
  now injection lifted.
Qed.

Local Lemma lower_uniform_lift count n k t :
  PCUICFixPremGuard.annotation_free_vars true (fun i => count <=? i) t ->
  rename (fun i => i - count) (lift n (count + k) t) =
  lift n k (rename (fun i => i - count) t).
Proof.
  intro scoped. rw !lift_rename !(rename_compose _ _ _).
  eapply rename_ext_annotation_scope; [|exact scoped].
  unfold Basics.compose, lift_renaming.
  intros i above. apply Nat.leb_le in above. repeat nat_compare_specs; lia.
Qed.

Import EncodingSourceLayout.

Local Lemma recover_encoding_inputs_lift Σ d ds n k :
  (forall kn mib component ind recovered_instance args,
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
    nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
    kn = ind.(inductive_mind) ->
    structural_inductive_view d.(rarg) d.(dtype) = Some (ind, recovered_instance, args) ->
    let nuniform := count_uniform_parameters kn mib in
    let nvarying := mib.(ind_npars) - nuniform + context_assumptions component.(ind_indices) in
    nvarying <= d.(rarg) /\
    forallb (PCUICFixPremGuard.annotation_free_vars true (fun i => nvarying <=? i))
      (firstn nuniform args)) ->
  recover_encoding_inputs Σ (lift_mfixpoint n k (d :: ds)) =
  option_map (fun '(kn, mib, u, fixed, uniform, s) =>
    (kn, mib, u, lift_context n k fixed, map (lift n (#|fixed| + k)) uniform, s))
    (recover_encoding_inputs Σ (d :: ds)).
Proof.
  intro scoped. unfold recover_encoding_inputs, lift_mfixpoint.
  cbn [map map_def map_def_su nth_error rarg dtype dsort obind].
  rw strip_prods_lift.
  destruct (strip_prods d.(rarg) d.(dtype)) as [[ctx ty]|] eqn:strip;
    cbn [obind option_map]; [|reflexivity].
  pose proof (strip_prods_length _ _ _ _ strip) as ctx_size.
  rw strip_up_lift.
  destruct (strip_up ty) eqn:product; cbn [lift obind]; try reflexivity.
  rw strip_lifts_lift view_appplied_tInd_lift.
  destruct (PCUICFixPremGuard.view_appplied_tInd (strip_lifts t1)) as [[[ind instance] args]|] eqn:view;
    cbn [obind option_map]; [|reflexivity].
  destruct (lookup_env Σ ind.(inductive_mind)) as [[|mib]|] eqn:lookup; try reflexivity.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:component_at;
    cbn [obind option_map]; [|reflexivity].
  set nuniform := count_uniform_parameters _ _.
  set nvarying := mib.(ind_npars) - nuniform + context_assumptions component.(ind_indices).
  rw strip_prods_lift.
  destruct (strip_prods (d.(rarg) - nvarying) d.(dtype)) as [[fixed residual]|] eqn:fixed_view;
    cbn [obind option_map]; [|reflexivity].
  have args_view : structural_inductive_view d.(rarg) d.(dtype) = Some (ind, instance, args).
  { unfold structural_inductive_view. rw strip. cbn [obind]. now rw product view. }
  specialize (scoped _ _ _ _ _ _ lookup component_at eq_refl args_view).
  cbn zeta in scoped.
  pose proof (strip_prods_length _ _ _ _ fixed_view) as fixed_size.
  rw firstn_map !map_map.
  f_equal. f_equal. f_equal.
  apply map_ext_in. intros arg member.
  destruct scoped as [fits scoped].
  have scoped_arg := proj1 (forallb_forall _ _) scoped arg member.
  replace (#|ctx| + k) with (nvarying + (#|fixed| + k)) by lia.
  exact (lower_uniform_lift _ _ _ _ scoped_arg).
Qed.

Lemma recover_encoding_inputs_lift_from_guard Σ Σ' Γ source source_tail target target_tail n k :
  translated_declarations (translate_fixpoints encode_fix) Σ Σ' ->
  PCUICFixPremGuard.check_fix Σ Γ (source :: source_tail) ->
  translate_def (translate_fixpoints encode_fix Σ') source = Some target ->
  (forall ind u args arg arg',
    structural_inductive_view source.(rarg) source.(dtype) = Some (ind, u, args) ->
    In arg args ->
    translate_fixpoints encode_fix Σ' arg = Some arg' ->
    forall cutoff, translate_fixpoints encode_fix Σ' (lift 1 cutoff arg) =
      Some (lift 1 cutoff arg')) ->
  recover_encoding_inputs Σ'.1 (lift_mfixpoint n k (target :: target_tail)) =
  option_map (fun '(kn, mib, u, fixed, uniform, s) =>
    (kn, mib, u, lift_context n k fixed, map (lift n (#|fixed| + k)) uniform, s))
    (recover_encoding_inputs Σ'.1 (target :: target_tail)).
Proof.
  intros declarations guarded translated preserve_scope.
  apply recover_encoding_inputs_lift.
  intros kn mib component ind u args lookup component_at -> raw_view. cbn zeta.
  destruct (guard_uniform_scope_translated _ _ _ _ _ _ _ _ _ _ _
    declarations guarded translated raw_view lookup component_at)
    as [source_uniform [fits [scoped [translated_uniform [[source_args [source_view members]] _]]]]].
  split; [exact fits|].
  apply translate_list_as_All2 in translated_uniform.
  revert scoped members.
  induction translated_uniform as [|arg arg' tail tail' arg_at tail_at ih]; cbn [forallb].
  - auto.
  - move/andP => [arg_scope tail_scope] members. apply/andP. split.
    + change (PCUICFixPremGuard.annotation_free_vars true
        (fun i => (i <? 0) || (0 + (mib.(ind_npars) - count_uniform_parameters ind.(inductive_mind) mib +
          context_assumptions component.(ind_indices)) <=? i)) arg').
      eapply translate_annotation_scope_lift_interval; [exact arg_at| |exact arg_scope].
      eapply preserve_scope; [exact source_view|apply members; now left|exact arg_at].
    + apply ih; [exact tail_scope|]. intros x member. apply members. now right.
Qed.


Local Lemma lift_map_rels n cutoff len :
  len <= cutoff ->
  map (lift n cutoff) (map tRel (seq 0 len)) = map tRel (seq 0 len).
Proof.
  intros bound. rw map_map. apply map_ext_in. intros i member.
  apply in_seq in member. cbn [lift].
  now destruct (Nat.leb_spec cutoff i); [lia|].
Qed.

Local Lemma lift_subst_closed n k values t :
  closedn #|values| t ->
  subst (map (lift n k) values) 0 t = lift n k (subst values 0 t).
Proof.
  intro closed. rw distr_lift_subst. f_equal.
  symmetry. apply lift_closed. eapply closed_upwards; [exact closed|lia].
Qed.

Local Lemma lift_subst_context_closed n k j values ctx :
  closedn_ctx (j + #|values|) ctx ->
  subst_context (map (lift n k) values) j ctx =
    lift_context n (j + k) (subst_context values j ctx).
Proof.
  intro closed. rw distr_lift_subst_context_rec.
  have extended : closedn_ctx (#|values| + k + j) ctx
    by eapply closedn_ctx_upwards; [exact closed|lia].
  now rw (closed_ctx_lift n _ _ extended).
Qed.

Lemma recovered_inductive_declared Σ defs kn mib u fixed uniform s :
  recover_encoding_inputs Σ defs = Some (kn, mib, u, fixed, uniform, s) ->
  declared_minductive Σ kn mib.
Proof.
  unfold recover_encoding_inputs.
  destruct defs as [|d defs]; [discriminate|].
  cbn [nth_error obind].
  destruct (strip_prods (rarg d) (dtype d)) as [[ctx ty]|]; cbn [obind]; [|discriminate].
  destruct (strip_up ty); try discriminate.
  destruct (PCUICFixPremGuard.view_appplied_tInd (strip_lifts t1)) as [[[ind instance] args]|];
    cbn [obind]; [|discriminate].
  destruct (lookup_env Σ ind.(inductive_mind)) as [[|block]|] eqn:lookup; try discriminate.
  destruct (nth_error block.(ind_bodies) ind.(inductive_ind)); cbn [obind]; [|discriminate].
  destruct (strip_prods _ _) as [[prefix residual]|]; cbn [obind]; [|discriminate].
  intros [= <- <- _ _ _ _]. exact (declared_minductive_from_gen lookup).
Qed.

Local Lemma fix_result_sort_lift r t n k :
  PCUICFixPremGuard.fix_result_sort r (lift n k t) = PCUICFixPremGuard.fix_result_sort r t.
Proof.
  induction t in r, k |- *; cbn [lift PCUICFixPremGuard.fix_result_sort]; try reflexivity.
  all: destruct r; cbn; auto.
Qed.

Lemma check_common_result_sort_lift defs n k :
  PCUICFixPremGuard.check_common_result_sort (lift_mfixpoint n k defs) = PCUICFixPremGuard.check_common_result_sort defs.
Proof.
  unfold PCUICFixPremGuard.check_common_result_sort, lift_mfixpoint.
  destruct defs as [|d defs]; [reflexivity|].
  cbn [map rarg dtype map_def map_def_su].
  rewrite fix_result_sort_lift.
  destruct (PCUICFixPremGuard.fix_result_sort (rarg d) (dtype d)); [|reflexivity].
  cbn [forallb].
  rewrite fix_result_sort_lift forallb_map.
  f_equal. apply forallb_ext. intro x.
  cbn [rarg dtype map_def map_def_su]. now rewrite fix_result_sort_lift.
Qed.

Local Lemma strengthen_lift n k depth count t :
  PCUICFixPremGuard.annotation_free_vars true (fun i => (i <? depth) || (depth + count <=? i)) t ->
  rename (shiftn depth (fun i => i - count)) (lift n (depth + count + k) t) =
  lift n (depth + k) (rename (shiftn depth (fun i => i - count)) t).
Proof.
  intro scoped. rw !lift_rename !(rename_compose _ _ _).
  eapply rename_ext_annotation_scope; [|exact scoped].
  unfold Basics.compose, shiftn, lift_renaming.
  intros i valid.
  move/orP: valid => [/Nat.ltb_lt below|/Nat.leb_le above].
  all: repeat nat_compare_specs; lia.
Qed.

Local Lemma strengthen_lift_positive n k depth count t :
  0 < k ->
  rename (shiftn depth (fun i => i - count)) (lift n (depth + count + k) t) =
  lift n (depth + k) (rename (shiftn depth (fun i => i - count)) t).
Proof.
  intro positive.
  rw !lift_rename !(rename_compose _ _ _).
  apply rename_ext. intro i.
  unfold Basics.compose, shiftn, lift_renaming.
  repeat nat_compare_specs; lia.
Qed.

Local Lemma lifted_method_context n k nfix (ctx : context) :
  lift_context nfix 0 (lift_context n k ctx) =
  lift_context n (nfix + k) (lift_context nfix 0 ctx).
Proof.
  induction ctx as [|decl ctx ih]; [reflexivity|].
  rw !lift_context_snoc0 !lift_context_length ih.
  unfold snoc. f_equal.
  unfold lift_decl. rw !compose_map_decl.
  apply map_decl_ext. intro t.
  have bound : #|ctx| + 0 <= #|ctx| + k by lia.
  rw (permute_lift t n (#|ctx| + k) nfix (#|ctx| + 0) bound). f_equal. lia.
Qed.

Local Lemma recursive_arguments_bounded (defs : mfixpoint) depth k :
  0 < #|defs| ->
  Forall (fun entry => entry.1 < depth + #|defs| + k)
    (mapi (fun i (d : def sort term) => (depth + (#|defs| - S i), d.(rarg))) defs).
Proof.
  intros nonempty.
  apply Forall_forall. intros entry member.
  destruct (In_nth_error _ _ member) as [i at_entry].
  rw nth_error_mapi in at_entry.
  destruct (nth_error defs i); cbn [option_map] in at_entry; [|discriminate].
  inversion at_entry; cbn [fst]. lia.
Qed.

Local Lemma lift_subst_under_closed n k j values t :
  closedn (j + #|values|) t ->
  subst (map (lift n k) values) j t = lift n (j + k) (subst values j t).
Proof.
  intro closed. rw distr_lift_subst_rec. f_equal.
  symmetry. apply lift_closed. eapply closed_upwards; [exact closed|lia].
Qed.

Lemma encode_method_lift defs nfixed s method values (source : nat * branch term) n k :
  0 < #|defs| ->
  closedn_ctx #|values| method.(method_inputs) ->
  closedn (#|method_inputs method| + #|values|) method.(method_result) ->
  forallb (closedn (#|method_inputs method| + #|values|)) method.(method_motive_arguments) ->
  Forall (fun position => position < #|method_inputs method|) method.(method_field_positions) ->
  #|method_field_positions method| + #|method_motive_arguments method| = source.1 ->
  let ctx := subst_context values 0 method.(method_inputs) in
  let depth := #|ctx| in
  let specialize := subst values depth in
  let replacements := map tRel method.(method_field_positions) ++
    List.rev (map specialize method.(method_motive_arguments)) in
  let body := inst (fun i =>
    match nth_error replacements i with
    | Some value => lift #|defs| depth value
    | None => tRel (depth + (i - source.1))
    end) (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody)) in
  let rargs := mapi (fun i (def : def sort term) =>
    (depth + (#|defs| - S i), def.(rarg))) defs in
  (0 < nfixed + k \/
   PCUICFixPremGuard.annotation_free_vars true
     (fun i => (i <? depth) || (depth + #|defs| <=? i))
     (substitute_reccall rargs (lift_context #|defs| 0 ctx) 0 body [])) ->
  encode_method (lift_mfixpoint n k defs) nfixed s method
    (map (lift n (nfixed + k)) values)
    (source.1, map_branch (lift n (source.1 + #|defs| + nfixed + k)) id source.2) =
  lift n (nfixed + k) (encode_method defs nfixed s method values source).
Proof.
  intros nonempty closed_ctx closed_result closed_args field_bounds arity.
  intros ctx depth specialize replacements body rargs scoped.
  unfold encode_method. destruct source as [original_depth br].
  cbn [fst snd map_branch bbody] in *.
  change (#|lift_mfixpoint n k defs|) with (#|map (map_def (lift n k) (lift n (#|defs| + k))) defs|).
  rw length_map.
  rw exchange_fixed_arguments_lift.
  pose cutoff := nfixed + k.
  have ctx_lift : subst_context (map (lift n cutoff) values) 0 (method_inputs method) =
      lift_context n cutoff ctx
    by apply lift_subst_context_closed.
  rw ctx_lift lift_context_length.
  have depth_eq : depth = #|method_inputs method| by unfold depth, ctx; apply subst_context_length.
  have lift_result := lift_subst_under_closed n cutoff depth values (method_result method).
  rw depth_eq in lift_result. rw -depth_eq in lift_result.
  rw (lift_result ltac:(now rw depth_eq)).
  have lift_args : map (subst (map (lift n cutoff) values) depth) (method_motive_arguments method) =
    map (lift n (depth + cutoff)) (map specialize (method_motive_arguments method)).
  { rw map_map. apply map_ext_in. intros arg member.
    apply lift_subst_under_closed. rw depth_eq.
    exact (proj1 (forallb_forall _ _) closed_args _ member). }
  have fields : map (lift n (depth + cutoff)) (map tRel (method_field_positions method)) =
    map tRel (method_field_positions method).
  { rw map_map. apply map_ext_in. intros position member. cbn [lift].
    have lt := proj1 (Forall_forall _ _) field_bounds position member.
    destruct (Nat.leb_spec (depth + cutoff) position); [lia|reflexivity]. }
  have replacement_len : #|replacements| = original_depth.
  { unfold replacements. now rw length_app !length_map List.length_rev length_map. }
  have lift_replacements : map tRel (method_field_positions method) ++
    List.rev (map (subst (map (lift n cutoff) values) depth) (method_motive_arguments method)) =
    map (lift n (depth + cutoff)) replacements.
  { unfold replacements. now rw lift_args map_app fields map_rev. }
  rw lift_replacements.
  have rename_body := instantiate_branch_binders_lift n cutoff depth #|defs| replacements
    (exchange_fixed_arguments #|defs| nfixed original_depth br.(bbody)).
  cbv zeta in rename_body. rw length_map replacement_len in rename_body.
  fold body in rename_body.
  replace (original_depth + #|defs| + nfixed + k)
    with (original_depth + #|defs| + cutoff) by (unfold cutoff; lia).
  rw rename_body.
  have args_stable :
    mapi (fun i (d : def sort term) => (depth + (#|defs| - S i), d.(rarg)))
      (lift_mfixpoint n k defs) = rargs.
  { unfold rargs, lift_mfixpoint. now rw mapi_map. }
  rw args_stable lifted_method_context.
  have calls := substitute_reccall_lift n (#|defs| + cutoff)
    (lift_context #|defs| 0 ctx) 0 rargs body [] ltac:(lia).
  cbn [map Nat.add] in calls. rw lift_context_length Nat.add_assoc in calls.
  have bounds := recursive_arguments_bounded defs depth cutoff nonempty.
  rw (calls bounds).
  rw lift_it_mkLambda_or_LetIn.
  destruct scoped as [positive|scoped].
  - now rw (strengthen_lift_positive n cutoff depth #|defs|).
  - now rw (strengthen_lift n cutoff depth #|defs|).
Qed.

Local Lemma map2i_translate_right {A B C D E}
    (f : nat -> A -> D -> E) (g : nat -> A -> B -> C)
    (translate_b : B -> D) (translate_c : C -> E) xs ys start :
  (forall j a b, nth_error xs j = Some a -> nth_error ys j = Some b ->
    f (start + j) a (translate_b b) = translate_c (g (start + j) a b)) ->
  map2i_rec f start xs (map translate_b ys) = map translate_c (map2i_rec g start xs ys).
Proof.
  induction xs as [|a xs ih] in start, ys |- *; destruct ys as [|b ys];
    cbn [map2i_rec map]; intro pointwise; try reflexivity.
  have hd := pointwise 0 a b eq_refl eq_refl.
  rw Nat.add_0_r in hd. rw hd.
  f_equal. eapply ih. intros j ctor br at_ctor at_br.
  replace (S start + j) with (start + S j) by lia.
  exact (pointwise (S j) _ _ at_ctor at_br).
Qed.

Import PCUICFixPremGuard.

Lemma recovered_guarded_layout Σ Σ' Γ source source_tail target target_tail
    kn mib u fixed uniform s :
  translated_declarations (translate_fixpoints encode_fix) Σ Σ' ->
  check_fix Σ Γ (source :: source_tail) ->
  translate_def (translate_fixpoints encode_fix Σ') source = Some target ->
  recover_encoding_inputs Σ'.1 (target :: target_tail) = Some (kn, mib, u, fixed, uniform, s) ->
  exists mib_source prefix,
    recover_fixpoint_block Σ.1 (map skeleton_def (source :: source_tail)) =
      Some (kn, mib_source, u, prefix) /\
    translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib_source = Some mib /\
    #|fixed| = prefix.(prefix_nfixed) /\
    #|uniform| = count_uniform_parameters kn mib.
Proof.
  intros env guarded translated. unfold recover_encoding_inputs.
  cbn [nth_error obind].
  destruct (strip_prods target.(rarg) target.(dtype)) as [[ctx ty]|] eqn:strip;
    cbn [obind]; [|discriminate].
  destruct (strip_up ty) eqn:product; try discriminate.
  destruct (view_appplied_tInd (strip_lifts t1)) as [[[ind instance] args]|] eqn:view;
    cbn [obind]; [|discriminate].
  destruct (lookup_env Σ'.1 ind.(inductive_mind)) as [[|block]|] eqn:lookup; try discriminate.
  destruct (nth_error block.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:component_at;
    cbn [obind]; [|discriminate].
  set nuniform := count_uniform_parameters _ _.
  set nvarying := block.(ind_npars) - nuniform + context_assumptions component.(ind_indices).
  destruct (strip_prods (target.(rarg) - nvarying) target.(dtype)) as [[prefix_ctx residual]|] eqn:prefix_at;
    cbn [obind]; [|discriminate].
  intros [= <- <- <- <- <- _].
  have structural : structural_inductive_view target.(rarg) target.(dtype) = Some (ind, instance, args).
  { unfold structural_inductive_view. rw strip. cbn [obind]. now rw product view. }
  destruct (guard_uniform_scope_translated _ _ _ _ _ _ _ _ _ _ _
    env guarded translated structural lookup component_at)
    as [uniform_source [_ [_ [_ [_ [source_mib [prefix [recovery [translated_mib [fixed_length args_length]]]]]]]]]].
  exists source_mib, prefix. split; [exact recovery|].
  split; [exact translated_mib|]. split.
  - rw (strip_prods_length _ _ _ _ prefix_at). symmetry. exact fixed_length.
  - rw length_map length_firstn. now apply Nat.min_l.
Qed.

Lemma guarded_target_arities Σ Σ' defs defs' kn mib mib' u prefix :
  recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib = Some mib' ->
  Forall (fun (member : def sort term) => prefix.(prefix_nfixed) <= S member.(rarg)) defs'.
Proof.
  intros recovered shape members block.
  have shape_length : #|defs| = #|mib.(ind_bodies)|.
  { unfold check_annotated_block in shape.
    have recovery : recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs) =
      recover_fixpoint_block Σ (map skeleton_def defs) by destruct defs as [|[] defs].
    rw recovery recovered in shape. move/andP: shape => [_ shape].
    pose proof (forallb2_length _ _ _ shape) as len. now rw mapi_length in len. }
  destruct (translate_inductive_layout _ _ _ block) as [_ [_ components]].
  have length_defs : #|defs'| = #|mib'.(ind_bodies)|.
  { unfold translate_mfixpoint in members. rw -(translate_list_length _ _ _ members) shape_length.
    now apply All2_length in components. }
  apply Forall_forall. intros d member.
  destruct (In_nth_error _ _ member) as [i at_member].
  destruct (nth_error mib'.(ind_bodies) i) as [component|] eqn:at_component.
  - destruct (translated_guarded_prefix_member_layout _ _ _ _ _ _ _ _ _ _ _ _
      recovered shape members block at_member at_component) as [arity _]. lia.
  - apply nth_error_None in at_component. have below : i < #|defs'|
      by apply nth_error_Some; rw at_member; discriminate.
    lia.
Qed.

Import RecursiveCallScope.


(** The input to raw lowering fits in the structural telescope of the
    translated definition, by the source guard's layout check. *)
Lemma guarded_translated_recovery_fits Σ Σ' Γ source source_tail target
    (env : translated_declarations (translate_fixpoints encode_fix) Σ Σ') :
  check_fix Σ Γ (source :: source_tail) ->
  translate_def (translate_fixpoints encode_fix Σ') source = Some target ->
  forall ind instance args mib component,
    structural_inductive_view target.(rarg) target.(dtype) = Some (ind, instance, args) ->
    lookup_env Σ'.1 ind.(inductive_mind) = Some (InductiveDecl mib) ->
    nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
    mib.(ind_npars) - count_uniform_parameters ind.(inductive_mind) mib +
      context_assumptions component.(ind_indices) <= target.(rarg).
Proof.
  intros guarded translated ind instance args mib component view lookup selected.
  destruct (guard_uniform_scope_translated _ _ _ _ _ _ _ _ _ _ _ env guarded translated view lookup selected)
    as [uniform [fits _]].
  exact fits.
Qed.

Local Lemma all_option_outputs_fields {A : Type} (P : term -> Type)
    (f : A -> option term) inputs outputs :
  All (fun input => forall output, f input = Some output -> P output) inputs ->
  map_option_out (map f inputs) = Some outputs ->
  All P outputs.
Proof.
  induction 1 as [|input inputs step rest ih] in outputs |- *; cbn [map map_option_out].
  - now intros [= <-]; constructor.
  - destruct (f input) as [output|] eqn:computed; [|discriminate].
    destruct (map_option_out (map f inputs)) as [tail|] eqn:outputs_at; [|discriminate].
    intros [= <-]. constructor; [now apply step|now apply ih].
Qed.

Lemma recursive_method_replace_and_lower r field defs ctx body result :
  r 0 = None ->
  recursive_context_fields r field ctx ->
  recursive_calls_use_fields (under_call_binders (#|ctx| + #|defs|) None r)
    (under_call_binders (#|ctx| + #|defs|) false field) body [] ->
  recursive_calls_use_fields (under_call_binders (#|ctx| + #|defs|) None r)
    (under_call_binders (#|ctx| + #|defs|) false field) result [] ->
  let rargs := mapi (fun (i : nat) (d : def sort term) =>
    (#|ctx| + (#|defs| - S i), d.(rarg))) defs in
  let replaced := substitute_reccall rargs (lift_context #|defs| 0 ctx) 0 body [] in
  let lower := shiftn #|ctx| (fun n => n - #|defs|) in
  recursive_calls_use_fields (under_call_binders #|ctx| None r)
    (under_call_binders #|ctx| false field) (rename lower replaced) [] ×
  recursive_calls_use_fields (under_call_binders #|ctx| None r)
    (under_call_binders #|ctx| false field) (rename lower result) [].
Proof.
  intros gap ctx_scope body_scope result_scope keys replaced lower. split.
  - apply recursive_calls_transport_lower; [exact gap|]. unfold replaced.
    eapply recursive_calls_replace_inner; [ |exact body_scope|constructor|constructor].
    constructor.
    + intro i. unfold under_call_binders.
      destruct (Nat.ltb_spec i (#|ctx|+#|defs|)) as [inside|outside].
      * intros [impossible|impossible]; [now destruct impossible|discriminate].
      * intros _. apply lookup_recarg_absent. intros found arg member same; subst found.
        unfold keys in member. destruct (In_nth_error _ _ member) as [j located].
        rw nth_error_mapi in located.
        destruct (nth_error defs j) as [d|] eqn:decl; [|discriminate].
        cbn in located. injection located as <- _.
        have below : 0 < #|defs| by (have := nth_error_Some_length decl; lia).
        lia.
    + intros i local. unfold under_call_binders. rw lift_context_length in local.
      now rw (proj2 (Nat.ltb_lt i (#|ctx|+#|defs|)) ltac:(lia)).
    + intros j d found. rw nth_error_lift_context in found.
      destruct (nth_error ctx j) as [raw|] eqn:raw_at; [|discriminate].
      cbn [option_map] in found. injection found as <-.
      cbn [Nat.add map_decl decl_type].
      have scope := recursive_context_fields_type _ _ _ _ _ raw_at ctx_scope.
      have inserted := recursive_calls_lift_prefix _ _ _ #|defs| _ scope.
      have shifted := recursive_calls_below_weakening _ _ _ (S j) inserted.
      cbn [Nat.add] in shifted |- *.
      eapply recursive_calls_map_ext; [ | | exact shifted]; intro i;
        rw recursive_call_binders_add; f_equal;
        have bound := nth_error_Some_length raw_at; lia.
  - now apply recursive_calls_transport_lower.
Qed.

Lemma exchange_fixed_arguments_preserves_fields r field nfix nfixed depth body :
  recursive_calls_use_fields (under_call_binders (depth+nfix+nfixed) None r)
    (under_call_binders (depth+nfix+nfixed) false field) body [] ->
  recursive_calls_use_fields (under_call_binders (depth+nfix+nfixed) None r)
    (under_call_binders (depth+nfix+nfixed) false field)
    (exchange_fixed_arguments nfix nfixed depth body) [].
Proof.
  intro scope. unfold exchange_fixed_arguments.
  destruct (nfixed == 0) eqn:empty; [exact scope|].
  eapply recursive_calls_rename_prefix; [ | | exact scope].
  - intros i below. unfold shiftn.
    destruct (Nat.ltb_spec i depth) as [local|above]; [lia|].
    destruct (Nat.ltb_spec (i-depth) nfixed); [lia|].
    destruct (Nat.ltb_spec (i-depth) (nfixed+nfix)); lia.
  - intro i. unfold shiftn.
    rw (proj2 (Nat.ltb_ge (depth+nfix+nfixed+i) depth) ltac:(lia)).
    rw (proj2 (Nat.ltb_ge (depth+nfix+nfixed+i-depth) nfixed) ltac:(lia)).
    rw (proj2 (Nat.ltb_ge (depth+nfix+nfixed+i-depth) (nfixed+nfix)) ltac:(lia)).
    lia.
Qed.

Lemma recursive_calls_relocate_method_fields r field old_depth new_depth nfix f t :
  (forall i, f (old_depth+i) = new_depth+i) ->
  (forall count i, outside_recursive_block count new_depth (f i) =
    outside_recursive_block count old_depth i) ->
  recursive_calls_use_fields (under_call_binders (old_depth+nfix) None r)
    (under_call_binders (old_depth+nfix) false field) t [] ->
  recursive_calls_use_fields (under_call_binders (new_depth+nfix) None r)
    (under_call_binders (new_depth+nfix) false field) (rename f t) [].
Proof.
  intros ambient preserved cert. eapply recursive_calls_rename_prefix; [ | | exact cert].
  - intros i below. destruct (Nat.lt_ge_cases i old_depth) as [local|after].
    + have h := preserved (S (f i)) i.
      unfold outside_recursive_block in h.
      rw (proj2 (Nat.ltb_lt i old_depth) local) /= in h.
      rw (proj2 (Nat.leb_gt (new_depth+S (f i)) (f i)) ltac:(lia)) orb_false_r in h.
      have := proj1 (Nat.ltb_lt _ _) h. lia.
    + replace i with (old_depth+(i-old_depth)) at 1 by lia. rw ambient. lia.
  - intro i. now rw -Nat.add_assoc ambient Nat.add_assoc.
Qed.

Lemma recursive_calls_of_closedn r field cutoff t :
  closedn cutoff t ->
  recursive_calls_use_fields (under_call_binders cutoff None r)
    (under_call_binders cutoff false field) t [].
Proof.
  intro closed. refine (recursive_calls_use_fields_of_scoped _ _ t [] _).
  refine (on_free_vars_ambient_annotation _ t _).
  pose proof (closedn_on_free_vars (P := xpred0) closed) as free.
  eapply on_free_vars_impl; [|exact free].
  intro i. unfold shiftnP, under_call_binders, no_recursive_call.
  now destruct (i <? cutoff).
Qed.

Lemma parameter_substitution_uses_fields r field decls args values result :
  alli (fun i d => closed_decl i d) #|values| decls ->
  All (fun t => recursive_calls_use_fields r field t []) args ->
  All (fun t => recursive_calls_use_fields r field t []) values ->
  make_context_subst decls args values = Some result ->
  All (fun t => recursive_calls_use_fields r field t []) result.
Proof.
  induction decls as [|[na [value|] ty s] decls ih] in args, values |- *;
    cbn [make_context_subst decl_body length alli].
  - destruct args; [now intros _ _ all_values [= <-]|discriminate].
  - move/andP=> [/andP [value_closed _] closed_decls] all_args all_values computed.
    eapply (ih args (subst0 values value :: values)); [exact closed_decls|exact all_args| |exact computed].
    constructor; [|exact all_values]. apply recursive_calls_subst_values_zero; [exact all_values|].
    now apply recursive_calls_of_closedn.
  - move/andP=> [_ closed_decls].
    destruct args as [|arg args]; [discriminate|].
    intros all_args all_values computed.
    inversion all_args as [|? ? arg_scope args_scope]; subst.
    eapply (ih args (arg :: values)); [exact closed_decls|exact args_scope|now constructor|exact computed].
Qed.

Local Lemma closed_context_parameter_declarations (ctx : context) :
  closedn_ctx 0 ctx ->
  alli (fun i d => closed_decl i d) 0 (List.rev ctx).
Proof.
  intro closed.
  pose proof (fst (closedn_ctx_spec 0 ctx) (box closed)) as H.
  revert H. generalize 0 at 1 2.
  induction (List.rev ctx) as [|d ds ih]; intros i H; [reflexivity|].
  depelim H. cbn [alli]. apply/andP. split; [exact (unbox b)|now apply ih].
Qed.

Lemma closed_parameter_substitution_uses_fields r field ctx args result :
  closedn_ctx 0 ctx ->
  All (fun t => recursive_calls_use_fields r field t []) args ->
  make_context_subst (List.rev ctx) args [] = Some result ->
  All (fun t => recursive_calls_use_fields r field t []) result.
Proof.
  intros closed args_scope computed.
  eapply parameter_substitution_uses_fields; [|exact args_scope|constructor|exact computed].
  now apply closed_context_parameter_declarations.
Qed.

Lemma subst_closed_schema_uses_fields r field cutoff values schema :
  All (fun t => recursive_calls_use_fields r field t []) values ->
  closedn_ctx (cutoff + #|values|) schema ->
  recursive_context_fields (under_call_binders cutoff None r) (under_call_binders cutoff false field)
    (subst_context values cutoff schema).
Proof.
  intros vals. induction schema as [|[na [body|] ty s] tail ih].
  - intros _. exact tt.
  - rw closedn_ctx_cons. move/andP=> [tail_closed /andP [body_closed ty_closed]].
    rw subst_context_snoc. cbn [recursive_context_fields].
    split; [|now apply ih].
    unfold recursive_declaration_fields.
    cbn [subst_decl map_decl decl_type decl_body option_map].
    rw subst_context_length. split.
    + eapply recursive_calls_map_ext; [ | |apply recursive_calls_subst_values; [exact vals|]].
      * intro i. symmetry. apply recursive_call_binders_add.
      * intro i. symmetry. apply recursive_call_binders_add.
      * apply recursive_calls_of_closedn.
        eapply closed_upwards; [exact ty_closed|lia].
    + eapply recursive_calls_map_ext; [ | |apply recursive_calls_subst_values; [exact vals|]].
      * intro i. symmetry. apply recursive_call_binders_add.
      * intro i. symmetry. apply recursive_call_binders_add.
      * apply recursive_calls_of_closedn.
        eapply closed_upwards; [exact body_closed|lia].
  - rw closedn_ctx_cons. move/andP=> [tail_closed ty_closed].
    rw subst_context_snoc. cbn [recursive_context_fields].
    split; [|now apply ih].
    unfold recursive_declaration_fields.
    cbn [subst_decl map_decl decl_type decl_body option_map].
    rw subst_context_length. split; [|exact tt].
    eapply recursive_calls_map_ext; [ | |apply recursive_calls_subst_values; [exact vals|]].
    + intro i. symmetry. apply recursive_call_binders_add.
    + intro i. symmetry. apply recursive_call_binders_add.
    + apply recursive_calls_of_closedn.
      eapply closed_upwards; [exact ty_closed|lia].
Qed.

Lemma context_arguments_use_fields r field ctx offset depth :
  offset + #|ctx| <= depth ->
  All (fun t => recursive_calls_use_fields (under_call_binders depth None r)
    (under_call_binders depth false field) t []) (context_arguments ctx offset).
Proof.
  intro bounded. apply In_All. intros t member. apply recursive_calls_of_closedn.
  eapply closed_upwards; [|exact bounded].
  unfold context_arguments in member.
  exact (proj1 (forallb_forall _ _) (closedn_to_extended_list_k ctx offset) t member).
Qed.

Lemma recursive_context_fields_map_ext r r' field field' ctx :
  r ≐1 r' -> field ≐1 field' ->
  recursive_context_fields r field ctx ->
  recursive_context_fields r' field' ctx.
Proof.
  intros keys fields. induction ctx as [|[na [body|] ty s] tail ih]; [easy| |];
    intros [[type_scope body_scope] tail_scope]; cbn [recursive_context_fields recursive_declaration_fields decl_type decl_body];
    split; [split|now apply ih|split|now apply ih].
  all: try exact tt.
  all: first [eapply recursive_calls_map_ext; [ | |exact type_scope]
          |eapply recursive_calls_map_ext; [ | |exact body_scope]].
  all: intro i; unfold under_call_binders; destruct (i <? #|tail|); auto.
Qed.

Definition lift_source n k nfixed nfix (source : encoding_source) : encoding_source :=
  {| source_motive := lift n (nfixed + k) source.(source_motive);
     source_branches := map (fun '(depth, br) =>
       (depth, map_branch (lift n (depth + nfix + nfixed + k)) id br)) source.(source_branches) |}.

Local Lemma prepare_source_lift n k nfixed nfix idecl source :
  nfixed <= S source.(rarg) ->
  (let* (ctx, result, s) := read_source_type
     (map_def (lift n k) (lift n (nfix + k)) source) in
   prepare_source nfixed idecl (map_def (lift n k) (lift n (nfix + k)) source)
     (firstn (S source.(rarg) - nfixed) ctx) result s) =
  option_map (lift_source n k nfixed nfix)
  (let* (ctx, result, s) := read_source_type source in
   prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s).
Proof.
  intro bound. unfold read_source_type. cbn [map_def map_def_su dtype dsort rarg].
  rw strip_prods_s_lift.
  destruct (strip_prods_s _ source.(dtype) source.(dsort)) as [[[ctx result] s]|] eqn:strip;
    cbn [obind option_map]; [|reflexivity].
  have ctx_size := strip_prods_s_length _ _ _ _ _ _ strip.
  rw lift_context_firstn_at ctx_size.
  replace (S source.(rarg) - (S source.(rarg) - nfixed) + k)
    with (nfixed + k) by lia.
  unfold prepare_source. cbn [map_def map_def_su dbody rarg].
  rw decompose_entry_lift.
  destruct (decompose_entry _ _) as [[core lifts]|]; cbn [obind option_map]; [|reflexivity].
  destruct core; cbn [lift]; try reflexivity.
  destruct core; cbn [lift]; try reflexivity.
  destruct n0 as [|j].
  - cbn [Nat.leb]. unfold map_branches_k, lift_source, make_motive.
    cbn [source_motive source_branches].
    have zero_cmp : (S source.(rarg) + (nfix + k) <=? 0) = false by apply Nat.leb_gt; lia.
    rw zero_cmp. cbn [option_map source_motive source_branches].
    rw lift_it_mkLambda_or_LetIn length_firstn ctx_size.
    replace (min (S source.(rarg) - nfixed) (S source.(rarg)) + (nfixed + k))
      with (S source.(rarg) + k) by lia.
    f_equal. f_equal.
    rw firstn_map.
    generalize (firstn #|ind_ctors idecl| brs) as branches.
    intros branches. induction branches as [|[ctx0 body] branches ih];
      cbn [map map_branches_k map_branch_k map_branch bcontext bbody]; [reflexivity|].
    rw ih. f_equal.
    unfold map_branch, map_branch_k, id. cbn [bcontext bbody].
    replace (#|ctx0| + (S source.(rarg) - nfixed) + nfix + nfixed + k)
      with (#|ctx0| + (S source.(rarg) + (nfix + k))) by lia.
    now rw apply_entry_lifts_lift.
  - destruct (S (rarg source) + (nfix + k) <=? S j); [now rw Nat.add_succ_r|reflexivity].
Qed.

Definition lift_method_branch n k nfixed nfix (source : nat * branch term) :=
  let '(depth, br) := source in
  (depth, map_branch (lift n (depth + nfix + nfixed + k)) id br).

Lemma encode_methods_lift defs nfixed s base previous methods branches values n k :
  #|values| = base + previous ->
  All2i (fun previous method source => forall values, #|values| = base + previous ->
    encode_method (lift_mfixpoint n k defs) nfixed s method
      (map (lift n (nfixed + k)) values) (lift_method_branch n k nfixed #|defs| source) =
    lift n (nfixed + k) (encode_method defs nfixed s method values source)) previous methods branches ->
  encode_methods (lift_mfixpoint n k defs) nfixed s methods
    (map (lift_method_branch n k nfixed #|defs|) branches)
    (map (lift n (nfixed + k)) values) =
  option_map (map (lift n (nfixed + k))) (encode_methods defs nfixed s methods branches values).
Proof.
  intros len related.
  induction related as [j|j method source methods branches next tail ih] in values, len |- *.
  - reflexivity.
  - cbn [map encode_methods]. rw (next values len).
    change (lift n (nfixed + k) (encode_method defs nfixed s method values source) ::
      map (lift n (nfixed + k)) values) with
      (map (lift n (nfixed + k)) (encode_method defs nfixed s method values source :: values)).
    have len' : #|encode_method defs nfixed s method values source :: values| = base + S j by cbn; lia.
    rw (ih _ len').
    now destruct (encode_methods defs nfixed s methods branches
      (encode_method defs nfixed s method values source :: values)).
Qed.

Lemma make_context_subst_length decls args values result :
  make_context_subst decls args values = Some result ->
  #|result| = #|decls| + #|values|.
Proof.
  induction decls as [|[na [value|] ty s] decls ih] in args, values |- *;
    cbn [make_context_subst decl_body length].
  - destruct args; [now intros [= <-]|discriminate].
  - intro success. specialize (ih _ _ success). cbn [length] in ih. lia.
  - destruct args as [|arg args]; [discriminate|].
    intro success. specialize (ih _ _ success). cbn [length] in ih. lia.
Qed.

Lemma make_context_subst_lift decls args values n k :
  alli (fun i d => closed_decl i d) #|values| decls ->
  make_context_subst decls (map (lift n k) args) (map (lift n k) values) =
  option_map (map (lift n k)) (make_context_subst decls args values).
Proof.
  induction decls as [|[na [value|] ty s] decls ih] in args, values |- *;
    cbn [make_context_subst decl_body length alli].
  - now destruct args.
  - move/andP => [first rest]. move/andP: first => /= [value_closed _].
    have val := lift_closed n (#|values| + k) value
      (@closed_upwards #|values| value (#|values| + k) value_closed ltac:(lia)).
    have rec := ih args (subst0 values value :: values) rest.
    cbn [map] in rec. now rw distr_lift_subst val in rec.
  - move/andP => [_ rest].
    destruct args as [|arg args]; [reflexivity|].
    exact (ih args (arg :: values) rest).
Qed.

Lemma collect_sources_lift defs idecls nfixed n k :
  Forall (fun (member : def sort term) => nfixed <= S member.(rarg)) defs ->
  map_option_out (map2i (fun _ idecl source =>
    let* (ctx, result, s) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s)
    idecls (lift_mfixpoint n k defs)) =
  option_map (map (lift_source n k nfixed #|defs|))
    (map_option_out (map2i (fun _ idecl source =>
      let* (ctx, result, s) := read_source_type source in
      prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s)
      idecls defs)).
Proof.
  intro arities.
  unfold lift_mfixpoint, map2i.
  generalize #|defs| as nfix. intros nfix.
  generalize 0 as i.
  induction arities as [|d defs arity more ih] in idecls |- *;
    intros i; destruct idecls as [|idecl idecls];
    cbn [map map2i_rec map_option_out]; try reflexivity.
  have hd := prepare_source_lift n k nfixed nfix idecl d arity.
  cbn [map_def map_def_su rarg] in hd. rw hd.
  have tl := ih idecls (S i).
  rw tl.
  destruct (read_source_type d) as [[[ctx result] s]|]; [|reflexivity].
  cbn [obind option_map]. destruct (prepare_source _ _ _ _ _ _); [|reflexivity].
  now destruct (map_option_out (map2i_rec _ (S i) idecls defs)).
Qed.

End EncodingLift.

(** The replacement list moves the constructor fields into the generated
    telescope and leaves the recursive block intact until call replacement. *)
Local Lemma generated_method_assignment_relocation (method : eliminator_method)
    (values : list term) old_depth nfix :
  let ctx := subst_context values 0 method.(method_inputs) in
  let depth := #|ctx| in
  let replacements := map tRel method.(method_field_positions) ++
    List.rev (map (subst values depth) method.(method_motive_arguments)) in
  let assign i :=
    match nth_error replacements i with
    | Some value => lift nfix depth value
    | None => tRel (depth + (i - old_depth))
    end in
  #|method.(method_field_positions)| + #|method.(method_motive_arguments)| = old_depth ->
  Forall (fun i => i < #|method.(method_inputs)|) method.(method_field_positions) ->
  (forall i, old_depth <= i < old_depth + nfix ->
    assign i = tRel (depth + (i - old_depth))) /\
  (forall i, (i <? old_depth) || (old_depth + nfix <=? i) ->
    PCUICFixPremGuard.annotation_free_vars true
      (fun j => (j <? depth) || (depth + nfix <=? j)) (assign i)) /\
  (forall i, i < #|method.(method_field_positions)| ->
    exists j, assign i = tRel j /\ j < depth).
Proof.
  intros ctx depth replacements assign arity bounded.
  have count : #|replacements| = old_depth.
  { unfold replacements. now rw length_app !length_map List.length_rev length_map. }
  split.
  - intros i [lo hi]. unfold assign.
    have beyond : nth_error replacements i = None by apply nth_error_None; lia.
    now rw beyond.
  - split.
    + intros i outside. unfold assign.
      destruct (nth_error replacements i) as [value|] eqn:at_index.
      * rw lift_rename PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_rename.
        erewrite PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_ext;
          [apply PCUICFixPremGuardLemmas.AnnotationScopes.annotation_vars_all|].
        intro j. unfold Basics.compose, lift_renaming.
        destruct (Nat.leb_spec depth j) as [above|below].
        -- cbn [Nat.add]. apply/orP; right. apply Nat.leb_le. lia.
        -- apply/orP; left. now apply Nat.ltb_lt.
      * apply nth_error_None in at_index.
        rw count in at_index.
        cbn [PCUICFixPremGuard.annotation_free_vars].
        move/orP: outside => [/Nat.ltb_lt early|/Nat.leb_le beyond]; [lia|].
        apply/orP; right. apply Nat.leb_le. lia.
    + intros i field. unfold assign, replacements.
      have within : i < #|map tRel method.(method_field_positions)| by now rw length_map.
      rw (nth_error_app1 _ _ within) nth_error_map.
      destruct (nth_error method.(method_field_positions) i) as [j|] eqn:at_index.
      * have j_bound : j < depth.
        { unfold depth, ctx. rw subst_context_length.
          apply (proj1 (Forall_forall _ _) bounded j). exact (nth_error_In _ _ at_index). }
        exists j. split; [|exact j_bound].
        cbn [option_map lift]. destruct (Nat.leb_spec depth j); [lia|reflexivity].
      * apply nth_error_None in at_index. lia.
Qed.
Local Lemma translate_recursive_signature Σ t t' ind count :
  translate_fixpoints encode_fix Σ t = Some t' ->
  PCUICSyntacticPositivityEliminatorsCorrect.recursive_signature t = Some (ind, count) ->
  PCUICSyntacticPositivityEliminatorsCorrect.recursive_signature t' = Some (ind, count).
Proof.
  induction t in t', ind, count |- *;
    cbn [PCUICSyntacticPositivityEliminatorsCorrect.recursive_signature translate_fixpoints]; try discriminate.
  all: repeat
    lazymatch goal with
    | |- context [translate_fixpoints encode_fix ?env ?t] =>
      destruct (translate_fixpoints encode_fix env t) eqn:?;
        cbn [obind option_map]; try discriminate
    | |- context [translate_list (translate_fixpoints encode_fix ?env) ?ts] =>
      destruct (translate_list (translate_fixpoints encode_fix env) ts) eqn:?;
        cbn [obind option_map]; try discriminate
    end.
  all: intros [= <-] selected; cbn [PCUICSyntacticPositivityEliminatorsCorrect.recursive_signature] in *;
    try solve [eauto].
  now erewrite <- translate_list_length by eassumption.
Qed.

Local Lemma translate_recursive_field_selection Σ ind ctx ctx' index :
  translate_context (translate_fixpoints encode_fix Σ) ctx = Some ctx' ->
  nth_error (PCUICFixPremGuard.recursive_field_selection ind ctx) index = Some true ->
  nth_error (PCUICFixPremGuard.recursive_field_selection ind ctx') index = Some true.
Proof.
  unfold translate_context, PCUICFixPremGuard.recursive_field_selection.
  intro translated. apply translate_list_as_All2 in translated.
  rewrite !nth_error_map.
  destruct (nth_error ctx index) as [[na [body|] A s]|] eqn:field;
    cbn [option_map decl_body decl_type decl_sort]; try discriminate.
  intro selected. injection selected as selected.
  destruct (All2_nth_error_Some index _ translated field) as [d' [field' step]].
  unfold translate_decl in step. cbn [decl_type decl_sort decl_body decl_name] in step.
  destruct (translate_fixpoints encode_fix Σ A) as [A'|] eqn:ty; cbn [obind translate_optional] in step;
    [|discriminate].
  injection step as <-. rewrite field'. cbn [option_map decl_body decl_type decl_sort].
  rw EliminatorClosure.recursive_field_view_isSome_signature in selected.
  rw EliminatorClosure.recursive_field_view_isSome_signature.
  destruct (PCUICSyntacticPositivityEliminatorsCorrect.recursive_signature A) as [[i n]|] eqn:signature; [|discriminate].
  now rw (translate_recursive_signature _ _ _ _ _ ty signature) selected.
Qed.

Local Lemma translate_selected_constructor_context Σ mib mib' i j component' ctor' :
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ) mib = Some mib' ->
  nth_error mib'.(ind_bodies) i = Some component' ->
  nth_error component'.(ind_ctors) j = Some ctor' ->
  ∑ component ctor, (nth_error mib.(ind_bodies) i = Some component) ×
    (nth_error component.(ind_ctors) j = Some ctor) ×
    (translate_context (translate_fixpoints encode_fix Σ) ctor.(cstr_args) = Some ctor'.(cstr_args)).
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context _ mib.(ind_params)); cbn [obind]; [|discriminate].
  destruct (translate_list (translate_one_inductive_body (translate_fixpoints encode_fix Σ)) mib.(ind_bodies)) eqn:bodies; cbn [obind]; [|discriminate].
  intros [= <-] member constructor.
  apply translate_list_as_All2 in bodies.
  destruct (All2_nth_error_Some_r _ _ bodies member) as [component [component_at step]].
  unfold translate_one_inductive_body in step.
  destruct (translate_context _ component.(ind_indices)),
    (translate_fixpoints encode_fix Σ component.(ind_type)),
    (translate_list (translate_constructor_body (translate_fixpoints encode_fix Σ)) component.(ind_ctors)) eqn:constructors,
    (translate_list (translate_projection_body (translate_fixpoints encode_fix Σ)) component.(ind_projs)); cbn [obind] in step; try discriminate.
  injection step as <-.
  apply translate_list_as_All2 in constructors.
  destruct (All2_nth_error_Some_r _ _ constructors constructor) as [ctor [ctor_at step]].
  unfold translate_constructor_body in step.
  destruct (translate_context _ ctor.(cstr_args)) eqn:args,
    (translate_list (translate_fixpoints encode_fix Σ) ctor.(cstr_indices)), (translate_fixpoints encode_fix Σ ctor.(cstr_type));
    cbn [obind] in step; try discriminate.
  injection step as <-.
  now exists component, ctor.
Qed.


Section GuardedMethodBranchScope.
Import PCUICFixPremGuard RecursiveCallScope EncodingSourceLayout.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Context {cf : checker_flags} {gc_source : GuardChecker}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  (Σ Σ' : global_env_ext) (wf_source : @wf syntactic_positivity_criterion cf gc_source Σ.1).

Local Lemma translate_residual_field_certificates
  (nested : forall Δ block i, @typed_fixpoint_block cf gc_source Σ Δ block ->
    ambient_fixpoint_translation Σ' block i)
  (rarg_of : nat -> option nat) (source_lifts target_lifts : list (term * sort)) :
  rarg_of 0 = None ->
  list_scope (fun entry => ambient_fixpoint_nodes
    (fun defs _ => ∑ Δ, @typed_fixpoint_block cf gc_source Σ Δ defs) entry.1)
    source_lifts ->
  list_scope (fun entry => recursive_calls_use_fields rarg_of (fun _ => false) entry.1 [])
    source_lifts ->
  translate_list (fun '(arity, target) =>
    option_map (fun arity' => (arity', target)) (translate_fixpoints encode_fix Σ' arity)) source_lifts =
    Some target_lifts ->
  list_scope (fun entry => recursive_calls_use_fields rarg_of (fun _ => false) entry.1 [])
    target_lifts.
Proof.
  intros gap nodes fields translated.
  apply translate_list_as_All2 in translated.
  revert nodes fields.
  induction translated as [|[arity target] [arity' target'] rest rest' step more ih];
    intros nodes fields.
  - exact tt.
  - destruct nodes as [head tail]. destruct fields as [scope rest_scope].
    cbn [fst] in head, scope, step |- *.
    destruct (translate_fixpoints encode_fix Σ' arity) as [out|] eqn:converted; [|discriminate].
    injection step as <- <-.
    split; [|now apply ih].
    eapply (translate_ambient_calls Σ' arity out rarg_of (fun _ => false) [] []);
      [exact converted|reflexivity|exact gap| |exact scope].
    refine (ambient_fixpoint_nodes_map _ _ arity _ head).
    intros block i [local_context block_typed]. exact (nested local_context block i block_typed).
Qed.

(** Recover the guard certificate for an entry branch after nested
    compilation and after transferring the entry lifts. *)
Local Lemma guarded_method_branch_origin Γ defs defs' kn mib mib' u prefix
    i component source ci p branches lifts j ctor br
    (nested : forall Δ block i, @typed_fixpoint_block cf gc_source Σ Δ block ->
    ambient_fixpoint_translation Σ' block i) :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn,mib,u,prefix) ->
  check_fix Σ Γ defs ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib = Some mib' ->
  nth_error defs' i = Some source ->
  nth_error mib'.(ind_bodies) i = Some component ->
  decompose_entry (S source.(rarg)) source.(dbody) = Some (tCase ci p (tRel 0) branches, lifts) ->
  nth_error component.(ind_ctors) j = Some ctor ->
  nth_error branches j = Some br ->
  ∑ tags, (#|tags| = (#|br.(bcontext)| + S source.(rarg))%nat) ×
    (forall position decl, nth_error tags position = Some (decl, StrictSubterm) ->
      nth_error (recursive_field_selection ci.(ci_ind) ctor.(cstr_args)) position = Some true) ×
    recursive_calls_use_fields (recursive_argument_position (map rarg defs) #|tags|)
      (strict_constructor_field tags) (apply_entry_lifts #|br.(bcontext)| lifts br.(bbody)) [].
Proof.
  intros recovered guarded typed members block source_at component_at
    stripped ctor_at br_at.
  have shape : check_annotated_block Σ.1 defs by exact guarded.
  destruct (typed_source_branch_of_translation wf_source Σ' Γ defs defs' kn mib mib' u prefix
    i source component ci p (tRel 0) branches lifts j br
    recovered shape typed members block source_at component_at stripped br_at)
    as (source0 & component0 & p0 & c0 & branches0 & br0 & source_lifts & Δ & A & source0_at & component0_at &
        same_rarg & source_strip & lifts_translation & branch0_at & branch_translation & branch_typed).
  destruct (translated_guarded_constructor_layout wf_source Σ' Γ defs defs' kn mib mib' u prefix
    i source component ci p (tRel 0) branches lifts j ctor br
    recovered shape typed members block source_at component_at stripped ctor_at br_at)
    as [case_ind [fields_count _]].
  have branch_layout : #|br0.(bcontext)| = #|br.(bcontext)| /\
      translate_fixpoints encode_fix Σ' br0.(bbody) = Some br.(bbody).
  { unfold translate_branch in branch_translation.
    destruct (translate_context _ br0.(bcontext)) as [ctx'|] eqn:contexts; [|discriminate].
    destruct (translate_fixpoints encode_fix Σ' br0.(bbody)) as [body'|] eqn:bodies; [|discriminate].
    injection branch_translation as <-. cbn. split; [exact (translate_list_length _ _ _ contexts)|reflexivity]. }
  destruct branch_layout as [branch_size branch_body].
  destruct (RecursiveCallScope.guarded_source_branch_context Σ.1 defs kn mib u prefix i source0 component0
     ci p0 c0 branches0 source_lifts j br0 recovered shape source0_at component0_at source_strip branch0_at)
    as [tags [class [tags_size [strict branch_guard]]]].
  have target_depth : #|tags| = (#|br.(bcontext)| + S source.(rarg))%nat
    by now rw tags_size branch_size same_rarg.
  destruct (translate_selected_constructor_context _ _ _ _ _ _ _ block component_at ctor_at)
    as (component0' & ctor0 & at_component0' & at_ctor0 & ctor_context).
  rewrite component0_at in at_component0'. injection at_component0' as <-.
  have strict_target index decl : nth_error tags index = Some (decl, StrictSubterm) ->
    nth_error (recursive_field_selection ci.(ci_ind) ctor.(cstr_args)) index = Some true.
  { intros tagged. have chosen := strict index decl tagged.
    unfold recursive_branch_selection in chosen.
    rewrite case_ind (EncodingSourceLayout.recovered_shape_block_lookup _ _ _ _ _ _ recovered) in chosen.
    unfold recursive_branch_selection_block in chosen.
    destruct (_ == _) eqn:parameters in chosen; [|now destruct index].
    rw !case_ind /= component0_at at_ctor0 in chosen.
    rw case_ind.
    exact (translate_recursive_field_selection _ _ _ _ _ ctor_context chosen). }
  have typed_bodies := @typed_fixpoint_block_bodies _ _ _ _ _ typed.
  destruct (nth_error_all source0_at (All_def_body_of_c typed_bodies)) as [original_body_typed _].
  unfold on_def_body in original_body_typed. cbn in original_body_typed.
  have original_nodes := (typing_entry_ambient_nodes Σ wf_source _ _ _ _ _ _
    original_body_typed source_strip).2.
  destruct (checked_annotated_block_member _ _ _ _ _ _ _ _ _
    recovered shape source0_at component0_at) as [_ [_ [prefix_class original_checked]]].
  have original_fields := checked_entry_residual_fields _ _ _ _ _ [] _ _ _ _
    ltac:(intros [|j'] decl; discriminate) original_checked
    (typed_evar_free Σ wf_source _ _ _ original_body_typed) source_strip.
  cbn [length] in original_fields. rewrite Nat.add_0_r in original_fields.
  have arity_scope := translate_residual_field_certificates nested
    (recursive_argument_position (map rarg defs) (S source0.(rarg))) source_lifts lifts
    (recursive_argument_position_none_below _ _ _ (Nat.lt_0_succ _))
    original_nodes original_fields lifts_translation.
  set (keys := recursive_argument_position (map rarg defs) #|tags|).
  have branch_fields : recursive_calls_use_fields keys (strict_constructor_field tags) br.(bbody) [].
  { refine (translate_ambient_calls Σ' br0.(bbody) br.(bbody) keys
      (strict_constructor_field tags) [] [] branch_body eq_refl _ _ _).
    - apply recursive_argument_position_none_below. lia.
    - refine (ambient_fixpoint_nodes_map _ _ _ _
        (typing_ambient_nodes Σ wf_source Δ br0.(bbody) A branch_typed)).
      intros subblock focus [local_context subblock_typed].
      exact (nested local_context subblock focus subblock_typed).
    - eapply (recursive_calls_use_fields_of_annotated_body defs prefix.(prefix_nfixed) class br0.(bbody) tags [] keys (strict_constructor_field tags)); [intro; reflexivity| |exact branch_guard|].
      + exact (fun index decl h => strict_constructor_field_at tags index decl h).
      + exact (typed_evar_free Σ wf_source Δ br0.(bbody) A branch_typed). }
  have keys_under : forall j',
    under_call_binders #|br.(bcontext)| None
      (recursive_argument_position (map rarg defs) (S source0.(rarg))) j' = keys j'.
  { intro j'. unfold keys. rewrite tags_size branch_size.
    apply recursive_argument_position_under. }
  exists tags. split; [exact target_depth|]. split; [exact strict_target|].
  - eapply recursive_calls_map_ext; [exact keys_under|reflexivity|].
    eapply (recursive_calls_apply_entry_lifts_with_fields
      (recursive_argument_position (map rarg defs) (S source0.(rarg)))
      (fun _ => false) (strict_constructor_field tags) #|br.(bcontext)| lifts br.(bbody));
      [|exact arity_scope|].
    + intros j' no_field. unfold under_call_binders in no_field.
      destruct (j' <? #|br.(bcontext)|) in no_field; discriminate.
    + eapply recursive_calls_map_ext; [|reflexivity|exact branch_fields].
      intro j'. symmetry. exact (keys_under j').
Qed.

(** The generated assignment satisfies the same relocation conditions as
    the one used by the guard's branch certificate. *)
(** The marked method positions are the images of selected constructor fields. *)
Definition method_constructor_field kn i (ctor : constructor_body)
    (method : eliminator_method) (position : nat) : bool :=
  existsb (fun index =>
    (nth_error (recursive_field_selection (mkInd kn i) ctor.(cstr_args)) index == Some true) &&
    (nth_error method.(method_field_positions) index == Some position))
    (seq 0 #|method.(method_field_positions)|).

Local Lemma method_constructor_field_intro kn i ctor method index position :
  nth_error (recursive_field_selection (mkInd kn i) ctor.(cstr_args)) index = Some true ->
  nth_error method.(method_field_positions) index = Some position ->
  method_constructor_field kn i ctor method position.
Proof.
  intros selected placed. apply existsb_exists. exists index. split.
  - apply in_seq. pose proof (nth_error_Some_length placed). lia.
  - now rewrite selected placed !eqb_refl.
Qed.

Lemma method_constructor_field_hypothesis kn i ctor method position :
  Forall (fun index => index < #|method.(method_inputs)|) method.(method_field_positions) ->
  EliminatorClosure.method_selected_hypotheses kn i ctor method ->
  method_constructor_field kn i ctor method position ->
  position < #|method.(method_inputs)| /\ EliminatorClosure.field_hypothesis_at method.(method_inputs) position.
Proof.
  intros bounds ih field. unfold method_constructor_field in field.
  apply existsb_exists in field. destruct field as [index [_ mask]].
  move/andP: mask => [selected placed].
  apply eqb_eq in selected, placed.
  split.
  - apply (proj1 (Forall_forall _ _) bounds position). exact (nth_error_In _ _ placed).
  - exact (ih _ _ selected placed).
Qed.

Local Lemma exchange_fixed_arguments_as_inst nfix nfixed depth body (assign : nat -> term) :
  let swap := shiftn depth (fun n =>
    if n <? nfixed then nfix + n
    else if n <? nfixed + nfix then n - nfixed
    else n) in
  inst assign (exchange_fixed_arguments nfix nfixed depth body) =
  inst (fun i => assign (swap i)) body.
Proof.
  cbn zeta. unfold exchange_fixed_arguments.
  destruct (nfixed == 0) eqn:zero.
  - apply eqb_eq in zero. subst nfixed. apply inst_ext. intro i. unfold shiftn.
    destruct (i <? depth) eqn:below; [reflexivity|].
    change (assign i = assign (depth + (if i - depth <? nfix then i - depth - 0 else i - depth))).
    apply Nat.ltb_ge in below. destruct (_ <? _); f_equal; lia.
  - now rewrite rename_inst rename_inst_assoc.
Qed.

Local Lemma guarded_generated_method_field_calls Γ defs defs' kn mib mib' u prefix
    i component source ci p branches lifts j ctor br method values
    (nested : forall Δ block i, @typed_fixpoint_block cf gc_source Σ Δ block ->
    ambient_fixpoint_translation Σ' block i) :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn,mib,u,prefix) ->
  check_fix Σ Γ defs ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib = Some mib' ->
  nth_error defs' i = Some source ->
  nth_error mib'.(ind_bodies) i = Some component ->
  decompose_entry (S source.(rarg)) source.(dbody) = Some (tCase ci p (tRel 0) branches, lifts) ->
  nth_error component.(ind_ctors) j = Some ctor ->
  nth_error branches j = Some br ->
  #|method.(method_field_positions)| = #|ctor.(cstr_args)| ->
  Forall (fun index => index < #|method.(method_inputs)|) method.(method_field_positions) ->
  #|method.(method_field_positions)| + #|method.(method_motive_arguments)| =
    #|br.(bcontext)| + (S source.(rarg) - prefix.(prefix_nfixed)) ->
  prefix.(prefix_nfixed) <= S source.(rarg) ->
  let ctx := subst_context values 0 method.(method_inputs) in
  let depth := #|ctx| in
  let old_depth := #|br.(bcontext)| + (S source.(rarg) - prefix.(prefix_nfixed)) in
  let replacements := map tRel method.(method_field_positions) ++
    List.rev (map (subst values depth) method.(method_motive_arguments)) in
  let assign index :=
    match nth_error replacements index with
    | Some value => lift #|defs'| depth value
    | None => tRel (depth + (index - old_depth))
    end in
  let body := inst assign (exchange_fixed_arguments #|defs'| prefix.(prefix_nfixed) old_depth
    (apply_entry_lifts #|br.(bcontext)| lifts br.(bbody))) in
  recursive_calls_use_fields (recursive_argument_position (map rarg defs') depth)
    (method_constructor_field kn i ctor method) body [].
Proof.
  intros recovered guarded typed members block source_at component_at
    stripped ctor_at br_at field_count field_bounds arity fixed_bound ctx depth old_depth replacements assign body.
  destruct (guarded_method_branch_origin Γ defs defs' kn mib mib' u prefix
    i component source ci p branches lifts j ctor br nested recovered guarded typed members
    block source_at component_at stripped ctor_at br_at) as (tags & tags_depth & strict & raw).
  have shape : check_annotated_block Σ.1 defs by exact guarded.
  destruct (translated_guarded_constructor_layout wf_source Σ' Γ defs defs' kn mib mib' u prefix
    i source component ci p (tRel 0) branches lifts j ctor br recovered shape typed members block
    source_at component_at stripped ctor_at br_at) as [case_ind [fields_count _]].
  have same_rargs : map rarg defs' = map rarg defs by exact (translated_mfixpoint_recargs _ _ _ members).
  have same_length : #|defs'| = #|defs|.
  { have count := f_equal (@length nat) same_rargs. now rw !length_map in count. }
  destruct (generated_method_assignment_relocation method values old_depth
    #|defs'| arity field_bounds) as (recursion & outside & _).
  change (forall idx, old_depth <= idx < old_depth + #|defs'| ->
    assign idx = tRel (depth + (idx - old_depth))) in recursion.
  change (forall idx, outside_recursive_block #|defs'| old_depth idx ->
    annotation_free_vars true (outside_recursive_block #|defs'| depth) (assign idx)) in outside.
  have old_tags : #|tags| = old_depth + prefix.(prefix_nfixed) by unfold old_depth; lia.
  set (swap := shiftn old_depth (fun n =>
    if n <? prefix.(prefix_nfixed) then #|defs'| + n
    else if n <? prefix.(prefix_nfixed) + #|defs'| then n - prefix.(prefix_nfixed)
    else n)).
  have moved_recursion : recursive_binder_relocation #|defs| #|tags| depth (fun i => assign (swap i)).
  { constructor.
    - intros index range. unfold swap, shiftn.
      rw (proj2 (Nat.ltb_ge index old_depth) ltac:(lia))
        (proj2 (Nat.ltb_ge (index - old_depth) prefix.(prefix_nfixed)) ltac:(lia))
        (proj2 (Nat.ltb_lt (index - old_depth) (prefix.(prefix_nfixed) + #|defs'|)) ltac:(lia)).
      rw recursion; [lia|f_equal; lia].
    - intros index allowed. rw -same_length. apply outside.
      unfold swap, shiftn, outside_recursive_block in *.
      move/orP: allowed => [/Nat.ltb_lt before|/Nat.leb_le after].
      + destruct (Nat.ltb_spec index old_depth) as [local|fixed].
        * apply/orP; left. now apply Nat.ltb_lt.
        * rw (proj2 (Nat.ltb_lt (index - old_depth) prefix.(prefix_nfixed)) ltac:(lia)).
          apply/orP; right. apply Nat.leb_le; lia.
      + rw (proj2 (Nat.ltb_ge index old_depth) ltac:(lia))
          (proj2 (Nat.ltb_ge (index - old_depth) prefix.(prefix_nfixed)) ltac:(lia))
          (proj2 (Nat.ltb_ge (index - old_depth) (prefix.(prefix_nfixed) + #|defs'|)) ltac:(lia)).
        apply/orP; right. apply Nat.leb_le; lia. }
  have moved_fields index decl : nth_error tags index = Some (decl, StrictSubterm) ->
    exists position, assign (swap index) = tRel position /\ method_constructor_field kn i ctor method position.
  { intros tagged. have selected := strict index decl tagged.
    rw case_ind in selected.
    have index_bound := nth_error_Some_length selected.
    unfold recursive_field_selection in index_bound. rw length_map -field_count in index_bound.
    have index_local : index < old_depth by unfold old_depth; lia.
    unfold swap, shiftn. rw (proj2 (Nat.ltb_lt _ _) index_local).
    unfold assign, replacements.
    have within : index < #|map tRel method.(method_field_positions)| by now rw length_map.
    rw (nth_error_app1 _ _ within) nth_error_map.
    destruct (nth_error method.(method_field_positions) index) as [position|] eqn:placed;
      [|apply nth_error_None in placed; lia].
    have bound := proj1 (Forall_forall _ _) field_bounds position (nth_error_In _ _ placed).
    unfold depth, ctx. rw subst_context_length. cbn [option_map lift].
    rw (proj2 (Nat.leb_gt _ _) bound).
    exists position. split; [reflexivity|].
    exact (method_constructor_field_intro _ _ _ _ _ _ selected placed). }
  unfold body. rw exchange_fixed_arguments_as_inst. cbn zeta.
  fold swap. rw same_rargs.
  exact (relocated_branch_calls_use_fields _ _ _ _ _ _ moved_recursion moved_fields raw).
Qed.


End GuardedMethodBranchScope.

(** The source of a prepared method, in the constructor order chosen by
    [constructors]. The source branch is retained before entry lifts. *)
Definition method_branch_origin (defs : mfixpoint) (mib : mutual_inductive_body)
    (nfixed : nat) (entry : nat * nat * constructor_body)
    (prepared : nat * branch term) : Type :=
  let '(i, j, ctor) := entry in
  ∑ (component : one_inductive_body) (source : def sort term)
    (ci : case_info) (p : predicate term) (branches : list (branch term))
    (lifts : list (term * sort)) (br : branch term),
    (nth_error mib.(ind_bodies) i = Some component) ×
    (nth_error defs i = Some source) ×
    (nth_error component.(ind_ctors) j = Some ctor) ×
    (decompose_entry (S source.(rarg)) source.(dbody) =
      Some (tCase ci p (tRel 0) branches, lifts)) ×
    (nth_error branches j = Some br) ×
    (prepared = ((#|br.(bcontext)| + (S source.(rarg) - nfixed))%nat,
      map_branch (apply_entry_lifts #|br.(bcontext)| lifts) id br)).

Local Lemma prepare_source_branches_origin defs mib nfixed i component source shape result s
    prepared :
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error defs i = Some source ->
  (forall ci p branches lifts,
    decompose_entry (S source.(rarg)) source.(dbody) = Some (tCase ci p (tRel 0) branches, lifts) ->
    #|branches| = #|component.(ind_ctors)|) ->
  prepare_source nfixed component source shape result s = Some prepared ->
  All2 (method_branch_origin defs mib nfixed)
    (mapi (fun j ctor => (i, j, ctor)) component.(ind_ctors))
    prepared.(source_branches).
Proof.
  intros component_at source_at branch_count built.
  unfold prepare_source in built.
  destruct (decompose_entry (S source.(rarg)) source.(dbody))
    as [[entry lifts]|] eqn:strip; [|discriminate].
  destruct entry; try discriminate.
  match type of built with context [match ?c with tRel _ => _ | _ => _ end] =>
    destruct c; try discriminate
  end.
  match type of built with context [match ?n with 0 => _ | S _ => _ end] =>
    destruct n; try discriminate
  end.
  cbn [obind] in built.
  injection built as <-.
  cbn [source_branches].
  have count := branch_count _ _ _ _ eq_refl.
  rw -count firstn_all.
  apply All2_from_nth_error.
  - now rw mapi_length length_map.
  - intros j selected passed _ ctor_at br_at.
    rw nth_error_mapi in ctor_at.
    rw nth_error_map in br_at.
    destruct (nth_error component.(ind_ctors) j) as [ctor|] eqn:at_ctor; [|discriminate].
    match type of br_at with
    | context [option_map _ (nth_error ?brs j)] =>
      destruct (nth_error brs j) as [br|] eqn:at_br; [|discriminate]
    end.
    injection ctor_at as <-. injection br_at as <-.
    cbn [method_branch_origin].
    do 7 eexists. repeat split; eassumption.
Qed.

(** Prepare each component in the same order used to enumerate constructors. *)
Lemma prepare_sources_method_branch_origins defs mib nfixed sources :
  #|mib.(ind_bodies)| = #|defs| ->
  (forall i component source ci p branches lifts,
    nth_error mib.(ind_bodies) i = Some component ->
    nth_error defs i = Some source ->
    decompose_entry (S source.(rarg)) source.(dbody) = Some (tCase ci p (tRel 0) branches, lifts) ->
    #|branches| = #|component.(ind_ctors)|) ->
  map_option_out (map2i (fun _ component source =>
      let* (shape, residual, s) := read_source_type source in
      prepare_source nfixed component source (firstn (S source.(rarg) - nfixed) shape) residual s)
    mib.(ind_bodies) defs) = Some sources ->
  All2 (method_branch_origin defs mib nfixed)
    (constructors mib) (List.concat (map source_branches sources)).
Proof.
  intros count branch_count prepared.
  set prepare := fun (_ : nat) component source =>
    let* (shape, residual, s) := read_source_type source in
    prepare_source nfixed component source (firstn (S source.(rarg) - nfixed) shape) residual s.
  change (map_option_out (map2i prepare mib.(ind_bodies) defs) = Some sources) in prepared.
  unfold constructors, mapi, map2i in *.
  cut (forall components members i out,
    #|components| = #|members| ->
    (forall j comp, nth_error components j = Some comp ->
      nth_error mib.(ind_bodies) (i + j) = Some comp) ->
    (forall j src, nth_error members j = Some src -> nth_error defs (i + j) = Some src) ->
    map_option_out (map2i_rec prepare i components members) = Some out ->
    All2 (method_branch_origin defs mib nfixed)
      (List.concat (mapi_rec
        (fun i component => mapi (fun j ctor => (i, j, ctor)) component.(ind_ctors)) components i))
      (List.concat (map source_branches out))).
  { intros H. exact (H mib.(ind_bodies) defs 0 sources count (fun _ _ h => h) (fun _ _ h => h) prepared). }
  induction components as [|component components ih]; destruct members as [|source members];
    intros i out len at_components at_members ready; cbn [length] in len; try discriminate.
  - cbn [map2i_rec map_option_out] in ready. injection ready as <-. constructor.
  - cbn [map2i_rec map_option_out] in ready.
    destruct (prepare i component source) as [head|] eqn:head_at; [|discriminate].
    destruct (map_option_out (map2i_rec prepare (S i) components members)) as [tail|] eqn:tail_at;
      [|discriminate].
    injection ready as <-.
    cbn [mapi_rec map List.concat].
    apply All2_app.
    + have selected_component : nth_error mib.(ind_bodies) i = Some component.
      { have e := at_components 0 component eq_refl. now rw Nat.add_0_r in e. }
      have selected_source : nth_error defs i = Some source.
      { have e := at_members 0 source eq_refl. now rw Nat.add_0_r in e. }
      unfold prepare in head_at.
      destruct (read_source_type source) as [[[shape result] s]|]; [|discriminate].
      eapply prepare_source_branches_origin; [eassumption|eassumption| |exact head_at].
      intros ci p branches lifts stripped.
      exact (branch_count i _ _ _ _ _ _ selected_component selected_source stripped).
    + apply (ih members (S i) tail); [lia| | |exact tail_at].
      * intros j comp lookup. replace (S i + j) with (i + S j) by lia.
        exact (at_components (S j) comp lookup).
      * intros j src lookup. replace (S i + j) with (i + S j) by lia.
        exact (at_members (S j) src lookup).
Qed.

(** The generated split and the guarded member prefix count the same
    non-uniform arguments, including when parameters contain lets. *)
Lemma prepared_nonuniform_assumptions kn u mib s open_methods params :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  prepare_eliminator (fun methods method => method :: methods) [] kn u mib s =
    Some (params, open_methods) ->
  context_assumptions params.(elim_nonuniform) =
    mib.(ind_npars) - count_uniform_parameters kn mib.
Proof.
  intros pars built.
  unfold prepare_eliminator in built.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u)
    as [uniform nonuniform] eqn:split.
  destruct (fold_eliminator_methods _ _ _ _ _ _ _ _ _ _ _ _) as [[ctx methods]|];
    [|discriminate].
  injection built as <- _. cbn [elim_nonuniform].
  destruct (get_params_sep_counts _ _ _ _ _ pars (count_uniform_parameters_bound kn mib) split).
  lia.
Qed.

Import EliminatorClosure.

(** The guarded branch after specializing its binders, with the induction
    hypothesis identified for each structural field the branch can use. *)
Definition method_field_calls (defs : mfixpoint) (nfixed : nat)
    (method : eliminator_method) (source : nat * branch term) : Type :=
  forall values,
    let ctx := subst_context values 0 method.(method_inputs) in
    let depth := #|ctx| in
    let replacements := map tRel method.(method_field_positions) ++
      List.rev (map (subst values depth) method.(method_motive_arguments)) in
    let body := inst (fun index =>
      match nth_error replacements index with
      | Some value => lift #|defs| depth value
      | None => tRel (depth + (index - source.1))
      end) (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody)) in
    ∑ selected : nat -> bool,
      (forall position, selected position ->
        position < #|method.(method_inputs)| /\ EliminatorClosure.field_hypothesis_at method.(method_inputs) position) ×
      RecursiveCallScope.recursive_calls_use_fields
        (PCUICFixPremGuard.recursive_argument_position (map rarg defs) depth) selected body [].

Lemma method_replacement_avoids_block defs nfixed method source :
  method_field_calls defs nfixed method source ->
  forall values,
    let ctx := subst_context values 0 method.(method_inputs) in
    let depth := #|ctx| in
    let replacements := map tRel method.(method_field_positions) ++
      List.rev (map (subst values depth) method.(method_motive_arguments)) in
    let body := inst (fun index =>
      match nth_error replacements index with
      | Some value => lift #|defs| depth value
      | None => tRel (depth + (index - source.1))
      end) (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody)) in
    let rargs := mapi (fun idx (d : def sort term) => (depth + (#|defs| - S idx), d.(rarg))) defs in
    PCUICFixPremGuard.annotation_free_vars true
      (fun i => (i <? depth) || (depth + #|defs| <=? i))
      (substitute_reccall rargs (lift_context #|defs| 0 ctx) 0 body []).
Proof.
  intros calls values. cbv zeta.
  set (ctx := subst_context values 0 method.(method_inputs)).
  set (depth := #|ctx|).
  set (replacements := map tRel method.(method_field_positions) ++
    List.rev (map (subst values depth) method.(method_motive_arguments))).
  set (body := inst (fun index =>
    match nth_error replacements index with
    | Some value => lift #|defs| depth value
    | None => tRel (depth + (index - source.1))
    end) (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody))).
  set (rargs := mapi (fun idx (d : def sort term) => (depth + (#|defs| - S idx), d.(rarg))) defs).
  destruct (calls values) as [selected [bounds guarded]].
  change (RecursiveCallScope.recursive_calls_use_fields
    (PCUICFixPremGuard.recursive_argument_position (map rarg defs) depth) selected body []) in guarded.
  have local_field i : selected i -> 0 <= i < #|ctx|.
  { intros field. split; [lia|]. unfold ctx. rw subst_context_length. exact (proj1 (bounds i field)). }
  have scoped := RecursiveCallScope.recursive_calls_use_fields_expose ctx (map rarg defs) 0
    body [] [] (PCUICFixPremGuard.recursive_argument_position (map rarg defs) depth) selected
    (fun _ => eq_refl) local_field eq_refl guarded.
  rw length_map in scoped. unfold RecursiveCallScope.method_recursive_arguments in scoped.
  rw mapi_map length_map in scoped. cbn [Nat.add] in scoped.
  exact (RecursiveCallScope.substitute_reccall_avoids_block _ _ _ 0 _ [] eq_refl scoped).
Qed.


(** The facts used to lift one method under the fixed prefix. The substitution
    contains the eliminator's shared inputs and the preceding methods. *)
Definition method_lift_inputs (defs : mfixpoint) (nfixed base previous : nat)
    (method : eliminator_method) (source : nat * branch term) : Type :=
  let outer := base + previous in
  closedn_ctx outer method.(method_inputs) ×
  closedn (#|method.(method_inputs)| + outer) method.(method_result) ×
  forallb (closedn (#|method.(method_inputs)| + outer)) method.(method_motive_arguments) ×
  Forall (fun index => index < #|method.(method_inputs)|) method.(method_field_positions) ×
  (#|method.(method_field_positions)| + #|method.(method_motive_arguments)| = source.1)%nat ×
  method_field_calls defs nfixed method source.

Section GuardedMethodLiftInputs.
Import PCUICFixPremGuard RecursiveCallScope EncodingSourceLayout.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Context {cf : checker_flags} {gc_source : GuardChecker}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  (Σ Σ' : global_env_ext) (wf_source : @wf syntactic_positivity_criterion cf gc_source Σ.1).

Lemma guarded_method_lift_inputs Γ defs defs' kn mib mib' u prefix
    nfixed base nnonuniform previous entries methods prepared :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn,mib,u,prefix) ->
  check_fix Σ Γ defs ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib = Some mib' ->
  prefix.(prefix_nfixed) = nfixed ->
  nnonuniform = mib'.(ind_npars) - count_uniform_parameters kn mib' ->
  (forall Δ block i, @typed_fixpoint_block cf gc_source Σ Δ block ->
    ambient_fixpoint_translation Σ' block i) ->
  All2i (method_scope kn base nnonuniform) previous entries methods ->
  All2 (method_branch_origin defs' mib' nfixed) entries prepared ->
  All2i (method_lift_inputs defs' nfixed base) previous methods prepared.
Proof.
  intros recovered guarded typed members block fixed_eq nonuniform_eq nested scopes.
  have shape : check_annotated_block Σ.1 defs by exact guarded.
  induction scopes as [previous|previous entry method entries methods scoped scopes ih]
    in prepared |- *; intros origins; dependent destruction origins; [constructor|].
  constructor; [|exact (ih _ origins)].
  destruct entry as [[i j] ctor].
  match goal with
  | source_origin : method_branch_origin _ _ _ _ _ |- _ =>
    cbn [method_branch_origin] in source_origin;
    destruct source_origin as
      (component & source & ci & p & branches & lifts & br &
       component_at & source_at & ctor_at & strip & branch_at & ->)
  end.
  destruct (translated_guarded_constructor_layout wf_source Σ' Γ defs defs' kn mib mib' u prefix
     i source component ci p (tRel 0) branches lifts j ctor br
     recovered shape typed members block source_at component_at strip ctor_at branch_at)
    as [_ [fields_count indices_count]].
  destruct (translated_guarded_prefix_member_layout Σ.1 Σ' defs defs' kn mib mib' u prefix i source component
    recovered shape members block source_at component_at) as [source_layout _].
  unfold method_scope in scoped. cbn [snd] in scoped.
  destruct scoped as (closed_ctx & closed_result & closed_args & positions_bound & positions_count & motive_count & selected_hypotheses).
  have arity : (#|method.(method_field_positions)| + #|method.(method_motive_arguments)|)%nat
    = (#|br.(bcontext)| + (S source.(rarg) - nfixed))%nat.
  { rw positions_count motive_count fields_count indices_count nonuniform_eq.
    rw fixed_eq in source_layout.
    lia. }
  cbn [method_lift_inputs fst snd].
  split; [exact closed_ctx|]. split; [exact closed_result|]. split; [exact closed_args|].
  split; [exact positions_bound|]. split; [exact arity|].
  intros values. cbn [map_branch bbody id].
  exists (method_constructor_field kn i ctor method). split.
  - intros position selected.
    exact (method_constructor_field_hypothesis _ _ _ _ position positions_bound selected_hypotheses selected).
  - rw -fixed_eq in arity |- *.
    exact (guarded_generated_method_field_calls (source_correct := source_correct) Σ Σ' wf_source Γ defs defs' kn mib mib' u prefix
      i component source ci p branches lifts j ctor br method values nested recovered guarded typed members
      block source_at component_at strip ctor_at branch_at positions_count positions_bound arity ltac:(lia)).
Qed.

End GuardedMethodLiftInputs.

Lemma encode_guarded_methods_lift defs nfixed s base previous methods branches values n k :
  0 < #|defs| ->
  #|values| = base + previous ->
  All2i (method_lift_inputs defs nfixed base) previous methods branches ->
  encode_methods (lift_mfixpoint n k defs) nfixed s methods
    (map (lift_method_branch n k nfixed #|defs|) branches)
    (map (lift n (nfixed + k)) values) =
  option_map (map (lift n (nfixed + k))) (encode_methods defs nfixed s methods branches values).
Proof.
  intros nonempty len inputs.
  apply (encode_methods_lift defs nfixed s base previous methods branches values n k len).
  clear len values.
  induction inputs as [previous|previous method src methods branches scoped rest ih].
  - constructor.
  - constructor; [|exact ih]. intros method_values count.
    destruct src as [depth br].
    destruct scoped as (closed_ctx & closed_result & closed_args & positions_bound & arity & calls).
    cbn [lift_method_branch].
    apply (encode_method_lift defs nfixed s method method_values (depth, br) n k);
      [exact nonempty|now rw count|now rw count|now rw count|exact positions_bound|exact arity|].
    right. exact (method_replacement_avoids_block _ _ _ _ calls method_values).
Qed.

Section AmbientEncoder.
Import RecursiveCallScope EncodingSourceLayout.

(** The generated application has a closed head and a closed function type. *)
Lemma prepared_eliminator_closed {pc : PositivityCriterion} {cf : checker_flags}
    {gc : GuardChecker} (Σ : global_env_ext) kn mib u s params components focus selected :
  wf Σ.1 ->
  declared_minductive Σ.1 kn mib ->
  make_eliminator_parameters kn u mib s = Some params ->
  gen_elim_components_prepared mib kn u s params = Some components ->
  let block := map (close_component #|mib.(ind_bodies)| s) components in
  nth_error block focus = Some selected ->
  closedn 0 selected.(dtype) × closedn 0 (tFix block focus).
Proof.
  intros wfΣ declared prepared generated block chosen.
  have component_count : #|components| = #|mib.(ind_bodies)|.
  { unfold gen_elim_components_prepared in generated.
    destruct (map_option_out (mapi _ _)) as [signatures|]; cbn [bind obind] in generated; [|discriminate].
    apply map_option_out_length in generated. now rw mapi_length in generated. }
  have focus_bound := nth_error_Some_length chosen.
  unfold block in focus_bound. rw length_map component_count in focus_bound.
  have built : gen_elim_term mib (mkInd kn focus) u s = Some (tFix block focus).
  { unfold gen_elim_term, gen_elim_block, gen_elim_components.
    cbn [inductive_mind inductive_ind] in *.
    destruct (nth_error mib.(ind_bodies) focus) eqn:body_at.
    - cbn [bind obind]. now rw prepared generated.
    - apply nth_error_None in body_at. lia. }
  have closed := EliminatorClosure.gen_elim_term_closed Σ mib (mkInd kn focus) u s
    (tFix block focus) wfΣ declared built.
  split; [|exact closed].
  cbn [closedn] in closed. apply forallb_forall with (x := selected) in closed.
  - unfold test_def in closed. now move/andP: closed => [h _].
  - exact (nth_error_In _ _ chosen).
Qed.

Local Abbreviation use_fields := recursive_calls_use_fields.
Local Abbreviation beneath k r f t :=
  (use_fields (under_call_binders k None r) (under_call_binders k false f) t []).

Local Lemma use_fields_under_appended n k r f t :
  beneath (n + k) r f t ->
  beneath n (under_call_binders k None r) (under_call_binders k false f) t.
Proof.
  intro scoped. eapply recursive_calls_map_ext; [ | | exact scoped];
    intro i; symmetry; apply recursive_call_binders_add.
Qed.

Local Lemma ambient_schema_term r f values depth term :
  All (fun t => use_fields r f t []) values ->
  closedn (depth + #|values|) term ->
  beneath depth r f (subst values depth term).
Proof.
  intros scoped closed.
  apply recursive_calls_subst_values; [exact scoped|now apply recursive_calls_of_closedn].
Qed.

(** Scope of the generated schema and the corresponding source branch. This
    fact is independent of the particular ambient substitution. *)
Definition ambient_method_schema base (method : eliminator_method)
    (source : nat * branch term) : Type :=
  let depth := #|method.(method_inputs)| in
  closedn_ctx base method.(method_inputs) ×
  closedn (depth + base) method.(method_result) ×
  forallb (closedn (depth + base)) method.(method_motive_arguments) ×
  Forall (fun position => position < depth) method.(method_field_positions) ×
  #|method.(method_field_positions)| + #|method.(method_motive_arguments)| = source.1.

Local Definition ambient_method_inputs r f nfixed nfix base (method : eliminator_method)
    (source : nat * branch term) : Type :=
  ambient_method_schema base method source ×
  beneath (source.1 + nfix + nfixed) r f source.2.(bbody).

Local Lemma ambient_encode_method r f defs nfixed s base method source values :
  r 0 = None ->
  #|values| = base ->
  All (fun t => beneath nfixed r f t) values ->
  ambient_method_inputs r f nfixed #|defs| base method source ->
  beneath nfixed r f (encode_method defs nfixed s method values source).
Proof.
  intros gap <- vals [[ctx_closed [result_closed [arguments_closed [positions arity]]]] body_scope].
  unfold encode_method.
  set keys := under_call_binders nfixed None r.
  set fields := under_call_binders nfixed false f.
  set ctx := subst_context values 0 method.(method_inputs).
  set depth := #|ctx|.
  set specialize := subst values depth.
  set replacements := map tRel method.(method_field_positions) ++
    List.rev (map specialize method.(method_motive_arguments)).
  set exchanged := exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody).
  have depth_eq : depth = #|method_inputs method| by unfold depth, ctx; apply subst_context_length.
  have key_gap : keys 0 = None by unfold keys; destruct nfixed.
  have result_scope : beneath depth keys fields (specialize method.(method_result)).
  { apply ambient_schema_term; [exact vals|now rw depth_eq]. }
  have ctx_scope : recursive_context_fields keys fields ctx.
  { unfold ctx. change (recursive_context_fields keys fields (subst_context values 0 (method_inputs method))) with
      (recursive_context_fields keys fields (subst_context values 0 (method_inputs method))).
    eapply recursive_context_fields_map_ext.
    - apply recursive_call_binders_zero.
    - apply recursive_call_binders_zero.
    - apply subst_closed_schema_uses_fields; [exact vals|exact ctx_closed]. }
  have replacements_scope : All (fun t => beneath depth keys fields t) replacements.
  { unfold replacements. apply All_app_inv.
    - apply In_All. intros t member. apply recursive_calls_of_closedn.
      apply in_map_iff in member as [i [<- found]]. cbn [closedn].
      rewrite depth_eq. apply Nat.ltb_lt.
      exact (proj1 (Forall_forall _ _) positions i found).
    - apply All_rev. apply All_map, In_All. intros t member.
      apply ambient_schema_term; [exact vals|].
      rewrite depth_eq. exact (proj1 (forallb_forall _ _) arguments_closed t member). }
  have count : #|replacements| = source.1.
  { unfold replacements. now rw length_app !length_map List.length_rev length_map. }
  set assign := fun i =>
    match nth_error replacements i with
    | Some value => lift #|defs| depth value
    | None => tRel (depth + (i - source.1))
    end.
  have body_under : beneath (depth + #|defs|) keys fields (inst assign exchanged).
  { eapply recursive_calls_inst_prefix with (cutoff := source.1 + #|defs|).
    - intros i local. unfold assign. destruct (nth_error replacements i) as [value|] eqn:at_i.
      + apply recursive_calls_lift_prefix. exact (nth_error_all at_i replacements_scope).
      + apply nth_error_None in at_i. rw count in at_i.
        cbn [recursive_calls_use_fields]. unfold under_call_binders at 1.
        rewrite (proj2 (Nat.ltb_lt (depth + (i - source.1)) (depth + #|defs|)) ltac:(lia)).
        exact I.
    - intro i. unfold assign.
      have none : nth_error replacements (source.1 + #|defs| + i) = None.
      { apply nth_error_None. lia. }
      rw none. f_equal. lia.
    - apply use_fields_under_appended. now apply exchange_fixed_arguments_preserves_fields. }
  apply abstract_recursive_calls; [exact ctx_scope|exact result_scope|].
  exact (fst (recursive_method_replace_and_lower keys fields defs ctx
    (inst assign exchanged) (inst assign exchanged) key_gap ctx_scope body_under body_under)).
Qed.

Local Lemma ambient_encode_methods r f defs nfixed s base methods sources values compiled :
  r 0 = None ->
  #|values| = base ->
  All (fun t => beneath nfixed r f t) values ->
  All2i (ambient_method_inputs r f nfixed #|defs|) base methods sources ->
  encode_methods defs nfixed s methods sources values = Some compiled ->
  All (fun t => beneath nfixed r f t) compiled.
Proof.
  intros gap values_length vals scoped.
  induction scoped as [base|base method source methods sources step scoped ih] in compiled, values, values_length, vals |- *.
  - cbn [encode_methods]. now intros [= <-]; constructor.
  - cbn [encode_methods].
    set (encoded := encode_method defs nfixed s method values source).
    have method_scope := ambient_encode_method r f defs nfixed s _ method source values
      gap values_length vals step.
    destruct (encode_methods defs nfixed s methods sources (encoded :: values)) as [tail|] eqn:built;
      cbn [option_map]; [|discriminate].
    intros [= <-]. constructor; [exact method_scope|].
    eapply ih with (values := encoded :: values); [now cbn; rw values_length|now constructor|exact built].
Qed.

(** Preparing entry branches preserves the scope of ambient calls. *)
Local Definition ambient_source_fields r f nfixed nfix (source : encoding_source) : Type :=
  beneath nfixed r f source.(source_motive) ×
  All (fun br => beneath (br.1 + nfix + nfixed) r f br.2.(bbody)) source.(source_branches).

Local Lemma ambient_prepare_source r f nfixed nfix idecl source prepared :
  nfixed <= S source.(rarg) ->
  use_fields r f source.(dtype) [] ->
  beneath nfix r f source.(dbody) ->
  (let* (ctx, result, sort) := read_source_type source in
    prepare_source nfixed idecl source
      (firstn (S source.(rarg) - nfixed) ctx) result sort) = Some prepared ->
  ambient_source_fields r f nfixed nfix prepared.
Proof.
  intros bound typed body.
  destruct (read_source_type source) as [[[ctx result] sort]|] eqn:signature;
    cbn [obind]; [|discriminate].
  unfold prepare_source.
  destruct (decompose_entry (S source.(rarg)) source.(dbody)) as [[core lifts]|]
    eqn:entry; cbn [obind]; [|discriminate].
  destruct core; try discriminate. destruct core; try discriminate.
  destruct n; [|discriminate].
  intros [= <-]. unfold ambient_source_fields. cbn [source_motive source_branches].
  split.
  - exact (recursive_calls_motive r f nfixed source ctx result sort bound typed signature).
  - destruct (recursive_calls_decompose_entry _ _ _ _ _ _ body entry) as [opened lifts_scope].
    cbn [recursive_calls_use_fields] in opened.
    destruct opened as [_ [_ [_ [_ branches_cert]]]].
    apply All_map, All_firstn.
    eapply All_impl; [exact (list_scope_All _ _ branches_cert)|].
    intros [brctx brbody] branch.
    pose proof (wrapped := recursive_calls_apply_entry_lifts _ _ _ _ _ lifts_scope branch).
    eapply recursive_calls_map_ext; [ | |exact wrapped];
      intro i; cbn [fst snd bcontext]; rewrite !recursive_call_binders_add;
      f_equal; lia.
Qed.

Local Lemma ambient_prepare_sources r f nfixed nfix start bodies defs prepared :
  All (fun d => ((nfixed <= S d.(rarg)) × use_fields r f d.(dtype) [] × beneath nfix r f d.(dbody))%type) defs ->
  map_option_out (map2i_rec (fun _ idecl source =>
    let* (ctx, result, result_sort) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result result_sort)
    start bodies defs) = Some prepared ->
  All (ambient_source_fields r f nfixed nfix) prepared.
Proof.
  intro scoped. induction scoped as [|source defs [bound [typed body]] scoped ih]
    in start, bodies, prepared |- *; destruct bodies as [|idecl bodies];
    cbn [map2i_rec map_option_out]; try solve [intros [= <-]; constructor].
  destruct (let* (ctx, result, result_sort) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result result_sort)
    as [head|] eqn:made; [|discriminate].
  destruct (map_option_out (map2i_rec _ (S start) bodies defs)) as [tail|] eqn:rest; [|discriminate].
  intros [= <-]. constructor.
  - exact (ambient_prepare_source r f nfixed nfix idecl source head bound typed body made).
  - exact (ih _ _ _ rest).
Qed.

Local Lemma ambient_collect_branches r f nfixed nfix sources :
  All (ambient_source_fields r f nfixed nfix) sources ->
  All (fun br => beneath (br.1 + nfix + nfixed) r f br.2.(bbody))
    (concat (map source_branches sources)).
Proof.
  induction 1 as [|source sources head tail ih]; cbn [map concat]; [constructor|].
  apply All_app_inv; [exact (snd head)|exact ih].
Qed.

Local Lemma ambient_method_pairing r f nfixed nfix methods sources base :
  All2i ambient_method_schema base methods sources ->
  All (fun br => beneath (br.1 + nfix + nfixed) r f br.2.(bbody)) sources ->
  All2i (ambient_method_inputs r f nfixed nfix) base methods sources.
Proof.
  induction 1 as [base|base method source methods sources step rest ih];
    intro scoped; [constructor|].
  inversion scoped; subst. constructor; [now split|now apply ih].
Qed.

(** Scope preservation for the assembly of the encoded application. The
    declaration-specific obligations are only the correspondence of method
    schemas with branches and the scope of the common argument telescope. *)
Local Lemma raw_fields_encode_fix_result {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} (Σ : global_env_ext) (wfΣ : @wf pc cf gc Σ.1)
    r f defs focus compiled :
  r 0 = None ->
  ambient_block_fields r f defs ->
  (forall kn mib u fixed uniform s,
    recover_encoding_inputs Σ.1 defs = Some (kn,mib,u,fixed,uniform,s) ->
    declared_minductive Σ.1 kn mib ×
    All (fun d => #|fixed| <= S d.(rarg)) defs ×
    All (fun t => beneath #|fixed| r f t) uniform ×
    forall params open_methods sources,
      prepare_eliminator (fun ms m => m :: ms) [] kn u mib s = Some (params,open_methods) ->
      map_option_out (map2i (fun _ idecl source =>
        let* (ctx, result, result_sort) := read_source_type source in
        prepare_source #|fixed| idecl source
          (firstn (S source.(rarg) - #|fixed|) ctx) result result_sort)
        mib.(ind_bodies) defs) = Some sources ->
      closedn_ctx 0 (params.(elim_motives) ++ params.(elim_uniform)) ×
      All2i ambient_method_schema #|params.(elim_motives) ++ params.(elim_uniform)|
        (List.rev open_methods) (concat (map source_branches sources))) ->
  encode_fix Σ defs focus = Some compiled ->
  use_fields r f compiled [].
Proof.
  intros gap scoped layout.
  unfold encode_fix.
  destruct (PCUICFixPremGuard.check_common_result_sort defs); [|discriminate].
  destruct (recover_encoding_inputs Σ.1 defs) as [[[[[[kn mib] u] fixed] uniform] s]|]
    eqn:recovered; cbn [bind obind]; [|discriminate].
  destruct (layout _ _ _ _ _ _ eq_refl) as [declared [arities [uniform_scope schemas]]].
  destruct (prepare_eliminator (fun ms m => m :: ms) [] kn u mib s) as [[params methods]|]
    eqn:prepared; cbn [bind obind]; [|discriminate].
  destruct (map_option_out (map2i _ _ _)) as [sources|] eqn:made;
    cbn [bind obind]; [|discriminate].
  destruct (schemas _ _ _ eq_refl eq_refl) as [closed_prefix paired].
  set (prefix := params.(elim_motives) ++ params.(elim_uniform)) in *.
  set (motives := map source_motive sources) in *.
  destruct (make_context_subst (List.rev prefix) (uniform ++ motives) []) as [values|]
    eqn:initial; cbn [bind obind]; [|discriminate].
  destruct (encode_methods defs #|fixed| s (List.rev methods) (concat (map source_branches sources)) values)
    as [compiled_methods|] eqn:translated_methods; cbn [bind obind]; [|discriminate].
  destruct (gen_elim_components_prepared mib kn u s params) as [components|] eqn:generated;
    cbn [bind obind]; [|discriminate].
  set (block := map (close_component #|mib.(ind_bodies)| s) components) in *.
  destruct (nth_error block focus) as [selected|] eqn:selected_at; cbn [bind obind]; [|discriminate].
  destruct (apply_arguments_from_type selected.(dtype) (tFix block focus) []
    (uniform ++ motives ++ compiled_methods)) as [applied|] eqn:application;
    cbn [bind obind]; [|discriminate].
  destruct (nth_error defs focus) as [source|] eqn:source_at; cbn [bind obind]; [|discriminate].
  destruct (strip_prods_s #|fixed| source.(dtype) source.(dsort)) as [[[ctx result] result_sort]|]
    eqn:stripped; cbn [bind obind]; [|discriminate].
  intros [= <-].
  have bodies := list_scope_All _ _ scoped.
  have scoped_sources : All (ambient_source_fields r f #|fixed| #|defs|) sources.
  { eapply ambient_prepare_sources; [|exact made].
    eapply All_impl; [eapply All_prod; [exact arities|exact bodies]|].
    intros [na ty body rarg sort] [arity [raw_ty raw_body]]. exact (arity,(raw_ty,raw_body)). }
  have motives_scope : All (fun t => beneath #|fixed| r f t) motives.
  { apply All_map. eapply All_impl; [exact scoped_sources|]. intros src [h _]. exact h. }
  have values_scope : All (fun t => beneath #|fixed| r f t) values.
  { eapply closed_parameter_substitution_uses_fields; [exact closed_prefix| |exact initial].
    now apply All_app_inv. }
  have values_length : #|values| = #|prefix|.
  { apply make_context_subst_spec in initial. rw List.rev_involutive in initial.
    symmetry. exact (context_subst_length initial). }
  have methods_scope : All (fun t => beneath #|fixed| r f t) compiled_methods.
  { eapply ambient_encode_methods; [exact gap|exact values_length|exact values_scope| |exact translated_methods].
    apply ambient_method_pairing; [exact paired|now apply ambient_collect_branches]. }
  have prepared_params : make_eliminator_parameters kn u mib s = Some params.
  { rw make_eliminator_parameters_equation
      -(prepare_eliminator_parameters (fun ms m => m :: ms) []).
    now rw prepared. }
  destruct (prepared_eliminator_closed Σ kn mib u s params components focus selected
    wfΣ declared prepared_params generated selected_at) as [type_closed term_closed].
  have raw_type : use_fields r f source.(dtype) [].
  { destruct source. exact (fst (nth_error_all source_at bodies)). }
  destruct (recursive_calls_strip_prods_s _ _ _ _ _ _ _ _ raw_type stripped)
    as [count [fixed_scope result_scope]].
  apply abstract_recursive_calls; [exact fixed_scope|now rewrite count|].
  rewrite count.
  set (keys := under_call_binders #|fixed| None r).
  set (fields := under_call_binders #|fixed| false f).
  eapply (recursive_calls_apply_arguments keys fields selected.(dtype) (tFix block focus) []);
    [apply fields_at_zero; now apply closed_term_uses_no_fields|now apply closed_term_uses_no_fields|
      constructor| |exact application].
  apply All_app_inv; [exact uniform_scope|].
  now apply All_app_inv.
Qed.

(** A typed source provides the fixed-prefix and uniform-argument layout
    used when preserving calls to enclosing fixpoints. *)
Lemma guarded_ambient_fixpoint_translation {cf : checker_flags}
    {gc_source gc_target : GuardChecker} (Σ Σ' : global_env_ext)
    (wf_target : @wf syntactic_positivity_criterion cf gc_target Σ'.1)
    (env : translated_declarations (translate_fixpoints encode_fix) Σ Σ')
    (source_guard : forall Γ defs, @fix_guard gc_source Σ Γ defs -> PCUICFixPremGuard.check_fix Σ Γ defs)
    Γ defs focus :
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  (forall defs' kn mib_source mib u prefix (fixed : context) (uniform : list term) s params open_methods sources,
    translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
    PCUICFixPremGuard.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn,mib_source,u,prefix) ->
    translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib_source = Some mib ->
    declared_minductive Σ'.1 kn mib ->
    #|fixed| = prefix.(PCUICFixPremGuard.prefix_nfixed) ->
    #|uniform| = count_uniform_parameters kn mib ->
    prepare_eliminator (fun ms m => m :: ms) [] kn u mib s = Some (params,open_methods) ->
    map_option_out (map2i (fun _ idecl source =>
      let* (ctx, result, result_sort) := read_source_type source in
      prepare_source #|fixed| idecl source
        (firstn (S source.(rarg) - #|fixed|) ctx) result result_sort)
      mib.(ind_bodies) defs') = Some sources ->
    All2i ambient_method_schema #|params.(elim_motives) ++ params.(elim_uniform)|
      (List.rev open_methods) (concat (map source_branches sources))) ->
  ambient_fixpoint_translation Σ' defs focus.
Proof.
  intros typed schemas defs' compiled r f translated successful gap source_scoped scoped.
  have guarded := source_guard _ _ (@typed_fixpoint_block_guard cf gc_source Σ Γ defs typed).
  have shape : PCUICFixPremGuard.check_annotated_block Σ.1 defs by exact guarded.
  refine (@raw_fields_encode_fix_result cf gc_target syntactic_positivity_criterion
    Σ' wf_target r f defs' focus compiled gap scoped _ successful).
  intros kn mib u fixed uniform s recovered.
  destruct defs as [|source source_tail].
  { cbn [translate_mfixpoint translate_list map map_option_out] in translated.
    injection translated as <-. discriminate recovered. }
  destruct defs' as [|target target_tail]; [discriminate recovered|].
  have translated_head : translate_def (translate_fixpoints encode_fix Σ') source = Some target.
  { unfold translate_mfixpoint in translated. apply translate_list_as_All2 in translated.
    now inversion translated. }
  have raw_ty : use_fields r f target.(dtype) [].
  { destruct target. exact (fst (fst scoped)). }
  have fits := fun ind instance args component view lookup selected =>
    guarded_translated_recovery_fits Σ Σ' Γ source source_tail target
      env guarded translated_head ind instance args mib component view lookup selected.
  destruct (recover_encoding_inputs_preserves_fields r f Σ'.1
    (target :: target_tail) target kn mib u fixed uniform s
    eq_refl raw_ty gap fits recovered) as [_ uniform_scope].
  have layout := recovered_guarded_layout _ _ _ _ _ _ _ _ _ _ _ _ _
    env guarded translated_head recovered.
  destruct (PCUICFixPremGuard.recover_fixpoint_block Σ.1
    (map skeleton_def (source :: source_tail)))
    as [[[[kn0 mib_source] u0] prefix]|] eqn:source_recovered.
  2: { exfalso. destruct layout as (? & ? & impossible & _). discriminate impossible. }
  have agrees : kn0 = kn /\ u0 = u /\
    translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib_source = Some mib /\
    #|fixed| = prefix.(PCUICFixPremGuard.prefix_nfixed) /\ #|uniform| = count_uniform_parameters kn mib.
  { destruct layout as (? & ? & matched & rest).
    inversion matched. subst. now repeat split. }
  destruct agrees as (-> & -> & block & fixed_count & uniform_count).
  have declared := recovered_inductive_declared _ _ _ _ _ _ _ _ recovered.
  have arities : Forall (fun (member : def sort term) => #|fixed| <= S member.(rarg))
      (target :: target_tail).
  { rw fixed_count.
    exact (guarded_target_arities _ _ _ _ _ _ _ _ _ source_recovered shape translated block). }
  split; [exact declared|].
  split; [eapply Forall_All; [|exact arities]; auto|].
  split; [exact uniform_scope|].
  intros params methods sources prepared made.
  have param_context : make_eliminator_parameters kn u mib s = Some params.
  { rw make_eliminator_parameters_equation
      -(prepare_eliminator_parameters (fun ms m => m :: ms) []).
    now rw prepared. }
  have param_scope := EliminatorClosure.make_eliminator_parameters_closed kn mib u s params
    (declared_minductive_closed (wfΣ := wf_target) declared) param_context.
  have shared_closed := EliminatorClosure.eliminator_shared_closed _ _ param_scope.
  split.
  - unfold shared_inputs in shared_closed.
    change (is_true (closedn_ctx 0 ((params.(elim_motives) ++ params.(elim_uniform)) ,,, params.(elim_methods))))
      in shared_closed.
    rw closedn_ctx_app in shared_closed.
    now move/andP: shared_closed => [closed_prefix _].
  - exact (schemas _ _ _ _ _ _ _ _ _ _ _ _ translated eq_refl block declared
      fixed_count uniform_count prepared made).
Qed.

End AmbientEncoder.

Section GuardedAmbientEncoding.
Import PCUICFixPremGuard RecursiveCallScope EncodingSourceLayout.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  (Σ Σ' : global_env_ext)
  (wf_source : @wf syntactic_positivity_criterion cf gc_source Σ.1)
  (wf_target : @wf syntactic_positivity_criterion cf gc_target Σ'.1)
  (env : translated_declarations (translate_fixpoints encode_fix) Σ Σ')
  (source_guard : forall Γ defs, @fix_guard gc_source Σ Γ defs -> check_fix Σ Γ defs).

Local Lemma ambient_schemas_of_origins Γ defs defs' kn mib mib' u prefix
    nfixed base nnonuniform previous entries methods prepared :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn,mib,u,prefix) ->
  check_annotated_block Σ.1 defs ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  translate_mutual_inductive_body (translate_fixpoints encode_fix Σ') mib = Some mib' ->
  prefix.(prefix_nfixed) = nfixed ->
  nnonuniform = mib'.(ind_npars) - count_uniform_parameters kn mib' ->
  All2i (method_scope kn base nnonuniform) previous entries methods ->
  All2 (method_branch_origin defs' mib' nfixed) entries prepared ->
  All2i ambient_method_schema (base + previous) methods prepared.
Proof.
  intros recovered shape typed members block fixed_eq nonuniform_eq scopes.
  induction scopes as [previous|previous entry method entries methods scoped scopes ih]
    in prepared |- *; intros origins; dependent destruction origins; [constructor|].
  constructor.
  - destruct entry as [[i j] ctor].
    match goal with
    | source_origin : method_branch_origin _ _ _ _ _ |- _ =>
      cbn [method_branch_origin] in source_origin;
      destruct source_origin as
        (component & source & ci & p & branches & lifts & br &
         component_at & source_at & ctor_at & strip & branch_at & ->)
    end.
    destruct (translated_guarded_constructor_layout wf_source Σ' Γ defs defs' kn mib mib' u prefix
      i source component ci p (tRel 0) branches lifts j ctor br
      recovered shape typed members block source_at component_at strip ctor_at branch_at)
      as [_ [fields_count indices_count]].
    destruct (translated_guarded_prefix_member_layout Σ.1 Σ' defs defs' kn mib mib' u prefix
      i source component recovered shape members block source_at component_at) as [source_layout _].
    unfold method_scope in scoped. cbn [snd] in scoped.
    destruct scoped as (closed_ctx & closed_result & closed_args & positions_bound & positions_count & motive_count & selected_hypotheses).
    have arity : (#|method.(method_field_positions)| + #|method.(method_motive_arguments)|)%nat
      = (#|br.(bcontext)| + (S source.(rarg) - nfixed))%nat.
    { rw positions_count motive_count fields_count indices_count nonuniform_eq.
      rw fixed_eq in source_layout. lia. }
    cbn [ambient_method_schema fst].
    exact (closed_ctx, (closed_result, (closed_args, (positions_bound, arity)))).
  - replace (S (base + previous)) with (base + S previous) by lia.
    exact (ih _ origins).
Qed.

(** Calls to an enclosing fixpoint remain exposed after translating a typed,
    guarded block. Generator and source layouts agree constructor by constructor. *)
Lemma guarded_encoding_ambient Γ defs focus :
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  ambient_fixpoint_translation Σ' defs focus.
Proof.
  intros typed.
  refine (guarded_ambient_fixpoint_translation Σ Σ' wf_target env source_guard Γ defs focus typed _).
  intros defs' kn mib mib' u prefix fixed uniform s params methods sources
    translated recovered block declared fixed_eq uniform_eq generated prepared.
  have guarded := source_guard _ _ (@typed_fixpoint_block_guard cf gc_source Σ Γ defs typed).
  have shape : check_annotated_block Σ.1 defs by exact guarded.
  have members_count : #|mib'.(ind_bodies)| = #|defs'|.
  { have original_count : #|defs| = #|mib.(ind_bodies)|.
    { unfold check_annotated_block in shape.
      have recovery : recover_fixpoint_block Σ.1 (map (map_def annotation_skeleton id) defs) =
        recover_fixpoint_block Σ.1 (map skeleton_def defs) by destruct defs as [|[] defs].
      rw recovery recovered in shape. move/andP: shape => [_ shape].
      pose proof (forallb2_length _ _ _ shape) as len. now rw mapi_length in len. }
    destruct (translate_inductive_layout _ _ _ block) as [_ [_ components]].
    unfold translate_mfixpoint in translated.
    rw -(translate_list_length _ _ _ translated) original_count.
    symmetry. exact (All2_length components). }
  have origins := prepare_sources_method_branch_origins defs' mib' #|fixed| sources members_count
    (fun i component source ci p branches lifts component_at source_at stripped =>
      translated_guarded_branch_count wf_source Σ' Γ defs defs' kn mib mib' u prefix
        i source component ci p (tRel 0) branches lifts recovered shape typed translated block
        source_at component_at stripped) prepared.
  have scopes := prepare_eliminator_methods_closed kn mib' u s params methods
    (declared_minductive_closed (wfΣ := wf_target) declared) generated.
  have nonuniform := prepared_nonuniform_assumptions kn u mib' s methods params
    (eq_sym (declared_minductive_ind_npars (wfΣ := wf_target) declared)) generated.
  rewrite length_app Nat.add_comm.
  rewrite -(Nat.add_0_r (#|params.(elim_uniform)| + #|params.(elim_motives)|)).
  exact (ambient_schemas_of_origins Γ defs defs' kn mib mib' u prefix #|fixed|
    (#|params.(elim_uniform)| + #|params.(elim_motives)|) _ 0 _ _ _
    recovered shape typed translated block (eq_sym fixed_eq) nonuniform scopes (origins syntactic_positivity_stable source_correct)).
Qed.

End GuardedAmbientEncoding.

Import TypedTermLift EncodingSourceLayout RecursiveCallScope EliminatorClosure.

Local Lemma encode_fix_lift_from_methods {pc : PositivityCriterion} {cf : checker_flags}
    {gc : GuardChecker} Σ defs focus n k kn mib u fixed uniform s :
  recover_encoding_inputs Σ.1 defs = Some (kn, mib, u, fixed, uniform, s) ->
  recover_encoding_inputs Σ.1 (lift_mfixpoint n k defs) =
    Some (kn, mib, u, lift_context n k fixed, map (lift n (#|fixed| + k)) uniform, s) ->
  Forall (fun (d : def sort term) => #|fixed| <= S d.(rarg)) defs ->
  wf Σ.1 ->
  (forall params open_methods sources,
    prepare_eliminator (fun ms m => m :: ms) [] kn u mib s = Some (params, open_methods) ->
    map_option_out (map2i (fun _ idecl source =>
      let* (ctx, result, rs) := read_source_type source in
      prepare_source #|fixed| idecl source (firstn (S source.(rarg) - #|fixed|) ctx) result rs)
      mib.(ind_bodies) defs) = Some sources ->
    All2i (method_lift_inputs defs #|fixed| (#|params.(elim_uniform)| + #|params.(elim_motives)|))
      0 (List.rev open_methods) (concat (map source_branches sources))) ->
  encode_fix Σ (lift_mfixpoint n k defs) focus = option_map (lift n k) (encode_fix Σ defs focus).
Proof.
  intros recovered recovered_lifted arities wf_env method_inputs.
  have declared := recovered_inductive_declared _ _ _ _ _ _ _ _ recovered.
  have nonempty : 0 < #|defs| by destruct defs; [discriminate recovered|cbn; lia].
  unfold encode_fix. rw check_common_result_sort_lift.
  destruct (PCUICFixPremGuard.check_common_result_sort defs); [|reflexivity].
  rw recovered recovered_lifted. cbn [obind].
  rw lift_context_length.
  destruct (prepare_eliminator (fun ms m => m :: ms) [] kn u mib s)
    as [[params open_methods]|] eqn:prepared; cbn [obind]; [|reflexivity].
  rw (collect_sources_lift _ _ _ _ _ arities).
  destruct (map_option_out (map2i _ mib.(ind_bodies) defs)) as [sources|] eqn:collected;
    cbn [obind option_map]; [|reflexivity].
  have scopes := method_inputs _ _ _ eq_refl eq_refl.
  have parameters : make_eliminator_parameters kn u mib s = Some params.
  { rw make_eliminator_parameters_equation.
    rw -(prepare_eliminator_parameters (fun ms m => m :: ms) []). now rw prepared. }
  set cutoff := #|fixed| + k.
  have motives : map source_motive (map (lift_source n k #|fixed| #|defs|) sources) =
    map (lift n cutoff) (map source_motive sources) by now rw !map_map.
  have branches : forall srcs,
    concat (map source_branches (map (lift_source n k #|fixed| #|defs|) srcs)) =
    map (lift_method_branch n k #|fixed| #|defs|) (concat (map source_branches srcs)).
  { induction srcs; cbn [map concat]; [reflexivity|]. now rw map_app IHsrcs. }
  rw motives branches -!map_app.
  have closed_prefix : closedn_ctx 0 (params.(elim_motives) ++ params.(elim_uniform)).
  { pose proof (EliminatorClosure.make_eliminator_parameters_closed kn mib u s params
      (declared_minductive_closed (wfΣ := wf_env) declared) parameters) as scope.
    have closed := EliminatorClosure.eliminator_shared_closed _ _ scope.
    unfold shared_inputs in closed. rw closedn_ctx_app in closed.
    now move/andP: closed => [prefix _]. }
  have prepared_ctx : alli (fun j d => closed_decl j d) 0
    (List.rev (params.(elim_motives) ++ params.(elim_uniform))).
  { pose proof (fst (closedn_ctx_spec 0 _) (box closed_prefix)) as H.
    revert H. generalize 0 at 1 2. induction (List.rev (elim_motives params ++ elim_uniform params))
      as [|d ds ih]; intros i H; [reflexivity|].
    depelim H. cbn [alli]. apply/andP; split.
    - exact (unbox b).
    - exact (ih _ H). }
  rw (make_context_subst_lift _ _ [] _ _ prepared_ctx).
  destruct (make_context_subst (List.rev (params.(elim_motives) ++ params.(elim_uniform)))
    (uniform ++ map source_motive sources) []) as [values|] eqn:substituted; cbn [obind option_map]; [|reflexivity].
  have len := make_context_subst_length _ _ _ _ substituted.
  rw List.length_rev length_app in len.
  cbn [length] in len.
  have len' : #|values| = #|params.(elim_uniform)| + #|params.(elim_motives)| + 0 by lia.
  rw (encode_guarded_methods_lift _ _ _ _ _ _ _ _ _ _ nonempty len' scopes).
  destruct (encode_methods _ _ _ _ _ _) as [methods|]; cbn [obind option_map]; [|reflexivity].
  destruct (gen_elim_components_prepared mib kn u s params) as [components|] eqn:generated;
    cbn [obind option_map]; [|reflexivity].
  set block := map (close_component #|mib.(ind_bodies)| s) components.
  destruct (nth_error block focus) as [selected|] eqn:selected_at; cbn [obind option_map]; [|reflexivity].
  destruct (prepared_eliminator_closed Σ kn mib u s params components focus selected
    wf_env declared parameters generated selected_at) as [closed_ty closed_elim].
  rw -!map_app.
  have ty_eq : lift n cutoff selected.(dtype) = selected.(dtype).
  { apply lift_closed. eapply closed_upwards; [exact closed_ty|lia]. }
  have elim_eq : lift n cutoff (tFix block focus) = tFix block focus.
  { apply lift_closed. eapply closed_upwards; [exact closed_elim|lia]. }
  rw -{1}ty_eq -{1}elim_eq.
  rw (apply_arguments_from_type_lift selected.(dtype) (tFix block focus) [] _ n cutoff).
  destruct (apply_arguments_from_type selected.(dtype) (tFix block focus) []
    (uniform ++ map source_motive sources ++ methods)) as [encoded|];
    cbn [obind option_map]; [|reflexivity].
  unfold lift_mfixpoint. rw nth_error_map.
  destruct (nth_error defs focus) as [source|];
    cbn [obind option_map map_def map_def_su dtype dsort]; [|reflexivity].
  rw strip_prods_s_lift.
  destruct (strip_prods_s _ _ _) as [[[ctx result] rs]|] eqn:strip;
    cbn [obind option_map]; [|reflexivity].
  rw lift_it_mkLambda_or_LetIn (strip_prods_s_length _ _ _ _ _ _ strip).
  reflexivity.
Qed.
Section GuardedMethodLift.
Import PCUICFixPremGuard.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  (Σ Σ' : global_env_ext) (wf_source : @wf syntactic_positivity_criterion cf gc_source Σ.1)
  (wf_target : @wf syntactic_positivity_criterion cf gc_target Σ'.1).

Local Lemma encode_fix_lift_with_scope Γ defs defs' focus compiled n k :
  translated_declarations (translate_fixpoints encode_fix) Σ Σ' ->
  check_fix Σ Γ defs ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  encode_fix Σ' defs' focus = Some compiled ->
  (forall source ind u args arg arg' Δ A,
    nth_error defs 0 = Some source ->
    structural_inductive_view source.(rarg) source.(dtype) = Some (ind, u, args) ->
    In arg args ->
    compilation_term_size arg < compilation_term_size (tFix defs focus) ->
    @typing cf gc_source Σ Δ arg A ->
    translate_fixpoints encode_fix Σ' arg = Some arg' ->
    forall cutoff, translate_fixpoints encode_fix Σ' (lift 1 cutoff arg) =
      Some (lift 1 cutoff arg')) ->
  (forall Δ block i, @typed_fixpoint_block cf gc_source Σ Δ block ->
    ambient_fixpoint_translation Σ' block i) ->
  encode_fix Σ' (lift_mfixpoint n k defs') focus = Some (lift n k compiled).
Proof.
  intros env guarded typed translated encoded uniform_scope nested.
  have shape : check_annotated_block Σ.1 defs by exact guarded.
  have recovered : exists kn mib u fixed uniform s,
    recover_encoding_inputs Σ'.1 defs' = Some (kn, mib, u, fixed, uniform, s).
  { unfold encode_fix in encoded.
    destruct (PCUICFixPremGuard.check_common_result_sort defs'); [|discriminate].
    destruct (recover_encoding_inputs Σ'.1 defs')
      as [[[[[[kn mib] u] fixed] uniform] s]|] eqn:recovery;
      [eauto 8|discriminate]. }
  destruct recovered as (kn & mib & u & fixed & uniform & s & recovered).
  destruct defs as [|source source_tail].
  { cbn [translate_mfixpoint translate_list map map_option_out] in translated.
    injection translated as <-. discriminate recovered. }
  destruct defs' as [|target target_tail]; [discriminate recovered|].
  have translated_head : translate_def (translate_fixpoints encode_fix Σ') source = Some target.
  { unfold translate_mfixpoint in translated. apply translate_list_as_All2 in translated.
    now inversion translated. }
  destruct (recovered_guarded_layout _ _ _ _ _ _ _ _ _ _ _ _ _
    env guarded translated_head recovered)
    as [mib_source [prefix [source_recovered [block [fixed_count uniform_count]]]]].
  have source_type : @typing cf gc_source Σ Γ source.(dtype) (tSort source.(dsort)).
  { pose proof (types := All_def_type_of_c (@typed_fixpoint_block_types cf gc_source Σ Γ (source :: source_tail) typed)).
    have head : nth_error (source :: source_tail) 0 = Some source by reflexivity.
    exact (unlift_TypUniv (nth_error_all head types)). }
  have scoped_arguments i instance args arg arg' :
    structural_inductive_view source.(rarg) source.(dtype) = Some (i, instance, args) ->
    In arg args ->
    translate_fixpoints encode_fix Σ' arg = Some arg' ->
    forall cutoff, translate_fixpoints encode_fix Σ' (lift 1 cutoff arg) =
      Some (lift 1 cutoff arg').
  { intros view member arg_translation cutoff.
    destruct (typed_structural_arguments wf_source _ _ _ _ _ _ _ source_type view) as [Δ types].
    destruct (All_In _ _ _ member types) as [[A arg_type]].
    have arg_size := structural_argument_size _ _ _ _ _ _ view member.
    have smaller : compilation_term_size arg < compilation_term_size (tFix (source :: source_tail) focus).
    { change (compilation_term_size arg < S (S (def_size compilation_term_size source + mfixpoint_size compilation_term_size source_tail))).
      unfold def_size. lia. }
    exact (uniform_scope source _ _ _ _ _ Δ A eq_refl view member smaller
      arg_type arg_translation cutoff). }
  have lifted := recover_encoding_inputs_lift_from_guard Σ Σ' Γ source source_tail target target_tail n k
    env guarded translated_head scoped_arguments.
  rw recovered in lifted. cbn [option_map] in lifted.
  have arities : Forall (fun (member : def sort term) => #|fixed| <= S member.(rarg)) (target :: target_tail).
  { rw fixed_count.
    exact (guarded_target_arities _ _ _ _ _ _ _ _ _ source_recovered shape translated block). }
  have declared := recovered_inductive_declared _ _ _ _ _ _ _ _ recovered.
  have result := encode_fix_lift_from_methods _ _ focus n k _ _ _ _ _ _
    recovered lifted arities wf_target.
  rw encoded in result. apply result.
  intros params open_methods sources generated prepared.
  have members_count : #|mib.(ind_bodies)| = #|target :: target_tail|.
  { have original_count : #|source :: source_tail| = #|mib_source.(ind_bodies)|.
    { unfold check_annotated_block in shape.
      have recovery :
        recover_fixpoint_block Σ.1 (map (map_def annotation_skeleton id) (source :: source_tail)) =
        recover_fixpoint_block Σ.1 (map skeleton_def (source :: source_tail)) by reflexivity.
      rw recovery source_recovered in shape. move/andP: shape => [_ shape].
      pose proof (forallb2_length _ _ _ shape) as len. now rw mapi_length in len. }
    destruct (translate_inductive_layout _ _ _ block) as [_ [_ components]].
    unfold translate_mfixpoint in translated.
    rw -(translate_list_length _ _ _ translated) original_count.
    symmetry. exact (All2_length components). }
  have origins := prepare_sources_method_branch_origins _ _ #|fixed| sources members_count
    (fun i component member ci p branches lifts component_at source_at stripped =>
      translated_guarded_branch_count wf_source Σ' Γ _ _ kn mib_source mib u prefix
        i member component ci p (tRel 0) branches lifts source_recovered shape typed translated block
        source_at component_at stripped) prepared.
  have scopes := prepare_eliminator_methods_closed kn mib u s params open_methods
    (declared_minductive_closed (wfΣ := wf_target) declared) generated.
  have nonuniform := prepared_nonuniform_assumptions kn u mib s open_methods params
    (eq_sym (declared_minductive_ind_npars (wfΣ := wf_target) declared)) generated.
  exact (guarded_method_lift_inputs (source_correct := source_correct) Σ Σ' wf_source Γ _ _
    kn mib_source mib u prefix #|fixed| _ _ 0 _ _ _
    source_recovered guarded typed translated block (eq_sym fixed_count) nonuniform
    nested scopes (origins syntactic_positivity_stable source_correct)).
Qed.

(** Encoding commutes with debruijn lifting of a translated, typed block. *)
Lemma encode_fix_lift
  (env : translated_declarations (translate_fixpoints encode_fix) Σ Σ')
  (source_guard : forall Γ defs, @fix_guard gc_source Σ Γ defs -> check_fix Σ Γ defs)
  (source_reject_cofix : forall Σ0 Γ defs, @cofix_guard gc_source Σ0 Γ defs -> False) :
  forall Γ defs defs' focus compiled n k,
    @typed_fixpoint_block cf gc_source Σ Γ defs ->
    translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
    encode_fix Σ' defs' focus = Some compiled ->
    encode_fix Σ' (lift_mfixpoint n k defs') focus = Some (lift n k compiled).
Proof.
  have below : forall bound, @compile_typed_fixpoint_lift_below cf gc_source encode_fix Σ' bound Σ.
  { refine (well_founded_induction_type lt_wf _ _). intros bound IH.
    intros Γ defs defs' focus compiled n k small typed translated successful.
    eapply (encode_fix_lift_with_scope Γ defs defs' focus compiled n k env
      (source_guard _ _ (@typed_fixpoint_block_guard cf gc_source Σ Γ defs typed))
      typed translated successful).
    - intros source ind u args arg arg' Δ A member view in_args smaller arg_type arg_translation cutoff.
      exact (@translate_typed_term_lift_below syntactic_positivity_criterion cf gc_source encode_fix Σ'
        (compilation_term_size (tFix defs focus)) source_reject_cofix Σ wf_source Δ arg A arg_type
        smaller (IH _ small) 1 cutoff arg' arg_translation).
    - exact (guarded_encoding_ambient Σ Σ' wf_source wf_target env source_guard). }
  intros Γ defs defs' focus compiled n k typed translated successful.
  exact (below (S (compilation_term_size (tFix defs focus))) Γ defs defs' focus compiled n k
    (Nat.lt_succ_diag_r _) typed translated successful).
Qed.

End GuardedMethodLift.

(** The debruijn lift clause of [FixpointCompilationSpecification] for
    the PremGuard to ElimGuard compiler. *)
Lemma prem_to_elim_compile_tFix_lift {cf : checker_flags} Σ Σ'
    (wf_source : @wf syntactic_positivity_criterion cf
      PCUICFixPremGuard.prem_guard_checker Σ.1)
    (wf_target : @wf syntactic_positivity_criterion cf
      PCUICFixElimGuard.elim_guard_checker Σ'.1)
    (env : translated_declarations (translate_fixpoints encode_fix) Σ Σ') :
  forall Γ defs defs' focus compiled n k,
    @typed_fixpoint_block cf PCUICFixPremGuard.prem_guard_checker Σ Γ defs ->
    translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
    encode_fix Σ' defs' focus = Some compiled ->
    encode_fix Σ' (lift_mfixpoint n k defs') focus = Some (lift n k compiled).
Proof.
  refine (@encode_fix_lift cf PCUICFixPremGuard.prem_guard_checker
    PCUICFixElimGuard.elim_guard_checker
    (@PCUICFixPremGuardCorrect.prem_guard_checker_correct cf)
    Σ Σ' wf_source wf_target env _ _).
  - intros Γ defs guarded. exact guarded.
  - intros Σ_local Γ defs guarded. exact guarded.
Qed.

Section EncodingSubstitutionSyntax.

Local Lemma strip_up_subst_success σ k t :
  (forall n, strip_up t <> tRel n) ->
  strip_up (subst σ k t) = subst σ k (strip_up t).
Proof.
  induction t; cbn [strip_up subst]; try reflexivity.
  - intro no_rel. now exfalso; apply (no_rel n).
  - exact IHt.
Qed.

Lemma strip_prods_s_subst σ k count ty s ctx result rs :
  strip_prods_s count ty s = Some (ctx, result, rs) ->
  strip_prods_s count (subst σ k ty) s =
    Some (subst_context σ k ctx, subst σ (#|ctx| + k) result, rs).
Proof.
  induction count in k, ty, s, ctx, result, rs |- *.
  - cbn [strip_prods_s]. intros [= <- <- <-]. reflexivity.
  - cbn [strip_prods_s].
    destruct (strip_up ty) eqn:head; try discriminate.
    cbn [obind].
    destruct (strip_prods_s count t2 sB) as [[[tail residual] tail_sort]|] eqn:rest;
      cbn [obind]; try discriminate.
    intros [= <- <- <-].
    have head_subst : strip_up (subst σ k ty) = subst σ k (strip_up ty).
    { apply strip_up_subst_success. intros i. rw head. discriminate. }
    rw head_subst head. cbn [subst obind]. rewrite (IHcount (S k) _ _ _ _ _ rest).
    cbn [obind].
    change (tail ++ [vass na sA t1]) with ([vass na sA t1] ,,, tail).
    rewrite subst_context_app. cbn [app_context]. f_equal. f_equal.
    rewrite length_app. cbn [length].
    now replace (#|tail| + 1 + k) with (#|tail| + S k) by lia.
Qed.

Lemma strip_prods_subst σ k count ty ctx result :
  strip_prods count ty = Some (ctx, result) ->
  strip_prods count (subst σ k ty) =
    Some (subst_context σ k ctx, subst σ (#|ctx| + k) result).
Proof.
  induction count in k, ty, ctx, result |- *.
  - cbn [strip_prods]. intros [= <- <-]. reflexivity.
  - cbn [strip_prods]. destruct (strip_up ty) eqn:head; try discriminate.
    cbn [obind].
    destruct (strip_prods count t2) as [[tail residual]|] eqn:rest;
      cbn [obind]; try discriminate.
    intros [= <- <-].
    have head_subst : strip_up (subst σ k ty) = subst σ k (strip_up ty).
    { apply strip_up_subst_success. intros i. rw head. discriminate. }
    rw head_subst head. cbn [subst obind]. rewrite (IHcount (S k) _ _ _ rest).
    cbn [obind].
    change (tail ++ [vass na sA t1]) with ([vass na sA t1] ,,, tail).
    rewrite subst_context_app. cbn [app_context]. f_equal. f_equal.
    rewrite length_app. cbn [length].
    now replace (#|tail| + 1 + k) with (#|tail| + S k) by lia.
Qed.

Local Lemma fix_result_sort_subst σ k r t s :
  PCUICFixPremGuard.fix_result_sort r t = Some s ->
  PCUICFixPremGuard.fix_result_sort r (subst σ k t) = Some s.
Proof.
  induction t in k, r, s |- *; cbn [subst PCUICFixPremGuard.fix_result_sort]; try discriminate.
  - auto.
  - destruct r; auto.
Qed.

Lemma check_common_result_sort_subst σ k defs :
  PCUICFixPremGuard.check_common_result_sort defs ->
  PCUICFixPremGuard.check_common_result_sort (subst_mfixpoint σ k defs).
Proof.
  unfold PCUICFixPremGuard.check_common_result_sort, subst_mfixpoint.
  destruct defs as [|d defs]; [discriminate|].
  cbn [map rarg dtype map_def map_def_su].
  destruct (PCUICFixPremGuard.fix_result_sort (rarg d) (dtype d)) as [s|] eqn:head_sort; [|discriminate].
  rw (fix_result_sort_subst σ k _ _ _ head_sort).
  change (forallb (fun d0 : def sort term =>
    PCUICFixPremGuard.fix_result_sort (rarg d0) (dtype d0) == Some s) (d :: defs) = true ->
    forallb (fun d0 : def sort term =>
    PCUICFixPremGuard.fix_result_sort (rarg d0) (dtype d0) == Some s)
      (map (map_def (subst σ k) (subst σ (#|d :: defs| + k))) (d :: defs)) = true).
  rw forallb_map.
  intros all. apply forallb_forall. intros d0 member.
  cbn [map_def map_def_su dtype rarg]. erewrite fix_result_sort_subst; [apply eqb_refl|]. apply eqb_eq.
  exact (proj1 (forallb_forall _ _) all d0 member).
Qed.

Lemma subst_it_mkLambda_or_LetIn σ k ctx T s t :
  subst σ k (it_mkLambda_or_LetIn ctx T s t) =
  it_mkLambda_or_LetIn (subst_context σ k ctx) (subst σ (#|ctx| + k) T) s
    (subst σ (#|ctx| + k) t).
Proof.
  induction ctx as [|decl ctx ih] in k, T, s, t |- *; [reflexivity|].
  rewrite subst_context_snoc.
  change (decl :: ctx) with ([decl] ++ ctx).
  rw !it_mkLambda_or_LetIn_app ih.
  unfold snoc.
  change (subst_decl σ (#|ctx| + k) decl :: subst_context σ k ctx)
    with ([subst_decl σ (#|ctx| + k) decl] ++ subst_context σ k ctx).
  rw it_mkLambda_or_LetIn_app.
  destruct decl as [na [b|] ty sa]; cbn.
  2: reflexivity.
  f_equal. rw distr_subst /= //.
Qed.

Local Lemma apply_arguments_from_type_nil ty f values :
  apply_arguments_from_type ty f values [] = Some f.
Proof. induction ty in values |- *; cbn [apply_arguments_from_type]; auto. Qed.

Lemma apply_arguments_from_type_subst σ k ty f values args result :
  apply_arguments_from_type ty f values args = Some result ->
  apply_arguments_from_type (subst σ (#|values| + k) ty) (subst σ k f)
    (map (subst σ k) values) (map (subst σ k) args) = Some (subst σ k result).
Proof.
  induction ty in k, f, values, args, result |- *;
    destruct args as [|arg args];
    try solve [rewrite !apply_arguments_from_type_nil; now intros [= <-]];
    cbn [apply_arguments_from_type];
    try discriminate.
  - exact (IHty k f values (arg :: args) result).
  - cbn [subst map apply_arguments_from_type].
    rewrite <- (distr_subst σ values ty1 k).
    replace (S (#|values| + k)) with (1 + #|values| + k) by lia.
    rewrite <- (distr_subst_rec ty2 values σ k 1).
    exact (IHty2 k (tApp na sA sB (subst values 0 ty1) (subst values 1 ty2) f arg)
      (arg :: values) (args) result).
  - cbn [subst map apply_arguments_from_type]. rewrite <- (distr_subst σ values ty1 k).
    exact (IHty3 k f (subst0 values ty1 :: values) (arg :: args) result).
Qed.

Lemma make_context_subst_subst σ k decls args values :
  alli (fun i d => closed_decl i d) #|values| decls ->
  make_context_subst decls (map (subst σ k) args) (map (subst σ k) values) =
  option_map (map (subst σ k)) (make_context_subst decls args values).
Proof.
  induction decls as [|[na [value|] ty s] decls ih] in args, values |- *;
    cbn [make_context_subst decl_body length alli].
  - now destruct args.
  - move/andP => [first rest]. move/andP: first => /= [value_closed _].
    have val := subst_closedn σ (#|values| + k) value
      (@closed_upwards #|values| value (#|values| + k) value_closed ltac:(lia)).
    have rec := ih args (subst0 values value :: values) rest.
    cbn [map] in rec. now rw distr_subst val in rec.
  - move/andP => [_ rest].
    destruct args as [|arg args]; [reflexivity|].
    exact (ih args (arg :: values) rest).
Qed.

End EncodingSubstitutionSyntax.

Section EncodingSubstitutionEntry.

(** Entry wrappers remember residual syntactic arities after the leading
    lambdas. The outer constructor of each arity determines the lift node. *)
Definition entry_lifts_arities (lifts : list (term * sort)) : Prop :=
  Forall (fun lift => exists s, arity_concl lift.1 = Some s) lifts.

Definition subst_entry_lifts σ k (lifts : list (term * sort)) : list (term * sort) :=
  map (fun '(arity, target) => (subst σ k arity, target)) lifts.

Lemma decompose_entry_case_subst σ k remaining body ci p branches lifts :
  decompose_entry remaining body = Some (tCase ci p (tRel 0) branches, lifts) ->
  0 < remaining + k ->
  decompose_entry remaining (subst σ k body) =
    Some (subst σ (remaining + k) (tCase ci p (tRel 0) branches),
          subst_entry_lifts σ (remaining + k) lifts).
Proof.
  induction body in remaining, k, lifts |- *; destruct remaining;
    cbn [decompose_entry] in *; try discriminate.
  all: try solve [intros [=] ?; subst; reflexivity].
  - destruct (decompose_entry 0 body) as [[entry pending]|] eqn:next; cbn [obind];
      [|discriminate].
    intros [= -> <-] positive.
    cbn [subst decompose_entry].
    now rw (IHbody _ _ _ next positive).
  - destruct (decompose_entry remaining body3) as [[entry pending]|] eqn:next; try discriminate.
    intros [= -> <-] _.
    cbn [subst decompose_entry].
    replace (S remaining + k) with (remaining + S k) by lia.
    apply (IHbody3 _ _ _ next). lia.
  - destruct (strip_prods 0 body1) as [[ctx residual]|] eqn:read; cbn [obind]; [|discriminate].
    destruct (decompose_entry 0 body2) as [[entry pending]|] eqn:next; cbn [obind]; [|discriminate].
    intros [= -> <-] positive.
    cbn [strip_prods] in read. injection read as <- <-.
    change (subst σ k (tUpA body1 s' body2)) with (tUpA (subst σ k body1) s' (subst σ k body2)).
    cbn [decompose_entry strip_prods obind subst_entry_lifts map].
    now rw (IHbody2 _ _ _ next positive).
  - destruct (strip_prods (S remaining) body1) as [[ctx residual]|] eqn:read; cbn [obind]; [|discriminate].
    destruct (decompose_entry (S remaining) body2) as [[entry pending]|] eqn:next; cbn [obind]; [|discriminate].
    intros [= -> <-] positive.
    have ctx_size := PCUICFixPremGuardLemmas.Prefix.strip_prods_inst (S remaining) body1 ctx residual ids read.
    destruct ctx_size as [_ ctx_size].
    cbn [subst decompose_entry].
    rw (strip_prods_subst σ k _ _ _ _ read) ctx_size.
    cbn [obind]. now rw (IHbody2 _ _ _ next positive).
Qed.

Lemma apply_entry_lifts_subst σ k depth lifts body :
  entry_lifts_arities lifts ->
  subst σ (depth + k) (apply_entry_lifts depth lifts body) =
  apply_entry_lifts depth (subst_entry_lifts σ k lifts) (subst σ (depth + k) body).
Proof.
  induction 1 as [|[arity target] lifts [s arity_sort] lifts_ok ih];
    cbn [apply_entry_lifts subst_entry_lifts fst map fold_right]; [reflexivity|].
  have lifted_sort : arity_concl (lift0 depth arity) = Some s.
  { clear -arity_sort. change (arity_concl arity = Some s) in arity_sort.
    revert arity_sort. generalize 0. intro cutoff. induction arity in cutoff |- *;
      cbn [arity_concl]; try discriminate; cbn [arity_concl lift]; auto. }
  rw (subst_up_at _ _ _ _ _ _ lifted_sort) ih.
  rw (Nat.add_comm depth k) -(commut_lift_subst_rec arity σ depth k 0 ltac:(lia)).
  reflexivity.
Qed.

End EncodingSubstitutionEntry.

Section EncodingSubstitutionSources.

Local Lemma firstn_subst_context count σ k (ctx : context) :
  firstn count (subst_context σ k ctx) =
  subst_context σ (#|ctx| - count + k) (firstn count ctx).
Proof.
  induction count in ctx |- *; destruct ctx as [|decl ctx]; try reflexivity.
  cbn [firstn length]. rw !subst_context_snoc. cbn [firstn snoc].
  rw IHcount. f_equal.
  unfold snoc. rw length_firstn.
  now replace (min count #|ctx| + (#|ctx| - count + k)) with (#|ctx| + k) by lia.
Qed.

Definition subst_method_branch σ k nfixed nfix (source : nat * branch term) :=
  let '(depth, br) := source in
  (depth, map_branch (subst σ (depth + nfix + nfixed + k)) id br).

Definition subst_encoding_source σ k nfixed nfix (source : encoding_source) : encoding_source :=
  {| source_motive := subst σ (nfixed + k) source.(source_motive);
     source_branches := map (subst_method_branch σ k nfixed nfix) source.(source_branches) |}.

Definition source_entry_arities (source : def sort term) : Prop :=
  forall ci p branches lifts,
    decompose_entry (S source.(rarg)) source.(dbody) =
      Some (tCase ci p (tRel 0) branches, lifts) ->
    entry_lifts_arities lifts.

Local Lemma prepare_source_subst σ k nfixed nfix idecl source encoded :
  nfixed <= S source.(rarg) ->
  source_entry_arities source ->
  (let* (ctx, result, s) := read_source_type source in
   prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s) =
    Some encoded ->
  (let* (ctx, result, s) := read_source_type
     (map_def (subst σ k) (subst σ (nfix + k)) source) in
   prepare_source nfixed idecl (map_def (subst σ k) (subst σ (nfix + k)) source)
     (firstn (S source.(rarg) - nfixed) ctx) result s) =
    Some (subst_encoding_source σ k nfixed nfix encoded).
Proof.
  intros bound typed_lifts. unfold read_source_type, prepare_source.
  cbn [map_def map_def_su dtype dsort dbody rarg].
  destruct (strip_prods_s _ source.(dtype) source.(dsort)) as [[[ctx result] s]|] eqn:strip;
    cbn [obind]; [|discriminate].
  rw (strip_prods_s_subst σ k _ _ _ _ _ _ strip).
  cbn [obind].
  have ctx_size := strip_prods_s_length _ _ _ _ _ _ strip.
  rw firstn_subst_context ctx_size.
  replace (S source.(rarg) - (S source.(rarg) - nfixed) + k)
    with (nfixed + k) by lia.
  destruct (decompose_entry (S source.(rarg)) source.(dbody))
    as [[core lifts]|] eqn:entry; cbn [obind]; [|discriminate].
  destruct core; try discriminate.
  destruct core; try discriminate.
  destruct n; try discriminate.
  intros [= <-].
  rw (decompose_entry_case_subst σ (nfix + k) _ _ _ _ _ _ entry ltac:(lia)).
  cbn [obind subst].
  have keep_scrutinee : (S source.(rarg) + (nfix + k) <=? 0) = false by apply Nat.leb_gt; lia.
  rw keep_scrutinee.
  unfold subst_encoding_source, make_motive. cbn [source_motive source_branches].
  rw subst_it_mkLambda_or_LetIn length_firstn ctx_size.
  replace (min (S source.(rarg) - nfixed) (S source.(rarg)) + (nfixed + k))
    with (S source.(rarg) + k) by lia.
  f_equal. f_equal.
  rw firstn_map.
  specialize (typed_lifts _ _ _ _ entry).
  generalize (firstn #|ind_ctors idecl| brs) as branches.
  intros branches. induction branches as [|[ctx0 body] branches ih];
    cbn [map map_branches_k map_branch_k map_branch bcontext bbody]; [reflexivity|].
  rw ih. f_equal.
  unfold map_branch, map_branch_k, subst_method_branch, id. cbn [bcontext bbody].
  replace (#|ctx0| + (S source.(rarg) - nfixed) + nfix + nfixed + k)
    with (#|ctx0| + (S source.(rarg) + (nfix + k))) by lia.
  set (cutoff := S source.(rarg) + (nfix + k)).
  pose proof (moved := apply_entry_lifts_subst σ cutoff #|ctx0| lifts body typed_lifts).
  fold cutoff. now rewrite <- moved.
Qed.

Lemma collect_sources_subst σ k defs idecls nfixed sources :
  Forall (fun (member : def sort term) => nfixed <= S member.(rarg) /\ source_entry_arities member) defs ->
  map_option_out (map2i (fun _ idecl source =>
    let* (ctx, result, s) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s)
    idecls defs) = Some sources ->
  map_option_out (map2i (fun _ idecl source =>
    let* (ctx, result, s) := read_source_type source in
    prepare_source nfixed idecl source (firstn (S source.(rarg) - nfixed) ctx) result s)
    idecls (subst_mfixpoint σ k defs)) =
      Some (map (subst_encoding_source σ k nfixed #|defs|) sources).
Proof.
  intro arities. unfold subst_mfixpoint, map2i.
  generalize #|defs| as nfix. intros nfix.
  generalize 0 as i.
  induction arities as [|d defs [arity valid] more ih] in idecls, sources |- *;
    intros i; destruct idecls as [|idecl idecls];
    cbn [map map2i_rec map_option_out]; try (now intros [= <-]).
  destruct (let* (ctx, result, s) := read_source_type d in
    prepare_source nfixed idecl d (firstn (S d.(rarg) - nfixed) ctx) result s) as [head|] eqn:prepared;
    cbn [obind]; [|discriminate].
  destruct (map_option_out (map2i_rec _ (S i) idecls defs)) as [tail|] eqn:tails;
    cbn [obind]; [|discriminate].
  intros [= <-].
  rw (prepare_source_subst σ k nfixed nfix idecl d head arity valid prepared).
  cbn [obind]. now rw (ih _ _ (S i) tails).
Qed.

End EncodingSubstitutionSources.

Section EncodingSubstitutionRecovery.
Import EncodingSourceLayout.

Local Lemma lower_uniform_subst count σ k t :
  PCUICFixPremGuard.annotation_free_vars true (fun i => count <=? i) t ->
  rename (fun i => i - count) (subst σ (count + k) t) =
  subst σ k (rename (fun i => i - count) t).
Proof.
  intro scoped.
  have raised : lift0 count (rename (fun i => i - count) t) = t.
  { rw lift0_rename (rename_compose _ _ _).
    transitivity (rename id t); [|apply rename_ren_id].
    eapply rename_ext_annotation_scope; [|exact scoped].
    unfold Basics.compose, rshiftk. intros i above. apply Nat.leb_le in above. change (count + (i - count) = i). lia. }
  replace (count + k) with (k + count) by lia.
  rw -{1}raised -(commut_lift_subst_rec _ σ count k 0 (Nat.le_0_l k)).
  apply PCUICFixPremGuardLemmas.Prefix.lower_lift.
Qed.

Lemma recover_encoding_inputs_subst σ k Σ d ds kn mib u fixed uniform s :
  (forall ind args component,
    structural_inductive_view d.(rarg) d.(dtype) = Some (ind, u, args) ->
    lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
    nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
    let nuniform := count_uniform_parameters ind.(inductive_mind) mib in
    let nvarying := mib.(ind_npars) - nuniform + context_assumptions component.(ind_indices) in
    nvarying <= d.(rarg) /\
    forallb (PCUICFixPremGuard.annotation_free_vars true (fun i => nvarying <=? i))
      (firstn nuniform args)) ->
  recover_encoding_inputs Σ (d :: ds) = Some (kn, mib, u, fixed, uniform, s) ->
  recover_encoding_inputs Σ (subst_mfixpoint σ k (d :: ds)) =
    Some (kn, mib, u, subst_context σ k fixed, map (subst σ (#|fixed| + k)) uniform, s).
Proof.
  intro scoped. unfold recover_encoding_inputs, subst_mfixpoint.
  cbn [map map_def map_def_su nth_error rarg dtype dsort obind].
  destruct (strip_prods d.(rarg) d.(dtype)) as [[ctx ty]|] eqn:strip;
    cbn [obind]; [|discriminate].
  rw (strip_prods_subst σ k _ _ _ _ strip).
  cbn [obind].
  have ctx_size := PCUICFixPremGuardLemmas.Prefix.strip_prods_inst _ _ _ _ ids strip.
  destruct ctx_size as [_ ctx_size].
  destruct (strip_up ty) eqn:product; try discriminate.
  have head_subst : strip_up (subst σ (#|ctx| + k) ty) =
                    subst σ (#|ctx| + k) (strip_up ty).
  { apply strip_up_subst_success. intros i. rw product. discriminate. }
  rw head_subst product. cbn [subst].
  destruct (PCUICFixPremGuard.view_appplied_tInd (strip_lifts t1))
    as [[[ind instance] args]|] eqn:view; cbn [obind]; [|discriminate].
  destruct (lookup_env Σ ind.(inductive_mind)) as [[|mib_found]|] eqn:lookup; try discriminate.
  destruct (nth_error mib_found.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:component_at;
    cbn [obind]; [|discriminate].
  set nuniform := count_uniform_parameters _ _.
  set nvarying := mib_found.(ind_npars) - nuniform + context_assumptions component.(ind_indices).
  destruct (strip_prods (d.(rarg) - nvarying) d.(dtype)) as [[params residual]|] eqn:fixed_view;
    cbn [obind]; [|discriminate].
  intros [= <- <- <- <- <- <-].
  have structural : structural_inductive_view d.(rarg) d.(dtype) = Some (ind, instance, args).
  { unfold structural_inductive_view. rw strip. cbn [obind]. now rw product view. }
  specialize (scoped _ _ _ structural lookup component_at). cbn zeta in scoped.
  change (nvarying <= d.(rarg) /\
    forallb (PCUICFixPremGuard.annotation_free_vars true (fun i => nvarying <=? i))
      (firstn nuniform args)) in scoped.
  have viewed := PCUICFixPremGuardLemmas.UniformScopes.uniform_inductive_view_inst t1
    (up (#|ctx| + k) (subst_fn σ)) ind instance args view.
  rw -!subst_inst_aux in viewed.
  rw viewed lookup component_at (strip_prods_subst σ k _ _ _ _ fixed_view).
  cbn [obind].
  have param_size := PCUICFixPremGuardLemmas.Prefix.strip_prods_inst _ _ _ _ ids fixed_view.
  destruct param_size as [_ param_size].
  rw firstn_map !map_map.
  f_equal. f_equal. f_equal.
  apply map_ext_in. intros arg member.
  destruct scoped as [fits args_scope].
  have arg_scope := proj1 (forallb_forall _ _) args_scope arg member.
  replace (#|ctx| + k) with (nvarying + (#|params| + k)) by lia.
  rw -subst_inst_aux. exact (lower_uniform_subst _ _ _ _ arg_scope).
Qed.

End EncodingSubstitutionRecovery.

Section EncodingSubstitutionEntryTyping.
Import EncodingSourceLayout.
Import PCUICFixPremGuard.

Local Lemma strip_prods_arity_concl count arity ctx residual s :
  arity_concl arity = Some s ->
  strip_prods count arity = Some (ctx, residual) ->
  arity_concl residual = Some s.
Proof.
  induction count in arity, ctx, residual |- *.
  - cbn [strip_prods]. now intros ? [= _ <-].
  - destruct arity; cbn [arity_concl]; try discriminate.
    cbn [strip_prods strip_up].
      destruct (strip_prods count arity2) as [[tail result]|] eqn:read; cbn [obind]; [|discriminate].
      intros concl [= _ <-]. exact (IHcount _ _ _ concl read).
Qed.

Context {pc : PositivityCriterion} {pc_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {gcc : @GuardCheckerCorrect cf gc}
    {Σ : global_env_ext} (wfΣ : wf Σ).

Local Lemma typed_entry_lifts_arities count Γ t T core lifts :
  typing Σ Γ t T ->
  decompose_entry count t = Some (core, lifts) ->
  entry_lifts_arities lifts.
Proof.
  induction t in count, Γ, T, core, lifts |- *; intros typed read;
    cbn [decompose_entry] in read.
  all: try solve [destruct count; [injection read as <- <-; constructor|discriminate]].
  - destruct count; [|discriminate].
    destruct (decompose_entry 0 t) as [[entry pending]|] eqn:next;
      cbn [obind] in read; [|discriminate].
    injection read as <- <-.
    destruct (inversion_tUp typed) as [inner _].
    constructor; [now exists s|exact (IHt _ _ _ _ _ inner next)].
  - destruct count as [|count].
    + injection read as <- <-. constructor.
    + destruct (inversion_tLambda (wfΣ := wfΣ) typed) as [_ [_ inner]].
      eapply IHt3; eassumption.
  - destruct (strip_prods count t1) as [[ctx residual]|] eqn:arity_read;
      cbn [obind] in read; [|discriminate].
    destruct (decompose_entry count t2) as [[entry pending]|] eqn:next;
      cbn [obind] in read; [|discriminate].
    injection read as <- <-.
    destruct (inversion_tUpA typed) as (na & sA & sB & A & B & s & sT & sU &
      eq & inner & _ & concl & _).
    constructor.
    + exists s. refine (strip_prods_arity_concl _ _ _ _ _ _ arity_read). now rw eq.
    + exact (IHt2 _ _ _ _ _ inner next).
Qed.

Local Lemma translate_entry_arity_concl Σ' T T' s :
  arity_concl T = Some s ->
  translate_fixpoints encode_fix Σ' T = Some T' ->
  arity_concl T' = Some s.
Proof.
  induction T in T', s |- *; cbn [arity_concl] in *; try discriminate.
  - intros e h. injection h as <-. exact e.
  - intros e h. cbn [translate_fixpoints] in h.
    destruct (translate_fixpoints encode_fix Σ' T1),
      (translate_fixpoints encode_fix Σ' T2) eqn:eb; try discriminate.
    injection h as <-. cbn [arity_concl]. eapply IHT2; [exact e|reflexivity].
Qed.

Local Lemma translate_entry_lifts_arities Σ' lifts lifts' :
  entry_lifts_arities lifts ->
  translate_list (fun '(arity, target) =>
      option_map (fun arity' => (arity', target)) (translate_fixpoints encode_fix Σ' arity)) lifts =
    Some lifts' ->
  entry_lifts_arities lifts'.
Proof.
  intros arities. induction arities as [|[arity target] lifts [s concl] ok ih] in lifts' |- *;
    cbn [translate_list map map_option_out option_map obind].
  - intros [= <-]. constructor.
  - destruct (translate_fixpoints encode_fix Σ' arity) as [arity'|] eqn:translated;
      cbn [obind]; [|discriminate].
    destruct (map_option_out _) eqn:tail; cbn [obind]; [|discriminate].
    intros [= <-]. constructor.
    + now exists s; eapply translate_entry_arity_concl.
    + now apply ih.
Qed.

Lemma guarded_translated_entry_arities Σ' Γ defs defs' kn mib u prefix :
  recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
  check_annotated_block Σ.1 defs ->
  @typed_fixpoint_block cf gc Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  Forall source_entry_arities defs'.
Proof.
  intros recovered guarded typed translated.
  have ndefs : #|defs| = #|mib.(ind_bodies)|.
  { unfold check_annotated_block in guarded.
    have recovery :
      recover_fixpoint_block Σ.1 (map (map_def annotation_skeleton id) defs) =
      recover_fixpoint_block Σ.1 (map skeleton_def defs) by destruct defs as [|[] defs].
    rw recovery recovered in guarded. move/andP: guarded => [_ checked].
    pose proof (len := forallb2_length _ _ _ checked). now rw mapi_length in len. }
  apply Forall_forall. intros d' member.
  destruct (In_nth_error _ _ member) as [i d'_at].
  unfold translate_mfixpoint in translated. apply translate_list_as_All2 in translated.
  destruct (All2_nth_error_Some_r i d' translated d'_at) as [d [d_at d_tr]].
  destruct (translate_def_layout _ _ _ d_tr) as [rarg_eq body_tr].
  have component_at : exists component, nth_error mib.(ind_bodies) i = Some component.
  { destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:component_at; [eauto|].
    apply nth_error_None in component_at. apply nth_error_Some_length in d_at. lia. }
  destruct component_at as [component component_at].
  destruct (guarded_prefix_member_case _ _ _ _ _ _ _ _ _ recovered guarded d_at component_at)
    as (sk_ci & sk_pred & sk_c & sk_branches & source_ind & skeleton).
  intros ci p branches lifts entry.
  rw -rarg_eq in entry.
  destruct (translate_decompose_entry_case_inv _ _ _ _ _ _ _ _ _ _ _ _ _
    skeleton body_tr entry) as (source_p & source_c & source_brs & source_lifts & _ &
      source_entry & _ & _ & _ & lifts_tr).
  have typed_bodies := @typed_fixpoint_block_bodies _ _ _ _ _ typed.
  destruct (nth_error_all d_at (All_def_body_of_c typed_bodies)) as [original_body _].
  unfold on_def_body in original_body. cbn in original_body.
  eapply translate_entry_lifts_arities; [|exact lifts_tr].
  exact (typed_entry_lifts_arities _ _ _ _ _ _ original_body source_entry).
Qed.

End EncodingSubstitutionEntryTyping.
Section RecursiveCallSubstitution.

Import EliminatorClosure RecursiveCallScope.

(** A generated IH's telescope ends in a motive application. Substituting
    for the motive leaves that final application syntactically intact. *)
Fixpoint hypothesis_application_shape (ty : term) : Prop :=
  match ty with
  | tUp _ _ A => hypothesis_application_shape A
  | tProd _ _ _ _ B | tLetIn _ _ _ _ B _ => hypothesis_application_shape B
  | _ => isApp ty = true
  end.

Lemma hypothesis_application_shape_telescope ctx result s :
  hypothesis_application_shape result ->
  hypothesis_application_shape (it_mkProd_or_LetIn ctx s result).
Proof.
  induction ctx as [|[na [value|] A sort] ctx ih] in result, s |- *; [exact (fun x => x)| |].
  all: intro shape; match goal with |- context [it_mkProd_or_LetIn (?d :: ?tail)] => change (d :: tail) with ([d] ++ tail) end;
    rw it_mkProd_or_LetIn_app; apply ih; exact shape.
Qed.

Lemma hypothesis_application_shape_generated ty :
  induction_hypothesis_shape ty -> hypothesis_application_shape ty.
Proof.
  intros generated.
  destruct (induction_hypothesis_telescope _ generated) as [ctx [result [s [app ->]]]].
  apply hypothesis_application_shape_telescope.
  now destruct result.
Qed.

Lemma hypothesis_application_shape_subst values k ty :
  hypothesis_application_shape ty ->
  hypothesis_application_shape (subst values k ty).
Proof. induction ty in k |- *; cbn [hypothesis_application_shape subst isApp]; auto; discriminate. Qed.

Lemma hypothesis_application_shape_lift n k ty :
  hypothesis_application_shape ty ->
  hypothesis_application_shape (lift n k ty).
Proof. induction ty in k |- *; cbn [hypothesis_application_shape lift isApp]; auto; discriminate. Qed.

Local Lemma apply_hypothesis_arguments_subst ty fn values args terms k :
  hypothesis_application_shape ty ->
  apply_hypothesis_arguments (subst terms (#|values| + k) ty)
    (subst terms k fn) (map (subst terms k) values) (map (map_annot_k (subst terms) k) args) =
  subst terms k (apply_hypothesis_arguments ty fn values args).
Proof.
  induction ty in fn, values, args |- *;
    cbn [hypothesis_application_shape isApp] in *; try discriminate.
  - exact (IHty _ _ _).
  - destruct args as [|a args]; [reflexivity|].
    intro shape.
    cbn [subst apply_hypothesis_arguments map map_annot_k aa_arg].
    rw -(distr_subst_rec ty1 values terms k 0) -(distr_subst_rec ty2 values terms k 1).
    exact (IHty2
      (tApp na sA sB (subst values 0 ty1) (subst values 1 ty2) fn a.(aa_arg))
      (a.(aa_arg) :: values) args shape).
  - intro shape. cbn [subst apply_hypothesis_arguments].
    rw -(distr_subst_rec ty1 values terms k 0).
    exact (IHty3 fn (subst values 0 ty1 :: values) args shape).
  - intros _. cbn [subst apply_hypothesis_arguments]. now rw subst_mkApps.
Qed.

Local Lemma decompose_app_rec_subst_local values k t spine index args :
  index < k ->
  decompose_app_rec t spine = (tRel index, args) ->
  decompose_app_rec (subst values k t) (map (map_annot_k (subst values) k) spine) =
    (tRel index, map (map_annot_k (subst values) k) args).
Proof.
  induction t in spine |- *; cbn [decompose_app_rec]; try discriminate.
  - intros before [= -> <-]. now rw subst_rel_lt.
  - exact (IHt3 (mk_app_annot na sA sB t1 t2 t4 :: spine)).
Qed.

Definition field_application_shape (ctx : context) (position : nat) : Prop :=
  0 < position /\
  exists ih, nth_error ctx (position - 1) = Some ih /\
    hypothesis_application_shape ih.(decl_type).

Lemma field_application_shape_generated ctx position :
  field_hypothesis_at ctx position ->
  field_application_shape ctx position.
Proof.
  intros [positive [ih [at_ih shape]]].
  split; [exact positive|]. exists ih. split; [exact at_ih|].
  now apply hypothesis_application_shape_generated.
Qed.

Lemma field_application_shape_subst values k ctx position :
  field_application_shape ctx position ->
  field_application_shape (subst_context values k ctx) position.
Proof.
  intros [positive [ih [at_ih shape]]].
  split; [exact positive|].
  rw nth_error_subst_context at_ih.
  cbn [option_map].
  eexists. split; [reflexivity|].
  apply hypothesis_application_shape_subst. exact shape.
Qed.

Lemma field_application_shape_lift n k ctx position :
  field_application_shape ctx position ->
  field_application_shape (lift_context n k ctx) position.
Proof.
  intros [positive [ih [at_ih shape]]].
  split; [exact positive|].
  rw nth_error_lift_context at_ih.
  cbn [option_map].
  eexists. split; [reflexivity|].
  apply hypothesis_application_shape_lift. exact shape.
Qed.

Local Lemma apply_hypothesis_subst terms k rarg ctx depth spine position recursive args :
  let cutoff := depth + #|ctx| + k in
  nth_error spine rarg = Some recursive ->
  decompose_app recursive.(aa_arg) = (tRel (depth + position), args) ->
  position < #|ctx| ->
  field_application_shape ctx position ->
  apply_hypothesis rarg (subst_context terms k ctx) depth
    (map (map_annot_k (subst terms) cutoff) spine) =
  option_map (subst terms cutoff) (apply_hypothesis rarg ctx depth spine).
Proof.
  cbn zeta.
  set (cutoff := depth + #|ctx| + k).
  intros at_arg head below [positive [decl [at_decl shape]]].
  unfold apply_hypothesis.
  rw nth_error_map at_arg. cbn [bind option_map map_annot_k aa_arg].
  unfold decompose_app in *.
  change (@nil app_annot) with (map (map_annot_k (subst terms) cutoff) []) at 1.
  rw (decompose_app_rec_subst_local terms cutoff _ [] (depth + position) args ltac:(unfold cutoff; lia) head)
    head nth_error_subst_context.
  replace (depth + position - depth - 1) with (position - 1) by lia.
  rw at_decl. cbn [option_map bind map_decl decl_type].
  rw subst_mkApps map_skipn.
  f_equal. f_equal.
  set (local := depth + S (position - 1)).
  have cut : (#|ctx| - S (position - 1) + k) + local = cutoff by (unfold local, cutoff; lia).
  have variable : subst terms cutoff (tRel (depth + position - 1)) = tRel (depth + position - 1)
    by (apply subst_rel_lt; unfold cutoff; lia).
  rw (commut_lift_subst_rec _ terms local _ 0 ltac:(lia)).
  rw cut.
  replace (tRel (depth + position - 1)) with (subst terms cutoff (tRel (depth + position - 1))) at 1
    by exact variable.
  apply (apply_hypothesis_arguments_subst _ _ [] args).
  apply hypothesis_application_shape_lift.
  exact shape.
Qed.

Local Lemma renamed_keys_absent_under rargs f binders :
  (forall i, lookup_recarg (f i) rargs = None) ->
  forall i, lookup_recarg (shiftn binders f i) (lift_rargs binders rargs) = None.
Proof.
  intros outside i. rw lookup_recarg_lift_under.
  unfold shiftn, under_call_binders.
  destruct (Nat.ltb_spec i binders) as [below|after].
  - now rw (proj2 (Nat.ltb_lt _ _) below).
  - rw (proj2 (Nat.ltb_ge (binders + f (i - binders)) binders) ltac:(lia)).
    now replace (binders + f (i - binders) - binders) with (f (i - binders)) by lia.
Qed.

(** Renaming into a context outside the recursive keys makes replacement
    act as the identity, even when an application spine is already present. *)
Local Lemma replace_rename_without_keys ctx depth rargs t spine f :
  (forall i, lookup_recarg (f i) rargs = None) ->
  substitute_reccall rargs ctx depth (rename f t) spine = mkApps (rename f t) spine.
Proof.
  induction t in depth, rargs, spine, f |- * using term_forall_list_ind;
    intros outside.
  { cbn [rename substitute_reccall]. now rw outside. }
  all: cbn [rename substitute_reccall]; try reflexivity.
  all: try solve [now rw (IHt _ _ [] _ outside)].
  all: try solve [do 2 f_equal; fold @List.map; rw map_map; eapply All_map_eq; [exact X|];
    intros node ih; exact (ih _ _ [] _ outside)].
  { rw (IHt1 _ _ [] _ outside).
    now rw (IHt2 _ _ [] _ (renamed_keys_absent_under _ _ _ outside)). }
  { rw (IHt1 _ _ [] _ outside).
    now rw (IHt2 _ _ [] _ (renamed_keys_absent_under _ _ _ outside)) (IHt3 _ _ [] _ (renamed_keys_absent_under _ _ _ outside)). }
  { rw (IHt1 _ _ [] _ outside) (IHt2 _ _ [] _ outside).
    now rw (IHt3 _ _ [] _ (renamed_keys_absent_under _ _ _ outside)) (IHt4 _ _ [] _ (renamed_keys_absent_under _ _ _ outside)). }
  { rw (IHt3 _ _ _ _ outside).
    rw (IHt1 _ _ [] _ outside) (IHt4 _ _ [] _ outside).
    now rw (IHt2 _ _ [] _ (renamed_keys_absent_under _ _ _ outside)). }
  { destruct X as [params [indices [_ ret]]].
    unfold map_predicate_shift, map_predicate_k, map_branch_shift, map_branches_k.
    cbn [pparams pindices pcontext psort puinst preturn id].
    rw (IHt _ _ [] _ outside) (ret _ _ [] _ (renamed_keys_absent_under _ _ _ outside)).
    do 2 f_equal.
    - f_equal.
      + change (map (fun t => substitute_reccall rargs ctx depth t []) (map (rename f) (pparams p))
          = map (rename f) (pparams p)).
        rw map_map. eapply All_map_eq; [exact params|].
        intros node ih. exact (ih _ _ [] _ outside).
      + change (map (fun t => substitute_reccall rargs ctx depth t []) (map (rename f) (pindices p))
          = map (rename f) (pindices p)).
        rw map_map. eapply All_map_eq; [exact indices|].
        intros node ih. exact (ih _ _ [] _ outside).
    - change (map (fun br =>
        {| bcontext := bcontext br; bbody := substitute_reccall
            (lift_rargs #|bcontext br| rargs) ctx (#|bcontext br| + depth)
            (bbody br) [] |}) (map (map_branch_shift rename shiftn f) l) =
        map (map_branch_shift rename shiftn f) l).
      rw map_map. eapply All_map_eq; [exact X0|].
      intros [brctx body] [_ ih]. unfold map_branch_k.
      cbn [bcontext bbody id].
      now rw (ih _ _ [] _ (renamed_keys_absent_under _ _ _ outside)). }
  { rw (IHt _ _ [] _ outside).
    do 2 f_equal. fold @List.map; rw map_map.
    eapply All_map_eq; [exact X|].
    intros node ih. exact (ih _ _ [] _ outside). }
  1-2: rw !length_map; do 2 f_equal; fold @List.map; rw map_map;
    eapply All_map_eq; [exact X|];
    intros d [ty body]; unfold map_def, map_def_su; cbn [dtype dbody dname dsort rarg];
    now rw (ty _ _ [] _ outside) (body _ _ [] _ (renamed_keys_absent_under _ _ _ outside)).
  { do 2 f_equal.
    destruct p as [? []]; try reflexivity.
    destruct a; cbn in X |- *.
    unfold PCUICPrimitive.map_array_model. cbn.
    destruct X as [ty [default values]].
    rw (ty _ _ [] _ outside) (default _ _ [] _ outside).
    do 3 f_equal. fold @List.map; rw map_map.
    eapply All_map_eq; [exact values|].
    intros node ih. exact (ih _ _ [] _ outside). }
  { now rw (IHt1 _ _ [] _ outside) (IHt2 _ _ [] _ outside). }
Qed.

Local Lemma lookup_recarg_above rargs cutoff index :
  Forall (fun entry => entry.1 < cutoff) rargs ->
  cutoff <= index ->
  lookup_recarg index rargs = None.
Proof.
  intros bounds above. apply lookup_recarg_absent.
  intros key arg member equal.
  have valid := proj1 (Forall_forall _ _) bounds (key, arg) member.
  cbn in valid.
  lia.
Qed.

Local Lemma replace_lifted_without_keys ctx depth rargs t spine cutoff :
  Forall (fun entry => entry.1 < cutoff) rargs ->
  substitute_reccall rargs ctx depth (lift0 cutoff t) spine = mkApps (lift0 cutoff t) spine.
Proof.
  intros bounds. rw lift0_rename.
  apply replace_rename_without_keys.
  intro i. apply (lookup_recarg_above rargs cutoff); [exact bounds|].
  unfold rshiftk. lia.
Qed.

Local Lemma usable_field_under here ctx (field : nat -> bool) rargs extra :
  (forall i, field i ->
     here <= i < here + #|ctx| /\ field_application_shape ctx (i - here) /\
       lookup_recarg i rargs = None) ->
  forall i, under_call_binders extra false field i ->
    extra + here <= i < extra + here + #|ctx| /\
    field_application_shape ctx (i - (extra + here)) /\
    lookup_recarg i (lift_rargs extra rargs) = None.
Proof.
  intros usable i. rw lookup_recarg_lift_under.
  unfold under_call_binders.
  destruct (Nat.ltb_spec i extra) as [below|above]; [discriminate|].
  intros selected.
  destruct (usable _ selected) as [bounds [shape absent]].
  split; [lia|]. split; [|exact absent].
  now replace (i - (extra + here)) with (i - extra - here) by lia.
Qed.

(** Replace recursive calls using the generated IHs before or after an
    ambient substitution. The recursive keys and field heads are local. *)
Lemma substitute_reccall_subst terms k ctx depth rargs (field : nat -> bool) t spine source_args :
  let cutoff := depth + #|ctx| + k in
  Forall (fun entry => entry.1 < cutoff) rargs ->
  (forall i, field i ->
     depth <= i < depth + #|ctx| /\ field_application_shape ctx (i - depth) /\
       lookup_recarg i rargs = None) ->
  map aa_arg spine =
    map (fun t => substitute_reccall rargs ctx depth t []) source_args ->
  recursive_calls_use_fields (fun i => lookup_recarg i rargs) field t source_args ->
  substitute_reccall rargs (subst_context terms k ctx) depth
    (subst terms cutoff t) (map (map_annot_k (subst terms) cutoff) spine) =
  subst terms cutoff (substitute_reccall rargs ctx depth t spine).
Proof.
  cbn zeta.
  induction t in rargs, depth, field, spine, source_args |- * using term_forall_list_ind;
    intros bounds usable aligned cert.
  { cbn [recursive_calls_use_fields] in cert.
    cbn [substitute_reccall].
    destruct (Nat.lt_ge_cases n (depth + #|ctx| + k)) as [local|ambient].
    - rw (subst_rel_lt terms n _ local). cbn [substitute_reccall].
      destruct (lookup_recarg n rargs) as [rarg|] eqn:head; cbn [bind].
      + destruct cert as [arg [i [at_arg [field_head selected]]]].
        destruct (usable _ selected) as [field_range [ih_type field_not_recursive]].
        destruct (raw_field_head_replace rargs ctx depth (depth + #|ctx|) arg i
          (recursive_field_head_to_raw (depth + #|ctx|) _ i field_head ltac:(lia)) field_not_recursive)
          as [args rebuilt].
        have eq := f_equal (fun xs => nth_error xs rarg) aligned.
        cbn beta in eq. rw !nth_error_map at_arg in eq.
        destruct (nth_error spine rarg) as [annotation|] eqn:at_annot;
          cbn [option_map] in eq; [|discriminate].
        injection eq as eq. rw -eq in rebuilt.
        have shifted_i : depth + (i - depth) = i by lia.
        rw -shifted_i in rebuilt.
        rw (apply_hypothesis_subst terms k rarg ctx depth spine (i - depth) annotation args
          at_annot rebuilt ltac:(lia) ih_type).
        destruct (apply_hypothesis rarg ctx depth spine); [reflexivity|].
        now rw subst_mkApps subst_rel_lt.
      + now rw subst_mkApps subst_rel_lt.
    - rw (lookup_recarg_above _ _ _ bounds ambient).
      cbn [bind].
      rw subst_mkApps.
      destruct (nth_error terms (n - (depth + #|ctx| + k))) as [value|] eqn:at_value.
      + rw (subst_rel_eq terms (depth + #|ctx| + k) (n - (depth + #|ctx| + k)) value n at_value ltac:(lia)).
        now apply replace_lifted_without_keys.
      + have past : #|terms| + (depth + #|ctx| + k) <= n.
        { apply nth_error_None in at_value. lia. }
        rw (subst_rel_gt terms n (depth + #|ctx| + k) ltac:(lia)).
        cbn [substitute_reccall].
        now rw (lookup_recarg_above rargs (depth + #|ctx| + k) (n - #|terms|) bounds ltac:(lia)). }
  all: cbn [subst substitute_reccall recursive_calls_use_fields] in cert |- *.
  all: try rw subst_mkApps.
  all: cbn [subst].
  all: try reflexivity.
  all: try solve [now rw -(IHt _ _ _ [] [] bounds usable eq_refl cert)].
  all: try solve [
    do 2 f_equal; rw !map_map;
    eapply All_map_eq; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros node [ih cert_node]; exact (ih _ _ _ [] [] bounds usable eq_refl cert_node) ].
  Local Ltac subst_call_under depth bounds usable ih child :=
    let next := fresh "next" in
    let extended := fresh "extended" in
    let n := match type of child with
      | recursive_calls_use_fields (under_call_binders ?n None _) _ _ _ => n
      end in
    have next : _ := lift_rargs_bounded_under _ depth n _ _ bounds;
    have extended : _ := usable_field_under depth _ _ _ n usable;
    let rewritten := fresh "rewritten" in
    have rewritten := recursive_calls_map_ext _ _ _ _ _ _
      (fun i => eq_sym (lookup_recarg_lift_under _ n i)) (fun _ => eq_refl) child;
    let law := fresh "law" in
    let context_tel := lazymatch type of bounds with Forall (fun entry => entry.1 < _ + #|?tel| + _) _ => tel end in
    let cutoff := lazymatch type of bounds with Forall (fun entry => entry.1 < _ + #|_| + ?cutoff) _ => cutoff end in
    have law := ih _ _ _ [] [] next extended eq_refl rewritten;
    replace ((n + depth) + #|context_tel| + cutoff) with (n + (depth + #|context_tel| + cutoff)) in law by lia;
    rw -law.
  { destruct cert as [domain codomain].
    rw -(IHt1 _ _ _ [] [] bounds usable eq_refl domain).
    subst_call_under depth bounds usable IHt2 codomain.
    reflexivity. }
  { destruct cert as [domain [codomain body]].
    rw -(IHt1 _ _ _ [] [] bounds usable eq_refl domain).
    subst_call_under depth bounds usable IHt2 codomain.
    subst_call_under depth bounds usable IHt3 body.
    reflexivity. }
  { destruct cert as [value [domain [body codomain]]].
    rw -(IHt1 _ _ _ [] [] bounds usable eq_refl value)
      -(IHt2 _ _ _ [] [] bounds usable eq_refl domain).
    subst_call_under depth bounds usable IHt3 body.
    subst_call_under depth bounds usable IHt4 codomain.
    reflexivity. }
  { destruct cert as [domain [codomain [arg fn]]].
    assert (aligned' : map aa_arg
      (mk_app_annot n sA sB (substitute_reccall rargs ctx depth t1 [])
        (substitute_reccall (lift_rargs 1 rargs) ctx (1 + depth) t2 [])
        (substitute_reccall rargs ctx depth t4 []) :: spine) =
      map (fun t => substitute_reccall rargs ctx depth t []) (t4 :: source_args)).
    { cbn [map aa_arg]. now rw aligned. }
    rw -(IHt3 _ _ _ _ _ bounds usable aligned' fn).
    unfold PCUICAst.map_annot_k, PCUICAst.PCUICTerm.map_annot_k.
    cbn [map aa_dom aa_cod aa_arg aa_name aa_sdom aa_scod].
    rw -(IHt1 _ _ _ [] [] bounds usable eq_refl domain)
      -(IHt4 _ _ _ [] [] bounds usable eq_refl arg).
    subst_call_under depth bounds usable IHt2 codomain.
    reflexivity. }
  { destruct X as [params [indices [_ ret]]].
    destruct cert as [hpars [hidx [hret [hdiscr hbranches]]]].
    unfold map_predicate_k.
    cbn [pparams pindices pcontext psort puinst preturn id].
    rw -(IHt _ _ _ [] [] bounds usable eq_refl hdiscr).
    subst_call_under depth bounds usable ret hret.
    do 2 f_equal.
    - f_equal.
      + rw !map_map.
        eapply All_map_eq; [eapply All_prod; [exact params|exact (list_scope_All _ _ hpars)]|].
        intros node [ih cert_node]. exact (ih _ _ _ [] [] bounds usable eq_refl cert_node).
      + rw !map_map.
        eapply All_map_eq; [eapply All_prod; [exact indices|exact (list_scope_All _ _ hidx)]|].
        intros node [ih cert_node]. exact (ih _ _ _ [] [] bounds usable eq_refl cert_node).
    - rw !map_map.
      eapply All_map_eq; [eapply All_prod; [exact X0|exact (list_scope_All _ _ hbranches)]|].
      intros [brctx body] [[_ ih] hbody].
      unfold map_branch_k. cbn [bcontext bbody id] in *.
      subst_call_under depth bounds usable ih hbody.
      reflexivity. }
  { destruct cert as [params discr].
    rw -(IHt _ _ _ [] [] bounds usable eq_refl discr).
    do 2 f_equal. rw !map_map.
    eapply All_map_eq; [eapply All_prod; [exact X|exact (list_scope_All _ _ params)]|].
    intros node [ih cert_node]. exact (ih _ _ _ [] [] bounds usable eq_refl cert_node). }
  1-2: rw !length_map; do 2 f_equal; rw !map_map;
    eapply All_map_eq; [eapply All_prod; [exact X|exact (list_scope_All _ _ cert)]|];
    intros [name ty sort body structural_argument] [[ihty ihbody] [hty hbody]];
    unfold map_def, map_def_su; cbn [dtype dbody dname dsort rarg];
    rw -(ihty _ _ _ [] [] bounds usable eq_refl hty);
    subst_call_under depth bounds usable ihbody hbody;
    reflexivity.
  { do 2 f_equal.
    destruct p as [? []]; try reflexivity.
    destruct a; cbn in X, cert |- *.
    unfold PCUICPrimitive.map_array_model. cbn.
    destruct X as [ty [default values]].
    destruct cert as [hty [hdefault hvalues]].
    rw (ty _ _ _ [] [] bounds usable eq_refl hty) (default _ _ _ [] [] bounds usable eq_refl hdefault).
    do 3 f_equal. rw !map_map.
    eapply All_map_eq; [eapply All_prod; [exact values|exact (list_scope_All _ _ hvalues)]|].
    intros node [ih cert_node]. exact (ih _ _ _ [] [] bounds usable eq_refl cert_node). }
  { destruct cert as [arity fn].
    now rw -(IHt1 _ _ _ [] [] bounds usable eq_refl arity)
      -(IHt2 _ _ _ [] [] bounds usable eq_refl fn). }
Qed.

End RecursiveCallSubstitution.
Section SubstitutionAssembly.
Local Lemma subst_method_up_lt n s i : i < n -> up n s i = tRel i.
Proof. intro h; unfold up; now rw (proj2 (Nat.leb_gt _ _) h). Qed.
Local Lemma subst_method_up_ge n s i : n <= i -> up n s i = rename (Nat.add n) (s (i - n)).
Proof. intro h; unfold up; now rw (proj2 (Nat.leb_le _ _) h). Qed.

Local Lemma subst_specialized_schema values σ k depth term :
  closedn (depth + #|values|) term ->
  subst (map (subst σ k) values) depth term =
  subst σ (depth + k) (subst values depth term).
Proof.
  intros scoped. rw distr_subst_rec.
  have closed : closedn (depth + #|values| + k) term.
  { eapply closed_upwards; [exact scoped|lia]. }
  now rw (subst_closedn σ _ term closed).
Qed.

Local Lemma subst_specialized_context values σ k ctx :
  closedn_ctx #|values| ctx ->
  subst_context (map (subst σ k) values) 0 ctx =
  subst_context σ k (subst_context values 0 ctx).
Proof.
  induction ctx as [|decl ctx ih]; [reflexivity|].
  rw closedn_ctx_cons. move/andP => [closed_ctx closed_decl].
  rw !subst_context_snoc subst_context_length (ih closed_ctx) !Nat.add_0_r.
  f_equal. destruct decl as [na [body|] ty s]; cbn [test_decl decl_body decl_type] in closed_decl.
  - move/andP: closed_decl => [closed_body closed_ty].
    unfold subst_decl, map_decl; cbn. f_equal.
    + f_equal. apply subst_specialized_schema. now rw Nat.add_comm.
    + apply subst_specialized_schema. now rw Nat.add_comm.
  - unfold subst_decl, map_decl; cbn. f_equal.
    apply subst_specialized_schema. now rw Nat.add_comm.
Qed.

Local Lemma rename_local_subst f σ depth t :
  (forall i, i < depth -> f i < depth) ->
  (forall i, depth <= i -> f i = i) ->
  rename f (subst σ depth t) = subst σ depth (rename f t).
Proof.
  intros stays fixed. rw !subst_inst_aux !rename_inst !inst_assoc.
  apply inst_ext. intro i. unfold subst_compose, ren; cbn [inst].
  destruct (Nat.lt_ge_cases i depth) as [local|ambient].
  - now rw !subst_method_up_lt; auto.
  - rw (fixed i ambient) subst_method_up_ge // -rename_inst rename_compose.
    apply rename_ext. intro j. unfold Basics.compose.
    apply fixed. lia.
Qed.

Local Lemma exchange_fixed_arguments_subst nfix nfixed depth σ k body :
  exchange_fixed_arguments nfix nfixed depth
    (subst σ (depth + nfix + nfixed + k) body) =
  subst σ (depth + nfix + nfixed + k)
    (exchange_fixed_arguments nfix nfixed depth body).
Proof.
  unfold exchange_fixed_arguments. destruct (nfixed == 0); [reflexivity|].
  apply rename_local_subst; intros i bound; unfold shiftn;
    repeat nat_compare_specs; lia.
Qed.

Local Lemma lower_subst σ k depth count t :
  PCUICFixPremGuard.annotation_free_vars true
    (fun i => (i <? depth) || (depth + count <=? i)) t ->
  rename (shiftn depth (fun i => i - count)) (subst σ (depth + count + k) t) =
  subst σ (depth + k) (rename (shiftn depth (fun i => i - count)) t).
Proof.
  intros scope. set lower := shiftn depth (fun i => i - count).
  have cancel t' : rename lower (lift count depth t') = t'.
  { transitivity (rename Datatypes.id t'); [rw lift_rename rename_compose|apply rename_ren_id].
    apply rename_ext. intro i. unfold lower, Basics.compose, shiftn, lift_renaming, id.
    repeat nat_compare_specs; lia. }
  have restore : lift count depth (rename lower t) = t.
  { transitivity (rename Datatypes.id t); [rw lift_rename rename_compose|apply rename_ren_id].
    eapply rename_ext_annotation_scope; [|exact scope].
    intros i used. move/orP: used => [/Nat.ltb_lt used|/Nat.leb_le used];
      unfold lower, Basics.compose, shiftn, lift_renaming, id;
      repeat nat_compare_specs; lia. }
  rewrite -{1}restore.
  replace (depth + count + k) with ((depth + k) + count) by lia.
  rw -(commut_lift_subst_rec (rename lower t) σ count (depth+k) depth); [lia|apply cancel].
Qed.

End SubstitutionAssembly.
(** Branch instantiation replaces constructor fields and the match binders.
    Outside that prefix it just shifts indices to the method context. *)
Local Definition branch_assignment (depth nfix : nat) (replacements : list term) i :=
  match nth_error replacements i with
  | Some value => lift nfix depth value
  | None => tRel (depth + (i - #|replacements|))
  end.

Local Lemma branch_assignment_above depth nfix replacements offset t :
  #|replacements| <= offset ->
  inst (branch_assignment depth nfix replacements) (rename (Nat.add offset) t) =
  rename (Nat.add (depth + (offset - #|replacements|))) t.
Proof.
  intro above. rw !rename_inst inst_assoc. apply inst_ext. intro i.
  unfold subst_compose, ren, branch_assignment. cbn [inst].
  have out : nth_error replacements (offset + i) = None by apply nth_error_None; lia.
  rw out.
  f_equal. lia.
Qed.

Local Lemma instantiate_branch_binders_subst σ k depth nfix replacements body :
  inst (branch_assignment depth nfix (map (subst σ (depth + k)) replacements))
    (subst σ (#|replacements| + nfix + k) body) =
  subst σ (depth + nfix + k) (inst (branch_assignment depth nfix replacements) body).
Proof.
  rw !subst_inst_aux !inst_assoc.
  apply inst_ext. intro i. unfold subst_compose.
  destruct (Nat.lt_ge_cases i (#|replacements| + nfix + k)) as [local|ambient].
  - rw subst_method_up_lt //.
    unfold branch_assignment at 1 2. cbn [inst]. rewrite nth_error_map length_map.
    destruct (nth_error replacements i) as [value|] eqn:lookup; cbn [option_map].
    + rw -subst_inst_aux (commut_lift_subst_rec value σ nfix (depth + k) depth); [lia|].
      replace (depth + k + nfix) with (depth + nfix + k) by lia. reflexivity.
    + apply nth_error_None in lookup. cbn [inst]. rw subst_method_up_lt; [lia|reflexivity].
  - rw (subst_method_up_ge _ _ _ ambient).
    rw branch_assignment_above; [rw length_map; lia|].
    unfold branch_assignment.
    have out : nth_error replacements i = None by apply nth_error_None; lia.
    rw out.
    cbn [inst]. rw subst_method_up_ge; [lia|].
    rewrite length_map.
    replace (depth + (#|replacements| + nfix + k - #|replacements|))
      with (depth + nfix + k) by lia.
    replace (depth + (i - #|replacements|) - (depth + nfix + k))
      with (i - (#|replacements| + nfix + k)) by lia.
    reflexivity.
Qed.

Section MethodSubstitution.
Import RecursiveCallScope PCUICFixPremGuard.

Local Lemma subst_lift_method_context σ k nfix (ctx : context) :
  subst_context σ (nfix + k) (lift_context nfix 0 ctx) =
  lift_context nfix 0 (subst_context σ k ctx).
Proof.
  induction ctx as [|decl ctx ih]; [reflexivity|].
  rw lift_context_snoc0 !subst_context_snoc lift_context_snoc0 lift_context_length subst_context_length ih.
  unfold snoc. f_equal.
  unfold lift_decl, subst_decl. rewrite !compose_map_decl.
  apply map_decl_ext. intro t. rw Nat.add_0_r.
  rw (commut_lift_subst_rec t σ nfix (#|ctx| + k) #|ctx|); [lia|].
  now replace (#|ctx| + k + nfix) with (#|ctx| + (nfix + k)) by lia.
Qed.

Local Lemma encoded_method_reccall_subst defs nfixed method source values σ k :
  method_field_calls defs nfixed method source ->
  0 < #|defs| ->
  let ctx := subst_context values 0 method.(method_inputs) in
  let depth := #|ctx| in
  let replacements := map tRel method.(method_field_positions) ++
    List.rev (map (subst values depth) method.(method_motive_arguments)) in
  #|replacements| = source.1 ->
  let body := inst (branch_assignment depth #|defs| replacements)
    (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody)) in
  let keys := method_recursive_arguments (map rarg defs) depth in
  let cutoff := nfixed + k in
  substitute_reccall keys (lift_context #|defs| 0 (subst_context σ cutoff ctx)) 0
    (subst σ (depth + #|defs| + cutoff) body) [] =
  subst σ (depth + #|defs| + cutoff)
    (substitute_reccall keys (lift_context #|defs| 0 ctx) 0 body []).
Proof.
  intros field_calls nonempty ctx depth replacements arity body keys cutoff.
  destruct (field_calls values) as [selected [selected_ih uses]].
  have depth_eq : depth = #|method_inputs method| by unfold depth, ctx; apply subst_context_length.
  have body_eq : body = inst (fun i => match nth_error replacements i with
      | Some value => lift #|defs| depth value
      | None => tRel (depth + (i - source.1)) end)
      (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody)).
  { unfold body, branch_assignment. now rw arity. }
  fold ctx depth replacements in uses. rw -body_eq in uses.
  have calls_use : recursive_calls_use_fields (fun i => lookup_recarg i keys) selected body [].
  { eapply recursive_calls_map_ext; [|reflexivity|exact uses].
    intro i. symmetry. apply lookup_method_recursive_arguments. }
  have good_fields i : selected i ->
    0 <= i < 0 + #|lift_context #|defs| 0 ctx| /\
    field_application_shape (lift_context #|defs| 0 ctx) (i - 0) /\
    lookup_recarg i keys = None.
  { intros tagged. destruct (selected_ih i tagged) as [range ih].
    split; [rw lift_context_length; lia|]. split.
    - rewrite Nat.sub_0_r. unfold ctx.
      apply field_application_shape_lift, field_application_shape_subst.
      now apply field_application_shape_generated.
    - unfold keys. rw lookup_method_recursive_arguments.
      now apply recursive_argument_position_none_below. }
  have bounds : Forall (fun entry => entry.1 < 0 + #|lift_context #|defs| 0 ctx| + (#|defs| + cutoff)) keys.
  { rw lift_context_length. unfold keys, method_recursive_arguments. rw length_map mapi_map.
    cbn [Nat.add]. rw Nat.add_assoc. exact (recursive_arguments_bounded _ _ _ nonempty). }
  have calls := substitute_reccall_subst σ (#|defs| + cutoff) (lift_context #|defs| 0 ctx)
    0 keys selected body [] [] bounds good_fields eq_refl calls_use.
  cbn [map Nat.add] in calls.
  now rw lift_context_length subst_lift_method_context Nat.add_assoc in calls.
Qed.

Local Lemma encode_method_subst defs nfixed s method values (source : nat * branch term) σ k :
  0 < #|defs| ->
  closedn_ctx #|values| method.(method_inputs) ->
  closedn (#|method_inputs method| + #|values|) method.(method_result) ->
  forallb (closedn (#|method_inputs method| + #|values|)) method.(method_motive_arguments) ->
  Forall (fun position => position < #|method_inputs method|) method.(method_field_positions) ->
  #|method_field_positions method| + #|method_motive_arguments method| = source.1 ->
  method_field_calls defs nfixed method source ->
  encode_method (subst_mfixpoint σ k defs) nfixed s method
    (map (subst σ (nfixed + k)) values)
    (subst_method_branch σ k nfixed #|defs| source) =
  subst σ (nfixed + k) (encode_method defs nfixed s method values source).
Proof.
  intros nonempty closed_ctx closed_result closed_args field_bounds arity field_calls.
  pose cutoff := nfixed + k.
  pose ctx := subst_context values 0 method.(method_inputs).
  pose depth := #|ctx|.
  pose replacements := map tRel method.(method_field_positions) ++
    List.rev (map (subst values depth) method.(method_motive_arguments)).
  pose rargs := method_recursive_arguments (map rarg defs) depth.
  pose body := inst (branch_assignment depth #|defs| replacements)
    (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody)).
  have depth_eq : depth = #|method_inputs method| by unfold depth, ctx; apply subst_context_length.
  have replacement_len : #|replacements| = source.1.
  { unfold replacements. now rw length_app !length_map List.length_rev length_map. }
  have args_subst : map (subst (map (subst σ cutoff) values) depth) method.(method_motive_arguments) =
    map (subst σ (depth + cutoff)) (map (subst values depth) method.(method_motive_arguments)).
  { rw map_map. apply map_ext_in. intros arg member.
    apply subst_specialized_schema. rw depth_eq.
    exact (proj1 (forallb_forall _ _) closed_args _ member). }
  have fields_stay : map (subst σ (depth + cutoff)) (map tRel method.(method_field_positions)) =
    map tRel method.(method_field_positions).
  { rw map_map. apply map_ext_in. intros position member. apply subst_rel_lt.
    have lt := proj1 (Forall_forall _ _) field_bounds position member. lia. }
  have replacement_subst :
    map tRel method.(method_field_positions) ++
      List.rev (map (subst (map (subst σ cutoff) values) depth) method.(method_motive_arguments)) =
    map (subst σ (depth + cutoff)) replacements.
  { unfold replacements. now rw args_subst map_app fields_stay map_rev. }
  have result_subst := subst_specialized_schema values σ cutoff depth method.(method_result).
  specialize (result_subst ltac:(now rw depth_eq)).
  have calls := encoded_method_reccall_subst defs nfixed method source values σ k field_calls nonempty replacement_len.
  have scope := method_replacement_avoids_block _ _ _ _ field_calls values.
  cbn zeta in calls, scope.
  fold cutoff ctx depth replacements in calls, scope.
  have body_eq : body = inst (fun i => match nth_error replacements i with
      | Some value => lift #|defs| depth value
      | None => tRel (depth + (i - source.1)) end)
      (exchange_fixed_arguments #|defs| nfixed source.1 source.2.(bbody)).
  { unfold body, branch_assignment. now rw replacement_len. }
  have rargs_eq : rargs = mapi (fun idx (d : def sort term) =>
    (depth + (#|defs| - S idx), d.(rarg))) defs.
  { unfold rargs, method_recursive_arguments. now rw length_map mapi_map. }
  rw -body_eq -rargs_eq in scope.
  change (PCUICFixPremGuard.annotation_free_vars true
    (fun i => (i <? depth) || (depth + #|defs| <=? i))
    (substitute_reccall rargs (lift_context #|defs| 0 ctx) 0 body []) = true) in scope.
  have remove := lower_subst σ cutoff depth #|defs| _ scope.
  change (substitute_reccall rargs (lift_context #|defs| 0 (subst_context σ cutoff ctx)) 0
    (subst σ (depth + #|defs| + cutoff) body) [] =
    subst σ (depth + #|defs| + cutoff)
      (substitute_reccall rargs (lift_context #|defs| 0 ctx) 0 body [])) in calls.
  destruct source as [original_depth br].
  unfold encode_method, subst_method_branch. cbn [fst snd map_branch bbody] in *.
  change (#|subst_mfixpoint σ k defs|) with (#|map (map_def (subst σ k) (subst σ (#|defs| + k))) defs|).
  rw length_map exchange_fixed_arguments_subst subst_specialized_context // subst_context_length.
  fold cutoff ctx depth.
  rw result_subst replacement_subst.
  unfold subst_mfixpoint. rw mapi_map -rargs_eq.
  replace (original_depth + #|defs| + nfixed + k) with (original_depth + #|defs| + cutoff) by lia.
  have moved := instantiate_branch_binders_subst σ cutoff depth #|defs| replacements
      (exchange_fixed_arguments #|defs| nfixed original_depth br.(bbody)).
  unfold branch_assignment at 1 in moved. rw length_map replacement_len in moved.
  fold body in moved.
  rw moved.
  rw calls remove subst_it_mkLambda_or_LetIn body_eq. reflexivity.
Qed.

End MethodSubstitution.

Section BlockSubstitution.
Import EliminatorClosure.

Local Lemma encode_methods_subst defs nfixed s base previous methods sources values σ k :
  0 < #|defs| ->
  #|values| = base + previous ->
  All2i (method_lift_inputs defs nfixed base) previous methods sources ->
  encode_methods (subst_mfixpoint σ k defs) nfixed s methods
    (map (subst_method_branch σ k nfixed #|defs|) sources)
    (map (subst σ (nfixed + k)) values) =
  option_map (map (subst σ (nfixed + k))) (encode_methods defs nfixed s methods sources values).
Proof.
  intros nonempty len inputs.
  induction inputs as [previous|previous method src methods sources scoped rest ih] in values, len |- *.
  - reflexivity.
  - destruct scoped as (closed_ctx & closed_result & closed_args & positions_bound & arity & field_calls).
    rw -len in closed_ctx closed_result closed_args.
    cbn [map encode_methods].
    rw (encode_method_subst defs nfixed s method values src σ k nonempty
      closed_ctx closed_result closed_args positions_bound arity field_calls).
    change (map (subst σ (nfixed + k)) (encode_method defs nfixed s method values src :: values))
      with (subst σ (nfixed + k) (encode_method defs nfixed s method values src)
         :: map (subst σ (nfixed + k)) values).
    rw -(map_cons (subst σ (nfixed + k))).
    rw (ih (encode_method defs nfixed s method values src :: values) ltac:(cbn [length]; lia)).
    now destruct (encode_methods defs nfixed s methods sources
      (encode_method defs nfixed s method values src :: values)).
Qed.

Local Lemma encode_fix_subst_from_methods {pc : PositivityCriterion} {cf : checker_flags}
    {gc : GuardChecker} Σ defs focus σ k kn mib u fixed uniform s compiled :
  recover_encoding_inputs Σ.1 defs = Some (kn, mib, u, fixed, uniform, s) ->
  recover_encoding_inputs Σ.1 (subst_mfixpoint σ k defs) =
    Some (kn, mib, u, subst_context σ k fixed, map (subst σ (#|fixed| + k)) uniform, s) ->
  Forall (fun (d : def sort term) => #|fixed| <= S d.(rarg) /\ source_entry_arities d) defs ->
  wf Σ.1 ->
  (forall params open_methods sources,
    prepare_eliminator (fun ms m => m :: ms) [] kn u mib s = Some (params, open_methods) ->
    map_option_out (map2i (fun _ idecl source =>
      let* (ctx, result, rs) := read_source_type source in
      prepare_source #|fixed| idecl source (firstn (S source.(rarg) - #|fixed|) ctx) result rs)
      mib.(ind_bodies) defs) = Some sources ->
    All2i (method_lift_inputs defs #|fixed| (#|params.(elim_uniform)| + #|params.(elim_motives)|))
      0 (List.rev open_methods) (concat (map source_branches sources))) ->
  encode_fix Σ defs focus = Some compiled ->
  encode_fix Σ (subst_mfixpoint σ k defs) focus = Some (subst σ k compiled).
Proof.
  intros recovered recovered_subst arities wf_env method_inputs success.
  have declared := recovered_inductive_declared _ _ _ _ _ _ _ _ recovered.
  have nonempty : 0 < #|defs| by destruct defs; [discriminate recovered|cbn; lia].
  unfold encode_fix in success |- *.
  destruct (PCUICFixPremGuard.check_common_result_sort defs) eqn:common; [|discriminate].
  rw (check_common_result_sort_subst _ _ _ common) recovered_subst.
  rw recovered in success. cbn [obind] in success |- *.
  rw subst_context_length.
  destruct (prepare_eliminator (fun ms m => m :: ms) [] kn u mib s)
    as [[params open_methods]|] eqn:prepared; cbn [obind] in success |- *; [|discriminate].
  destruct (map_option_out (map2i _ mib.(ind_bodies) defs)) as [sources|] eqn:collected;
    cbn [obind] in success; [|discriminate].
  rw (collect_sources_subst σ k _ _ _ _ arities collected). cbn [obind].
  have scopes := method_inputs _ _ _ eq_refl eq_refl.
  have parameters : make_eliminator_parameters kn u mib s = Some params.
  { rw make_eliminator_parameters_equation.
    rw -(prepare_eliminator_parameters (fun ms m => m :: ms) []). now rw prepared. }
  set cutoff := #|fixed| + k.
  have motives : map source_motive (map (subst_encoding_source σ k #|fixed| #|defs|) sources) =
    map (subst σ cutoff) (map source_motive sources) by now rw !map_map.
  have branches : forall srcs,
    concat (map source_branches (map (subst_encoding_source σ k #|fixed| #|defs|) srcs)) =
    map (subst_method_branch σ k #|fixed| #|defs|) (concat (map source_branches srcs)).
  { induction srcs; cbn [map concat]; [reflexivity|]. now rw map_app IHsrcs. }
  rw motives branches -!map_app.
  have closed_prefix : closedn_ctx 0 (params.(elim_motives) ++ params.(elim_uniform)).
  { pose proof (EliminatorClosure.make_eliminator_parameters_closed kn mib u s params
      (declared_minductive_closed (wfΣ := wf_env) declared) parameters) as scope.
    have closed := EliminatorClosure.eliminator_shared_closed _ _ scope.
    unfold shared_inputs in closed. rw closedn_ctx_app in closed.
    now move/andP: closed => [prefix _]. }
  have prepared_ctx : alli (fun j d => closed_decl j d) 0
    (List.rev (params.(elim_motives) ++ params.(elim_uniform))).
  { clear -closed_prefix. pose proof (fst (closedn_ctx_spec 0 _) (box closed_prefix)) as H.
    revert H. generalize 0 at 1 2. induction (List.rev (elim_motives params ++ elim_uniform params))
      as [|d ds ih]; intros i H; [reflexivity|].
    depelim H. cbn [alli]. apply/andP; split.
    - exact (unbox b).
    - exact (ih _ H). }
  rw (make_context_subst_subst σ cutoff _ _ [] prepared_ctx).
  destruct (make_context_subst (List.rev (params.(elim_motives) ++ params.(elim_uniform)))
    (uniform ++ map source_motive sources) []) as [values|] eqn:substituted; cbn [obind option_map] in success |- *; [|discriminate].
  have len := make_context_subst_length _ _ _ _ substituted.
  rw List.length_rev length_app in len.
  cbn [length] in len.
  have len' : #|values| = #|params.(elim_uniform)| + #|params.(elim_motives)| + 0 by lia.
  rw (encode_methods_subst _ _ _ _ _ _ _ _ _ _ nonempty len' scopes).
  destruct (encode_methods _ _ _ _ _ _) as [methods|]; cbn [obind option_map] in success |- *; [|discriminate].
  destruct (gen_elim_components_prepared mib kn u s params) as [components|] eqn:generated;
    cbn [obind option_map] in success |- *; [|discriminate].
  set block := map (close_component #|mib.(ind_bodies)| s) components in success |- *.
  destruct (nth_error block focus) as [selected|] eqn:selected_at; cbn [obind option_map] in success |- *; [|discriminate].
  destruct (prepared_eliminator_closed Σ kn mib u s params components focus selected
    wf_env declared parameters generated selected_at) as [closed_ty closed_elim].
  rw -!map_app.
  have ty_eq : subst σ cutoff selected.(dtype) = selected.(dtype).
  { apply subst_closedn. eapply closed_upwards; [exact closed_ty|lia]. }
  have elim_eq : subst σ cutoff (tFix block focus) = tFix block focus.
  { apply subst_closedn. eapply closed_upwards; [exact closed_elim|lia]. }
  destruct (apply_arguments_from_type selected.(dtype) (tFix block focus) []
    (uniform ++ map source_motive sources ++ methods)) as [encoded|] eqn:applied;
    cbn [obind] in success; [|discriminate].
  have applied_subst := apply_arguments_from_type_subst σ cutoff _ _ [] _ _ applied.
  cbn [map length Nat.add] in applied_subst.
  rw ty_eq elim_eq in applied_subst. rw applied_subst. cbn [obind].
  unfold subst_mfixpoint. rw nth_error_map.
  destruct (nth_error defs focus) as [source|];
    cbn [obind option_map map_def map_def_su dtype dsort] in success |- *; [|discriminate].
  destruct (strip_prods_s #|fixed| source.(dtype) source.(dsort))
    as [[[ctx result] rs]|] eqn:strip; cbn [obind] in success; [|discriminate].
  rw (strip_prods_s_subst σ k _ _ _ _ _ _ strip). cbn [obind].
  injection success as <-.
  rw subst_it_mkLambda_or_LetIn (strip_prods_s_length _ _ _ _ _ _ strip).
  reflexivity.
Qed.

End BlockSubstitution.
Section GuardedMethodSubstitution.
Import PCUICFixPremGuard.
Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  (Σ Σ' : global_env_ext) (wf_source : @wf syntactic_positivity_criterion cf gc_source Σ.1)
  (wf_target : @wf syntactic_positivity_criterion cf gc_target Σ'.1).

Lemma encode_fix_subst Γ defs defs' focus compiled σ k :
  translated_declarations (translate_fixpoints encode_fix) Σ Σ' ->
  (forall Γ defs, @fix_guard gc_source Σ Γ defs -> check_fix Σ Γ defs) ->
  (forall Σ0 Γ defs, @cofix_guard gc_source Σ0 Γ defs -> False) ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
  encode_fix Σ' defs' focus = Some compiled ->
  encode_fix Σ' (subst_mfixpoint σ k defs') focus = Some (subst σ k compiled).
Proof.
  intros env source_guard reject_cofix typed translated encoded.
  have guarded := source_guard _ _ (@typed_fixpoint_block_guard cf gc_source Σ Γ defs typed).
  have shape : check_annotated_block Σ.1 defs by exact guarded.
  have recovered : exists kn mib u fixed uniform s,
    recover_encoding_inputs Σ'.1 defs' = Some (kn, mib, u, fixed, uniform, s).
  { unfold encode_fix in encoded.
    destruct (PCUICFixPremGuard.check_common_result_sort defs'); [|discriminate].
    destruct (recover_encoding_inputs Σ'.1 defs')
      as [[[[[[kn mib] u] fixed] uniform] s]|] eqn:recovery;
      [eauto 8|discriminate]. }
  destruct recovered as (kn & mib & u & fixed & uniform & s & recovered).
  destruct defs as [|source source_tail].
  { cbn [translate_mfixpoint translate_list map map_option_out] in translated.
    injection translated as <-. discriminate recovered. }
  destruct defs' as [|target target_tail]; [discriminate recovered|].
  have translated_head : translate_def (translate_fixpoints encode_fix Σ') source = Some target.
  { unfold translate_mfixpoint in translated. apply translate_list_as_All2 in translated.
    now inversion translated. }
  destruct (recovered_guarded_layout _ _ _ _ _ _ _ _ _ _ _ _ _
    env guarded translated_head recovered)
    as [mib_source [prefix [source_recovered [block [fixed_count uniform_count]]]]].
  have source_type : @typing cf gc_source Σ Γ source.(dtype) (tSort source.(dsort)).
  { pose proof (types := All_def_type_of_c (@typed_fixpoint_block_types cf gc_source Σ Γ (source :: source_tail) typed)).
    have head : nth_error (source :: source_tail) 0 = Some source by reflexivity.
    exact (unlift_TypUniv (nth_error_all head types)). }
  have scoped_arguments i instance args arg arg' :
    structural_inductive_view source.(rarg) source.(dtype) = Some (i, instance, args) ->
    In arg args ->
    translate_fixpoints encode_fix Σ' arg = Some arg' ->
    forall cutoff, translate_fixpoints encode_fix Σ' (lift 1 cutoff arg) =
      Some (lift 1 cutoff arg').
  { intros view member arg_translation cutoff.
    destruct (typed_structural_arguments wf_source _ _ _ _ _ _ _ source_type view) as [Δ types].
    destruct (All_In _ _ _ member types) as [[A arg_type]].
    eapply (@translate_typed_term_lift_below syntactic_positivity_criterion cf gc_source encode_fix Σ'
      (S (compilation_term_size arg)) reject_cofix Σ wf_source Δ arg A arg_type).
    - lia.
    - intros local_ctx nested_defs translated_nested_defs nested_index nested_compiled n depth _ typed' translated' encoded'.
      exact (encode_fix_lift Σ Σ' wf_source wf_target env source_guard reject_cofix _ _ _ _ _ _ _
        typed' translated' encoded').
    - exact arg_translation. }
  have substituted : recover_encoding_inputs Σ'.1 (subst_mfixpoint σ k (target :: target_tail)) =
    Some (kn, mib, u, subst_context σ k fixed, map (subst σ (#|fixed| + k)) uniform, s).
  { eapply recover_encoding_inputs_subst; [|exact recovered].
    intros ind args component view lookup component_at.
    destruct (guard_uniform_scope_translated _ _ _ _ _ _ _ _ _ _ _
      env guarded translated_head view lookup component_at)
      as [source_uniform [fits [scoped [translated_uniform [[source_args [source_view members]] _]]]]].
    split; [exact fits|].
    apply translate_list_as_All2 in translated_uniform.
    revert scoped members.
    induction translated_uniform as [|arg arg' tail tail' arg_at tail_at ih]; cbn [forallb].
    - auto.
    - move/andP => [arg_scope tail_scope] members. apply/andP. split.
      + change (PCUICFixPremGuard.annotation_free_vars true
          (fun i => (i <? 0) || (0 + (mib.(ind_npars) - count_uniform_parameters ind.(inductive_mind) mib +
            context_assumptions component.(ind_indices)) <=? i)) arg').
        eapply translate_annotation_scope_lift_interval; [exact arg_at| |exact arg_scope].
        eapply scoped_arguments; [exact source_view|apply members; now left|exact arg_at].
      + apply ih; [exact tail_scope|]. intros x member. apply members. now right. }
  have arities : Forall (fun (member : def sort term) => #|fixed| <= S member.(rarg)) (target :: target_tail).
  { rw fixed_count.
    exact (guarded_target_arities _ _ _ _ _ _ _ _ _ source_recovered shape translated block). }
  have declared := recovered_inductive_declared _ _ _ _ _ _ _ _ recovered.
  have entry_arities : Forall source_entry_arities (target :: target_tail).
  { eapply guarded_translated_entry_arities; eassumption. }
  have combined : Forall (fun (member : def sort term) =>
      #|fixed| <= S member.(rarg) /\ source_entry_arities member) (target :: target_tail).
  { clear -arities entry_arities. induction arities; inversion entry_arities; subst; constructor; auto. }
  refine (encode_fix_subst_from_methods Σ' _ focus σ k _ _ _ _ _ _ compiled
    recovered substituted combined wf_target _ encoded).
  intros params open_methods sources generated prepared.
  have members_count : #|mib.(ind_bodies)| = #|target :: target_tail|.
  { have original_count : #|source :: source_tail| = #|mib_source.(ind_bodies)|.
    { unfold check_annotated_block in shape.
      have recovery :
        recover_fixpoint_block Σ.1 (map (map_def annotation_skeleton id) (source :: source_tail)) =
        recover_fixpoint_block Σ.1 (map skeleton_def (source :: source_tail)) by reflexivity.
      rw recovery source_recovered in shape. move/andP: shape => [_ shape].
      pose proof (forallb2_length _ _ _ shape) as len. now rw mapi_length in len. }
    destruct (translate_inductive_layout _ _ _ block) as [_ [_ components]].
    unfold translate_mfixpoint in translated.
    rw -(translate_list_length _ _ _ translated) original_count.
    symmetry. exact (All2_length components). }
  have origins := prepare_sources_method_branch_origins _ _ #|fixed| sources members_count
    (fun i component member ci p branches lifts component_at source_at stripped =>
      translated_guarded_branch_count wf_source Σ' Γ _ _ kn mib_source mib u prefix
        i member component ci p (tRel 0) branches lifts source_recovered shape typed translated block
        source_at component_at stripped) prepared.
  have scopes := prepare_eliminator_methods_closed kn mib u s params open_methods
    (declared_minductive_closed (wfΣ := wf_target) declared) generated.
  have nonuniform := prepared_nonuniform_assumptions kn u mib s open_methods params
    (eq_sym (declared_minductive_ind_npars (wfΣ := wf_target) declared)) generated.
  exact (guarded_method_lift_inputs (source_correct := source_correct) Σ Σ' wf_source Γ _ _
    kn mib_source mib u prefix #|fixed| _ _ 0 _ _ _
    source_recovered guarded typed translated block (eq_sym fixed_count) nonuniform
    (guarded_encoding_ambient Σ Σ' wf_source wf_target env source_guard) scopes (origins syntactic_positivity_stable source_correct)).
Qed.

End GuardedMethodSubstitution.

(** Term substitution commutes with the PremGuard to ElimGuard compiler
    on a successfully encoded block obtained from a well-typed fixpoint. *)
Lemma prem_to_elim_compile_tFix_subst {cf : checker_flags} Σ Σ'
    (wf_source : @wf syntactic_positivity_criterion cf
      PCUICFixPremGuard.prem_guard_checker Σ.1)
    (wf_target : @wf syntactic_positivity_criterion cf
      PCUICFixElimGuard.elim_guard_checker Σ'.1)
    (env : translated_declarations (translate_fixpoints encode_fix) Σ Σ') :
  forall Γ defs defs' focus compiled source_substitution translated_substitution k,
    @typed_fixpoint_block cf PCUICFixPremGuard.prem_guard_checker Σ Γ defs ->
    translate_mfixpoint (translate_fixpoints encode_fix Σ') defs = Some defs' ->
    translate_list (translate_fixpoints encode_fix Σ') source_substitution = Some translated_substitution ->
    encode_fix Σ' defs' focus = Some compiled ->
    encode_fix Σ' (subst_mfixpoint translated_substitution k defs') focus =
      Some (subst translated_substitution k compiled).
Proof.
  intros Γ defs defs' focus compiled source_substitution translated_substitution k
    typed translated _ encoded.
  exact (@encode_fix_subst cf PCUICFixPremGuard.prem_guard_checker
    PCUICFixElimGuard.elim_guard_checker
    (@PCUICFixPremGuardCorrect.prem_guard_checker_correct cf)
    Σ Σ' wf_source wf_target Γ defs defs' focus compiled translated_substitution k
    env (fun _ _ guarded => guarded) (fun _ _ _ guarded => guarded) typed translated encoded).
Qed.
