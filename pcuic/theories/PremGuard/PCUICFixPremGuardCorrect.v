(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool ssrfun Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAnnotationSkeleton
  PCUICAnnotationSkeletonLemmas PCUICEquality PCUICGuardSpecification
  PCUICNamelessDef PCUICSigmaCalculus PCUICInstDef PCUICRenameDef.
From MetaRocq.PCUIC.PremGuard Require Import PCUICFixPremGuard
  PCUICFixPremGuardLemmas.
Import PCUICFixPremGuardLemmas.Body PCUICFixPremGuardLemmas.Prefix.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.PCUIC Require Import PCUICAstUtils PCUICWeakeningEnv PCUICInduction PCUICUnivSubst.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuardCorrect.
From Equations.Prop Require Import DepElim.

From MetaRocq.PCUIC Require Import PCUICRecursionSyntax.
Import RecursionSyntax.
Import PCUICEnvironment.

(** * Environment changes *)

Module Descent := PCUICFixPremGuardLemmas.Descent.
Module PremBody := PCUICFixPremGuardLemmas.Body.

Lemma component_assumptions_skeleton component :
  context_assumptions (guard_inductive_skeleton component).(ind_indices) =
  context_assumptions component.(ind_indices).
Proof.
  cbn [guard_inductive_skeleton ind_indices].
  unfold recursive_skeleton_context, map_context_su.
  induction component.(ind_indices) as [|[na [b|] A s] tele ih]; cbn;
    now rw ?ih.
Qed.

Lemma read_prefix_environment mib mib' component component' kn def :
  guard_block_skeleton mib = guard_block_skeleton mib' ->
  guard_inductive_skeleton component = guard_inductive_skeleton component' ->
  read_prefix mib component kn def = read_prefix mib' component' kn def.
Proof.
  intros same layout. unfold read_prefix.
  destruct (structural_view def) as [[[[tele ind] u] args]|]; [|reflexivity].
  have pars := f_equal ind_npars same.
  have indc := f_equal (fun b => context_assumptions b.(ind_indices)) layout.
  rw !component_assumptions_skeleton in indc.
  cbn [guard_block_skeleton ind_npars] in pars.
  now rw pars same indc.
Qed.

Lemma recover_fixpoint_block_environment Σ Σ' defs kn mib u prefix :
  guard_annotation_lookup_agreement Σ Σ' ->
  recover_fixpoint_block Σ defs = Some (kn, mib, u, prefix) ->
  exists mib', recover_fixpoint_block Σ' defs = Some (kn, mib', u, prefix) /\
    guard_block_skeleton mib = guard_block_skeleton mib'.
Proof.
  intros agreement. unfold recover_fixpoint_block.
  destruct defs as [|def defs]; [discriminate|].
  destruct (structural_view def) as [[[[tele ind] v] args]|]; [|discriminate].
  cbn beta iota zeta.
  destruct (lookup_env Σ (inductive_mind ind)) as [[constant|block]|] eqn:lookup; try discriminate.
  destruct (agreement _ _ lookup) as [[c'|block'] [lk same]]; [discriminate|].
  have blocks := f_equal (fun d => match d with
    | InductiveDecl b => b | _ => guard_block_skeleton block end) same.
  clear same. cbn [guard_declaration_skeleton] in blocks.
  have components := f_equal ind_bodies blocks.
  cbn [guard_block_skeleton ind_bodies] in components.
  destruct block.(ind_bodies) as [|component components0] eqn:bs; [discriminate|].
  destruct block'.(ind_bodies) as [|component' components'] eqn:bs'; [discriminate|].
  cbn [map] in components.
  have head := f_equal (hd (guard_inductive_skeleton component)) components.
  cbn [hd] in head.
  cbn [nth_error].
  have kelim := f_equal ind_kelim head.
  cbn [guard_inductive_skeleton ind_kelim] in kelim.
  rw lk bs'. cbn [nth_error]. rw -kelim.
  destruct component.(ind_kelim); [|discriminate].
  rw -(read_prefix_environment _ _ _ _ _ def blocks head).
  destruct (read_prefix block component (inductive_mind ind) def) as [[[i vi] p]|];
    [|discriminate].
  intros [= <- <- <- <-]. now exists block'.
Qed.

Lemma recover_fixpoint_block_complete (Σ : global_env_ext) kn md defs block mib u prefix :
  recover_fixpoint_block (arities_env Σ kn md).1 defs = Some (block, mib, u, prefix) ->
  recover_fixpoint_block Σ.1 defs = Some (block, mib, u, prefix).
Proof.
  destruct defs as [|d defs]; [discriminate|].
  unfold recover_fixpoint_block.
  destruct (structural_view d) as [[[[tele ind] v] args]|]; [|discriminate].
  cbn beta iota zeta. unfold arities_env, lookup_env, add_global_decl; cbn.
  destruct (ind.(inductive_mind) == kn); [|auto].
  cbn [arities_decl ind_bodies].
  destruct md.(ind_bodies); discriminate.
Qed.

Lemma check_elim_case_environment Σ Σ' nfix defs nfixed Δ t :
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  check_elim_case Σ nfix defs nfixed Δ t ->
  check_elim_case Σ' nfix defs nfixed Δ t.
Proof.
  intros branches.
  destruct t; cbn; try solve [auto]. destruct t; cbn; try solve [auto].
  repeat apply Descent.andb_preserves; try solve [auto].
  apply Descent.forallb_mapi_preserves with (P := fun _ => True).
  - apply In_All. intros. exact I.
  - intros br _ k. unfold check_branch.
    apply PremBody.guard_fix_body_spine_mono.
    apply Descent.context_le_app; [|apply Descent.context_le_refl].
    apply Descent.tag_branch_context_mono; [exact branches|reflexivity].
Qed.

Lemma check_fixpoint_definition_environment Σ Σ' nfix defs kn mib mib' u prefix i d c c' :
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  guard_block_skeleton mib = guard_block_skeleton mib' ->
  guard_inductive_skeleton c = guard_inductive_skeleton c' ->
  check_fixpoint_definition Σ nfix defs kn mib u prefix i d c ->
  check_fixpoint_definition Σ' nfix defs kn mib' u prefix i d c'.
Proof.
  intros branches blocks components. unfold check_fixpoint_definition.
  unfold check_fixpoint_prefix at 1 2.
  rw (read_prefix_environment _ _ _ _ _ _ blocks components).
  apply Descent.andb_preserves; [tauto|].
  unfold check_one_fix_with_prefix.
  destruct (decompose_fix_body nfix 0 (rarg d) [] (dbody d)) as [[Δ core]|]; [|auto].
  destruct core; try solve [auto].
  apply Descent.andb_preserves; [tauto|].
  now apply check_elim_case_environment.
Qed.

Lemma check_fix_shape_environment_mono Σ Σ' defs :
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  (forall kn mib u prefix,
    recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
    exists mib', recover_fixpoint_block Σ' (map skeleton_def defs) = Some (kn, mib', u, prefix) /\
      guard_block_skeleton mib = guard_block_skeleton mib') ->
  check_fix_shape Σ defs -> check_fix_shape Σ' defs.
Proof.
  intros branches recovery. unfold check_fix_shape.
  destruct (recover_fixpoint_block Σ (map skeleton_def defs))
    as [[[[kn mib] u] prefix]|]; [|discriminate].
  destruct (recovery _ _ _ _ eq_refl) as [mib' [target blocks]].
  rw target.
  have components := f_equal ind_bodies blocks.
  cbn [guard_block_skeleton ind_bodies] in components.
  generalize (mapi (fun i d => (i,d)) (map skeleton_def defs)).
  revert components. generalize mib.(ind_bodies), mib'.(ind_bodies).
  intros cs cs' annotations ds.
  induction ds as [|[i d] ds ih] in cs, cs', annotations |- *;
    destruct cs as [|c cs], cs' as [|c' cs']; cbn [forallb2 map] in *;
    try discriminate; try reflexivity.
  have head := f_equal (hd (guard_inductive_skeleton c)) annotations.
  have tail := f_equal (@tl one_inductive_body) annotations.
  cbn [hd tl] in head,tail.
  apply Descent.andb_preserves; [|now apply ih].
  now apply check_fixpoint_definition_environment.
Qed.

Theorem check_fix_shape_reannotation Σ Σ' defs :
  guard_annotation_lookup_agreement Σ Σ' ->
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  check_fix_shape Σ defs -> check_fix_shape Σ' defs.
Proof.
  intros same branches. apply check_fix_shape_environment_mono.
  - exact branches.
  - intros. now eapply recover_fixpoint_block_environment.
Qed.

Theorem check_fix_shape_extends Σ Σ' defs :
  lookup_agree Σ Σ' -> check_fix_shape Σ defs -> check_fix_shape Σ' defs.
Proof.
  intros [_ lookup _ _]. apply check_fix_shape_reannotation.
  - intros kn decl found. exists decl. split; [now apply lookup|reflexivity].
  - now apply Descent.recursive_branch_selection_extends.
Qed.

Theorem check_fix_shape_complete (Σ : global_env_ext) kn md defs :
  check_fix_shape (arities_env Σ kn md).1 defs -> check_fix_shape Σ.1 defs.
Proof.
  apply check_fix_shape_environment_mono.
  - intros ci k. unfold recursive_branch_selection, arities_env, lookup_env, add_global_decl; cbn.
    destruct (ci.(ci_ind).(inductive_mind) == kn).
    + left. apply Descent.recursive_branch_selection_arities.
    + right. reflexivity.
  - intros block mib u prefix recovery. exists mib. split; [|reflexivity].
    now apply (recover_fixpoint_block_complete _ _ _ _ _ _ _ _ recovery).
Qed.

Lemma map_skeleton_def_idempotent defs :
  map skeleton_def (map skeleton_def defs) = map skeleton_def defs.
Proof.
  rw map_map. apply map_ext. intros d. destruct d.
  unfold skeleton_def, map_def_su. cbn. now rw !annotation_skeleton_idempotent.
Qed.

Lemma check_fix_shape_skeleton Σ defs :
  check_fix_shape Σ (map skeleton_def defs) = check_fix_shape Σ defs.
Proof. unfold check_fix_shape. now rw map_skeleton_def_idempotent. Qed.

(** * Renaming binders *)

Module E := PCUICFixElimGuardCorrect.

Lemma up_names_prefix mib component kn u prefix i def def' :
  nl def.(dtype) = nl def'.(dtype) ->
  def.(rarg) = def'.(rarg) ->
  check_fixpoint_prefix mib component kn u prefix i def =
  check_fixpoint_prefix mib component kn u prefix i def'.
Proof. unfold check_fixpoint_prefix, read_prefix, structural_view. now intros -> ->. Qed.

Lemma recover_fixpoint_block_names Σ def defs def' defs' :
  nl def.(dtype) = nl def'.(dtype) ->
  def.(rarg) = def'.(rarg) ->
  recover_fixpoint_block Σ (def :: defs) = recover_fixpoint_block Σ (def' :: defs').
Proof. unfold recover_fixpoint_block, read_prefix, structural_view. now intros -> ->. Qed.

Lemma check_fix_shape_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_fix_shape Σ defs = check_fix_shape Σ defs'.
Proof.
  intros h. inversion h; subst.
  match goal with h : eq_mfixpoint _ _ _ _ |- _ => rename h into hm end.
  have paired : All2 (fun d d' : def sort term =>
    nl d.(dtype) = nl d'.(dtype) × d.(rarg) = d'.(rarg) ×
    upto_names d.(dbody) d'.(dbody))
    (map skeleton_def defs) (map skeleton_def defs').
  { apply All2_map. eapply All2_impl; [exact hm|].
    intros d d' [ty [body [[r] _]]]. cbn [skeleton_def map_def_su dtype dbody rarg].
    split; [now apply E.nl_skeleton_upto_names|].
    split; [exact r|exact (PCUICFixPremGuardLemmas.Descent.guard_skeleton_upto _ _ _ body)]. }
  have len := All2_length paired.
  assert (sig : map rarg (map skeleton_def defs) = map rarg (map skeleton_def defs')).
  { apply All2_eq. apply All2_map.
    eapply All2_impl; [exact paired|]. intros a b [_ [arg _]]. now constructor. }
  unfold check_fix_shape. rw -len.
  assert (head : recover_fixpoint_block Σ (map skeleton_def defs) =
                recover_fixpoint_block Σ (map skeleton_def defs')).
  { inversion paired as [|d d' ds ds' [ty [r _]] tail];
      [reflexivity|now apply recover_fixpoint_block_names]. }
  rw -head.
  destruct (recover_fixpoint_block Σ (map skeleton_def defs)) as [[[[kn mib] u] prefix]|];
    [|reflexivity].
  unfold mapi.
  assert (H : forall start left right c,
    All2 (fun d d' : def sort term =>
      nl d.(dtype) = nl d'.(dtype) × d.(rarg) = d'.(rarg) ×
      upto_names d.(dbody) d'.(dbody)) left right ->
    forallb2 (fun '(i,d) component => check_fixpoint_definition Σ
      #|map skeleton_def defs| (map skeleton_def defs) kn mib u prefix i d component)
      (mapi_rec (fun i d => (i,d)) left start) c =
    forallb2 (fun '(i,d) component => check_fixpoint_definition Σ
      #|map skeleton_def defs| (map skeleton_def defs') kn mib u prefix i d component)
      (mapi_rec (fun i d => (i,d)) right start) c).
  { intros start left right c hshape. induction hshape as [|d d' ds ds' p tail ih] in start, c |- *;
      destruct c; cbn; try reflexivity.
    destruct p as [ty [r body]]. rw ih.
    unfold check_fixpoint_definition.
    rw (up_names_prefix _ _ _ _ _ _ _ _ ty r).
    f_equal. rw r (check_one_fix_with_prefix_upto _ _ _ _ _ _ _ _ body).
    f_equal. now apply check_one_fix_with_prefix_signature. }
  now apply H.
Qed.

(** * Sort annotations *)

Module T := PCUICFixPremGuardLemmas.TelescopeSorts.
Module S := PCUICFixPremGuardLemmas.RecursiveApplicationSorts.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.PCUIC Require Import PCUICRecursionSyntax.
Import RecursionSyntax.
Import PCUICEnvironment.

Local Lemma initial_match_sort_inst_aux body n s σ :
  (n = 0 -> σ 0 = tRel 0) ->
  initial_match_sort n body = Some s ->
  initial_match_sort n (inst σ body) = Some s.
Proof.
  unfold initial_match_sort.
  induction n in body, σ |- *; destruct body; cbn [strip_lambdas]; try discriminate.
  - intros fixed. destruct body; try discriminate.
    destruct n; try discriminate. cbn [inst strip_lambdas].
    now rewrite (fixed eq_refl).
  - intros _ accepted. cbn [inst strip_lambdas].
    now apply IHn.
Qed.

Lemma initial_match_sort_inst body n s :
  initial_match_sort (S n) body = Some s ->
  forall σ, initial_match_sort (S n) (inst σ body) = Some s.
Proof.
  intros accepted σ. eapply initial_match_sort_inst_aux; [discriminate|exact accepted].
Qed.

Lemma initial_match_sort_instance body n u :
  initial_match_sort n (subst_instance u body) =
  option_map (subst_instance_sort u) (initial_match_sort n body).
Proof.
  unfold initial_match_sort.
  induction n in body |- *; destruct body; cbn [subst_instance strip_lambdas]; try reflexivity.
  - destruct body; try reflexivity. now destruct n.
  - apply IHn.
Qed.

Lemma initial_match_sort_upto_names body :
  forall n napp body',
    eq_term_upto_univ_napp empty_global_env eq eq
      napp body body' ->
    initial_match_sort n body = initial_match_sort n body'.
Proof.
  unfold initial_match_sort.
  intros n. revert body.
  induction n as [|n IH]; intros body napp body' eqt;
    destruct body; depelim eqt; cbn [strip_lambdas]; try reflexivity.
  - destruct e as [_ [_ [[same] _]]].
    match goal with
    | scrutinee_eq : eq_term_upto_univ_napp _ _ _ _ _ _ |- _ =>
        depelim scrutinee_eq
    end; try reflexivity.
    now rewrite same.
  - eapply IH. eassumption.
Qed.

Local Lemma checked_definition_entry Σ nfix defs fixed class ind remaining :
  forall Δ body,
    check_annotated_definition nfix defs fixed class Σ ind Δ remaining body ->
    exists ci p branches,
      strip_lambdas remaining (annotation_skeleton body) =
        Some (tCase ci p (tRel 0) branches).
Proof.
  intros Δ body. induction body in remaining, Δ |- *;
    cbn [check_annotated_definition annotation_skeleton]; try discriminate.
  - apply IHbody.
  - destruct remaining; [discriminate|].
    move/andP=> [_ accepted]. now apply IHbody3 in accepted.
  - destruct remaining; [|discriminate].
    destruct body; cbn [check_entry_case]; try discriminate.
    destruct n; try discriminate. intros _. do 3 eexists. reflexivity.
  - move/andP=> [_ accepted]. now apply IHbody2 in accepted.
Qed.

Lemma guarded_entry_lifts Σ Γ defs d :
  check_fix Σ Γ defs ->
  In d defs ->
  check_entry_lifts (S d.(rarg)) d.(dbody).
Proof.
  unfold check_fix, check_annotated_block.
  destruct (recover_fixpoint_block _ _) as [[[[kn mib] u] prefix]|]; [|discriminate].
  move/andP=> [_ checked].
  set (size := #|defs|) in checked. clearbody size.
  set (block := defs) in checked at 1. clearbody block.
  unfold mapi in checked.
  move: checked. generalize 0 at 1.
  generalize mib.(ind_bodies) as components. intros components.
  induction defs as [|head rest ih] in components |- *;
    intros offset; destruct components; cbn [mapi_rec forallb2]; try discriminate.
  - contradiction.
  - move/andP=> [head_ok tail_ok] [<-|member].
    + move/andP: head_ok=> [_ body].
      destruct (fix_telescope_propositional _ _) as [class|]; [|discriminate].
      now move/andP: body=> [entry _].
    + now eapply ih.
Qed.

Lemma guarded_entry_match Σ Γ defs d :
  check_fix Σ Γ defs ->
  In d defs ->
  exists ci p branches,
    strip_lambdas (S d.(rarg)) (annotation_skeleton d.(dbody)) =
      Some (tCase ci p (tRel 0) branches).
Proof.
  unfold check_fix, check_annotated_block.
  destruct (recover_fixpoint_block _ _) as [[[[kn mib] u] prefix]|]; [|discriminate].
  move/andP=> [_ checked].
  set (size := #|defs|) in checked. clearbody size.
  set (block := defs) in checked at 1. clearbody block.
  unfold mapi in checked.
  move: checked. generalize 0 at 1.
  generalize mib.(ind_bodies) as components. intros components.
  induction defs as [|head rest ih] in components |- *;
    intros offset; destruct components; cbn [mapi_rec forallb2]; try discriminate.
  - contradiction.
  - move/andP=> [head_ok tail_ok] [<-|member].
    + move/andP: head_ok=> [_ body].
      destruct (fix_telescope_propositional _ _) as [class|]; [|discriminate].
      move/andP: body=> [_ body].
      now eapply checked_definition_entry.
    + now eapply ih.
Qed.

Lemma fix_result_sort_inst n ty σ s :
  fix_result_sort n ty = Some s ->
  fix_result_sort n (inst σ ty) = Some s.
Proof. induction ty in n, σ |- *; cbn; try discriminate; auto. destruct n; auto. Qed.

Lemma fix_result_sort_instance n ty u :
  fix_result_sort n (subst_instance u ty) =
  option_map (subst_instance_sort u) (fix_result_sort n ty).
Proof. induction ty in n |- *; cbn; auto. destruct n; auto. Qed.

Lemma fix_result_sort_names n ty ty' napp :
  eq_term_upto_univ_napp empty_global_env eq eq napp ty ty' ->
  fix_result_sort n ty = fix_result_sort n ty'.
Proof.
  induction ty in n, napp, ty' |- *; intros eqty; depelim eqty; cbn; subst; auto.
  all: try solve [destruct n; cbn; eauto].
  all: try solve [f_equal; eauto].
Qed.

Lemma check_common_result_sort_preserved (f : sort -> sort) defs defs' :
  Forall2 (fun (d d' : def sort term) => forall s,
    fix_result_sort d.(rarg) d.(dtype) = Some s ->
    fix_result_sort d'.(rarg) d'.(dtype) = Some (f s)) defs defs' ->
  check_common_result_sort defs -> check_common_result_sort defs'.
Proof.
  intros rel. destruct rel as [|d d' ds ds' head tail]; [discriminate|].
  unfold check_common_result_sort.
  destruct (fix_result_sort (rarg d) (dtype d)) as [s|] eqn:read; [|discriminate].
  rw (head _ eq_refl). cbn [forallb].
  rewrite read (head _ eq_refl) !eqb_refl. cbn.
  clear d d' head read.
  induction tail as [|x y xs ys xy rest ih]; cbn [forallb]; [easy|].
  move/andP=> [read checks]. apply eqb_eq in read. now rewrite (xy _ read) eqb_refl (ih checks).
Qed.

Lemma check_sort_classes_inst Σ defs σ :
  check_sort_classes Σ defs ->
  check_sort_classes Σ (inst_mfix defs σ).
Proof.
  unfold check_sort_classes. eapply T.check_block_sorts_inst.
  intros d b _; move/andP => [calls result]. apply/andP; split.
  - unfold check_recursive_app_sorts, inst_mfix in *. cbn [map_def map_def_su dbody].
    rw map_map. cbn [map_def map_def_su rarg]. rw -/(map rarg defs).
    have ok := S.recursive_app_sorts_inst (map rarg defs) b d.(dbody) 0 σ [].
    cbn [Nat.add] in ok. rw length_map in ok. exact (eq_ind_r is_true calls ok).
  - unfold check_initial_match_sort in *. cbn [map_def map_def_su rarg dbody].
    destruct (initial_match_sort (S d.(rarg)) d.(dbody)) eqn:match_sort; [|discriminate].
    now rw (initial_match_sort_inst _ _ _ match_sort).
Qed.

Lemma check_sort_classes_rename Σ defs f :
  check_sort_classes Σ defs ->
  check_sort_classes Σ (rename_mfix defs f).
Proof.
  have same : rename_mfix defs f = inst_mfix defs (ren f).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro d.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intros i. symmetry. apply ren_shiftn. }
  rw same. exact (check_sort_classes_inst _ _ _).
Qed.

Lemma check_sort_classes_instance Σ defs v :
  check_sort_classes Σ defs ->
  check_sort_classes Σ (subst_instance_mfix defs v).
Proof.
  unfold check_sort_classes. eapply T.check_block_sorts_instance.
  intros d b _; move/andP => [calls result]. apply/andP; split.
  - unfold check_recursive_app_sorts, subst_instance_mfix in *.
    cbn [map_def_su dbody]. rw map_map. cbn [map_def_su rarg]. rw -/(map rarg defs).
    exact (eq_ind_r is_true calls
      (S.recursive_app_sorts_instance (map rarg defs) b d.(dbody) 0 [] v)).
  - unfold check_initial_match_sort in *. cbn [map_def_su rarg dbody].
    rw initial_match_sort_instance.
    destruct (initial_match_sort (S d.(rarg)) d.(dbody)) as [s|]; [|discriminate].
    now destruct s.
Qed.

Lemma check_sort_classes_raise Σ defs defs' :
  raised_mfix defs defs' ->
  check_sort_classes Σ defs ->
  check_sort_classes Σ defs'.
Proof.
  intros raise. have rargs := raised_mfix_map rarg defs defs' (fun _ _ => eq_refl) raise.
  unfold check_sort_classes. eapply T.check_block_sorts_raise; [| |exact raise].
  - intros d b. unfold check_recursive_app_sorts. now rw rargs.
  - intros d s b. unfold check_recursive_app_sorts, check_initial_match_sort.
    cbn [up_def rarg dbody]. now rw rargs.
Qed.

Lemma check_sort_classes_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_sort_classes Σ defs ->
  check_sort_classes Σ defs'.
Proof.
  intros names. unfold check_sort_classes.
  eapply T.check_block_sorts_names; [|exact names].
  intros d d' b _ _ body rarg_eq. unfold check_recursive_app_sorts, check_initial_match_sort.
  have sig : map rarg defs = map rarg defs'.
  { inversion names; subst.
    match goal with H : eq_mfixpoint _ _ _ _ |- _ =>
      apply All2_eq; apply All2_map; eapply All2_impl; [exact H|]
    end.
    intros x y [_ [_ [r _]]]. exact r. }
  move/andP => [calls result]. apply/andP; split.
  - rw -sig.
    have ok := S.recursive_app_sorts_names (map rarg defs) b d.(dbody) 0 d'.(dbody) 0 [] body.
    exact (eq_ind_r is_true calls (eq_sym ok)).
  - now rw -rarg_eq -(initial_match_sort_upto_names _ _ _ _ body).
Qed.

(** * Guard correctness *)

Lemma mapi_forallb2_transport {A B C} (f : A -> B) (p : nat -> A -> C -> bool)
    (q : nat -> B -> C -> bool) (xs : list A) (ys : list C)
    (start : nat) (entry : forall i x y, p i x y -> q i (f x) y) :
  forallb2 (fun '(i,x) y => p i x y) (mapi_rec (fun i x => (i,x)) xs start) ys ->
  forallb2 (fun '(i,x) y => q i x y)
    (mapi_rec (fun i x => (i,x)) (map f xs) start) ys.
Proof.
  induction xs in ys, start |- *; destruct ys; cbn; try discriminate; auto.
  move/andP=> [head tail]. apply/andP; split; [now apply entry|now apply IHxs].
Qed.

Lemma check_fix_shape_inst Σ defs σ :
  check_fix_shape Σ defs ->
  check_fix_shape Σ (inst_mfix defs σ).
Proof.
  unfold check_fix_shape.
  rw skeleton_inst_mfix.
  set ds := map skeleton_def defs.
  set σ' := fun i => annotation_skeleton (σ i).
  set n := #|ds|.
  pose (transform := (map_def (inst σ') (inst (up n σ')) : def sort term -> def sort term)).
  change ((match recover_fixpoint_block Σ ds with
    | Some (kn,mib,u,p) =>
      forallb2 (fun '(i,d) component => check_fixpoint_definition Σ n ds kn mib u p i d component)
        (mapi (fun i d => (i,d)) ds) mib.(ind_bodies)
    | None => false end) ->
    match recover_fixpoint_block Σ (map transform ds) with
    | Some (kn,mib,u,p) =>
      forallb2 (fun '(i,d) component => check_fixpoint_definition Σ #|map transform ds| (map transform ds) kn mib u p i d component)
        (mapi (fun i d => (i,d)) (map transform ds)) mib.(ind_bodies)
    | None => false end).
  destruct ds as [|d rest] eqn:nonempty; [discriminate|].
  destruct (recover_fixpoint_block Σ (d :: rest)) as [[[[kn mib] u] prefix]|] eqn:found;
    [|discriminate].
  change (map transform (d :: rest)) with (transform d :: map transform rest) at 1.
  rw (recover_fixpoint_block_inst _ _ _ _ _ _ _ σ' (inst (up n σ')) _ found).
  rw length_map. fold n. unfold mapi.
  apply mapi_forallb2_transport. intros i x component.
  unfold check_fixpoint_definition. move/andP => [declared body].
  apply/andP; split.
  - now apply check_fixpoint_prefix_inst.
  - unfold transform. cbn [map_def map_def_su dbody rarg prefix_nfixed inst_prefix].
    have sig : map rarg (d :: rest) = map rarg (map transform (d :: rest)).
    { now rw map_map. }
    rw -(check_one_fix_with_prefix_signature _ _ _ _ _ _ _ _ sig).
    now apply check_one_fix_with_prefix_inst.
Qed.

Lemma check_fix_shape_rename Σ defs f :
  check_fix_shape Σ defs -> check_fix_shape Σ (rename_mfix defs f).
Proof.
  have same : rename_mfix defs f = inst_mfix defs (ren f).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro d.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intros i. symmetry. apply ren_shiftn. }
  rw same. exact (check_fix_shape_inst _ _ _).
Qed.

Lemma check_fix_shape_raise Σ defs defs' :
  raised_mfix defs defs' -> check_fix_shape Σ defs -> check_fix_shape Σ defs'.
Proof.
  intros raised. unfold check_fix_shape. now rw -(raised_mfix_skeleton _ _ raised).
Qed.

Lemma check_fix_shape_instance Σ defs v :
  check_fix_shape Σ defs ->
  check_fix_shape Σ (subst_instance_mfix defs v).
Proof.
  unfold check_fix_shape.
  rw skeleton_subst_instance_mfix.
  set ds := map skeleton_def defs.
  set n := #|ds|.
  pose (transform := (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) : def sort term -> def sort term)).
  change (subst_instance_mfix ds v) with (map transform ds).
  destruct ds as [|d rest] eqn:nonempty; [discriminate|].
  destruct (recover_fixpoint_block Σ (d :: rest)) as [[[[kn mib] u] prefix]|] eqn:found;
    [|discriminate].
  change (map transform (d :: rest)) with (transform d :: map transform rest) at 1.
  rw (recover_fixpoint_block_instance _ _ _ _ _ _ _ v _ found).
  change (transform d :: map transform rest) with (map transform (d :: rest)).
  rw length_map. unfold mapi.
  apply mapi_forallb2_transport. intros i x component.
  unfold check_fixpoint_definition. move/andP => [declared body].
  apply/andP; split.
  - now apply check_fixpoint_prefix_instance.
  - unfold transform. cbn [map_def_su dbody rarg prefix_nfixed subst_instance_prefix].
    have sig : map rarg (d :: rest) = map rarg (map transform (d :: rest)).
    { now rw map_map. }
    rw -(check_one_fix_with_prefix_signature _ _ _ _ _ _ _ _ sig).
    now rw -(check_one_fix_with_prefix_instance _ _ _ _ _ _ _ _).
Qed.

Lemma check_common_result_sort_map (f : sort -> sort) (transform : def sort term -> def sort term) defs :
  (forall d s, fix_result_sort d.(rarg) d.(dtype) = Some s ->
    fix_result_sort (transform d).(rarg) (transform d).(dtype) = Some (f s)) ->
  check_common_result_sort defs -> check_common_result_sort (map transform defs).
Proof.
  intros step. eapply check_common_result_sort_preserved with (f := f).
  induction defs; cbn; constructor; auto.
Qed.

Lemma check_fix_context Σ Γ Γ' defs :
  check_fix Σ Γ defs = check_fix Σ Γ' defs.
Proof. reflexivity. Qed.

Import PCUICFixPremGuardLemmas.UniformScopes.

(** Stability of the raw application check for a mutual block. *)
Module RS := PCUICFixPremGuardLemmas.RecursiveApplicationSyntax.

Local Lemma check_recursive_app_syntax_inst nfixed defs σ :
  check_recursive_app_syntax_with_fixed nfixed defs -> check_recursive_app_syntax_with_fixed nfixed (inst_mfix defs σ).
Proof.
  unfold check_recursive_app_syntax_with_fixed, inst_mfix.
  rw map_map forallb_map. cbn [map_def map_def_su rarg dbody]. rw -/(map rarg defs).
  apply forallb_impl. intros d _ checked.
  have stable := RS.recursive_app_syntax_inst (map rarg defs) nfixed d.(dbody) 0 σ [] checked.
  now rw length_map in stable.
Qed.

Local Lemma check_recursive_app_syntax_instance nfixed defs v :
  check_recursive_app_syntax_with_fixed nfixed defs ->
  check_recursive_app_syntax_with_fixed nfixed (subst_instance_mfix defs v).
Proof.
  unfold check_recursive_app_syntax_with_fixed, subst_instance_mfix.
  rw map_map forallb_map. cbn [map_def_su rarg dbody]. rw -/(map rarg defs).
  apply forallb_impl. intros d _. now rw RS.recursive_app_syntax_instance.
Qed.

Local Lemma check_recursive_app_syntax_raise nfixed defs defs' :
  raised_mfix defs defs' -> check_recursive_app_syntax_with_fixed nfixed defs -> check_recursive_app_syntax_with_fixed nfixed defs'.
Proof.
  intros raised. unfold check_recursive_app_syntax_with_fixed.
  have rargs := raised_mfix_map rarg defs defs' (fun _ _ => eq_refl) raised.
  rw rargs.
  now rw (raised_mfix_forallb
    (fun d => check_recursive_app_syntax_spine_with_fixed (map rarg defs) nfixed 0 d.(dbody) [])
    _ _ (fun _ _ => eq_refl) raised).
Qed.

Local Lemma check_recursive_app_syntax_names nfixed defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_recursive_app_syntax_with_fixed nfixed defs -> check_recursive_app_syntax_with_fixed nfixed defs'.
Proof.
  intro paired. inversion paired; subst.
  match goal with em : eq_mfixpoint _ _ _ _ |- _ => rename em into members end.
  have rargs : map rarg defs = map rarg defs'.
  { apply All2_eq; apply All2_map; eapply All2_impl; [exact members|].
    intros x y [_ [_ [r _]]]. exact r. }
  unfold check_recursive_app_syntax_with_fixed. rw -rargs.
  suff -> : forallb (fun d => check_recursive_app_syntax_spine_with_fixed (map rarg defs) nfixed 0 (dbody d) []) defs =
    forallb (fun d => check_recursive_app_syntax_spine_with_fixed (map rarg defs) nfixed 0 (dbody d) []) defs' by auto.
  apply All2_forallb_eq; eapply All2_impl; [exact members|].
  intros x y [_ [body _]]. now apply (RS.recursive_app_syntax_names _ _ _ 0).
Qed.

Lemma check_uniform_scopes_recursive_app_syntax Σ defs :
  check_uniform_scopes Σ defs -> check_recursive_app_syntax defs.
Proof.
  unfold check_uniform_scopes, check_recursive_app_syntax.
  destruct (recover_fixpoint_block Σ (map skeleton_def defs))
    as [[[[kn mib] u] prefix]|]; [|discriminate].
  move/andP=> [_ syntax].
  unfold check_recursive_app_syntax_with_fixed in *.
  eapply forallb_impl; [|exact syntax].
  intros d _ accepted. now eapply RS.recursive_app_syntax_forget_fixed.
Qed.

Lemma check_uniform_scopes_environment Σ Σ' defs :
  (forall kn mib u prefix,
    recover_fixpoint_block Σ (map skeleton_def defs) = Some (kn, mib, u, prefix) ->
    exists mib', recover_fixpoint_block Σ' (map skeleton_def defs) = Some (kn, mib', u, prefix)) ->
  check_uniform_scopes Σ defs -> check_uniform_scopes Σ' defs.
Proof.
  unfold check_uniform_scopes.
  destruct (recover_fixpoint_block Σ (map skeleton_def defs)) as [[[[kn mib] u] prefix]|];
    [|discriminate].
  intros recovered. destruct (recovered _ _ _ _ eq_refl) as [mib' ->]. auto.
Qed.

Lemma check_uniform_scopes_raise Σ defs defs' :
  raised_mfix defs defs' -> check_uniform_scopes Σ defs -> check_uniform_scopes Σ defs'.
Proof.
  intros raised. unfold check_uniform_scopes. rw -(raised_mfix_skeleton _ _ raised).
  destruct (recover_fixpoint_block Σ (map skeleton_def defs)) as [[[[kn mib] u] prefix]|];
    [|auto].
  apply Descent.andb_preserves; [|now apply check_recursive_app_syntax_raise].
  induction raised as [|d d' ds ds' [->|[upper ->]] rel ih];
    cbn [forallb]; [auto| |rw check_uniform_arguments_raise].
  all: apply Descent.andb_preserves; auto.
Qed.

Lemma check_uniform_scopes_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_uniform_scopes Σ defs -> check_uniform_scopes Σ defs'.
Proof.
  intros names. inversion names; subst.
  match goal with hm : eq_mfixpoint _ _ _ _ |- _ => rename hm into paired end.
  unfold check_uniform_scopes.
  have head : recover_fixpoint_block Σ (map skeleton_def defs) =
      recover_fixpoint_block Σ (map skeleton_def defs').
  { destruct paired as [|d d' ds ds' [ty [_ [[r] _]]] tail]; [reflexivity|].
    cbn [map]. apply recover_fixpoint_block_names;
      cbn [skeleton_def map_def_su dtype rarg]; [now apply E.nl_skeleton_upto_names|exact r]. }
  rw -head.
  destruct (recover_fixpoint_block Σ (map skeleton_def defs)) as [[[[kn mib] u] prefix]|];
    [|discriminate].
  apply Descent.andb_preserves; [|now eapply check_recursive_app_syntax_names].
  clear names head.
  induction paired as [|d d' ds ds' [ty [_ [[r] _]]] tail ih]; [auto|].
  cbn [forallb]. apply Descent.andb_preserves; [|exact ih].
  now apply check_uniform_arguments_names.
Qed.

Lemma check_uniform_scopes_instance Σ defs v :
  check_uniform_scopes Σ defs -> check_uniform_scopes Σ (subst_instance_mfix defs v).
Proof.
  unfold check_uniform_scopes. rw skeleton_subst_instance_mfix.
  destruct (map skeleton_def defs) as [|d ds] eqn:sk; [discriminate|].
  destruct (recover_fixpoint_block Σ (d :: ds)) as [[[[kn mib] u] prefix]|] eqn:found;
    [|discriminate].
  change (subst_instance_mfix (d :: ds) v) with
    (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) d ::
      subst_instance_mfix ds v).
  rw (recover_fixpoint_block_instance _ _ _ _ _ _ _ v _ found).
  cbn [subst_instance_prefix prefix_uniform prefix_nfixed]. rw length_map.
  apply Descent.andb_preserves; [|now apply check_recursive_app_syntax_instance].
  unfold subst_instance_mfix. rw forallb_map. clear sk found.
  induction defs; cbn [forallb]; [auto|].
  apply Descent.andb_preserves; [|exact IHdefs].
  now rw check_uniform_arguments_instance.
Qed.

Lemma check_uniform_scopes_inst Σ defs σ :
  check_uniform_scopes Σ defs -> check_uniform_scopes Σ (inst_mfix defs σ).
Proof.
  unfold check_uniform_scopes. rw skeleton_inst_mfix.
  set σ' := fun i => annotation_skeleton (σ i).
  destruct (map skeleton_def defs) as [|d ds] eqn:sk; [discriminate|].
  destruct (recover_fixpoint_block Σ (d :: ds)) as [[[[kn mib] u] prefix]|] eqn:found;
    [|discriminate].
  change (inst_mfix (d :: ds) σ') with
    (map_def (inst σ') (inst (up #|d :: ds| σ')) d ::
      map (map_def (inst σ') (inst (up #|d :: ds| σ'))) ds).
  rw (recover_fixpoint_block_inst _ _ _ _ _ _ _ _ _ _ found).
  cbn [inst_prefix prefix_uniform prefix_nfixed]. rw length_map.
  apply Descent.andb_preserves; [|now apply check_recursive_app_syntax_inst].
  unfold inst_mfix. rw forallb_map. clear sk found.
  set n := #|defs|. induction defs; cbn [forallb]; [auto|].
  apply Descent.andb_preserves; [now apply check_uniform_arguments_inst|exact IHdefs].
Qed.

Lemma check_uniform_scopes_rename Σ defs f :
  check_uniform_scopes Σ defs -> check_uniform_scopes Σ (rename_mfix defs f).
Proof.
  have same : rename_mfix defs f = inst_mfix defs (ren f).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro d.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intros i. symmetry. apply ren_shiftn. }
  rw same. exact (check_uniform_scopes_inst _ _ _).
Qed.

Lemma check_entry_case_inst Σ nfix ds nfixed propositional expected Δ Δ' σ t :
  0 < #|Δ| + nfix -> map snd Δ = map snd Δ' ->
  check_entry_case nfix ds nfixed propositional Σ expected Δ t ->
  check_entry_case nfix ds nfixed propositional Σ expected Δ' (inst (up (#|Δ| + nfix) σ) t).
Proof.
  intros bound tags. destruct t; cbn; try discriminate. destruct t; cbn; try discriminate.
  destruct n; [|discriminate].
  move/andP=> [/andP [/andP [/andP [/andP [ind sort] pars] indices] ret] branches].
  assert (frozen : up (#|Δ| + nfix) σ 0 = tRel 0).
  { unfold up. destruct (Nat.leb_spec (#|Δ| + nfix) 0); [lia|reflexivity]. }
  rw frozen. cbn.
  apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|]|].
  - exact ind.
  - exact sort.
  - rw forallb_map. apply forallb_forall. intros x member.
    have hx := proj1 (forallb_forall _ _) pars x member.
    rw -(PremBody.check_annotated_body_inst nfix ds nfixed propositional x σ Δ Δ' [] tags). exact hx.
  - rw forallb_map. apply forallb_forall. intros x member.
    have hx := proj1 (forallb_forall _ _) indices x member.
    rw -(PremBody.check_annotated_body_inst nfix ds nfixed propositional x σ Δ Δ' [] tags). exact hx.
  - rw Descent.guard_inst_up_add.
    have h := PremBody.check_annotated_body_inst nfix ds nfixed propositional (preturn p) σ
      (tag_context NotSubterm (pcontext p) ++ Δ)
      (tag_context NotSubterm (pcontext p) ++ Δ') [] ltac:(now rw !map_app tags).
    rw length_app Descent.tag_context_length -Nat.add_assoc in h. now rw -h.
  - rw mapi_map. revert branches. eapply Descent.forallb_mapi_preserves.
    + apply In_All. intros. exact I.
    + intros br _ k. unfold check_branch. cbn. rw Descent.guard_inst_up_add.
      have h := PremBody.check_annotated_body_inst nfix ds nfixed propositional (bbody br) σ
        (tag_branch_context Σ indn k StrictSubterm (bcontext br) ++ Δ)
        (tag_branch_context Σ indn k StrictSubterm (bcontext br) ++ Δ') []
        ltac:(now rw !map_app tags).
      rw length_app Descent.tag_branch_context_length -Nat.add_assoc in h. now rw -h.
Qed.


Import PCUICFixPremGuardLemmas.AnnotationScopes.

Lemma entry_domain_inst depth nfix σ A :
  annotation_free_vars true (fun i => (i <? depth) || (depth + nfix <=? i)) A ->
  annotation_free_vars true (fun i => (i <? depth) || (depth + nfix <=? i))
    (inst (up (depth + nfix) σ) A).
Proof.
  eapply annotation_vars_inst.
  intros mode i accepted. unfold up.
  destruct (Nat.leb_spec (depth + nfix) i).
  - rw annotation_vars_rename.
    erewrite annotation_vars_ext; [apply annotation_vars_all|].
    intros j. unfold Basics.compose.
    have above : (depth + nfix <=? depth + nfix + j) = true by (apply Nat.leb_le; lia).
    now rw above orb_true_r.
  - destruct mode; cbn in *; [now rw (proj2 (Nat.leb_gt _ _) H)|exact accepted].
Qed.

Lemma check_annotated_definition_inst Σ nfix ds nfixed propositional expected remaining :
  forall t σ Δ Δ',
    map snd Δ = map snd Δ' ->
    (remaining = 0 -> 0 < #|Δ| + nfix) ->
    check_annotated_definition nfix ds nfixed propositional Σ expected Δ remaining t ->
    check_annotated_definition nfix ds nfixed propositional Σ expected Δ' remaining
      (inst (up (#|Δ| + nfix) σ) t).
Proof.
  intro t. induction t in remaining |- *; intros σ Δ Δ' tags positive;
    cbn [check_annotated_definition inst]; try discriminate.
  - now apply IHt.
  - destruct remaining; [discriminate|].
    move/andP=> [/andP [domain codomain] rest].
    have len := Descent.context_tags_length _ _ tags.
    apply/andP; split; [apply/andP; split|].
    + rewrite -len. now apply entry_domain_inst.
    + rw Descent.guard_inst_up_add.
      have same := PremBody.check_annotated_body_inst nfix ds nfixed propositional
        t2 σ (Δ ,, (vass na sA t1, NotSubterm))
        (Δ' ,, (vass na sA (inst (up (#|Δ| + nfix) σ) t1), NotSubterm))
        [] ltac:(cbn; now rw tags).
      exact (eq_ind _ is_true codomain _ same).
    + rewrite Descent.guard_inst_up_add.
      set (structural_tag := match remaining with 0 => LargeSubterm | S _ => NotSubterm end) in *.
      exact (IHt3 remaining σ (Δ ,, (vass na sA t1, structural_tag))
        (Δ' ,, (vass na sA (inst (up (#|Δ| + nfix) σ) t1), structural_tag))
        ltac:(cbn; now rw tags) ltac:(cbn; lia) rest).
  - destruct remaining; [|discriminate].
    exact (check_entry_case_inst Σ nfix ds nfixed propositional expected Δ Δ' σ _
      (positive eq_refl) tags).
  - move/andP=> [arity rest]. apply/andP; split.
    + now rw -(PremBody.check_annotated_body_inst nfix ds nfixed propositional t1 σ Δ Δ' [] tags).
    + now apply IHt2.
Qed.

Lemma check_entry_case_signature Σ nfix defs defs' nfixed propositional expected Δ body :
  map rarg defs = map rarg defs' ->
  check_entry_case nfix defs nfixed propositional Σ expected Δ body =
  check_entry_case nfix defs' nfixed propositional Σ expected Δ body.
Proof.
  intros signature. destruct body; try reflexivity.
  match goal with scrutinee : term |- _ => destruct scrutinee end;
    cbn [check_entry_case]; try reflexivity.
  destruct n; cbn [check_entry_case]; try reflexivity.
  assert (pars : forallb (fun t => check_annotated_body nfix defs nfixed propositional Δ t [])
      p.(pparams) =
    forallb (fun t => check_annotated_body nfix defs' nfixed propositional Δ t [])
      p.(pparams)).
  { apply forallb_ext. intros argument. now apply PremBody.check_annotated_body_signature. }
  assert (indices : forallb (fun t => check_annotated_body nfix defs nfixed propositional Δ t [])
      p.(pindices) =
    forallb (fun t => check_annotated_body nfix defs' nfixed propositional Δ t [])
      p.(pindices)).
  { apply forallb_ext. intros argument. now apply PremBody.check_annotated_body_signature. }
  rw pars indices (PremBody.check_annotated_body_signature _ _ _ _ _ p.(preturn) signature _ _).
  f_equal. unfold mapi. generalize 0 at 1 2.
  induction brs as [|br branches ih]; intros position; cbn; [reflexivity|].
  unfold check_branch at 1 2. now rw (PremBody.check_annotated_body_signature _ _ _ _ _ br.(bbody) signature _ _) ih.
Qed.

Lemma check_annotated_definition_signature Σ nfix defs defs' nfixed propositional expected Δ recarg body :
  map rarg defs = map rarg defs' ->
  check_annotated_definition nfix defs nfixed propositional Σ expected Δ recarg body =
  check_annotated_definition nfix defs' nfixed propositional Σ expected Δ recarg body.
Proof.
  intros signature. induction body in recarg, Δ |- *; cbn [check_annotated_definition]; try reflexivity.
  - apply IHbody.
  - destruct recarg; [reflexivity|].
    now rw (PremBody.check_annotated_body_signature _ _ _ _ _ body2 signature _ _) IHbody3.
  - destruct recarg; [now apply check_entry_case_signature|reflexivity].
  - now rw (PremBody.check_annotated_body_signature _ _ _ _ _ body1 signature _ _) IHbody2.
Qed.

Lemma check_annotated_block_inst Σ defs σ :
  check_annotated_block Σ defs -> check_annotated_block Σ (inst_mfix defs σ).
Proof.
  unfold check_annotated_block.
  destruct defs as [|d defs]; [discriminate|].
  set (block := d :: defs).
  set (signature := map_def annotation_skeleton id : def sort term -> def sort term).
  set (transform := map_def (inst σ) (inst (up #|block| σ)) : def sort term -> def sort term).
  change (inst_mfix block σ) with (map transform block).
  fold signature. fold block.
  destruct (recover_fixpoint_block Σ (map signature block))
     as [[[[kn mib] u] prefix]|] eqn:recovered; [|discriminate].
  have signature_inst x : signature (transform x) =
    map_def (inst (fun i => annotation_skeleton (σ i))) (inst (up #|block| σ)) (signature x).
  { destruct x; unfold signature, transform, map_def, map_def_su; cbn.
    now rw annotation_skeleton_inst. }
  have target : recover_fixpoint_block Σ (map signature (map transform block)) =
     Some (kn, mib, u, inst_prefix (fun i => nl (annotation_skeleton (σ i))) prefix).
  { change (map signature (map transform block)) with
       (signature (transform d) :: map signature (map transform defs)).
    rw signature_inst. eapply recover_fixpoint_block_inst. exact recovered. }
  rw target length_map. cbn [inst_prefix prefix_nfixed prefix_uniform]. rw length_map.
  move/andP=> [sorts bodies]. apply/andP; split.
  - unfold check_common_result_class in *.
    eapply T.check_block_sorts_inst; [intros; reflexivity|exact sorts].
  - move: bodies. unfold mapi. apply mapi_forallb2_transport.
    intros i x component. move/andP=> [/andP [prefix_ok uniform] body].
    apply/andP; split; [apply/andP; split|].
    + rw signature_inst. now apply check_fixpoint_prefix_inst.
    + now apply check_uniform_arguments_inst.
    + destruct (fix_telescope_propositional (S x.(rarg)) x.(dtype)) as [result|] eqn:read;
        [|discriminate].
      move/andP: body=> [entry_lifts body].
      unfold transform at 1 2. cbn [map_def map_def_su rarg dtype dbody].
      rw (T.fix_telescope_propositional_inst _ _ _ _ read).
      apply/andP; split.
      { eapply check_entry_lifts_inst. exact entry_lifts. }
      have same : map rarg block = map rarg (map transform block) by now rw map_map.
      (* The recursive binder positions are preserved by substitution. *)
      rw -(check_annotated_definition_signature _ _ _ _ _ _ _ _ _ _ same).
      exact (check_annotated_definition_inst Σ #|block| block prefix.(prefix_nfixed)
        result (mkInd kn i) (S x.(rarg)) x.(dbody) σ [] [] eq_refl ltac:(discriminate) body).
Qed.

Lemma check_entry_case_environment Σ Σ' nfix defs nfixed propositional expected Δ t :
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  check_entry_case nfix defs nfixed propositional Σ expected Δ t ->
  check_entry_case nfix defs nfixed propositional Σ' expected Δ t.
Proof.
  intros branches. destruct t; try solve [auto].
  match goal with scrutinee : term |- _ => destruct scrutinee end;
    cbn [check_entry_case]; try solve [auto].
  destruct n; cbn [check_entry_case]; try solve [auto].
  apply Descent.andb_preserves; [tauto|].
  apply Descent.forallb_mapi_preserves with (P := fun _ => True).
  - apply In_All. intros. exact I.
  - intros br _ k. unfold check_branch.
    apply PremBody.check_annotated_body_mono.
    apply Descent.context_le_app; [|apply Descent.context_le_refl].
    apply Descent.tag_branch_context_mono; [exact branches|reflexivity].
Qed.

Lemma check_annotated_definition_environment Σ Σ' nfix defs nfixed propositional expected Δ rarg body :
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  check_annotated_definition nfix defs nfixed propositional Σ expected Δ rarg body ->
  check_annotated_definition nfix defs nfixed propositional Σ' expected Δ rarg body.
Proof.
  intros branches. induction body in rarg, Δ |- *; cbn [check_annotated_definition];
    try solve [intro accepted; exact accepted].
  - apply IHbody.
  - destruct rarg; [tauto|].
    apply Descent.andb_preserves; [tauto|apply IHbody3].
  - destruct rarg; [now apply check_entry_case_environment|tauto].
  - apply Descent.andb_preserves; [tauto|apply IHbody2].
Qed.

Lemma check_annotated_block_environment_mono Σ Σ' defs :
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  (forall kn mib u prefix,
    recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs) = Some (kn, mib, u, prefix) ->
    exists mib', recover_fixpoint_block Σ' (map (map_def annotation_skeleton id) defs) = Some (kn, mib', u, prefix) /\
      guard_block_skeleton mib = guard_block_skeleton mib') ->
  check_annotated_block Σ defs -> check_annotated_block Σ' defs.
Proof.
  intros branches recovery. unfold check_annotated_block.
  destruct (recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs))
    as [[[[kn mib] u] prefix]|]; [|discriminate].
  destruct (recovery _ _ _ _ eq_refl) as [mib' [target blocks]].
  rw target. apply Descent.andb_preserves; [tauto|].
  have components := f_equal ind_bodies blocks.
  cbn [guard_block_skeleton ind_bodies] in components.
  generalize (mapi (fun i d => (i,d)) defs).
  revert components. generalize mib.(ind_bodies), mib'.(ind_bodies).
  intros cs cs' annotations ds.
  induction ds as [|[i d] ds ih] in cs, cs', annotations |- *;
    destruct cs as [|c cs], cs' as [|c' cs']; cbn [forallb2 map] in *;
    try discriminate; try reflexivity.
  have head := f_equal (hd (guard_inductive_skeleton c)) annotations.
  have tail := f_equal (@tl one_inductive_body) annotations.
  cbn [hd tl] in head,tail.
  apply Descent.andb_preserves; [|now apply ih].
  unfold check_fixpoint_prefix at 1 2.
  rw (read_prefix_environment _ _ _ _ _ _ blocks head).
  apply Descent.andb_preserves; [tauto|].
  destruct (fix_telescope_propositional _ _) as [propositional|]; [|auto].
  apply Descent.andb_preserves; [tauto|].
  now apply check_annotated_definition_environment.
Qed.

Theorem check_annotated_block_reannotation Σ Σ' defs :
  guard_annotation_lookup_agreement Σ Σ' ->
  (forall ci k, recursive_branch_selection Σ ci k = [] \/
    recursive_branch_selection Σ ci k = recursive_branch_selection Σ' ci k) ->
  check_annotated_block Σ defs -> check_annotated_block Σ' defs.
Proof.
  intros same branches. apply check_annotated_block_environment_mono.
  - exact branches.
  - intros. now eapply recover_fixpoint_block_environment.
Qed.

Theorem check_annotated_block_extends Σ Σ' defs :
  lookup_agree Σ Σ' -> check_annotated_block Σ defs -> check_annotated_block Σ' defs.
Proof.
  intros [_ lookup _ _]. apply check_annotated_block_reannotation.
  - intros kn decl found. exists decl. split; [now apply lookup|reflexivity].
  - now apply Descent.recursive_branch_selection_extends.
Qed.

Theorem check_annotated_block_complete (Σ : global_env_ext) kn md defs :
  check_annotated_block (arities_env Σ kn md).1 defs -> check_annotated_block Σ.1 defs.
Proof.
  apply check_annotated_block_environment_mono.
  - intros ci k. unfold recursive_branch_selection, arities_env, lookup_env, add_global_decl; cbn.
    destruct (ci.(ci_ind).(inductive_mind) == kn).
    + left. apply Descent.recursive_branch_selection_arities.
    + right. reflexivity.
  - intros block mib u prefix recovery. exists mib. split; [|reflexivity].
    now apply (recover_fixpoint_block_complete _ _ _ _ _ _ _ _ recovery).
Qed.

Lemma mapi_forallb2_paired {A B C : Type} (P : A -> B -> Type)
    (p : nat -> A -> C -> bool) (q : nat -> B -> C -> bool) xs ys
    (paired : All2 P xs ys) :
  (forall i x y c, P x y -> p i x c -> q i y c) ->
  forall cs start,
    forallb2 (fun '(i,x) c => p i x c) (mapi_rec (fun i x => (i,x)) xs start) cs ->
    forallb2 (fun '(i,y) c => q i y c) (mapi_rec (fun i y => (i,y)) ys start) cs.
Proof.
  intros preserves. induction paired as [|x y xs ys same paired ih];
    intros cs start; destruct cs as [|c cs]; cbn; try solve [auto].
  apply Descent.andb_preserves; [now apply preserves|apply ih].
Qed.

Lemma check_annotated_block_raise Σ defs defs' :
  raised_mfix defs defs' ->
  check_annotated_block Σ defs -> check_annotated_block Σ defs'.
Proof.
  intros raised. unfold check_annotated_block.
  assert (recovery : recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs) =
      recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs')).
  { destruct raised as [|d d' ds ds' [->|[upper ->]] rel]; reflexivity. }
  rw -recovery. clear recovery.
  destruct (recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs))
    as [[[[kn mib] u] prefix]|]; [|discriminate].
  apply Descent.andb_preserves.
  - unfold check_common_result_class.
    eapply T.check_block_sorts_raise; [intros; reflexivity|intros; reflexivity|exact raised].
  - have count : #|defs| = #|defs'| by now apply Forall2_length in raised.
    have signature : map rarg defs = map rarg defs'.
    { clear count. induction raised as [|d d' ds ds' [->|[upper ->]] rel ih];
        cbn; now rw ?ih. }
    rw -count. set (nfix := #|defs|). unfold mapi.
    have check_signature := check_annotated_definition_signature Σ nfix defs defs'
      prefix.(prefix_nfixed).
    eapply mapi_forallb2_paired with
      (P := fun (d d' : def sort term) => d' = d \/ exists upper, d' = up_def upper d).
    { eapply Forall2_All2; [exact raised|tauto]. }
    intros position d d' component [->|[upper ->]].
    + apply Descent.andb_preserves; [tauto|].
      destruct (fix_telescope_propositional _ _) as [propositional|]; [|auto].
      now rw -(check_signature _ _ _ _ _ signature).
    + cbn [map_def map_def_su up_def annotation_skeleton rarg dtype dbody fix_telescope_propositional].
      rw check_uniform_arguments_raise.
      apply Descent.andb_preserves; [tauto|].
      destruct (fix_telescope_propositional _ _) as [propositional|]; [|auto].
      now rw -(check_signature _ _ _ _ _ signature).
Qed.

Import AnnotatedBody UniformScopes.

Lemma annotated_signature_instance v (d : def sort term) :
  map_def annotation_skeleton id (map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) d) =
  map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) (map_def annotation_skeleton id d).
Proof.
  destruct d; unfold map_def, map_def_su; simpl.
  now rw annotation_skeleton_subst_instance.
Qed.

Lemma check_annotated_block_instance
    Σ defs v :
  check_annotated_block Σ defs -> check_annotated_block Σ (subst_instance_mfix defs v).
Proof.
  unfold check_annotated_block.
  pose (transform := map_def_su (subst_instance_sort v) (subst_instance v) (subst_instance v) : def sort term -> def sort term).
  change (subst_instance_mfix defs v) with (map transform defs).
  have signatures :
    map (map_def annotation_skeleton id) (map transform defs) =
    map transform (map (map_def annotation_skeleton id) defs).
  { rw !map_map. apply map_ext. intro d. apply annotated_signature_instance. }
  rw signatures.
  destruct (map (map_def annotation_skeleton id) defs) as [|d rest] eqn:nonempty; [discriminate|].
  destruct (recover_fixpoint_block Σ (d :: rest)) as [[[[kn mib] u] prefix]|] eqn:found;
    [|discriminate].
  rw (recover_fixpoint_block_instance _ _ _ _ _ _ _ v _ found) length_map.
  apply Descent.andb_preserves.
  - unfold check_common_result_class.
    change (map transform defs) with (subst_instance_mfix defs v).
    apply T.check_block_sorts_instance. intros. reflexivity.
  - unfold mapi. apply mapi_forallb2_transport. intros i entry component.
    move/andP => [/andP [prefix_check uniform] body].
    apply/andP; split; [apply/andP; split|].
    + unfold transform. rw annotated_signature_instance.
      now apply check_fixpoint_prefix_instance.
    + cbn [transform subst_instance_prefix prefix_uniform prefix_nfixed]. rw length_map.
      now rw (check_uniform_arguments_instance _ _ _ v).
    + cbn [transform map_def_su rarg dtype dbody subst_instance_prefix prefix_nfixed].
      rw TelescopeSorts.fix_telescope_propositional_instance.
      destruct (fix_telescope_propositional (S entry.(rarg)) entry.(dtype)) as [propositional|]; [|discriminate].
      have args : map rarg defs = map rarg (map transform defs)
        by now rw map_map.
      rw check_entry_lifts_instance.
      rw -(check_annotated_definition_signature _ _ _ _ _ _ _ _ _ _ args).
      now rw -(annotated_definition_instance _ _ _ _ _ _ _ _ _ _ _ eq_refl).
Qed.

Lemma check_annotated_block_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_annotated_block Σ defs -> check_annotated_block Σ defs'.
Proof.
  intros names. inversion names; subst.
  match goal with hm : eq_mfixpoint _ _ _ _ |- _ => rename hm into paired end.
  unfold check_annotated_block.
  have recovery : recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs) =
      recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs').
  { destruct paired as [|d d' ds ds' [ty [_ [[recarg] _]]] tail]; [reflexivity|].
    cbn [map]. apply recover_fixpoint_block_names;
      cbn [map_def map_def_su dtype rarg]; [now apply E.nl_skeleton_upto_names|exact recarg]. }
  rw -recovery.
  destruct (recover_fixpoint_block Σ (map (map_def annotation_skeleton id) defs))
    as [[[[kn mib] u] prefix]|]; [|discriminate].
  apply Descent.andb_preserves.
  - unfold check_common_result_class.
    eapply T.check_block_sorts_names; [intros; reflexivity|exact names].
  - rw -(All2_length paired).
    have signature : map rarg defs = map rarg defs'.
    { apply All2_eq, All2_map.
      eapply All2_impl; [exact paired|]. intros d d' [_ [_ [[recarg] _]]]. exact (box recarg). }
    unfold mapi. eapply mapi_forallb2_paired; [exact paired|].
    intros i d d' component [ty [body [[recarg] _]]].
    have skty : nl (annotation_skeleton d.(dtype)) = nl (annotation_skeleton d'.(dtype))
      by now apply E.nl_skeleton_upto_names.
    rw (up_names_prefix mib component kn u prefix i (map_def annotation_skeleton id d)
      (map_def annotation_skeleton id d') skty recarg).
    move/andP => [/andP [shape uniform] checked]. apply/andP; split.
    { apply/andP; split; [exact shape|]. now apply (PCUICFixPremGuardLemmas.UniformScopes.check_uniform_arguments_names _ _ _ _ ty recarg). }
    rw -recarg -(T.fix_telescope_propositional_names _ _ _ _ ty).
    destruct (fix_telescope_propositional _ _) as [propositional|]; [|discriminate].
    move/andP: checked=> [entry_lifts checked]. apply/andP; split.
    { eapply check_entry_lifts_names; eassumption. }
    rw -(check_annotated_definition_signature Σ _ _ _ prefix.(prefix_nfixed) propositional _ _ _ _ signature).
    now rw -(annotated_definition_names Σ _ defs prefix.(prefix_nfixed) propositional _ _ _ _ [] [] eq_refl body).
Qed.

Local Lemma rename_mfix_inst mfix f : rename_mfix mfix f = inst_mfix mfix (ren f).
Proof.
  unfold rename_mfix, inst_mfix. apply map_ext. intro d. apply map_def_eq_spec.
  - apply rename_inst.
  - rw rename_inst. apply inst_ext. intros j. now rw ren_shiftn.
Qed.

Theorem prem_guard_checker_correct {cf : checker_flags} :
  @GuardCheckerCorrect cf prem_guard_checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ defs defs' raised. now apply check_annotated_block_raise.
    + intros Σ Γ defs defs' focus names. now apply (check_annotated_block_names _ _ _ focus).
    + intros Σ Σ' Γ defs extends. now apply check_annotated_block_extends.
    + intros Σ kn md Γ defs declared. now apply check_annotated_block_complete.
    + intros _ Σ Γ Γ' defs _. exact id.
    + intros _ Σ Γ defs v univs _. apply check_annotated_block_instance.
    + intros flags pc Σ wfΣ Γ Δ defs σ _. apply check_annotated_block_inst.
    + intros flags pc P Σ wfΣ Γ Δ defs f _. rw rename_mfix_inst.
      apply check_annotated_block_inst.
  - constructor; intros; contradiction.
  - constructor; try unfold GuardObligationsLookup; intros; reflexivity.
Qed.
