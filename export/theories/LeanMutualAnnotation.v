(* Distributed under the terms of the MIT license. *)
(** Annotation erasure commutes with the substitution used by native mutual
    recursion. This connects source unfolding to annotated recursive blocks. *)
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonTerm LeanQuotient LeanTranslate LeanBack LeanTranslateRun LeanMutualNativeFix.
Import ListNotations.

Lemma mutual_erase_anames names :
 map erase_aname (map erase_aname names) = map erase_aname names.
Proof. rewrite map_map. apply map_ext. intros [name relevance]. reflexivity. Qed.

Lemma mutual_erd_lift t : forall width depth,
 erd (lift width depth t) = erd (lift width depth (erd t)).
Proof.
 induction t using term_export_ind; intros width depth;
   cbn [lift erd map_predicate map_branch map_def dtype dbody dname rarg bcontext bbody];
   try reflexivity; try (now rewrite IHt); try (now rewrite IHt1, IHt2);
   try (now rewrite IHt1, IHt2, IHt3).
 - f_equal. rewrite !map_map. apply map_ext_in. intros x hx.
   apply Forall_forall with (x:=x) in H; [apply H|exact hx].
 - rewrite IHt. f_equal. rewrite !map_map. apply map_ext_in. intros x hx.
   apply Forall_forall with (x:=x) in H; [apply H|exact hx].
 - rewrite IHt0. f_equal. rewrite !map_map. apply map_ext_in. intros branch present.
   apply Forall_forall with (x:=branch) in H1; [|exact present].
   unfold Ast.map_branch. cbn [bcontext bbody].
   now rewrite length_map, mutual_erase_anames, H1.
 - rewrite !length_map. f_equal. rewrite !map_map. apply map_ext_in. intros d present.
   apply Forall_forall with (x:=d) in H; [|exact present]. destruct H as [types bodies].
   destruct d as [name ty body recursive]. cbn [map_def dname dtype dbody rarg erase_aname] in *.
   now rewrite types, bodies.
 - rewrite !length_map. f_equal. rewrite !map_map. apply map_ext_in. intros d present.
   apply Forall_forall with (x:=d) in H; [|exact present]. destruct H as [types bodies].
   destruct d as [name ty body recursive]. cbn [map_def dname dtype dbody rarg erase_aname] in *.
   now rewrite types, bodies.
 - rewrite IHt1, IHt2. f_equal. rewrite !map_map. apply map_ext_in. intros x hx.
   apply Forall_forall with (x:=x) in H; [apply H|exact hx].
Qed.

Lemma mutual_erd_mkApps f args :
 erd (mkApps f args) = mkApps (erd f) (map erd args).
Proof.
 destruct args as [|a args]; [reflexivity|]. destruct f; cbn [mkApps erd]; try reflexivity.
 now rewrite map_app.
Qed.

Lemma mutual_erd_subst t : forall values depth,
 erd (subst values depth t) = erd (subst (map erd values) depth (erd t)).
Proof.
 induction t using term_export_ind; intros values depth;
   cbn [subst erd map_predicate map_branch map_def dtype dbody dname rarg bcontext bbody];
   try reflexivity; try (now rewrite IHt); try (now rewrite IHt1, IHt2);
   try (now rewrite IHt1, IHt2, IHt3).
 - destruct (Nat.leb depth n); [|reflexivity]. rewrite nth_error_map.
   destruct (nth_error values (n-depth)); cbn [option_map erd];
     [apply mutual_erd_lift|now rewrite length_map].
 - f_equal. rewrite !map_map. apply map_ext_in. intros x hx.
   apply Forall_forall with (x:=x) in H; [apply H|exact hx].
 - rewrite (mutual_erd_mkApps (subst values depth t) (map (subst values depth) args)).
   rewrite (mutual_erd_mkApps (subst (map erd values) depth (erd t))
      (map (subst (map erd values) depth) (map erd args))).
   rewrite IHt. f_equal. rewrite !map_map. apply map_ext_in. intros x hx.
   apply Forall_forall with (x:=x) in H; [apply H|exact hx].
 - rewrite IHt0. f_equal. rewrite !map_map. apply map_ext_in. intros branch present.
   apply Forall_forall with (x:=branch) in H1; [|exact present].
   unfold Ast.map_branch. cbn [bcontext bbody].
   now rewrite length_map, mutual_erase_anames, H1.
 - rewrite !length_map. f_equal. rewrite !map_map. apply map_ext_in. intros d present.
   apply Forall_forall with (x:=d) in H; [|exact present]. destruct H as [types bodies].
   destruct d as [name ty body recursive]. cbn [map_def dname dtype dbody rarg erase_aname] in *.
   now rewrite types, bodies.
 - rewrite !length_map. f_equal. rewrite !map_map. apply map_ext_in. intros d present.
   apply Forall_forall with (x:=d) in H; [|exact present]. destruct H as [types bodies].
   destruct d as [name ty body recursive]. cbn [map_def dname dtype dbody rarg erase_aname] in *.
   now rewrite types, bodies.
 - rewrite IHt1, IHt2. f_equal. rewrite !map_map. apply map_ext_in. intros x hx.
   apply Forall_forall with (x:=x) in H; [apply H|exact hx].
Qed.

Lemma mutual_erd_subst_congruence values values' t t' depth :
 map erd values = map erd values' -> erd t = erd t' ->
 erd (subst values depth t) = erd (subst values' depth t').
Proof. intros samevalues samebody. rewrite (mutual_erd_subst t values depth).
 rewrite (mutual_erd_subst t' values' depth). now rewrite samevalues, samebody. Qed.

Definition mutual_erase_definition (d : def term) : def term :=
 {| dname := erase_aname (dname d); dtype := erd (dtype d);
    dbody := erd (dbody d); rarg := rarg d |}.

Lemma mutual_erd_walk definitions n :
 map erd (native_mutual_walk definitions n) =
 native_mutual_walk (map mutual_erase_definition definitions) n.
Proof.
 induction n; cbn [native_mutual_walk map erd]; [reflexivity|]. now rewrite IHn.
Qed.

Lemma mutual_erd_values definitions :
 map erd (native_mutual_values definitions) =
 native_mutual_values (map mutual_erase_definition definitions).
Proof. unfold native_mutual_values. rewrite length_map. apply mutual_erd_walk. Qed.

Definition mutual_unfold_definitions (definitions : list (def term)) (j : nat) :=
 match nth_error definitions j with
 | Some d => Some (rarg d, subst (native_mutual_values definitions) 0 (dbody d))
 | None => None
 end.

Theorem mutual_annotated_unfold definitions annotated j recursive body :
 map mutual_erase_definition annotated = map mutual_erase_definition definitions ->
 mutual_unfold_definitions definitions j = Some (recursive,body) ->
 exists annotated_body,
   mutual_unfold_definitions annotated j = Some (recursive,annotated_body) /\
   erd annotated_body = erd body.
Proof.
 intros same unfolded. unfold mutual_unfold_definitions in *.
 destruct (nth_error definitions j) as [d|] eqn:selected; [|discriminate].
 inversion unfolded; subst recursive body; clear unfolded.
 pose proof (f_equal (fun l => nth_error l j) same) as at_member.
 cbn beta in at_member. rewrite !nth_error_map, selected in at_member.
 destruct (nth_error annotated j) as [a|] eqn:selected_annotated; [|discriminate].
 cbn in at_member.
 assert (members : mutual_erase_definition a = mutual_erase_definition d) by congruence.
 pose proof (f_equal rarg members) as same_recursive.
 pose proof (f_equal dbody members) as same_body.
 cbn [mutual_erase_definition rarg dbody] in same_recursive, same_body.
 eexists. split; [now rewrite same_recursive|].
 apply mutual_erd_subst_congruence; [|exact same_body].
 rewrite !mutual_erd_values. now rewrite same.
Qed.

Lemma mutual_unfold_definitions_native definitions j :
 mutual_unfold_definitions definitions j = native_mutual_unfold definitions j.
Proof. unfold mutual_unfold_definitions, native_mutual_unfold. destruct nth_error; reflexivity. Qed.

Lemma mutual_annotated_fix_shape g group j annotated :
 annR g (tFix (native_mutual_definitions group) j) annotated ->
 rshb (tFix (native_mutual_definitions group) j) = true ->
 exists definitions, annotated = tFix definitions j /\
   map mutual_erase_definition definitions =
   map mutual_erase_definition (native_mutual_definitions group).
Proof.
 intros preserved supported. destruct (proj1 preserved supported) as [_ same].
 destruct annotated; cbn [erd] in same; try discriminate.
 match goal with
 | same : tFix ?left ?li = tFix ?right ?ri |- _ =>
     injection same as bodies indices; subst li; exists mfix; split; [reflexivity|exact bodies]
 end.
Qed.

Theorem mutual_annotated_native_unfold g group j key definition annotated :
 nth_error group j = Some (key,definition) ->
 annR g (tFix (native_mutual_definitions group) j) annotated ->
 rshb (tFix (native_mutual_definitions group) j) = true ->
 exists definitions body,
   annotated = tFix definitions j /\
   native_mutual_unfold definitions j = Some (rarg definition,body) /\
   erd body = erd (mutual_expand_refs (native_mutual_refs group)
     (native_mutual_values (native_mutual_definitions group)) 0 (dbody definition)).
Proof.
 intros selected preserved supported.
 destruct (mutual_annotated_fix_shape g group j annotated preserved supported)
   as [definitions [shape same]].
 pose proof (native_mutual_unfold_source group j key definition selected) as unfolded.
 rewrite <- mutual_unfold_definitions_native in unfolded.
 destruct (mutual_annotated_unfold _ _ _ _ _ same unfolded) as [body [unfolded' erased]].
 exists definitions, body. split; [exact shape|]. split; [|exact erased].
 now rewrite <- mutual_unfold_definitions_native.
Qed.

Lemma mutual_bind_isApp refs width depth t :
 isApp (mutual_bind_refs refs width depth t) = isApp t.
Proof.
 destruct t; cbn [mutual_bind_refs isApp]; try reflexivity.
 destruct mutual_ref_index; reflexivity.
Qed.

Lemma mutual_forallb_map {A B} (f : A -> B) P Q xs :
 Forall (fun x => P (f x) = Q x) xs -> forallb P (map f xs) = forallb Q xs.
Proof. induction 1; cbn; congruence. Qed.

Lemma mutual_bind_rshb refs t : forall width depth,
 rshb (mutual_bind_refs refs width depth t) = rshb t.
Proof.
 induction t using term_export_ind; intros width depth;
 cbn [mutual_bind_refs rshb]; try reflexivity;
 try (now rewrite IHt); try (now rewrite IHt1, IHt2);
 try (now rewrite IHt1, IHt2, IHt3).
 - rewrite mutual_bind_isApp, IHt.
   assert (lists : forallb rshb (map (mutual_bind_refs refs width depth) args) = forallb rshb args).
   { apply mutual_forallb_map. apply Forall_forall. intros x present.
     apply Forall_forall with (x:=x) in H; [apply H|exact present]. }
   rewrite lists. destruct args; reflexivity.
 - destruct mutual_ref_index; reflexivity.
 - rewrite IHt0. f_equal. apply mutual_forallb_map.
   apply Forall_forall. intros b present.
   apply Forall_forall with (x:=b) in H1; [cbn [bbody]; apply H1|exact present].
 - apply mutual_forallb_map. apply Forall_forall. intros d present.
   apply Forall_forall with (x:=d) in H; [|exact present]. destruct H as [types bodies]. cbn [map_def dtype dbody]. now rewrite types, bodies.
Qed.

Lemma native_mutual_rshb group j :
 Forall (fun entry => rshb (dtype (snd entry)) = true /\ rshb (dbody (snd entry)) = true) group ->
 rshb (tFix (native_mutual_definitions group) j) = true.
Proof.
 intro supported. cbn [native_mutual_definitions rshb]. apply forallb_forall.
 intros definition present. apply in_map_iff in present.
 destruct present as [entry [<- present]]. cbn [dtype dbody].
 apply Forall_forall with (x:=entry) in supported; [|exact present].
 rewrite mutual_bind_rshb. destruct supported as [types bodies]. now rewrite types, bodies.
Qed.
