(* Distributed under the terms of the MIT license. *)
(** Reference metadata can grow when temporary arities acquire constructors.
    Existing universe telescopes, member indices, and constructor names must
    remain valid. These frame lemmas do not assert that every translator update
    satisfies the relation; that is an import-wide invariant obligation. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonTerm LeanQuotient LeanTranslate
 LeanTranslateRun LeanBack LeanBackInj LeanNorm LeanMutualTranslate LeanMutualBack LeanMutualTranslateRun.
Import ListNotations.

Definition mutual_body_metadata (before after : Env.one_inductive_body) : Prop :=
 Env.ind_name before = Env.ind_name after /\
 forall j c, nth_error (Env.ind_ctors before) j = Some c ->
 exists c', nth_error (Env.ind_ctors after) j = Some c' /\ Env.cstr_name c = Env.cstr_name c'.

Definition mutual_decl_metadata (before after : Env.global_decl) : Prop :=
 match before,after with
 | Env.ConstantDecl c,Env.ConstantDecl c' => Env.cst_universes c = Env.cst_universes c'
 | Env.InductiveDecl mb,Env.InductiveDecl mb' =>
     Env.ind_universes mb = Env.ind_universes mb' /\
     Forall2 mutual_body_metadata (Env.ind_bodies mb) (Env.ind_bodies mb')
 | _,_ => False
 end.

Definition mutual_global_metadata (before after : genv) : Prop :=
 forall key d, KernameMap.find key before = Some d ->
 exists d', KernameMap.find key after = Some d' /\ mutual_decl_metadata d d'.

Definition mutual_back_metadata (before after : benv) : Prop :=
 mutual_global_metadata (bv_decls before) (bv_decls after).

Lemma mutual_body_metadata_refl b : mutual_body_metadata b b.
Proof. split; [reflexivity|]. intros j c selected. exists c. auto. Qed.
Lemma mutual_body_metadata_trans a b c :
 mutual_body_metadata a b -> mutual_body_metadata b c -> mutual_body_metadata a c.
Proof.
 intros [names ab] [names' bc]. split; [congruence|]. intros j x selected.
 destruct (ab j x selected) as [y [at_y named_y]].
 destruct (bc j y at_y) as [z [at_z named_z]]. exists z. split; congruence.
Qed.
Lemma mutual_decl_metadata_refl d : mutual_decl_metadata d d.
Proof. destruct d; cbn; [reflexivity|]. split; [reflexivity|].
 induction (Env.ind_bodies m); constructor; auto using mutual_body_metadata_refl. Qed.
Lemma mutual_decl_metadata_trans a b c :
 mutual_decl_metadata a b -> mutual_decl_metadata b c -> mutual_decl_metadata a c.
Proof.
 destruct a,b,c; cbn; try contradiction; [congruence|].
 intros [universes ab] [universes' bc]. split; [congruence|].
 exact (Forall2_trans _ _ mutual_body_metadata_trans _ _ _ ab bc).
Qed.
Lemma mutual_global_metadata_refl g : mutual_global_metadata g g.
Proof. intros key d found. exists d. auto using mutual_decl_metadata_refl. Qed.
Lemma mutual_global_metadata_trans a b c :
 mutual_global_metadata a b -> mutual_global_metadata b c -> mutual_global_metadata a c.
Proof.
 intros ab bc key d found. destruct (ab key d found) as [d' [found' related]].
 destruct (bc key d' found') as [d'' [found'' related']].
 exists d''. split; eauto using mutual_decl_metadata_trans.
Qed.

Lemma mutual_global_metadata_add g key d :
 (forall old, KernameMap.find key g = Some old -> mutual_decl_metadata old d) ->
 mutual_global_metadata g (KernameMap.add key d g).
Proof.
 intros compatible other old found.
 destruct (eqb_spec other key) as [same|different].
 - subst other. exists d. split; [|now apply compatible].
   rewrite KernameMapFact.F.add_o. destruct (KernameMapFact.F.eq_dec key key) as [same|bad]; [reflexivity|].
   exfalso. apply bad. pose proof (KernameComp.compare_sym key key) as symmetric.
   destruct (KernameComp.compare key key); cbn in symmetric; congruence.
 - exists old. split; [|apply mutual_decl_metadata_refl].
   rewrite KernameMapFact.F.add_o. destruct (KernameMapFact.F.eq_dec key other) as [same|bad]; [|exact found].
   apply kn_compare_eq in same. congruence.
Qed.
Lemma mutual_global_metadata_add_fresh g key d :
 KernameMap.find key g = None -> mutual_global_metadata g (KernameMap.add key d g).
Proof. intro absent. apply mutual_global_metadata_add. intros old found. congruence. Qed.

Lemma mutual_metadata_universes d d' :
 mutual_decl_metadata d d' -> decl_universes d = decl_universes d' /\ is_ind_decl d = is_ind_decl d'.
Proof. destruct d,d'; cbn; try contradiction; intuition congruence. Qed.

Lemma mutual_metadata_univ_arity G G' isind key mask n :
 mutual_back_metadata G G' -> univ_arity G isind key mask = Some n ->
 univ_arity G' isind key mask = Some n.
Proof.
 intros extends read. unfold univ_arity in *.
 destruct (lookup G key) as [d|] eqn:found; [|discriminate].
 destruct (extends key d found) as [d' [found' related]].
 pose proof (mutual_metadata_universes d d' related) as [universes kind].
 change (lookup G' key = Some d') in found'.
 rewrite found', <- universes, <- kind. exact read.
Qed.

Lemma mutual_metadata_member G G' ii mb b :
 mutual_back_metadata G G' -> mutual_block_member G ii = Some (mb,b) ->
 exists mb' b', mutual_block_member G' ii = Some (mb',b') /\ mutual_body_metadata b b'.
Proof.
 intros extends selected. apply mutual_block_member_spec in selected as [found at_b].
 destruct (extends _ _ found) as [d' [found' related]].
 destruct d'; [contradiction|]. destruct related as [universes bodies].
 destruct (Forall2_nth_error_Some _ _ bodies at_b) as [b' [at_b' metadata]].
 exists m,b'. split; [apply mutual_block_member_spec;auto|exact metadata].
Qed.
Lemma mutual_metadata_ind_name G G' ii n :
 mutual_back_metadata G G' -> mutual_ind_name G ii = Some n -> mutual_ind_name G' ii = Some n.
Proof.
 intros extends read. unfold mutual_ind_name in *.
 destruct (mutual_block_member G ii) as [[mb b]|] eqn:found; [|discriminate].
 destruct (mutual_metadata_member G G' ii mb b extends found) as [mb' [b' [found' [names ctors]]]].
 rewrite found'. cbn in *. now rewrite <- names.
Qed.
Lemma mutual_metadata_ctor_name G G' ii j n :
 mutual_back_metadata G G' -> mutual_ctor_name G ii j = Some n -> mutual_ctor_name G' ii j = Some n.
Proof.
 intros extends read. unfold mutual_ctor_name in *.
 destruct (mutual_block_member G ii) as [[mb b]|] eqn:found; [|discriminate].
 cbn [snd] in read.
 destruct (nth_error (Env.ind_ctors b) j) as [c|] eqn:chosen; [|discriminate].
 destruct (mutual_metadata_member G G' ii mb b extends found) as [mb' [b' [found' [names ctors]]]].
 destruct (ctors j c chosen) as [c' [chosen' named]].
 rewrite found'. cbn. rewrite chosen'. cbn in *. now rewrite <- named.
Qed.
Lemma mutual_metadata_reference G G' be isind key u r :
 mutual_back_metadata G G' -> reference_of G be isind key u = Some r ->
 reference_of G' be isind key u = Some r.
Proof.
 intros extends read. unfold reference_of in *.
 destruct (decode_kn key) as [[[name mask] recursor]|]; [|discriminate].
 destruct (univ_arity G isind key mask) as [n|] eqn:arity; [|discriminate].
 rewrite (mutual_metadata_univ_arity G G' isind key mask n extends arity). exact read.
Qed.

Lemma mutual_arity_completion_metadata b ctors :
 Env.ind_ctors b = [] -> mutual_body_metadata b (mutual_finish_body b ctors).
Proof.
 intro empty. split; [reflexivity|]. intros j c selected. rewrite empty in selected.
 apply nth_error_In in selected. contradiction.
Qed.

Lemma mutual_omap_preserve {A B} (f g : A -> option B) xs :
 Forall (fun t => forall x, f t = Some x -> g t = Some x) xs ->
 forall ys, omap f xs = Some ys -> omap g xs = Some ys.
Proof.
 intro related. induction related as [|t ts item rest IH]; intros ys read; cbn [omap] in *.
 - exact read.
 - destruct (f t) as [x|] eqn:head; [|discriminate].
   destruct (omap f ts) as [tail|] eqn:tails; [|discriminate].
   inversion read; subst. rewrite (item x eq_refl), (IH tail eq_refl). reflexivity.
Qed.

Theorem mutual_metadata_read G G' be t :
 mutual_back_metadata G G' -> forall x,
 mutual_lean_of_term G be t = Some x -> mutual_lean_of_term G' be t = Some x.
Proof.
 intro extends. induction t using term_export_ind; intros x read;
 cbn [mutual_lean_of_term] in read |- *; try discriminate; try exact read.
 - destruct (mutual_lean_of_term G be t1) as [a|] eqn:arg; [|discriminate].
   destruct (mutual_lean_of_term G be t2) as [b|] eqn:body; [|discriminate].
   rewrite (IHt1 a eq_refl), (IHt2 b eq_refl). exact read.
 - destruct (mutual_lean_of_term G be t1) as [a|] eqn:arg; [|discriminate].
   destruct (mutual_lean_of_term G be t2) as [b|] eqn:body; [|discriminate].
   rewrite (IHt1 a eq_refl), (IHt2 b eq_refl). exact read.
 - destruct (mutual_lean_of_term G be t1) as [v|] eqn:value; [|discriminate].
   destruct (mutual_lean_of_term G be t2) as [a|] eqn:arg; [|discriminate].
   destruct (mutual_lean_of_term G be t3) as [b|] eqn:body; [|discriminate].
   rewrite (IHt1 v eq_refl), (IHt2 a eq_refl), (IHt3 b eq_refl). exact read.
 - destruct (mutual_lean_of_term G be t) as [f|] eqn:function; [|discriminate].
   destruct (omap (mutual_lean_of_term G be) args) as [xs|] eqn:arguments; [|discriminate].
   rewrite (IHt f eq_refl), (mutual_omap_preserve _ _ _ H xs arguments). exact read.
 - match type of read with context[decode_kn ?key] =>
     destruct (decode_kn key) as [[[name mask] recursor]|]; [|discriminate];
     destruct (reference_of G be false key u) as [[mask' levels]|] eqn:reference; [|discriminate];
     rewrite (mutual_metadata_reference G G' be false key u _ extends reference); exact read
   end.
 - destruct (mutual_ind_name G i) as [name|] eqn:named; [|discriminate].
   destruct (reference_of G be true (inductive_mind i) u) as [[mask levels]|] eqn:reference; [|discriminate].
   rewrite (mutual_metadata_ind_name G G' i name extends named),
    (mutual_metadata_reference G G' be true (inductive_mind i) u _ extends reference). exact read.
 - match type of read with context[mutual_ctor_name G ?ii ?index] =>
     destruct (mutual_ctor_name G ii index) as [name|] eqn:named; [|discriminate];
     destruct (reference_of G be true (inductive_mind ii) u) as [[mask levels]|] eqn:reference; [|discriminate];
     rewrite (mutual_metadata_ctor_name G G' ii index name extends named),
      (mutual_metadata_reference G G' be true (inductive_mind ii) u _ extends reference); exact read
   end.
 - destruct ci as [[key member] parameters relevance]. destruct member; [|discriminate].
   destruct brs as [|[ctx body] rest]; [discriminate|].
   destruct body; try discriminate. destruct rest; [|discriminate].
   destruct (negb (is_quot_kn key) && Nat.ltb n (List.length ctx)) eqn:valid; [|discriminate].
   destruct (mutual_ind_name G (mkInd key 0)) as [name|] eqn:named; [|discriminate].
   match type of read with context[mutual_lean_of_term G be ?scrutinee] =>
     destruct (mutual_lean_of_term G be scrutinee) as [value|] eqn:scrutinee_read; [|discriminate];
     assert (success : mutual_lean_of_term G' be scrutinee = Some value) by eauto;
     rewrite (mutual_metadata_ind_name G G' (mkInd key 0) name extends named), success; exact read
   end.
 - destruct p as [[key member] parameters field]. destruct member; [|discriminate].
   destruct (is_quot_kn key) eqn:quotient; [discriminate|].
   destruct (mutual_ind_name G (mkInd key 0)) as [name|] eqn:named; [|discriminate].
   destruct (mutual_lean_of_term G be t) as [scrutinee|] eqn:scrutinee_read; [|discriminate].
   rewrite (mutual_metadata_ind_name G G' (mkInd key 0) name extends named),
     (IHt scrutinee eq_refl). exact read.
Qed.

Lemma mutual_source_arity_completion ds groups env first params i arity ctors :
 mutual_arity_source ds groups env first params i arity ->
 mutual_body_metadata arity (mutual_finish_body arity ctors).
Proof.
 intro source. apply mutual_arity_completion_metadata.
 unfold mutual_arity_source in source.
 destruct source as [_ [_ [raw [annotated [g [binders facts]]]]]]. tauto.
Qed.

Lemma mutual_source_bodies_completion ds groups env first params members arities finished :
 Forall2 (mutual_arity_source ds groups env first params) members arities ->
 Forall2 (fun arity body => exists ctors, body = mutual_finish_body arity ctors) arities finished ->
 Forall2 mutual_body_metadata arities finished.
Proof.
 intros source complete. induction source in finished, complete |- *.
 - inversion complete. constructor.
 - inversion complete; subst. constructor; [|eauto].
   match goal with fact : exists ctors, _ = mutual_finish_body _ ctors |- _ =>
     destruct fact as [ctors ->]
   end. now apply (mutual_source_arity_completion ds groups env first params x).
Qed.

Lemma mutual_metadata_after_completion params count count_rec uctx arities finished :
 Forall2 mutual_body_metadata arities finished ->
 mutual_decl_metadata
   (Env.InductiveDecl {| Env.ind_finite := Finite; Env.ind_npars := count;
    Env.ind_npars_rec := count_rec; Env.ind_params := params; Env.ind_bodies := arities;
    Env.ind_universes := uctx; Env.ind_variance := None |})
   (Env.InductiveDecl {| Env.ind_finite := Finite; Env.ind_npars := count;
    Env.ind_npars_rec := count_rec; Env.ind_params := params; Env.ind_bodies := finished;
    Env.ind_universes := uctx; Env.ind_variance := None |}).
Proof. intro bodies. split; [reflexivity|exact bodies]. Qed.

Lemma mutual_metadata_state_add st key d :
 (forall old, KernameMap.find key (st_globals st) = Some old -> mutual_decl_metadata old d) ->
 mutual_global_metadata (st_globals st) (st_globals (add_global st key d)).
Proof. apply mutual_global_metadata_add. Qed.
Lemma mutual_metadata_state_push st key d :
 (forall old, KernameMap.find key (st_globals st) = Some old -> mutual_decl_metadata old d) ->
 mutual_global_metadata (st_globals st) (st_globals (push st key d)).
Proof. apply mutual_global_metadata_add. Qed.

Lemma mutual_metadata_family_completion G G' be t source ds groups env first params
 members arities finished key uctx count count_rec :
 Forall2 (mutual_arity_source ds groups env first params) members arities ->
 Forall2 (fun arity body => exists ctors, body = mutual_finish_body arity ctors) arities finished ->
 (forall old, KernameMap.find key (bv_decls G) = Some old -> old =
   Env.InductiveDecl {| Env.ind_finite := Finite; Env.ind_npars := count;
    Env.ind_npars_rec := count_rec; Env.ind_params := params; Env.ind_bodies := arities;
    Env.ind_universes := uctx; Env.ind_variance := None |}) ->
 bv_decls G' = KernameMap.add key
   (Env.InductiveDecl {| Env.ind_finite := Finite; Env.ind_npars := count;
    Env.ind_npars_rec := count_rec; Env.ind_params := params; Env.ind_bodies := finished;
    Env.ind_universes := uctx; Env.ind_variance := None |}) (bv_decls G) ->
 mutual_lean_of_term G be t = Some source -> mutual_lean_of_term G' be t = Some source.
Proof.
 intros arity_source completion prior updated read. eapply mutual_metadata_read; [|exact read].
 unfold mutual_back_metadata. rewrite updated. apply mutual_global_metadata_add.
 intros old found. rewrite (prior old found). apply mutual_metadata_after_completion.
 eapply mutual_source_bodies_completion; eassumption.
Qed.

Lemma mutual_source_inventory_arities ds groups env first owner params entries bodies :
 Forall2 (mutual_family_source ds groups env first owner params) entries bodies ->
 exists arities,
 Forall2 (fun entry arity => mutual_arity_source ds groups env first params (snd entry) arity) entries arities /\
 Forall2 mutual_body_metadata arities bodies.
Proof.
 intro source. induction source as [|entry body entries bodies family tail IH].
 - exists []. split; constructor.
 - destruct family as [arity [ctors [arity_source [constructor_source finished]]]].
   destruct IH as [arities [sources metadata]]. exists (arity::arities). split.
   + constructor; assumption.
   + constructor; [rewrite finished; now apply (mutual_source_arity_completion ds groups env first params (snd entry))|exact metadata].
Qed.

Definition mutual_emitted_metadata ds groups env uctx mask first members st : Prop :=
 exists params arities bodies earlier,
 st_decls st = (kn (xi_name first) mask,Env.InductiveDecl
   {| Env.ind_finite := Finite; Env.ind_npars := xi_nparams first;
    Env.ind_npars_rec := xi_nparams first; Env.ind_params := List.rev params;
    Env.ind_bodies := bodies; Env.ind_universes := uctx; Env.ind_variance := None |})::earlier /\
 Forall2 (fun entry arity => mutual_arity_source ds groups env first params (snd entry) arity)
   (combine (seq 0 (List.length members)) members) arities /\
 Forall2 mutual_body_metadata arities bodies.

Lemma mutual_emitted_block_metadata ds groups env uctx mask first members st :
 mutual_block_emitted ds groups env uctx mask first members st ->
 mutual_emitted_metadata ds groups env uctx mask first members st.
Proof.
 intros [params [bodies [earlier [declared [source recursion]]]]].
 destruct (mutual_source_inventory_arities ds groups env first (kn (xi_name first) mask) params
   _ _ source) as [arities [sources metadata]].
 exists params,arities,bodies,earlier. split; [exact declared|]. auto.
Qed.

Theorem mutual_build_inductive_metadata ds groups st env uctx mask first members :
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups))
   _ (mutual_build_inductive st env uctx mask first members)
   (okQ (mutual_emitted_metadata ds groups env uctx mask first members)).
Proof.
 eapply owp_mono. 2: apply mutual_build_inductive_source.
 intros result source. destruct result as [finished|err|err]; cbn [okQ] in *; try exact I.
 now apply mutual_emitted_block_metadata.
Qed.

Definition mutual_named_metadata (a b : kername * Env.global_decl) : Prop :=
 fst a = fst b /\ mutual_decl_metadata (snd a) (snd b).

Lemma mutual_global_metadata_parallel_add before after key d d' :
 mutual_global_metadata before after -> mutual_decl_metadata d d' ->
 mutual_global_metadata (KernameMap.add key d before) (KernameMap.add key d' after).
Proof.
 intros extends related other old found. rewrite KernameMapFact.F.add_o in found.
 destruct (KernameMapFact.F.eq_dec key other) as [same|different] eqn:choice.
 - inversion found; subst. exists d'. split; [|exact related].
   rewrite KernameMapFact.F.add_o,choice. reflexivity.
 - destruct (extends other old found) as [next [found' relation]].
   exists next. split; [|exact relation]. rewrite KernameMapFact.F.add_o,choice. exact found'.
Qed.

(** This is definitionally the fold step of [benv_of]; certificate maps do
    not enter reference observations, but remain unchanged by this proof. *)
Definition mutual_benv_step (G : benv) (entry : kername * Env.global_decl) : benv :=
 let '(k,d) := entry in
 {| bv_decls := KernameMap.add k d (bv_decls G);
    bv_certs := match is_ctor_params_cert k,decode_cert k with
    | true,Some (n,m) =>
      let key := cert_key (show_name n) m in
      KernameMap.add key
       (List.app (match KernameMap.find key (bv_certs G) with Some l => l | None => [] end) [(k,d)])
       (bv_certs G)
    | _,_ => bv_certs G end |}.

Lemma mutual_benv_fold_metadata xs ys : Forall2 mutual_named_metadata xs ys ->
 forall before after, mutual_back_metadata before after ->
 mutual_back_metadata (fold_left mutual_benv_step xs before) (fold_left mutual_benv_step ys after).
Proof.
 intro related. induction related as [|[key d] [key' d'] xs ys [same head] tail IH];
 intros before after extends; cbn [fold_left]; [exact extends|].
 cbn [fst snd] in same,head. subst key'. apply IH.
 now apply mutual_global_metadata_parallel_add.
Qed.

Theorem mutual_benv_metadata raw viewed :
 Forall2 mutual_named_metadata (Env.declarations raw) (Env.declarations viewed) ->
 mutual_back_metadata (benv_of raw) (benv_of viewed).
Proof.
 intro entries. unfold benv_of.
 change (mutual_back_metadata
  (fold_left mutual_benv_step (List.rev (Env.declarations raw))
   {| bv_decls := KernameMap.empty _; bv_certs := KernameMap.empty _ |})
  (fold_left mutual_benv_step (List.rev (Env.declarations viewed))
   {| bv_decls := KernameMap.empty _; bv_certs := KernameMap.empty _ |})).
 apply mutual_benv_fold_metadata; [now apply Forall2_rev|apply mutual_global_metadata_refl].
Qed.
