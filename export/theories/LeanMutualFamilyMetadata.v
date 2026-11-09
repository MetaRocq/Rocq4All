(* Distributed under the terms of the MIT license. *)
(** Actual singleton and native mutual-family emission metadata. The results cover arbitrary
    universe masks and fixes the constructor inventory from the source. *)
From Stdlib Require Import List NArith Bool Lia.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanNormProps LeanReadbackTerm LeanBack LeanBackInj LeanMutualTranslate LeanMutualTranslateRun
 LeanMutualResolve LeanMutualRecursorMetadata LeanMutualReadbackTerm LeanMutualBack LeanMutualDone.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.

Definition family_constructor_names source body :=
 Forall2 (fun c cd => Env.cstr_name cd = show_name (xk_name c))
   (xi_ctors source) (Env.ind_ctors body).
Definition singleton_family_emitted (env : uenv) uctx mask source final :=
 exists mb body tail,
 st_decls final = (kn (xi_name source) mask,Env.InductiveDecl mb)::tail /\
 Env.ind_universes mb = uctx /\ Env.ind_bodies mb = [body] /\
 Env.ind_name body = show_name (xi_name source) /\ family_constructor_names source body.

Lemma singleton_constructor_done_declarations mask cs st :
 st_decls (fold_left (fun state c => set_done state
   (KernameSet.add (kn (xk_name c) mask) (st_done state))) cs st) = st_decls st.
Proof. induction cs in st |- *;cbn;[reflexivity|now rewrite IHcs]. Qed.

Section Builders.
Variables (ds : list xdecl) (groups : list (list xind)).
Let syms := symbol_table ds.
Local Abbreviation gwp := (@owp (fun _ => True) (graph (mutual_step syms groups))).
Lemma ordinary_constructor_name st env uctx mask key nparams params source :
 gwp (build_ctor env uctx mask key nparams params st source)
 (okQ (fun result => Env.cstr_name (fst result) = show_name (xk_name source))).
Proof.
 unfold build_ctor. apply mutual_gwp_any_then. intros [ty state].
 destruct negb;[exact I|]. apply mutual_gwp_any_then. intro state'.
 apply mutual_gwp_any_then. intro renamed. destruct (products renamed) as [decls result].
 apply mutual_gwp_any_then. intro fields. destruct negb;[exact I|].
 destruct (deapp result) as [head args]. apply mutual_gwp_any_then. intro accepted.
 apply mutual_gwp_any_then. intro indices. apply owp_mret. reflexivity.
Qed.
Theorem singleton_build_inductive_metadata st env uctx mask source :
 gwp (build_inductive st env uctx mask source)
 (okQ (singleton_family_emitted env uctx mask source)).
Proof.
 unfold build_inductive. apply mutual_gwp_any_then. intros [ty state].
 destruct (products ty) as [decls result]. destruct negb;[exact I|].
 apply mutual_gwp_any_then. intro sort. apply mutual_gwp_any_then. intro params.
 apply mutual_gwp_any_then. intro indices.
 apply owp_mbind. eapply owp_mono.
 2: { apply (mutual_gwp_smap ds groups _ (fun c cd => Env.cstr_name cd = show_name (xk_name c))).
      intros;apply ordinary_constructor_name. }
 intros [[ctors finished]|error|error] related;cbn [okQ] in *;try exact I.
 apply owp_mret. unfold singleton_family_emitted. rewrite singleton_constructor_done_declarations.
 do 3 eexists. split;[reflexivity|].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|exact related].
Qed.
End Builders.

(** A full source constructor inventory at a precise family/index, including
    the specialization's source universe arity. *)
Definition family_record_metadata mask source target record :=
 fst record = target.(inductive_mind) /\
 exists mb body, snd record = Env.InductiveDecl mb /\
 nth_error mb.(Env.ind_bodies) target.(inductive_ind) = Some body /\
 mutual_universe_arity mb.(Env.ind_universes) mask =
   done_source_arity (List.length (xi_univs source)) mask /\
 body.(Env.ind_name) = show_name (xi_name source) /\ family_constructor_names source body.

Lemma family_record_reference G mask source target key decl :
 family_record_metadata mask source target (key,decl) ->
 N.shiftr mask (N.of_nat (List.length (xi_univs source))) = 0%N ->
 lookup G key = Some decl ->
 univ_arity G true target.(inductive_mind) mask = Some (List.length (xi_univs source)) /\
 mutual_ind_name G target = Some (canon_name (xi_name source)) /\
 (forall k c, nth_error (xi_ctors source) k = Some c ->
 mutual_ctor_name G target k = Some (canon_name (xk_name c))).
Proof.
 intros [name [mb [body [same [at_body [arity [named constructors]]]]]]] bounded found.
 cbn [fst snd] in name,same. subst key decl.
 rewrite (done_source_arity_bounded _ _ bounded) in arity.
 split.
 - unfold univ_arity. rewrite found. cbn.
   unfold mutual_universe_arity in arity.
   destruct (Env.ind_universes mb) as [|[names constraints]];cbn in *;now rewrite arity.
 - split.
   + unfold mutual_ind_name,mutual_block_member. rewrite found,at_body. cbn. now rewrite named.
   + intros k c selected.
     destruct (Forall2_nth_error_Some k c constructors selected) as [out [at_ctor out_name]].
     unfold mutual_ctor_name,mutual_block_member. rewrite found,at_body. cbn. rewrite at_ctor.
     cbn. now rewrite out_name.
Qed.

Lemma family_source_inventory ds groups env first owner params j source body :
 mutual_family_source ds groups env first owner params (j,source) body ->
 List.length (xi_univs source) = List.length (xi_univs first) /\
 Env.ind_name body = show_name (xi_name source) /\ family_constructor_names source body.
Proof.
 intro related. split.
 - destruct related as [arity [ctors [arity_source rest]]].
   destruct arity_source as [parameters [same rest']]. now apply forallb2_length in same.
 - split.
   + exact (mutual_family_source_name _ _ _ _ _ _ (j,source) _ related).
   + exact (mutual_family_constructor_names _ _ _ _ _ _ (j,source) _ related).
Qed.
Lemma family_source_entry_lookup {A} (members : list A) j member :
 nth_error members j = Some member -> forall offset,
 nth_error (combine (seq offset (List.length members)) members) j = Some (offset+j,member).
Proof.
 induction members as [|head rest IH] in j |- *;destruct j;cbn;intro selected;
 try discriminate;intro offset.
 - inversion selected;subst. cbn. now rewrite Nat.add_0_r.
 - cbn. rewrite (IH _ selected (S offset)). now rewrite Nat.add_succ_r.
Qed.

Lemma family_context_arity ns mask env uctx :
 universe_context ns mask = IOk (env,uctx) ->
 mutual_universe_arity uctx mask = done_source_arity (List.length ns) mask.
Proof.
 intro context. pose proof (done_context_arity _ _ _ _ context) as arity.
 destruct (uctx_at _ _ _ _ context) as [cs [shape [constraints generated]]].
 rewrite generated,mutual_ugen_length in arity. exact arity.
Qed.

Theorem singleton_build_inductive_record ds groups st env uctx mask source :
 mutual_universe_arity uctx mask = done_source_arity (List.length (xi_univs source)) mask ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (build_inductive st env uctx mask source)
 (okQ (fun final => exists record, In record (st_decls final) /\
  family_record_metadata mask source (mkInd (kn (xi_name source) mask) 0) record)).
Proof.
 intro context. eapply owp_mono;[|apply singleton_build_inductive_metadata].
 intros [final|error|error] related;cbn [okQ] in *;try exact I.
 destruct related as [mb [body [tail [decls [universes [bodies [named constructors]]]]]]].
 exists (kn (xi_name source) mask,Env.InductiveDecl mb). split;[rewrite decls;now left|].
 split;[reflexivity|]. exists mb,body. split;[reflexivity|].
 split;[cbn;now rewrite bodies|]. split;[now rewrite universes|now split].
Qed.

Theorem native_build_inductive_member_record ds groups st env uctx mask first members j source :
 universe_context (xi_univs first) mask = IOk (env,uctx) ->
 nth_error members j = Some source ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (mutual_build_inductive st env uctx mask first members)
 (okQ (fun final => exists record, In record (st_decls final) /\
  family_record_metadata mask source (mkInd (kn (xi_name first) mask) j) record)).
Proof.
 intros context selected. eapply owp_mono;[|apply mutual_build_inductive_source].
 intros [final|error|error] related;cbn [okQ] in *;try exact I.
 destruct related as [params [bodies [tail [decls [related approved]]]]].
 pose proof (family_source_entry_lookup _ _ _ selected 0) as entry. cbn [Nat.add] in entry.
 destruct (Forall2_nth_error_Some j (j,source) related entry) as [body [at_body source_body]].
 destruct (family_source_inventory _ _ _ _ _ _ _ _ _ source_body) as [sizes [named constructors]].
 eexists. split;[rewrite decls;now left|]. split;[reflexivity|].
 do 2 eexists. split;[reflexivity|]. split;[exact at_body|].
 split;[cbn;rewrite sizes;eapply family_context_arity;exact context|now split].
Qed.

Lemma native_emitted_member_record ds groups env uctx mask first members final j source :
 universe_context (xi_univs first) mask = IOk (env,uctx) ->
 nth_error members j = Some source ->
 mutual_block_emitted ds groups env uctx mask first members final ->
 exists record, In record (st_decls final) /\
 family_record_metadata mask source (mkInd (kn (xi_name first) mask) j) record.
Proof.
 intros context selected [params [bodies [tail [decls [related approved]]]]].
 pose proof (family_source_entry_lookup _ _ _ selected 0) as entry. cbn [Nat.add] in entry.
 destruct (Forall2_nth_error_Some j (j,source) related entry) as [body [at_body source_body]].
 destruct (family_source_inventory _ _ _ _ _ _ _ _ _ source_body) as [sizes [named constructors]].
 eexists. split;[rewrite decls;now left|]. split;[reflexivity|].
 do 2 eexists. split;[reflexivity|]. split;[exact at_body|].
 split;[cbn;rewrite sizes;eapply family_context_arity;exact context|now split].
Qed.

(** The address chosen by [mutual_reference], also for singleton families.
    Defaults are immaterial for successfully resolved member references. *)
Definition family_reference_target groups source mask : inductive :=
 match mutual_group_for groups (xi_name source) with
 | Some (first::rest) => mkInd (kn (xi_name first) mask)
     (match mutual_member_index (xi_name source) (first::rest) with Some j => j | None => 0 end)
 | _ => mkInd (kn (xi_name source) mask) 0
 end.

Lemma family_member_index_complete members j source :
 NoDup (map (fun i => render_name (xi_name i)) members) ->
 nth_error members j = Some source ->
 mutual_member_index (xi_name source) members = Some j.
Proof.
 induction members as [|first rest IH] in j |- *;intros unique selected;
 destruct j;cbn in selected;try discriminate.
 - inversion selected;subst first. cbn [mutual_member_index].
   rewrite (proj2 (LeanNorm.name_eqb_eq _ _) eq_refl). reflexivity.
 - inversion unique as [|name names absent distinct];subst.
   cbn [mutual_member_index]. destruct name_eqb eqn:same.
   + apply LeanNorm.name_eqb_eq in same. exfalso. apply absent.
     apply in_map_iff. exists source. split;[now rewrite same|eapply nth_error_In;exact selected].
   + now rewrite (IH _ distinct selected).
Qed.

Lemma family_resolved_member_names_unique lines resolved groups members :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 In members groups -> NoDup (map (fun i => render_name (xi_name i)) members).
Proof.
 intros resolution unique registered.
 pose proof (mutual_resolved_registry_keys _ _ _ resolution unique) as keys.
 pose proof (LeanNormProps.NoDup_flat_map_in LeanNorm.xdecl_key
   (fun ms => List.rev (map XDInd ms)) (List.rev groups) members keys
   (proj1 (in_rev _ _) registered)) as distinct.
 cbn beta in distinct. rewrite map_rev,map_map in distinct. apply List.NoDup_rev in distinct.
 now rewrite List.rev_involutive in distinct.
Qed.

Definition family_registry_layout groups :=
 forall name members first j source,
 mutual_group_for groups name = Some members ->
 nth_i members 0 = IOk first -> nth_error members j = Some source -> forall mask,
 family_reference_target groups source mask = mkInd (kn (xi_name first) mask) j.

Lemma family_resolved_registry_layout lines resolved groups :
 mutual_resolve_lines rs_init [] lines = IOk (resolved,groups) ->
 NoDup (map name_key (LeanNorm.all_names (List.rev (rs_decls resolved)))) ->
 family_registry_layout groups.
Proof.
 intros resolution unique name members first j source found first_found selected mask.
 pose proof found as registered. apply List.find_some in registered as [registered _].
 assert (group_found : mutual_group_for groups (xi_name source) = Some members).
 { eapply mutual_resolved_group_member_lookup;
   [exact resolution|exact unique|exact registered|eapply nth_error_In;exact selected]. }
 pose proof (family_resolved_member_names_unique _ _ _ _ resolution unique registered) as distinct.
 pose proof (family_member_index_complete _ _ _ distinct selected) as index.
 apply nth_i_nth in first_found. unfold family_reference_target. rewrite group_found.
 destruct members as [|head rest];[discriminate|]. inversion first_found;subst head.
 now rewrite index.
Qed.

Lemma family_reference_target_singleton groups source mask :
 mutual_group_for groups (xi_name source) = None ->
 family_reference_target groups source mask = mkInd (kn (xi_name source) mask) 0.
Proof. intro absent. unfold family_reference_target. now rewrite absent. Qed.

Lemma family_reference_target_group groups source members first j mask :
 mutual_group_for groups (xi_name source) = Some members ->
 nth_i members 0 = IOk first ->
 mutual_member_index (xi_name source) members = Some j ->
 family_reference_target groups source mask = mkInd (kn (xi_name first) mask) j.
Proof.
 intros grouped head indexed. apply nth_i_nth in head.
 unfold family_reference_target. rewrite grouped.
 destruct members;[discriminate|]. inversion head;subst x. now rewrite indexed.
Qed.

Definition family_symbol source (constructor : option nat) :=
 match constructor with None => SymI source | Some k => SymK source k end.
Definition family_reference_value target constructor u :=
 match constructor with None => tInd target u | Some k => tConstruct target k u end.

(** Bounds and addresses follow from successful translation itself. In
    particular no mask bound or output metadata is required from the caller. *)
Lemma family_source_reference_address ds groups env name us source constructor t :
 symbol_of (symbol_table ds) name = IOk (family_symbol source constructor) ->
 mutual_source_reference (symbol_table ds) groups env name us = IOk t ->
 exists ss u,
 imap (level env) us = IOk ss /\
 List.length ss = List.length (xi_univs source) /\
 N.shiftr (sort_mask ss) (N.of_nat (List.length (xi_univs source))) = 0%N /\
 t = family_reference_value (family_reference_target groups source (sort_mask ss)) constructor u.
Proof.
 intros found.
 assert (family_name : constructor = None -> name = xi_name source).
 { intro family. subst constructor. symmetry. exact (proj2 (symbol_kinds ds name _ found)). }
 unfold mutual_source_reference. rewrite found.
 destruct constructor as [k|];cbn [family_symbol ibind].
 all: destruct (mutual_group_for groups (xi_name source)) as [members|] eqn:grouped.
 1,3: (
   destruct (nth_i members 0) as [first|error|error] eqn:head;cbn [ibind];try discriminate;
   destruct (mutual_member_index (xi_name source) members) as [j|] eqn:indexed;cbn [ibind];try discriminate;
   destruct (imap (level env) us) as [ss|error|error] eqn:levels;cbn [ibind];try discriminate;
   destruct (negb _ || _) eqn:valid;[discriminate|];
   apply orb_false_iff in valid as [arity limit];apply negb_false_iff,Nat.eqb_eq in arity;cbn [symbol_univs] in arity;
   destruct (instance_of ss) as [u|error|error] eqn:instance;cbn [ibind];try discriminate;
   intros [= <-];exists ss,u;split;[reflexivity|];split;[exact arity|];split;
   [rewrite <- arity;apply sort_mask_shiftr|
    unfold family_reference_value;now rewrite (family_reference_target_group _ _ _ _ _ _ grouped head indexed)]).
 all: cbn [tr];destruct (imap (level env) us) as [ss|error|error] eqn:levels;
 cbn [ibind];try discriminate.
 all: unfold tref;rewrite found;cbn [family_symbol ibind symbol_univs];
 destruct Nat.ltb;[discriminate|];destruct negb eqn:arity;[discriminate|];
 apply negb_false_iff,Nat.eqb_eq in arity;
 destruct (instance_of ss) as [u|error|error] eqn:instance;cbn [ibind];try discriminate;
 intros [= <-];exists ss,u;split;[reflexivity|];split;[exact arity|];split;
 [rewrite <- arity;apply sort_mask_shiftr|
  unfold family_reference_value;rewrite (family_reference_target_singleton _ _ _ grouped);
  try rewrite (family_name eq_refl);reflexivity].
Qed.

Corollary family_translated_reference_address ds groups before env name us source constructor t after :
 symbol_of (symbol_table ds) name = IOk (family_symbol source constructor) ->
 graph (mutual_step (symbol_table ds) groups) (CTranslate before env (XConst name us)) (IOk (t,after)) ->
 exists ss u,
 imap (level env) us = IOk ss /\
 List.length ss = List.length (xi_univs source) /\
 N.shiftr (sort_mask ss) (N.of_nat (List.length (xi_univs source))) = 0%N /\
 t = family_reference_value (family_reference_target groups source (sort_mask ss)) constructor u.
Proof.
 intros found executed. eapply family_source_reference_address;[exact found|].
 exact (mutual_translate_graph (symbol_table ds) groups _ _ _ _ _ executed).
Qed.

(** A cached member retains the inventory of the entire native block.
    Completion of the owner can therefore discharge a busy reference to any
    other member, without assuming that the member's done bit was observed. *)
Definition family_block_record_metadata groups mask source record :=
 family_record_metadata mask source (family_reference_target groups source mask) record /\
 forall members, mutual_group_for groups (xi_name source) = Some members ->
 forall member, In member members ->
 family_record_metadata mask member (family_reference_target groups member mask) record.

Lemma native_emitted_family_records ds groups env uctx mask first members final :
 universe_context (xi_univs first) mask = IOk (env,uctx) ->
 mutual_block_emitted ds groups env uctx mask first members final ->
 exists record, In record (st_decls final) /\
 forall j source, nth_error members j = Some source ->
 family_record_metadata mask source (mkInd (kn (xi_name first) mask) j) record.
Proof.
 intros context [params [bodies [tail [decls [related approved]]]]].
 eexists. split;[rewrite decls;now left|]. intros j source selected.
 pose proof (family_source_entry_lookup _ _ _ selected 0) as entry. cbn [Nat.add] in entry.
 destruct (Forall2_nth_error_Some j (j,source) related entry) as [body [at_body source_body]].
 destruct (family_source_inventory _ _ _ _ _ _ _ _ _ source_body) as [sizes [named constructors]].
 split;[reflexivity|]. do 2 eexists. split;[reflexivity|]. split;[exact at_body|].
 split;[cbn;rewrite sizes;eapply family_context_arity;exact context|now split].
Qed.
