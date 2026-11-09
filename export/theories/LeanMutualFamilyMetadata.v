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
 LeanMutualRecursorMetadata LeanMutualReadbackTerm LeanMutualBack LeanMutualDone.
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
