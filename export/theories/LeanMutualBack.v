(* Distributed under the terms of the MIT license. *)
(** Indexed reverse references for experimental native mutual imports.
    This reader uses each member's stored source name; its correspondence
    lemmas require that metadata explicitly. It does not extend the normal
    reader or assert a full mutual environment/recursor round trip. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonTerm LeanAst LeanQuotient LeanNorm LeanTranslate LeanBack LeanTranslateRun TemplateContract LeanMutualNativeFix LeanMutualAnnotation.
From MetaRocq.Export Require LeanMutualResolve.
Import ListNotations.
Local Open Scope bs_scope.
Local Notation "x <- m ;; k" := (match m with Some x => k | None => None end)
  (at level 100, m at next level, right associativity, only parsing).

Definition mutual_block_member (G : benv) (ii : inductive) :
 option (Env.mutual_inductive_body * Env.one_inductive_body) :=
 match lookup G ii.(inductive_mind) with
 | Some (Env.InductiveDecl mb) =>
   b <- nth_error mb.(Env.ind_bodies) ii.(inductive_ind) ;; Some (mb,b)
 | _ => None
 end.

Definition mutual_ind_name (G : benv) (ii : inductive) : option lean_name :=
 pair <- mutual_block_member G ii ;; Some (name_of_string (Env.ind_name (snd pair))).

Definition mutual_ctor_name (G : benv) (ii : inductive) j : option lean_name :=
 pair <- mutual_block_member G ii ;;
 c <- nth_error (Env.ind_ctors (snd pair)) j ;;
 Some (name_of_string c.(Env.cstr_name)).

Fixpoint mutual_lean_of_term (G : benv) (be : back_env) (t : term) : option xexpr :=
  match t with
  | tRel i => Some (XBVar (N.of_nat i))
  | tSort s => option_map XSort (lean_of_sort be s)
  | tConst k u =>
    match decode_kn k with
    | Some (n, _, _) =>
      r <- reference_of G be false k u ;; Some (XConst (canon_name n) (snd r))
    | None => None
    end
  | tInd ii u =>
    n <- mutual_ind_name G ii ;; r <- reference_of G be true ii.(inductive_mind) u ;;
    Some (XConst n (snd r))
  | tConstruct ii j u =>
    n <- mutual_ctor_name G ii j ;; r <- reference_of G be true ii.(inductive_mind) u ;;
    Some (XConst n (snd r))
  | tApp f args =>
    f' <- mutual_lean_of_term G be f ;;
    args' <- omap (mutual_lean_of_term G be) args ;;
    Some (fold_left XApp args' f')
  | tProd na A B =>
    A' <- mutual_lean_of_term G be A ;; B' <- mutual_lean_of_term G be B ;;
    Some (XPi (name_of_binder na) A' B')
  | tLambda na A b =>
    A' <- mutual_lean_of_term G be A ;; b' <- mutual_lean_of_term G be b ;;
    Some (XLam (name_of_binder na) A' b')
  | tLetIn na v A b =>
    v' <- mutual_lean_of_term G be v ;; A' <- mutual_lean_of_term G be A ;;
    b' <- mutual_lean_of_term G be b ;;
    Some (XLet (name_of_binder na) A' v' b')
  | tProj {| proj_ind := {| inductive_mind := k; inductive_ind := 0 |}; proj_arg := j |} c =>
    (* [step_project] refuses the projections of [Quot] *)
    if is_quot_kn k then None else
    n <- mutual_ind_name G (mkInd k 0) ;; c' <- mutual_lean_of_term G be c ;; Some (XProj n (N.of_nat j) c')
  | tCase {| ci_ind := {| inductive_mind := k; inductive_ind := 0 |} |} p c
      [{| bcontext := bctx; bbody := tRel r |}] =>
    (* [step_project]'s elimination: one branch returning field
       [nf - 1 - r]; the predicate is derived data and is not read.  Not
       on [Quot]: the bodies of [Quot.lift] and [Quot.ind] contain such a
       case, and are checked as fixed terms instead. *)
    if negb (is_quot_kn k) && Nat.ltb r (List.length bctx) then
      n <- mutual_ind_name G (mkInd k 0) ;; c' <- mutual_lean_of_term G be c ;;
      Some (XProj n (N.of_nat (List.length bctx - 1 - r)) c')
    else None
  | _ => None
  end.


Lemma mutual_block_member_spec G ii mb b :
 mutual_block_member G ii = Some (mb,b) <->
 lookup G ii.(inductive_mind) = Some (Env.InductiveDecl mb) /\
 nth_error mb.(Env.ind_bodies) ii.(inductive_ind) = Some b.
Proof.
 unfold mutual_block_member. destruct (lookup G (inductive_mind ii)) as [[]|] eqn:found;
   try (split; [discriminate|intros [bad _];discriminate]).
 destruct (nth_error (Env.ind_bodies m) (inductive_ind ii)) eqn:selected.
 - split; [intros same; inversion same; subst; auto|]. intros [same lookup_b].
   inversion same; subst. congruence.
 - split; [discriminate|]. intros [same lookup_b]. inversion same; subst. congruence.
Qed.

Lemma mutual_ind_name_source G ii mb b n :
 lookup G ii.(inductive_mind) = Some (Env.InductiveDecl mb) ->
 nth_error mb.(Env.ind_bodies) ii.(inductive_ind) = Some b ->
 b.(Env.ind_name) = show_name n -> mutual_ind_name G ii = Some (canon_name n).
Proof.
 intros block member named. unfold mutual_ind_name.
 assert (selected : mutual_block_member G ii = Some (mb,b)).
 { apply mutual_block_member_spec. auto. }
 rewrite selected. cbn. now rewrite named.
Qed.

Lemma mutual_ctor_name_source G ii mb b j c n :
 lookup G ii.(inductive_mind) = Some (Env.InductiveDecl mb) ->
 nth_error mb.(Env.ind_bodies) ii.(inductive_ind) = Some b ->
 nth_error b.(Env.ind_ctors) j = Some c -> c.(Env.cstr_name) = show_name n ->
 mutual_ctor_name G ii j = Some (canon_name n).
Proof.
 intros block member ctor named. unfold mutual_ctor_name.
 assert (selected : mutual_block_member G ii = Some (mb,b)).
 { apply mutual_block_member_spec. auto. }
 rewrite selected. cbn. rewrite ctor. cbn. now rewrite named.
Qed.

Lemma mutual_ind_reference_readback G be ii mb b n u mask us :
 lookup G ii.(inductive_mind) = Some (Env.InductiveDecl mb) ->
 nth_error mb.(Env.ind_bodies) ii.(inductive_ind) = Some b ->
 b.(Env.ind_name) = show_name n ->
 reference_of G be true ii.(inductive_mind) u = Some (mask,us) ->
 mutual_lean_of_term G be (tInd ii u) = Some (XConst (canon_name n) us).
Proof.
 intros block member named instance. cbn [mutual_lean_of_term].
 rewrite (mutual_ind_name_source _ _ _ _ _ block member named), instance. reflexivity.
Qed.

Lemma mutual_ctor_reference_readback G be ii mb b j c n u mask us :
 lookup G ii.(inductive_mind) = Some (Env.InductiveDecl mb) ->
 nth_error mb.(Env.ind_bodies) ii.(inductive_ind) = Some b ->
 nth_error b.(Env.ind_ctors) j = Some c -> c.(Env.cstr_name) = show_name n ->
 reference_of G be true ii.(inductive_mind) u = Some (mask,us) ->
 mutual_lean_of_term G be (tConstruct ii j u) = Some (XConst (canon_name n) us).
Proof.
 intros block member ctor named instance. cbn [mutual_lean_of_term].
 rewrite (mutual_ctor_name_source _ _ _ _ _ _ _ block member ctor named), instance. reflexivity.
Qed.

(** Source correspondence retained by the real native-block builder supplies
    member names. Global lookup/reference correctness remains a separate
    environment obligation. *)
From MetaRocq.Export Require Import LeanMutualTranslate LeanMutualTranslateRun.

Lemma mutual_family_source_name ds groups env first owner params entry body :
 mutual_family_source ds groups env first owner params entry body ->
 body.(Env.ind_name) = show_name (xi_name (snd entry)).
Proof.
 intros [arity [ctors [source [constructors ->]]]].
 unfold mutual_arity_source in source.
 destruct source as [_ [_ [term0 [annotated [g [binders source]]]]]].
 cbn [mutual_finish_body]. tauto.
Qed.

Lemma mutual_family_reference_readback ds groups env first owner params
 entry body G be ii mb u mask us :
 mutual_family_source ds groups env first owner params entry body ->
 lookup G ii.(inductive_mind) = Some (Env.InductiveDecl mb) ->
 nth_error mb.(Env.ind_bodies) ii.(inductive_ind) = Some body ->
 reference_of G be true ii.(inductive_mind) u = Some (mask,us) ->
 mutual_lean_of_term G be (tInd ii u) =
 Some (XConst (canon_name (xi_name (snd entry))) us).
Proof.
 intros source block member instance. eapply mutual_ind_reference_readback; eauto.
 now apply (mutual_family_source_name _ _ _ _ _ _ _ _ source).
Qed.

Lemma mutual_reader_erasure G be t :
 mutual_lean_of_term G be (erd t) = mutual_lean_of_term G be t.
Proof.
 induction t using term_export_ind; cbn [erd mutual_lean_of_term];
   try reflexivity.
 - now rewrite IHt1,IHt2.
 - now rewrite IHt1,IHt2.
 - now rewrite IHt1,IHt2,IHt3.
 - rewrite IHt.
   assert (arguments : omap (mutual_lean_of_term G be) (map erd args) =
      omap (mutual_lean_of_term G be) args).
   { induction H as [|arg tail item rest IH]; cbn [map omap]; [reflexivity|].
     now rewrite item,IH. }
   now rewrite arguments.
 - rewrite IHt0. destruct ci as [[key member] npars rel]. destruct member; [|reflexivity].
   destruct brs as [|[ctx body] tail]; [reflexivity|].
   destruct tail.
   + destruct body; cbn [map erd ci_ind ci_npar ci_relevance bcontext bbody]; try reflexivity.
     now rewrite length_map.
   + destruct body; cbn [map erd ci_ind ci_npar ci_relevance bcontext bbody]; reflexivity.
 - now rewrite IHt.
Qed.

Corollary mutual_reader_annotation_metadata G be source target :
 erd source = erd target ->
 mutual_lean_of_term G be source = mutual_lean_of_term G be target.
Proof.
 intros same. rewrite <- (mutual_reader_erasure G be source),
   <- (mutual_reader_erasure G be target). now rewrite same.
Qed.

(** Constructor parameter certificates are validated by the existing reader.
    Native mutual constructors store named block references, so no singleton
    self-variable substitution is performed here. *)
Definition mutual_back_ctor (G : benv) (be : back_env)
 (mb : Env.mutual_inductive_body) (b : Env.one_inductive_body)
 (c : Env.constructor_body) : option xctor :=
 certificate <- find_ctor_params G be.(be_mask) c.(Env.cstr_name) ;;
 ty <- match certificate with
       | None => Some c.(Env.cstr_type)
       | Some cb => ctor_type_of_cert mb b cb c.(Env.cstr_type)
       end ;;
 source <- mutual_lean_of_term G be (norm_term ty) ;;
 Some {| xk_name := name_of_string c.(Env.cstr_name); xk_type := source;
         xk_nfields := count_after mb.(Env.ind_npars) ty |}.

Definition mutual_back_member (G : benv) (be : back_env) (key : kername)
 (mb : Env.mutual_inductive_body) (b : Env.one_inductive_body) : option xind :=
 recursive <- match mb.(Env.ind_finite) with
              | Finite => match mb.(Env.ind_bodies) with
                  | _::_::_ => Some (mutual_block_recursive key mb.(Env.ind_bodies))
                  | _ => Some true end
              | BiFinite => Some false | CoFinite => None end ;;
 ty <- mutual_lean_of_term G be b.(Env.ind_type) ;;
 constructors <- omap (mutual_back_ctor G be mb b) b.(Env.ind_ctors) ;;
 Some {| xi_name := name_of_string b.(Env.ind_name); xi_univs := unmasked be;
   xi_type := ty; xi_nparams := mb.(Env.ind_npars);
   xi_nindices := count_after mb.(Env.ind_npars) b.(Env.ind_type);
   xi_recursive := recursive; xi_ctors := constructors; xi_recs := [] |}.

(** This is the inductive inventory only. Recursors must be recovered from
    their separate emitted constants before a source-file round trip. *)
Definition mutual_back_block (G : benv) (be : back_env) (key : kername)
 (mb : Env.mutual_inductive_body) : option (list xind) :=
 if is_quot_kn key then None else
 match decode_kn key with
 | Some (name,mask,false) =>
   if N.eqb mask be.(be_mask) && univs_ok_at (is_eq0 key) be mb.(Env.ind_universes) &&
      Nat.eqb mb.(Env.ind_npars_rec) mb.(Env.ind_npars) &&
      match mb.(Env.ind_variance) with None => true | Some _ => false end
   then match mb.(Env.ind_bodies) with
     | [] => None
     | first::_ =>
       if name_eqb (name_of_string first.(Env.ind_name)) (canon_name name)
       then omap (mutual_back_member G be key mb) mb.(Env.ind_bodies)
       else None
     end
   else None
 | _ => None
 end.

Lemma mutual_constructor_source_name ds groups env owner member nparams params ctor out :
 mutual_constructor_source ds groups env owner member nparams params ctor out ->
 out.(Env.cstr_name) = show_name (xk_name ctor).
Proof.
 intros [source [annotated [g [fields [args [u facts]]]]]]. tauto.
Qed.

Lemma mutual_family_constructor_names ds groups env first owner params entry body :
 mutual_family_source ds groups env first owner params entry body ->
 Forall2 (fun ctor out => out.(Env.cstr_name) = show_name (xk_name ctor))
   (xi_ctors (snd entry)) body.(Env.ind_ctors).
Proof.
 intros [arity [ctors [source [constructors ->]]]]. cbn [mutual_finish_body].
 induction constructors; constructor; auto.
 now apply (mutual_constructor_source_name ds groups env owner (fst entry)
   (xi_nparams first) params).
Qed.

Lemma mutual_back_ctor_source G be mb b ctor name ty source :
 find_ctor_params G be.(be_mask) ctor.(Env.cstr_name) = Some None ->
 ctor.(Env.cstr_name) = show_name name -> ctor.(Env.cstr_type) = ty ->
 mutual_lean_of_term G be (norm_term ty) = Some source ->
 mutual_back_ctor G be mb b ctor = Some
   {| xk_name := canon_name name; xk_type := source;
      xk_nfields := count_after mb.(Env.ind_npars) ty |}.
Proof.
 intros certificate named typed read. unfold mutual_back_ctor.
 rewrite certificate. cbn. now rewrite typed,read,named.
Qed.

Lemma mutual_omap_inventory {A B : Type} (f : A -> option B) xs ys :
 omap f xs = Some ys -> Forall2 (fun x y => f x = Some y) xs ys.
Proof.
 revert ys. induction xs as [|x tail IH]; intros ys result; cbn [omap] in result.
 - inversion result; constructor.
 - destruct (f x) as [y|] eqn:read; try discriminate.
   destruct (omap f tail) as [more|] eqn:remaining; try discriminate.
   inversion result; subst. constructor; [exact read|]. now apply IH.
Qed.

Lemma mutual_back_block_inventory G be key mb members :
 mutual_back_block G be key mb = Some members ->
 Forall2 (fun body member => mutual_back_member G be key mb body = Some member)
   mb.(Env.ind_bodies) members.
Proof.
 unfold mutual_back_block.
 destruct (is_quot_kn key); [discriminate|].
 destruct (decode_kn key) as [[[name mask] recursive]|]; try discriminate.
 destruct recursive; try discriminate.
 destruct (_ && _ && _ && _); try discriminate.
 destruct (Env.ind_bodies mb) as [|first rest] eqn:bodies; try discriminate.
 destruct (name_eqb _ _); try discriminate.
 apply mutual_omap_inventory.
Qed.

(** Restore the entire native recursive context at once. The reverse order
    is the same order used by native mutual binding and runtime substitution. *)
Definition mutual_recursor_values_at (mask : N) (instance : Instance.t)
 (definitions : list (def term)) : option (list term) :=
 names <- omap (fun d => match binder_name d.(dname) with
   | nNamed name => Some (name_of_string name) | _ => None end) definitions ;;
 if names_unique names
 then Some (List.rev (map (fun name => tConst (kn_rec name mask) instance) names))
 else None.

Definition mutual_rec_heads (G : benv) (key : kername) (c : Env.constant_body) :
 option (inductive * Env.context * list term * nat * nat) :=
 match decode_kn key with
 | Some (name,mask,true) =>
   body <- c.(Env.cst_body) ;;
   let ty := c.(Env.cst_type) in
   let binders := fst (products ty) in
   let total := List.length binders in
   major <- nth_error binders (total - 1) ;;
   match fst (deapp (decl_type major)), body with
   | tInd ii _, tFix definitions selected =>
     pair <- mutual_block_member G ii ;;
     let '(mb,b) := pair in
     let nparams := mb.(Env.ind_npars) in
     let nindices := count_after nparams b.(Env.ind_type) in
     let nmotives := List.length mb.(Env.ind_bodies) in
     let nminors := fold_left (fun n b => n + List.length b.(Env.ind_ctors))
         mb.(Env.ind_bodies) 0 in
     let prefix := nparams + nmotives + nminors in
     definition <- nth_error definitions selected ;;
     if Nat.eqb total (prefix + nindices + 1) &&
        Nat.eqb (List.length definitions) nmotives &&
        Nat.eqb selected ii.(inductive_ind) &&
        Nat.eqb definition.(rarg) (total - 1) &&
        same_upto_relevance definition.(dtype) ty &&
        name_eqb (name_of_binder definition.(dname)) (canon_name name)
     then
       values <- mutual_recursor_values_at mask (own_instance_of c.(Env.cst_universes)) definitions ;;
       result <- peel_lambdas total (subst values 0 definition.(dbody)) ;;
       if same_context (fst result) binders then
         heads <- match case_heads ii nparams prefix total b.(Env.ind_ctors) (snd result) with
           | Some hs => Some hs
           | None => single_head ii nparams prefix total nindices b.(Env.ind_ctors) (snd result)
           end ;;
         Some (ii,binders,heads,nmotives,nminors)
       else None
     else None
   | _,_ => None
   end
 | _ => None
 end.

Definition mutual_rule_of (G : benv) (be : back_env) nparams
 (ctor : Env.constructor_body) head : option xrule :=
 source <- mutual_lean_of_term G be (norm_term head) ;;
 Some {| xru_ctor := name_of_string ctor.(Env.cstr_name);
         xru_nfields := count_after nparams ctor.(Env.cstr_type); xru_rhs := source |}.

Definition mutual_back_rec (G : benv) (be : back_env) (key : kername)
 (c : Env.constant_body) : option (inductive * xrec) :=
 match decode_kn key with
 | Some (name,mask,true) =>
   if N.eqb mask be.(be_mask) && univs_ok be c.(Env.cst_universes) then
     selected <- mutual_rec_heads G key c ;;
     let '(ii,binders,heads,nmotives,nminors) := selected in
     pair <- mutual_block_member G ii ;;
     let '(mb,b) := pair in
     rules <- omap (fun '(ctor,head) => mutual_rule_of G be mb.(Env.ind_npars) ctor head)
          (combine b.(Env.ind_ctors) heads) ;;
     ty <- mutual_lean_of_term G be (norm_term c.(Env.cst_type)) ;;
     Some (ii,{| xrec_name := canon_name name; xrec_univs := unmasked be;
       xrec_type := ty; xrec_rules := rules; xrec_nparams := mb.(Env.ind_npars);
       xrec_nindices := count_after mb.(Env.ind_npars) b.(Env.ind_type);
       xrec_nmotives := nmotives; xrec_nminors := nminors |})
   else None
 | _ => None
 end.

Lemma mutual_recursor_values_length mask instance definitions values :
 mutual_recursor_values_at mask instance definitions = Some values ->
 List.length values = List.length definitions.
Proof.
 unfold mutual_recursor_values_at.
 destruct (omap _ definitions) as [names|] eqn:read; try discriminate.
 destruct (names_unique names); try discriminate.
 intros same. inversion same; subst. rewrite List.length_rev,List.length_map.
 apply mutual_omap_inventory in read. now apply Forall2_length in read.
Qed.

Definition mutual_back_environment (G : benv) (key : kername) (isind : bool) : option back_env :=
 match decode_kn key with
 | Some (name,mask,recursive) =>
   names <- names_at G (if recursive then kn_rec name 0 else kn name 0) isind ;;
   Some {| be_names := names; be_mask := mask |}
 | None => None
 end.


Lemma mutual_restored_body_annotation G be values source annotated :
 erd source = erd annotated ->
 mutual_lean_of_term G be (subst values 0 source) =
 mutual_lean_of_term G be (subst values 0 annotated).
Proof.
 intro same. apply mutual_reader_annotation_metadata.
 apply mutual_erd_subst_congruence; auto.
Qed.

Lemma mutual_native_restore_source G be group values j key definition actual source :
 List.length values = List.length group ->
 nth_error group j = Some (key,definition) ->
 nth_error (native_mutual_definitions group) j = Some actual ->
 mutual_lean_of_term G be
   (mutual_expand_refs (native_mutual_refs group) values 0 (dbody definition)) = Some source ->
 mutual_lean_of_term G be (subst values 0 (dbody actual)) = Some source.
Proof.
 intros count selected original read.
 unfold native_mutual_definitions in original.
 rewrite nth_error_map,selected in original. cbn [option_map] in original.
 inversion original; subst actual. cbn [dbody].
 pose proof (mutual_bind_substitution (native_mutual_refs group) values) as restored.
 assert (bounded : forall k n, mutual_ref_index (native_mutual_refs group) k = Some n ->
   n < List.length values).
 { intros k n lookup. rewrite count. now apply (native_mutual_reference_bound group k n). }
 specialize (restored bounded (dbody definition) 0). rewrite count in restored.
 now rewrite restored.
Qed.

Lemma mutual_recursor_names_erase definitions :
 omap (fun d => match binder_name d.(dname) with
   | nNamed name => Some (name_of_string name) | _ => None end)
   (map mutual_erase_definition definitions) =
 omap (fun d => match binder_name d.(dname) with
   | nNamed name => Some (name_of_string name) | _ => None end) definitions.
Proof.
 induction definitions as [|[[name rel] ty body recursive] rest IH];
  cbn [map omap mutual_erase_definition erase_aname dname binder_name]; [reflexivity|].
 now rewrite IH.
Qed.

Lemma mutual_recursor_values_annotation mask instance source annotated :
 map mutual_erase_definition source = map mutual_erase_definition annotated ->
 mutual_recursor_values_at mask instance source =
 mutual_recursor_values_at mask instance annotated.
Proof.
 intro same. unfold mutual_recursor_values_at.
 rewrite <- (mutual_recursor_names_erase source),
   <- (mutual_recursor_names_erase annotated). now rewrite same.
Qed.

Theorem mutual_annotated_native_read G be mask instance g group j key definition
 annotated values source :
 nth_error group j = Some (key,definition) ->
 annR g (tFix (native_mutual_definitions group) j) annotated ->
 rshb (tFix (native_mutual_definitions group) j) = true ->
 mutual_recursor_values_at mask instance (native_mutual_definitions group) = Some values ->
 mutual_lean_of_term G be
   (mutual_expand_refs (native_mutual_refs group) values 0 (dbody definition)) = Some source ->
 exists definitions actual,
   annotated = tFix definitions j /\
   mutual_recursor_values_at mask instance definitions = Some values /\
   nth_error definitions j = Some actual /\
   mutual_lean_of_term G be (subst values 0 actual.(dbody)) = Some source.
Proof.
 intros selected preserved supported restored read.
 destruct (mutual_annotated_fix_shape g group j annotated preserved supported)
   as [definitions [shape same]].
 pose proof (f_equal (fun ds => nth_error ds j) same) as at_member.
 cbn beta in at_member. rewrite !nth_error_map in at_member.
 assert (original : nth_error (native_mutual_definitions group) j = Some
    {| dname := dname definition; dtype := dtype definition;
       dbody := mutual_bind_refs (native_mutual_refs group) (List.length group) 0 (dbody definition);
       rarg := rarg definition |}).
 { unfold native_mutual_definitions. now rewrite nth_error_map,selected. }
 rewrite original in at_member.
 destruct (nth_error definitions j) as [actual|] eqn:lookup_actual; [|discriminate].
 cbn [option_map] in at_member.
 assert (erased : mutual_erase_definition actual =
   mutual_erase_definition
    {| dname := dname definition; dtype := dtype definition;
       dbody := mutual_bind_refs (native_mutual_refs group) (List.length group) 0 (dbody definition);
       rarg := rarg definition |}) by congruence.
 pose proof (f_equal (@dbody term) erased) as body_same.
 cbn [mutual_erase_definition dbody] in body_same.
 assert (count : List.length values = List.length group).
 { pose proof (mutual_recursor_values_length mask instance _ _ restored) as count.
   now rewrite native_mutual_definitions_length in count. }
 exists definitions,actual. split; [exact shape|]. split.
 - rewrite (mutual_recursor_values_annotation mask instance _ _ same). exact restored.
 - split; [exact lookup_actual|].
   rewrite (mutual_restored_body_annotation G be values _ _ body_same).
   exact (mutual_native_restore_source G be group values j key definition _ source
     count selected original read).
Qed.

Lemma mutual_back_member_recursive_flag G be key mb body recovered :
 mb.(Env.ind_finite) = Finite -> 2 <= List.length mb.(Env.ind_bodies) ->
 mutual_back_member G be key mb body = Some recovered ->
 xi_recursive recovered = mutual_block_recursive key mb.(Env.ind_bodies).
Proof.
 intros finite count. unfold mutual_back_member. rewrite finite.
 destruct (Env.ind_bodies mb) as [|a [|b tail]] eqn:bodies; cbn in count; try lia.
 destruct (mutual_lean_of_term G be (Env.ind_type body)); try discriminate.
 destruct (omap _ (Env.ind_ctors body)); try discriminate.
 intro same. inversion same. reflexivity.
Qed.

Theorem mutual_emitted_recursion_readback ds groups env uctx mask first rest state mb earlier G be body recovered :
 mutual_block_emitted ds groups env uctx mask first (first::rest) state ->
 st_decls state = (kn (xi_name first) mask, Env.InductiveDecl mb)::earlier ->
 2 <= List.length (first::rest) ->
 mutual_back_member G be (kn (xi_name first) mask) mb body = Some recovered ->
 xi_recursive recovered = xi_recursive first.
Proof.
 intros [params [bodies [previous [decls [related approved]]]]] output count read.
 rewrite decls in output. inversion output; subst mb.
 assert (flag : xi_recursive recovered = mutual_block_recursive (kn (xi_name first) mask) bodies).
 { match type of read with mutual_back_member _ _ _ ?emitted _ = _ =>
     refine (mutual_back_member_recursive_flag G be _ emitted body recovered eq_refl _ read) end.
   cbn. rewrite <-(Forall2_length related), length_combine, length_seq, Nat.min_id. exact count. }
 rewrite flag. destruct (mutual_block_recursive (kn (xi_name first) mask) bodies);
 destruct (xi_recursive first); cbn in approved |- *; congruence.
Qed.


Theorem mutual_resolved_emitted_recursion_readback ds groups env uctx mask first rest state mb earlier G be body recovered
 st types ctors recs resolved member :
 mutual_resolve_block st types ctors recs = IOk (resolved,first::rest) ->
 In member (first::rest) ->
 mutual_block_emitted ds groups env uctx mask first (first::rest) state ->
 st_decls state = (kn (xi_name first) mask, Env.InductiveDecl mb)::earlier ->
 2 <= List.length (first::rest) ->
 mutual_back_member G be (kn (xi_name first) mask) mb body = Some recovered ->
 xi_recursive recovered = xi_recursive member.
Proof.
 intros resolution present emitted output count read.
 rewrite (LeanMutualResolve.mutual_recursion_flags_member _ _ _
   (LeanMutualResolve.mutual_resolve_block_flags_agree _ _ _ _ _ _ resolution) present).
 eapply mutual_emitted_recursion_readback; eassumption.
Qed.

Lemma mutual_back_rec_type_normalized G be key c ii r :
 mutual_back_rec G be key c = Some (ii,r) ->
 mutual_lean_of_term G be (norm_term c.(Env.cst_type)) = Some (xrec_type r).
Proof.
 unfold mutual_back_rec. destruct (decode_kn key) as [[[name mask] recursive]|];try discriminate.
 destruct recursive;try discriminate.
 destruct (_ && _);try discriminate.
 destruct (mutual_rec_heads G key c) as [[[[[ind binders] heads] motives] minors]|];try discriminate.
 destruct (mutual_block_member G ind) as [[mb body]|];try discriminate.
 destruct (omap _ _) as [rules|];try discriminate.
 destruct (mutual_lean_of_term G be (norm_term (Env.cst_type c))) as [ty|] eqn:read;try discriminate.
 intro same. inversion same;subst. reflexivity.
Qed.
