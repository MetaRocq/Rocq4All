(* Distributed under the terms of the MIT license. *)
(** Source ownership of the mutual resolver registry. No typing or generated
    environment invariant is assumed here. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanMutualTranslate.
From MetaRocq.Export Require LeanNormProps.
Import ListNotations.
Local Open Scope ires_scope.

Local Ltac resolve_steps h :=
 repeat match type of h with
 | ibind ?m _ = IOk _ =>
   let e := fresh "resolved" in destruct m eqn:e; cbn [ibind] in h; try discriminate h
 | (if ?b then _ else _) = IOk _ =>
   let e := fresh "test" in destruct b eqn:e; try discriminate h
 | (let '(_,_) := ?p in _) = IOk _ => destruct p
 | (match ?o with Some _ => _ | None => _ end) = IOk _ => destruct o
 end.

Local Ltac restore_declarations :=
 repeat match goal with
 | e : reserve _ _ = IOk _ |- _ =>
   rewrite (LeanNormProps.reserve_decls _ _ _ e); clear e
 | e : r_ctors _ _ _ _ _ = IOk _ |- _ =>
   rewrite (LeanNormProps.r_ctors_decls _ _ _ _ _ _ _ _ e); clear e
 | e : r_recs _ _ _ = IOk _ |- _ =>
   rewrite (LeanNormProps.r_recs_decls _ _ _ _ _ _ e); clear e
 | e : r_nested_recs _ _ = IOk _ |- _ =>
   rewrite (LeanNormProps.r_nested_recs_decls _ _ _ _ _ e); clear e
 | e : IOk _ = IOk _ |- _ => injection e as e; subst
 end.

Lemma mutual_resolve_members_declarations types ctors : forall st final members,
 mutual_resolve_members st types ctors = IOk (final,members) ->
 rs_decls final = rs_decls st.
Proof.
 induction types as [|i types IH]; intros st final members built;
 cbn [mutual_resolve_members] in built; [now injection built as <- _|].
 resolve_steps built. injection built as <- _.
 match goal with rec : mutual_resolve_members _ types ctors = IOk _ |- _ =>
   rewrite (IH _ _ _ rec) end.
 restore_declarations. reflexivity.
Qed.

Lemma mutual_push_declarations members st :
 rs_decls (fold_left (fun state member => push_decl state (XDInd member)) members st) =
 (List.rev (map XDInd members) ++ rs_decls st)%list.
Proof.
 induction members as [|i members IH] in st |- *; cbn [fold_left map List.rev]; [reflexivity|].
 rewrite IH. cbn [rs_decls push_decl]. now rewrite <- app_assoc.
Qed.

Lemma mutual_resolve_block_declarations st types ctors recs final members :
 mutual_resolve_block st types ctors recs = IOk (final,members) ->
 rs_decls final = (List.rev (map XDInd members) ++ rs_decls st)%list.
Proof.
 intro built. unfold mutual_resolve_block in built. resolve_steps built.
 injection built as <- <-. rewrite mutual_push_declarations.
 f_equal. restore_declarations.
 match goal with rec : mutual_resolve_members _ _ _ = IOk _ |- _ =>
   exact (mutual_resolve_members_declarations _ _ _ _ _ rec) end.
Qed.

Definition mutual_resolver_extends before after :=
 forall d, In d (rs_decls before) -> In d (rs_decls after).

Lemma mutual_nested_resolver_extends st i ctors recs final :
 r_nested_inductive st i ctors recs = IOk final -> mutual_resolver_extends st final.
Proof.
 intro built. unfold r_nested_inductive in built. resolve_steps built. injection built as <-.
 unfold mutual_resolver_extends. intros d member. cbn [rs_decls push_decl]. right.
 restore_declarations. exact member.
Qed.

Lemma mutual_decl_resolver_extends st declaration final :
 r_decl st declaration = IOk final -> mutual_resolver_extends st final.
Proof.
 destruct declaration as [a|d|t|o|q|types ctors recs]; cbn [r_decl]; intro built.
 1-4: unfold r_constant in built; resolve_steps built; injection built as <-;
   unfold mutual_resolver_extends; intros old member; cbn [rs_decls push_decl]; right;
   restore_declarations; exact member.
 - unfold r_quot in built. destruct (quot_shape (q_kind q)) as [suffix arity].
   resolve_steps built. injection built as <-. unfold mutual_resolver_extends.
   intros old member. cbn [rs_decls push_decl]. right. restore_declarations. exact member.
 - unfold r_inductive in built. resolve_steps built;
   try (eapply mutual_nested_resolver_extends; exact built).
   match goal with saved : (match recs with [] => _ | _::_ => _ end) = IOk _ |- _ =>
     destruct recs; cbn in saved end;
   injection built as <-; unfold mutual_resolver_extends; intros old member;
   cbn [rs_decls push_decl]; right; restore_declarations; exact member.
Qed.

Lemma mutual_line_resolver_extends st line final :
 r_line st line = IOk final -> mutual_resolver_extends st final.
Proof.
 destruct line as [id name|id level|id expr|declaration]; cbn [r_line]; intro built;
  [| | |now apply mutual_decl_resolver_extends with (declaration := declaration)].
 all: resolve_steps built; injection built as <-; exact (fun d h => h).
Qed.

Definition mutual_registry_owned st groups :=
 forall group, In group groups -> forall i, In i group -> In (XDInd i) (rs_decls st).

Definition mutual_source_group line :=
 match line with
 | LDecl (LInductive (i::j::rest) ctors recs) => Some (i::j::rest,ctors,recs)
 | _ => None
 end.

Definition mutual_resolve_one st groups line :=
 match mutual_source_group line with
 | Some (types,ctors,recs) =>
   ilet (final,members) := mutual_resolve_block st types ctors recs in
   IOk (final,members::groups)
 | None => ilet final := r_line st line in IOk (final,groups)
 end.

Lemma mutual_resolve_cons st groups line lines :
 mutual_resolve_lines st groups (line::lines) =
 (ilet (next,registry) := mutual_resolve_one st groups line in
  mutual_resolve_lines next registry lines).
Proof.
 unfold mutual_resolve_one,mutual_source_group.
 destruct line as [id name|id level|id expr|declaration]; cbn [mutual_resolve_lines];
 try (destruct (r_line _ _); reflexivity).
 destruct declaration; cbn [mutual_resolve_lines]; try (destruct (r_line _ _); reflexivity).
 destruct types as [|i [|j rest]]; cbn [mutual_resolve_lines];
 try (destruct (r_line _ _); reflexivity).
 destruct (mutual_resolve_block _ _ _ _) as [[next registry]| |]; reflexivity.
Qed.

Lemma mutual_resolve_one_owned st groups line final registry :
 mutual_registry_owned st groups ->
 mutual_resolve_one st groups line = IOk (final,registry) ->
 mutual_registry_owned final registry /\ mutual_resolver_extends st final.
Proof.
 intros owned built. unfold mutual_resolve_one in built.
 destruct (mutual_source_group line) as [[[types ctors] recs]|] eqn:shape.
 - resolve_steps built. injection built as <- <-.
   match goal with e : mutual_resolve_block _ _ _ _ = IOk _ |- _ =>
     pose proof (mutual_resolve_block_declarations _ _ _ _ _ _ e) as declarations end.
   assert (extends : mutual_resolver_extends st r).
   { intros d present. rewrite declarations. apply in_or_app. now right. }
   split; [|exact extends]. intros group [<-|present] i member.
   + rewrite declarations. apply in_or_app. left. apply -> in_rev. now apply in_map.
   + apply extends. now apply (owned group present).
 - resolve_steps built. injection built as <- <-.
   match goal with e : r_line _ _ = IOk _ |- _ =>
     pose proof (mutual_line_resolver_extends _ _ _ e) as extends end.
   split; [|exact extends]. intros group present i member.
   apply extends. now apply (owned group present).
Qed.

Theorem mutual_resolve_registry_owned lines : forall st groups final registry,
 mutual_registry_owned st groups ->
 mutual_resolve_lines st groups lines = IOk (final,registry) ->
 mutual_registry_owned final registry /\ mutual_resolver_extends st final.
Proof.
 induction lines as [|line lines IH]; intros st groups final registry owned built.
 - cbn [mutual_resolve_lines] in built. injection built as <- <-.
   split; [|intros d h; exact h]. intros group present i member.
   apply <- in_rev in present. now apply (owned group present).
 - rewrite mutual_resolve_cons in built. resolve_steps built.
   match goal with e : mutual_resolve_one _ _ _ = IOk _ |- _ =>
     destruct (mutual_resolve_one_owned _ _ _ _ _ owned e) as [next_owned next_extends] end.
   destruct (IH _ _ _ _ next_owned built) as [final_owned final_extends].
   split; [exact final_owned|]. intros d member. apply final_extends,next_extends,member.
Qed.

Corollary mutual_resolved_group_member lines final groups group member :
 mutual_resolve_lines rs_init [] lines = IOk (final,groups) ->
 In group groups -> In member group -> In (XDInd member) (rs_decls final).
Proof.
 intros built present selected.
 destruct (mutual_resolve_registry_owned lines rs_init [] final groups
   (fun g absent => False_rect _ (in_nil absent)) built) as [owned _].
 now apply (owned group present).
Qed.

From MetaRocq.Export Require LeanMutualNamespace.

Definition mutual_resolved_namesb ds :=
 forallb (fun d => match d with
   | XDInd i => negb (name_eqb (xi_name i) quot_name) | _ => true end) ds.

Lemma mutual_resolved_namespace_check lines final groups :
 mutual_resolve_lines rs_init [] lines = IOk (final,groups) ->
 mutual_resolved_namesb (List.rev (rs_decls final)) = true ->
 LeanMutualNamespace.mutual_namespace_sourcesb (List.rev (rs_decls final)) groups = true.
Proof.
 intros resolution named. apply andb_true_iff. split; [exact named|].
 apply forallb_forall. intros group present. apply forallb_forall. intros member selected.
 pose proof (mutual_resolved_group_member _ _ _ _ _ resolution present selected) as owned.
 apply -> in_rev in owned.
 exact (proj1 (forallb_forall _ _) named (XDInd member) owned).
Qed.

Definition mutual_resolved_source_check (source : lfile) :=
 match mutual_resolve_lines rs_init [] (lf_lines source) with
 | IOk (final,_) => mutual_resolved_namesb (List.rev (rs_decls final))
 | _ => false
 end.

Theorem mutual_resolved_source_check_sound source :
 mutual_resolved_source_check source = true ->
 LeanMutualNamespace.mutual_source_namespace_file source.
Proof.
 unfold mutual_resolved_source_check.
 destruct (mutual_resolve_lines rs_init [] (lf_lines source)) as [[final groups]| |] eqn:resolution;
 try discriminate.
 intros named actual registry same. rewrite resolution in same. inversion same; subst.
 now apply mutual_resolved_namespace_check with (lines := lf_lines source).
Qed.

Corollary mutual_resolved_group_reference lines final groups name members j :
 mutual_resolve_lines rs_init [] lines = IOk (final,groups) ->
 mutual_group_for groups name = Some members ->
 mutual_member_index name members = Some j ->
 exists member,
 nth_error members j = Some member /\ xi_name member = name /\
 In (XDInd member) (List.rev (rs_decls final)).
Proof.
 intros resolution grouped selected.
 apply List.find_some in grouped as [present _].
 destruct (mutual_member_index_sound name members j selected) as [member [index named]].
 exists member. split; [exact index|]. split; [exact named|]. apply -> in_rev.
 eapply mutual_resolved_group_member; [exact resolution|exact present|].
 now apply nth_error_In with (n:=j).
Qed.

Corollary mutual_resolved_group_matches_source lines final groups i members j :
 let ds := List.rev (rs_decls final) in
 NoDup (map name_key (LeanNorm.all_names ds)) ->
 mutual_resolve_lines rs_init [] lines = IOk (final,groups) ->
 In (XDInd i) ds ->
 mutual_group_for groups (xi_name i) = Some members ->
 mutual_member_index (xi_name i) members = Some j ->
 nth_error members j = Some i.
Proof.
 cbn zeta. intros unique resolution owned grouped selected.
 destruct (mutual_resolved_group_reference _ _ _ _ _ _ resolution grouped selected)
   as [actual [index [name actual_owned]]].
 assert (same : actual = i).
 { eapply (LeanTranslateRun.ind_names (List.rev (rs_decls final)) unique);
   [exact actual_owned|exact owned|]. now rewrite name. }
 now subst actual.
Qed.
