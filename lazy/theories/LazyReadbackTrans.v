(* Distributed under the terms of the MIT license. *)
(** * LazyReadbackTrans.v — [il_to_tterm] undoes the front end (WP-D3)

    [il_to_tterm_trans]: on a front-end-clean Template term (no cast, no
    declined constructor, [mkApps]-normal applications, cofixpoints with
    at least one component: [tfront_clean]) whose leaves the tables
    invert ([leaf_inv]), the readback's translation back to Template
    syntax is the identity on the front end's translation, at every
    level and laziness policy. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import TemplateRed LazyFront LazyReadback.
Import ListNotations.

Module T := Ast.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. The hypotheses *)

(** The tables invert on a leaf. *)
Definition leaf_inv (tb : tables) (l : leaf) : Prop :=
  match l with
  | Latom a => tb_atom_of tb (tb_atom tb a) = a
  | Lctor i k u => tb_ctor_of tb (tb_ctor tb i k u) = (i, k, u)
  | Lind i b => tb_ind_of tb (tb_ind tb i b) = (i, b)
  | Linst u o => tb_inst_of tb (tb_inst tb u o) = (u, o)
  | Lproj p => tb_proj_of tb (tb_proj tb p) = p
  | Lbad => False
  end.

Definition is_tApp (t : T.term) : bool := match t with T.tApp _ _ => true | _ => false end.

(** The shapes [trans] (PCUIC to Template) produces. *)
Fixpoint tfront_clean (t : T.term) : bool :=
  match t with
  | T.tRel _ | T.tSort _ | T.tConst _ _ | T.tInd _ _ | T.tConstruct _ _ _ => true
  | T.tVar _ | T.tEvar _ _ | T.tCast _ _ _ | T.tInt _ | T.tFloat _ | T.tString _ | T.tArray _ _ _ _ => false
  | T.tProd _ A B | T.tLambda _ A B => tfront_clean A && tfront_clean B
  | T.tLetIn _ b A t => tfront_clean b && tfront_clean A && tfront_clean t
  | T.tApp f args =>
      negb (is_tApp f) && negb (match args with [] => true | _ => false end) && tfront_clean f && forallb tfront_clean args
  | T.tCase ci p c brs =>
      forallb tfront_clean p.(T.pparams) &&
      match p.(T.pinvert) with Some l => forallb tfront_clean l | None => true end &&
      tfront_clean p.(T.preturn) && tfront_clean c && forallb (fun br => tfront_clean br.(T.bbody)) brs
  | T.tProj _ c => tfront_clean c
  | T.tFix mfix _ => forallb (fun d => tfront_clean d.(B.dtype) && tfront_clean d.(B.dbody)) mfix
  | T.tCoFix mfix _ =>
      negb (match mfix with [] => true | _ => false end) &&
      forallb (fun d => tfront_clean d.(B.dtype) && tfront_clean d.(B.dbody)) mfix
  end.

(** ** 2. Unfolding equations *)

Section Eqs.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat) (π : policy).
Local Notation tr := (trans_at Σ tb lvl π).
Local Notation lv := (leaves_at lvl Σ).

Lemma tr_rel d k : tr d (T.tRel k) = if Nat.ltb k d then Irel k else Iatom (tb_atom tb (AHyp (k - d))).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_sort d s : tr d (T.tSort s) = Iatom (tb_atom tb (ASort s)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_prod d na A B : tr d (T.tProd na A B) = Iprod na (tr d A) (tr (S d) B).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_lambda d na A B : tr d (T.tLambda na A B) = Ilam na (tr d A) (tr (S d) B).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_letin d na b A t : tr d (T.tLetIn na b A t) = Ilet na (delay π b (tr d b)) (tr d A) (tr (S d) t).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_app d f args : tr d (T.tApp f args) = mkIApps (tr d f) (map (fun a => delay π a (tr d a)) args).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_const d c u : tr d (T.tConst c u) = Iatom (tb_atom tb (AConst c u)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_ind d i u : tr d (T.tInd i u) = Iatom (tb_atom tb (AInd i u)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_construct d i k u : tr d (T.tConstruct i k u) = Ictor (tb_ctor tb i k u).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_proj d p c : tr d (T.tProj p c) = Iproj (tb_proj tb p) (tr d c).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_fix d mfix i : tr d (T.tFix mfix i) =
  Ifix (map (fun df => (df.(B.dname), tr d df.(B.dtype), df.(B.rarg), tr (#|mfix| + d) df.(B.dbody))) mfix) i.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_cofix d mfix i : tr d (T.tCoFix mfix i) =
  mkIApps (Iatom (tb_atom tb (ACofix (cofix_meta mfix) i)))
    (concat (map (fun df => [delay π df.(B.dtype) (tr d df.(B.dtype));
                             hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole))
                               (tr (#|mfix| + d) df.(B.dbody))]) mfix)).
Proof. destruct lvl; reflexivity. Qed.

Definition names_ctxs (brs : list (T.branch T.term)) : list (list (aname * option il)) :=
  map (fun br => map (fun na => (na, None)) br.(T.bcontext)) brs.

(** A case's branch contexts, as [trans_at] builds them. *)
Definition case_ctxs (ci : case_info) (p : T.predicate T.term) (brs : list (T.branch T.term))
  : list (list (aname * option il)) :=
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => names_ctxs brs
      | S l => map (ctx_trans (trans_at Σ tb l strict_policy) (#|p.(T.pparams)| + #|case_indices p|)) ctxs
      end
  | None => names_ctxs brs
  end.

Lemma tr_case d ci p c brs :
  tr d (T.tCase ci p c brs) =
  Icase (cinfo_of tb ci p (is_frozen (case_view Σ ci p brs)))
        (map (tr d) p.(T.pparams) ++ match p.(T.pinvert) with Some l => map (tr d) l | None => [] end)
        (tr (#|p.(T.pcontext)| + d) p.(T.preturn)) (tr d c)
        (combine (case_ctxs ci p brs) (map (fun br => tr (#|br.(T.bcontext)| + d) br.(T.bbody)) brs)).
Proof. unfold case_ctxs. destruct lvl; reflexivity. Qed.

Lemma tred_context_names_names : forall names ctx c, tred_context_names names ctx = Some c ->
  map B.decl_name c = names.
Proof.
  induction names as [|na names IH]; intros ctx c H; destruct ctx as [|dd ctx]; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (tred_context_names names ctx) as [c'|] eqn:E; cbn in H; [|discriminate].
    injection H as <-. cbn. f_equal. eapply IH; eassumption.
Qed.

Lemma case_view_names : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs ->
  Forall2 (fun br ctx => map fst ctx = br.(T.bcontext)) brs ctxs.
Proof.
  intros ci p brs ctxs. unfold case_view.
  destruct (lz_inductive Σ (ci_ind ci)) as [[md id]|]; [|discriminate].
  destruct (E.ind_relevance id); [|discriminate].
  generalize 0 as k. revert ctxs. induction brs as [|br brs IH]; intros ctxs k H.
  - injection H as <-. constructor.
  - cbn in H. destruct (nth_error (E.ind_ctors id) k) as [cd|]; [|discriminate].
    destruct (lz_fields_context _ _ _ _ _ _) as [fields|] eqn:Ef; [|discriminate].
    match type of H with (match ?x with _ => _ end) = _ => destruct x as [rest|] eqn:Er end; [|discriminate].
    injection H as <-. constructor; [|exact (IH _ _ Er)].
    rewrite map_map. cbn. rewrite lz_fields_context_eq in Ef. unfold tred_branch_context in Ef.
    destruct (tred_parameter_values _ _ _); [|discriminate]. exact (tred_context_names_names _ _ _ Ef).
Qed.

Lemma ctx_trans_names : forall f np ctx, map fst (ctx_trans f np ctx) = map fst ctx.
Proof. intros f np ctx. induction ctx as [|[na b] ctx IH]; cbn; [reflexivity|]. f_equal. exact IH. Qed.

Lemma case_ctxs_names : forall ci p brs, Forall2 (fun br ctx => map fst ctx = br.(T.bcontext)) brs (case_ctxs ci p brs).
Proof.
  intros ci p brs.
  assert (HN : Forall2 (fun br ctx => map fst ctx = br.(T.bcontext)) brs (names_ctxs brs)).
  { unfold names_ctxs. induction brs as [|br brs IH]; constructor; [|exact IH].
    rewrite map_map. cbn. apply map_id. }
  unfold case_ctxs. destruct (case_view Σ ci p brs) as [ctxs|] eqn:E; [|exact HN].
  destruct lvl as [|l]; [exact HN|].
  pose proof (case_view_names _ _ _ _ E) as H. clear -H. induction H; constructor; [|exact IHForall2].
  rewrite ctx_trans_names. exact H.
Qed.

Lemma lv_rel d k : lv d (T.tRel k) = if Nat.ltb k d then [] else [Latom (AHyp (k - d))].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_sort d s : lv d (T.tSort s) = [Latom (ASort s)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_prod d na A B : lv d (T.tProd na A B) = lv d A ++ lv (S d) B.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_lambda d na A B : lv d (T.tLambda na A B) = lv d A ++ lv (S d) B.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_letin d na b A t : lv d (T.tLetIn na b A t) = lv d b ++ lv d A ++ lv (S d) t.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_app d f args : lv d (T.tApp f args) = lv d f ++ concat (map (lv d) args).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_const d c u : lv d (T.tConst c u) = [Latom (AConst c u)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_ind d i u : lv d (T.tInd i u) = [Latom (AInd i u)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_construct d i k u : lv d (T.tConstruct i k u) = [Lctor i k u; Lind i false].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_case d ci p c brs : exists X, lv d (T.tCase ci p c brs) =
  Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs)) :: Linst p.(T.puinst) (ninv p) ::
  concat (map (lv d) p.(T.pparams)) ++
  match p.(T.pinvert) with Some l => concat (map (lv d) l) | None => [] end ++
  lv (#|p.(T.pcontext)| + d) p.(T.preturn) ++ lv d c ++
  concat (map (fun br => lv (#|br.(T.bcontext)| + d) br.(T.bbody)) brs) ++ X.
Proof. destruct lvl; eexists; reflexivity. Qed.
Lemma lv_proj d p c : lv d (T.tProj p c) = Lproj p :: Lind p.(proj_ind) false :: lv d c.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_fix d mfix i : lv d (T.tFix mfix i) =
  concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_cofix d mfix i : lv d (T.tCoFix mfix i) =
  Latom (ACofix (cofix_meta mfix) i) :: Latom AHole ::
      map (fun j => Latom (ACofix (cofix_meta mfix) j)) (seq 0 #|mfix|) ++
  concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix).
Proof. destruct lvl; reflexivity. Qed.

End Eqs.

(** ** 3. [il_to_tterm] on spines and encodings *)

Section ToTerm.
Variable tb : tables.
Local Notation img := (il_to_tterm tb).

Section Spine.
Variable d : nat.
Fixpoint tspine_ (t : il) (acc : list T.term) {struct t} : T.term :=
  match t with
  | Iapp f' a' => tspine_ f' (img d a' :: acc)
  | _ => app_term tb d (atom_head t) (img d t) acc
  end.
End Spine.
Definition tspine (d : nat) := tspine_ d.

Lemma img_app : forall d f a, img d (Iapp f a) = tspine d f [img d a].
Proof. intros. destruct f; reflexivity. Qed.

Lemma tspine_mkIApps : forall d h xs acc, (forall f a, h <> Iapp f a) ->
  tspine d (mkIApps h xs) acc = app_term tb d (atom_head h) (img d h) (map (img d) xs ++ acc).
Proof.
  intros d h xs. induction xs as [|x xs IH] using rev_ind; intros acc Hh.
  - cbn. destruct h; try reflexivity. exfalso; eapply Hh; reflexivity.
  - rewrite mkIApps_snoc. unfold tspine in *. cbn [tspine_]. rewrite IH by exact Hh. rewrite map_app, <- app_assoc. reflexivity.
Qed.

Lemma img_mkIApps : forall d h xs, (forall f a, h <> Iapp f a) -> xs <> [] ->
  img d (mkIApps h xs) = app_term tb d (atom_head h) (img d h) (map (img d) xs).
Proof.
  intros d h xs Hh Hne. destruct xs as [|x xs] using rev_ind; [contradiction|].
  rewrite mkIApps_snoc, img_app, tspine_mkIApps by exact Hh. rewrite map_app. reflexivity.
Qed.

Lemma img_delay : forall d π a p, img d (delay π a p) = img d p.
Proof. intros. unfold delay. destruct (π a); reflexivity. Qed.

Lemma strip_hole_lams : forall n d na hole b,
  strip_lams n (img d (hole_lams n na hole b)) = img (n + d) b.
Proof.
  induction n as [|n IH]; intros d na hole b; [reflexivity|].
  cbn [hole_lams il_to_tterm strip_lams]. rewrite IH. f_equal. lia.
Qed.

Lemma cofix_comps_app : forall n meta args ds rest ys, cofix_comps n meta args = Some (ds, rest) ->
  cofix_comps n meta (args ++ ys) = Some (ds, rest ++ ys).
Proof.
  intros n meta. induction meta as [|[na ra] meta IH]; intros args ds rest ys H; cbn in H |- *.
  - injection H as <- <-. reflexivity.
  - destruct args as [|ty [|body args]]; try discriminate. cbn.
    destruct (cofix_comps n meta args) as [[ds' rest']|] eqn:E; [|discriminate].
    injection H as <- <-. rewrite (IH _ _ _ ys E). reflexivity.
Qed.

Lemma cofix_term_app : forall meta i args mfix ys, cofix_term meta i args = T.tCoFix mfix i ->
  cofix_term meta i (args ++ ys) = T.mkApps (T.tCoFix mfix i) ys.
Proof.
  intros meta i args mfix ys H. unfold cofix_term in *.
  destruct (cofix_comps #|meta| meta args) as [[ds rest]|] eqn:E.
  - rewrite (cofix_comps_app _ _ _ _ _ ys E).
    destruct rest; cbn in H; [|discriminate]. injection H as ->. reflexivity.
  - destruct args; cbn in H; discriminate.
Qed.

End ToTerm.

(** ** 4. The round trip *)

Definition LIs (tb : tables) (ls : list leaf) : Prop := forall l, In l ls -> leaf_inv tb l.

Lemma LIs_app : forall tb a b, LIs tb (a ++ b) -> LIs tb a /\ LIs tb b.
Proof. intros tb a b H. split; intros l Hl; apply H, in_or_app; auto. Qed.

Lemma LIs_cons : forall tb x l, LIs tb (x :: l) -> leaf_inv tb x /\ LIs tb l.
Proof. intros tb x l H. split; [apply H; left; reflexivity|intros y Hy; apply H; right; exact Hy]. Qed.

Lemma LIs_concat : forall {A} tb (f : A -> list leaf) xs, LIs tb (concat (map f xs)) -> forall x, In x xs -> LIs tb (f x).
Proof.
  intros A tb f xs H x Hx l Hl. apply H. apply in_concat. exists (f x). split; [apply in_map; exact Hx|exact Hl].
Qed.

Lemma All_map_id' {A} (f : A -> A) : forall l, All (fun x => f x = x) l -> map f l = l.
Proof. induction 1; cbn; [reflexivity|]. rewrite p, IHX. reflexivity. Qed.

Lemma All_In_prop {A} (P : A -> Prop) : forall l, All P l -> forall x, In x l -> P x.
Proof. induction 1 as [|y l Hy _ IH]; intros x Hx; [destruct Hx|]. destruct Hx as [<-|Hx]; auto. Qed.

Lemma All_impl_In {A} (P Q : A -> Type) : forall l, All P l -> (forall x, In x l -> P x -> Q x) -> All Q l.
Proof.
  induction 1 as [|x l Hx _ IH]; intros H; constructor.
  - apply H; [left; reflexivity|exact Hx].
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Section Trans.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat) (π : policy).
Local Notation tr := (trans_at Σ tb lvl π).
Local Notation lv := (leaves_at lvl Σ).
Local Notation img := (il_to_tterm tb).

Definition RT (t : T.term) : Prop :=
  forall d, tfront_clean t = true -> LIs tb (lv d t) -> img d (tr d t) = t.

Lemma brs_back : forall d brs ctxs, Forall2 (fun br ctx => map fst ctx = br.(T.bcontext)) brs ctxs ->
  (forall br, In br brs -> img (#|br.(T.bcontext)| + d) (tr (#|br.(T.bcontext)| + d) br.(T.bbody)) = br.(T.bbody)) ->
  map (fun (br : list (aname * option il) * il) => {| T.bcontext := map fst (fst br); T.bbody := img (#|fst br| + d) (snd br) |})
    (combine ctxs (map (fun br => tr (#|br.(T.bcontext)| + d) br.(T.bbody)) brs)) = brs.
Proof.
  intros d brs ctxs H. induction H as [|br ctx brs ctxs E _ IH]; intros Hb; [reflexivity|].
  cbn. rewrite IH by (intros; apply Hb; right; assumption).
  replace #|ctx| with #|br.(T.bcontext)| by (rewrite <- E, length_map; reflexivity).
  rewrite E, (Hb br (or_introl eq_refl)). destruct br; reflexivity.
Qed.

Lemma cofix_comps_enc : forall n d ds,
  All (fun df => img d (tr d df.(B.dtype)) = df.(B.dtype) /\ img (n + d) (tr (n + d) df.(B.dbody)) = df.(B.dbody)) ds ->
  cofix_comps n (cofix_meta ds)
    (map (img d) (concat (map (fun df => [delay π df.(B.dtype) (tr d df.(B.dtype));
                                         hole_lams n df.(B.dname) (Iatom (tb_atom tb AHole))
                                           (tr (n + d) df.(B.dbody))]) ds))) = Some (ds, []).
Proof.
  intros n d ds H. induction H as [|df ds [Ht Hb] _ IH]; [reflexivity|].
  cbn [map concat app cofix_meta]. cbn [cofix_comps]. unfold cofix_meta in IH. rewrite IH.
  rewrite img_delay, Ht, strip_hole_lams, Hb. destruct df; reflexivity.
Qed.

Lemma img_cofix : forall d mfix i, mfix <> [] -> tb_atom_of tb (tb_atom tb (ACofix (cofix_meta mfix) i)) = ACofix (cofix_meta mfix) i ->
  All (fun df => img d (tr d df.(B.dtype)) = df.(B.dtype) /\ img (#|mfix| + d) (tr (#|mfix| + d) df.(B.dbody)) = df.(B.dbody)) mfix ->
  forall ys, img d (mkIApps (tr d (T.tCoFix mfix i)) ys) = T.mkApps (T.tCoFix mfix i) (map (img d) ys).
Proof.
  intros d mfix i Hne Hinv H ys. rewrite tr_cofix, <- mkIApps_app.
  rewrite img_mkIApps.
  2:{ discriminate. }
  2:{ destruct mfix; [contradiction|]. discriminate. }
  cbn [atom_head app_term]. rewrite Hinv. unfold cofix_term.
  replace #|cofix_meta mfix| with #|mfix| by (unfold cofix_meta; symmetry; apply length_map).
  rewrite map_app, (cofix_comps_app _ _ _ _ _ _ (cofix_comps_enc _ _ _ H)). reflexivity.
Qed.

End Trans.

Section Main.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat) (π : policy).
Local Notation tr := (trans_at Σ tb lvl π).
Local Notation lv := (leaves_at lvl Σ).
Local Notation img := (il_to_tterm tb).

Definition is_tCoFix (t : T.term) : bool := match t with T.tCoFix _ _ => true | _ => false end.

(** The head of a clean application: its translation is no application,
    and the readback of a spine with it at the head is [mkApps]. *)
Lemma tr_head_ok : forall f d, tfront_clean f = true -> is_tApp f = false -> is_tCoFix f = false ->
  LIs tb (lv d f) ->
  (forall g a, tr d f <> Iapp g a) /\
  forall ys, app_term tb d (atom_head (tr d f)) (img d (tr d f)) ys = T.mkApps (img d (tr d f)) ys.
Proof.
  intros f d Hc Ha Hco Hl. destruct f; cbn [tfront_clean is_tApp is_tCoFix] in *; try discriminate.
  - rewrite tr_rel. rewrite lv_rel in Hl. destruct (Nat.ltb n d); [split; [discriminate|reflexivity]|].
    split; [discriminate|]. intros ys. cbn [atom_head app_term il_to_tterm].
    rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - rewrite tr_sort. rewrite lv_sort in Hl. split; [discriminate|]. intros ys. cbn [atom_head app_term il_to_tterm].
    rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - rewrite tr_prod. split; [discriminate|reflexivity].
  - rewrite tr_lambda. split; [discriminate|reflexivity].
  - rewrite tr_letin. split; [discriminate|reflexivity].
  - rewrite tr_const. rewrite lv_const in Hl. split; [discriminate|]. intros ys. cbn [atom_head app_term il_to_tterm].
    rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - rewrite tr_ind. rewrite lv_ind in Hl. split; [discriminate|]. intros ys. cbn [atom_head app_term il_to_tterm].
    rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - rewrite tr_construct. split; [discriminate|reflexivity].
  - rewrite tr_case. split; [discriminate|reflexivity].
  - rewrite tr_proj. split; [discriminate|reflexivity].
  - rewrite tr_fix. split; [discriminate|reflexivity].
Qed.

Lemma img_args : forall d args, All (fun a => RT Σ tb lvl π a) args -> forallb tfront_clean args = true ->
  LIs tb (concat (map (lv d) args)) -> map (img d) (map (fun a => delay π a (tr d a)) args) = args.
Proof.
  intros d args H Hc Hl. rewrite map_map. apply All_map_id'.
  apply (All_impl_In _ _ _ H). intros a Ha IH. rewrite img_delay. apply IH.
  - rewrite forallb_forall in Hc. apply Hc, Ha.
  - exact (LIs_concat _ _ _ Hl a Ha).
Qed.

Lemma img_map : forall d l, All (fun a => RT Σ tb lvl π a) l -> forallb tfront_clean l = true ->
  LIs tb (concat (map (lv d) l)) -> map (img d) (map (tr d) l) = l.
Proof.
  intros d l H Hc Hl. rewrite map_map. apply All_map_id'.
  apply (All_impl_In _ _ _ H). intros a Ha IH. apply IH.
  - rewrite forallb_forall in Hc. apply Hc, Ha.
  - exact (LIs_concat _ _ _ Hl a Ha).
Qed.

Lemma mkApps_nonapp : forall f args, is_tApp f = false -> args <> [] -> T.mkApps f args = T.tApp f args.
Proof. intros f args Hf Hne. destruct args; [contradiction|]. destruct f; try reflexivity; discriminate. Qed.

Lemma fix_All : forall d mfix, All (fun df => RT Σ tb lvl π df.(B.dtype) × RT Σ tb lvl π df.(B.dbody)) mfix ->
  forallb (fun df => tfront_clean df.(B.dtype) && tfront_clean df.(B.dbody)) mfix = true ->
  LIs tb (concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix)) ->
  All (fun df => img d (tr d df.(B.dtype)) = df.(B.dtype) /\ img (#|mfix| + d) (tr (#|mfix| + d) df.(B.dbody)) = df.(B.dbody)) mfix.
Proof.
  intros d mfix H Hc Hl. apply (All_impl_In _ _ _ H). intros df Hdf [Ht Hb].
  pose proof (proj1 (forallb_forall _ _) Hc df Hdf) as Hcd. apply andb_prop in Hcd as [Hct Hcb].
  destruct (LIs_app _ _ _ (LIs_concat _ _ _ Hl df Hdf)) as [Hlt Hlb]. split; [apply Ht|apply Hb]; assumption.
Qed.

Theorem il_to_tterm_trans : forall t d, tfront_clean t = true -> LIs tb (lv d t) -> img d (tr d t) = t.
Proof.
  intros t. change (RT Σ tb lvl π t). induction t using TemplateSyntaxEquality.term_forall_list_rect;
    intros d Hc Hl; cbn [tfront_clean] in Hc; try discriminate.
  - (* rel *) rewrite tr_rel. rewrite lv_rel in Hl. destruct (Nat.ltb_spec n d); [reflexivity|].
    cbn [il_to_tterm atom_term]. rewrite (proj1 (LIs_cons _ _ _ Hl)). cbn. f_equal. lia.
  - (* sort *) rewrite tr_sort. rewrite lv_sort in Hl. cbn [il_to_tterm]. rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - (* prod *) rewrite tr_prod. rewrite lv_prod in Hl. apply LIs_app in Hl as [H1 H2].
    apply andb_prop in Hc as [C1 C2]. cbn [il_to_tterm]. rewrite IHt1, IHt2 by assumption. reflexivity.
  - (* lambda *) rewrite tr_lambda. rewrite lv_lambda in Hl. apply LIs_app in Hl as [H1 H2].
    apply andb_prop in Hc as [C1 C2]. cbn [il_to_tterm]. rewrite IHt1, IHt2 by assumption. reflexivity.
  - (* letin *) rewrite tr_letin. rewrite lv_letin in Hl. apply LIs_app in Hl as [H1 H2]. apply LIs_app in H2 as [H2 H3].
    apply andb_prop in Hc as [C C3]. apply andb_prop in C as [C1 C2]. cbn [il_to_tterm].
    rewrite img_delay, IHt1, IHt2, IHt3 by assumption. reflexivity.
  - (* app *) rename X into Hargs. rewrite tr_app. rewrite lv_app in Hl. apply LIs_app in Hl as [Hlf Hla].
    apply andb_prop in Hc as [C Cargs]. apply andb_prop in C as [C Cf]. apply andb_prop in C as [Cnf Cne].
    apply Bool.negb_true_iff in Cnf, Cne.
    assert (Hne : l <> []) by (destruct l; [discriminate|discriminate]).
    pose proof (img_args d l Hargs Cargs Hla) as Ea.
    destruct (is_tCoFix t) eqn:Eco.
    + destruct t as [| | | | | | | | | | | | | | |mfix i| | | |]; try discriminate.
      pose proof (IHt d Cf Hlf) as IHf.
      rewrite lv_cofix in Hlf. destruct (LIs_cons _ _ _ Hlf) as [Hinv _].
      cbn [tfront_clean] in Cf. apply andb_prop in Cf as [Cm _]. apply Bool.negb_true_iff in Cm.
      set (enc := concat (map (fun df => [delay π df.(B.dtype) (tr d df.(B.dtype));
                                  hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole))
                                    (tr (#|mfix| + d) df.(B.dbody))]) mfix)).
      assert (Hen : enc <> []) by (unfold enc; destruct mfix; [discriminate Cm|]; cbn [map concat app]; discriminate).
      rewrite tr_cofix in IHf |- *. fold enc in IHf |- *.
      rewrite img_mkIApps in IHf by (discriminate || exact Hen). cbn [atom_head app_term] in IHf. rewrite Hinv in IHf.
      rewrite <- mkIApps_app, img_mkIApps.
      2:{ discriminate. }
      2:{ destruct enc; [contradiction|discriminate]. }
      cbn [atom_head app_term]. rewrite Hinv, map_app, (cofix_term_app _ _ _ _ _ IHf), Ea.
      apply mkApps_nonapp; [reflexivity|exact Hne].
    + destruct (tr_head_ok t d Cf Cnf Eco Hlf) as [Hh Happ].
      rewrite img_mkIApps; [|exact Hh|destruct l; [contradiction|discriminate]].
      rewrite Happ, IHt, Ea by assumption. apply mkApps_nonapp; assumption.
  - (* const *) rewrite tr_const. rewrite lv_const in Hl. cbn [il_to_tterm]. rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - (* ind *) rewrite tr_ind. rewrite lv_ind in Hl. cbn [il_to_tterm]. rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - (* construct *) rewrite tr_construct. rewrite lv_construct in Hl. cbn [il_to_tterm].
    rewrite (proj1 (LIs_cons _ _ _ Hl)). reflexivity.
  - (* case *) rename X into Hp, X0 into Hbrs. destruct Hp as (Hpars & Hret & Hinv).
    destruct (lv_case Σ lvl d ci p0 t l) as [Xl El]. rewrite El in Hl.
    apply LIs_cons in Hl as [Hind Hl]. apply LIs_cons in Hl as [Hinst Hl].
    apply LIs_app in Hl as [Hlp Hl]. apply LIs_app in Hl as [Hli Hl]. apply LIs_app in Hl as [Hlr Hl].
    apply LIs_app in Hl as [Hlc Hl]. apply LIs_app in Hl as [Hlb _].
    apply andb_prop in Hc as [C Cb]. apply andb_prop in C as [C Cc]. apply andb_prop in C as [C Cr].
    apply andb_prop in C as [Cp Ci].
    rewrite tr_case. cbn [il_to_tterm]. unfold case_term. cbn [cinfo_of ci_inst_i ci_ind_i ci_npar_i ci_rel_i ci_pnames].
    cbn [leaf_inv] in Hind, Hinst. rewrite Hinst, Hind. cbn [fst].
    rewrite (brs_back Σ tb lvl π d l (case_ctxs Σ tb lvl ci p0 l) (case_ctxs_names Σ tb lvl ci p0 l)).
    2:{ intros br Hbr. unfold TemplateSyntaxEquality.tCaseBrsType in Hbrs. pose proof (All_In_prop _ _ Hbrs br Hbr) as Hb'.
        apply Hb'; [rewrite forallb_forall in Cb; apply (Cb br Hbr)|exact (LIs_concat _ _ _ Hlb br Hbr)]. }
    rewrite IHt by assumption.
    rewrite (Hret (#|T.pcontext p0| + d) Cr Hlr).
    destruct p0 as [pu pars pctx pret [inds|]]; cbn [T.pparams T.pinvert T.puinst T.pcontext T.preturn ninv] in *.
    + rewrite map_app, (img_map _ _ Hpars Cp Hlp), (img_map _ _ Hinv Ci Hli). unfold ninv; cbn [option_map T.pinvert].
      replace (#|pars ++ inds| - #|inds|) with #|pars| by (rewrite length_app; lia).
      rewrite List.firstn_app, List.firstn_all, Nat.sub_diag, List.firstn_O, app_nil_r, List.skipn_app, List.skipn_all, Nat.sub_diag, List.skipn_O. destruct ci; reflexivity.
    + rewrite app_nil_r, (img_map _ _ Hpars Cp Hlp). destruct ci; reflexivity.
  - (* proj *) rewrite tr_proj. rewrite lv_proj in Hl. apply LIs_cons in Hl as [Hp Hl]. apply LIs_cons in Hl as [_ Hl].
    cbn [il_to_tterm]. cbn [leaf_inv] in Hp. rewrite Hp, IHt by assumption. reflexivity.
  - (* fix *) rename X into Hm. rewrite tr_fix. rewrite lv_fix in Hl. pose proof (fix_All d m Hm Hc Hl) as HA.
    cbn [il_to_tterm]. f_equal. rewrite map_map, length_map. apply All_map_id'.
    apply (All_impl_In _ _ _ HA). intros [na ty b ra] _ [Ht Hb]. cbn in *. rewrite Ht, Hb. reflexivity.
  - (* cofix *) rename X into Hm. apply andb_prop in Hc as [Cm Cs]. apply Bool.negb_true_iff in Cm.
    rewrite lv_cofix in Hl. apply LIs_cons in Hl as [Hinv Hl]. apply LIs_cons in Hl as [_ Hl].
    apply LIs_app in Hl as [_ Hl].
    pose proof (fix_All d m Hm Cs Hl) as HA.
    assert (Hne : m <> []) by (destruct m; discriminate).
    pose proof (img_cofix Σ tb lvl π d m n Hne Hinv HA []) as E. cbn [mkIApps map] in E. rewrite E. reflexivity.
Qed.

End Main.

(** ** 5. The stripped translation

    The calculus runs on [strip]ped terms: stripping the laziness markers
    of a translation is the translation at the strict policy, and the
    round trip holds on it too. *)

Lemma strip_hole_lams_eq : forall n na h b, strip (hole_lams n na (Iatom h) b) = hole_lams n na (Iatom h) (strip b).
Proof. induction n as [|n IH]; intros; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma strip_delay : forall π a p, strip (delay π a p) = strip p.
Proof. intros. unfold delay. destruct (π a); reflexivity. Qed.

Lemma All_map_ext {A B} (P : A -> Type) (f g : A -> B) : forall l, All P l -> (forall x, P x -> f x = g x) ->
  map f l = map g l.
Proof. induction 1 as [|x l Hx _ IH]; intros H; cbn; [reflexivity|]. rewrite (H x Hx), IH by exact H. reflexivity. Qed.

Lemma map_combine_l {A B C} (f : A -> C) (g : B -> B) : forall l1 l2,
  map (fun x => (f (fst x), g (snd x))) (combine l1 l2) = combine (map f l1) (map g l2).
Proof. induction l1 as [|x l1 IH]; intros [|y l2]; cbn; auto. rewrite IH. reflexivity. Qed.

Theorem strip_trans : forall Σ tb lvl π t d,
  strip (trans_at Σ tb lvl π d t) = trans_at Σ tb lvl strict_policy d t.
Proof.
  intros Σ tb lvl. induction lvl as [lvl IHl] using lt_wf_ind; intros π t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d.
  all: try (destruct lvl; reflexivity).
  - rewrite !tr_rel. destruct (Nat.ltb n d); reflexivity.
  - assert (E : forall π', trans_at Σ tb lvl π' d (T.tCast t1 c t2) = trans_at Σ tb lvl π' d t1)
      by (destruct lvl; reflexivity).
    rewrite !E. apply IHt1.
  - rewrite !tr_prod. cbn [strip]. rewrite IHt1, IHt2. reflexivity.
  - rewrite !tr_lambda. cbn [strip]. rewrite IHt1, IHt2. reflexivity.
  - rewrite !tr_letin. cbn [strip]. rewrite strip_delay, IHt1, IHt2, IHt3. reflexivity.
  - rewrite !tr_app. rewrite strip_mkIApps, IHt, !map_map. f_equal. apply All_map_id' in X || idtac.
    induction X; cbn; [reflexivity|]. rewrite strip_delay, p, IHX. reflexivity.
  - rewrite !tr_case. cbn [strip]. f_equal.
    + destruct X as (Hp & _ & Hi). rewrite map_app. f_equal.
      * rewrite map_map. clear -Hp. induction Hp; cbn; [reflexivity|]. rewrite p, IHHp. reflexivity.
      * destruct (T.pinvert p0) as [inds|]; cbn in Hi |- *; [|reflexivity].
        rewrite map_map. clear -Hi. induction Hi; cbn; [reflexivity|]. rewrite p, IHHi. reflexivity.
    + destruct X as (_ & Hr & _). apply Hr.
    + apply IHt.
    + rewrite (map_combine_l (fun ctx => map (fun d0 => (fst d0, option_map strip (snd d0))) ctx) strip).
      f_equal.
      * unfold case_ctxs. destruct (case_view Σ ci p0 l) as [ctxs|].
        2:{ unfold names_ctxs. rewrite map_map. apply map_ext. intros br. rewrite map_map. reflexivity. }
        destruct lvl as [|l']; [unfold names_ctxs; rewrite map_map; apply map_ext; intros br; rewrite map_map; reflexivity|].
        rewrite map_map. apply map_ext. intros ctx. unfold ctx_trans. induction ctx as [|[na [b|]] ctx IHc]; cbn; [reflexivity| |].
        -- rewrite IHc. f_equal. f_equal. f_equal. apply (IHl l'). lia.
        -- rewrite IHc. reflexivity.
      * rewrite map_map. clear -X0. induction X0; cbn; [reflexivity|]. rewrite p, IHX0. reflexivity.
  - rewrite !tr_proj. cbn [strip]. rewrite IHt. reflexivity.
  - rewrite !tr_fix. cbn [strip]. f_equal. rewrite map_map. apply (All_map_ext _ _ _ _ X).
    intros df [Ht Hb]. rewrite Ht, Hb. reflexivity.
  - rewrite !tr_cofix. rewrite strip_mkIApps. cbn [strip]. f_equal.
    rewrite !(concat_map strip). f_equal. rewrite !map_map. apply (All_map_ext _ _ _ _ X).
    intros df [Ht Hb]. cbn. rewrite strip_delay, Ht, strip_hole_lams_eq, Hb. reflexivity.
Qed.

Corollary il_to_tterm_strip_trans : forall Σ tb lvl π t d, tfront_clean t = true ->
  LIs tb (leaves_at lvl Σ d t) -> il_to_tterm tb d (strip (trans_at Σ tb lvl π d t)) = t.
Proof. intros. rewrite strip_trans. apply il_to_tterm_trans; assumption. Qed.
