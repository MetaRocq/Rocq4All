(* Distributed under the terms of the MIT license. *)
(** * LazyFrontTotal.v — the front end answers [Some] (WP-D2, part 2)

    [lazy_front Σ Γ t <> None] from conditions on the INPUT, not on the
    front end's output ([front_input], section 3):

    - every leaf of the goal and of every reachable δ body is not [Lbad]
      (no [tVar], [tEvar], primitive, array, and the branch let-bodies'
      nesting fits the level [front_level Σ]);
    - every fixpoint of the goal and of every reachable δ body (branch
      let-bodies from Σ included) has its index in range and its
      recursive binder on the type's syntactic telescope
      ([fixok_at]; WP-D3's telescope obligation);
    - a finite set [R] of atoms containing the goal's atoms and closed
      under δ bodies, on which a [rank] decreases along δ bodies (no
      cycle: the post-order of the search is then the linker's order),
      and whose search cost [closure_cost R] fits the step bound
      [closure_bound] (2^30).

    Section 1: the code of a term is scoped ([iscoped]) when its leaves
    are.  Section 2: the search terminates within [closure_cost R] steps
    and emits children before parents.  Section 3: the theorem.  The
    discharge of [front_input] from syntactic conditions is [LazyFrontEnv.v]. *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyReadbackTrans LazyFrontFacts TemplateRed.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Scoping of the translation *)

(** The fixpoint condition, hereditarily, with the branch let-bodies at
    the next level down (as [leaves_at] and [trans_at] read them). *)
Definition tele_okb (k : nat) (ty : T.term) : bool :=
  match tred_telescope_binder k ty with Some _ => true | None => false end.

Fixpoint fixok_at (lvl : nat) (Σ : E.global_declarations) {struct lvl} : T.term -> bool :=
  fix fo (t : T.term) {struct t} : bool :=
  match t with
  | T.tCast t _ _ => fo t
  | T.tProd _ A B | T.tLambda _ A B => fo A && fo B
  | T.tLetIn _ b A t => fo b && fo A && fo t
  | T.tApp f args => fo f && forallb fo args
  | T.tCase ci p c brs =>
      forallb fo p.(T.pparams) && match p.(T.pinvert) with Some l => forallb fo l | None => true end &&
      fo p.(T.preturn) && fo c && forallb (fun br => fo br.(T.bbody)) brs &&
      match case_view Σ ci p brs with
      | Some ctxs =>
          match lvl with
          | 0 => true
          | S l => forallb (fun ctx => forallb (fun x => match snd x with Some b => fixok_at l Σ b | None => true end) ctx) ctxs
          end
      | None => true
      end
  | T.tProj _ c => fo c
  | T.tFix mfix i =>
      Nat.ltb i #|mfix| && forallb (fun d => tele_okb d.(B.rarg) d.(B.dtype) && fo d.(B.dtype) && fo d.(B.dbody)) mfix
  | T.tCoFix mfix _ => forallb (fun d => fo d.(B.dtype) && fo d.(B.dbody)) mfix
  | _ => true
  end.

Lemma iclosed_delay π a k p : iclosed k (delay π a p) = iclosed k p.
Proof. unfold delay. destruct (π a); reflexivity. Qed.
Lemma ifix_ok_delay π a p : ifix_ok (delay π a p) = ifix_ok p.
Proof. unfold delay. destruct (π a); reflexivity. Qed.
Lemma atoms_of_delay π a p : atoms_of (delay π a p) = atoms_of p.
Proof. unfold delay. destruct (π a); reflexivity. Qed.

Lemma ifix_ok_mkIApps f args : ifix_ok (mkIApps f args) = ifix_ok f && forallb ifix_ok args.
Proof.
  revert f; induction args as [|a args IH]; intros f; cbn; [rewrite andb_true_r; reflexivity|].
  rewrite IH. cbn. rewrite andb_assoc. reflexivity.
Qed.

Lemma atoms_of_mkIApps f args g : In g (atoms_of (mkIApps f args)) <-> In g (atoms_of f) \/ exists a, In a args /\ In g (atoms_of a).
Proof.
  revert f; induction args as [|a args IH]; intros f; cbn.
  - split; [intros H; left; exact H|intros [H|(? & [] & _)]; exact H].
  - rewrite IH. cbn. rewrite in_app_iff. split.
    + intros [[H|H]|(a' & H1 & H2)]; [left; exact H|right; exists a; auto|right; exists a'; auto].
    + intros [H|(a' & [<-|H1] & H2)]; [left; left; exact H|left; right; exact H2|right; exists a'; auto].
Qed.

Lemma hole_lams_iclosed n na g b k : iclosed k (hole_lams n na (Iatom g) b) = iclosed (n + k) b.
Proof. revert k. induction n as [|n IH]; intros k; cbn [hole_lams iclosed]; [reflexivity|]. rewrite IH. cbn. rewrite Nat.add_succ_r. reflexivity. Qed.

Lemma hole_lams_ifix n na g b : ifix_ok (hole_lams n na (Iatom g) b) = ifix_ok b.
Proof. induction n as [|n IH]; cbn [hole_lams ifix_ok]; [reflexivity|]. exact IH. Qed.

Lemma hole_lams_atoms n na g b x : In x (atoms_of (hole_lams n na (Iatom g) b)) -> x = g \/ In x (atoms_of b).
Proof. induction n as [|n IH]; cbn [hole_lams atoms_of]; [auto|]. intros [<-|H]; [left; reflexivity|apply IH, H]. Qed.

Lemma tele_okb_itele Σ tb lvl π : forall ty k d, tele_okb k ty = true -> itele_ok k (trans_at Σ tb lvl π d ty) = true.
Proof.
  induction ty; intros k d H; unfold tele_okb in H; cbn [tred_telescope_binder] in H; try discriminate.
  - rewrite tr_prod. cbn. destruct k as [|k]; [reflexivity|]. apply IHty2. exact H.
  - rewrite tr_letin. cbn. apply IHty3. exact H.
Qed.

Fixpoint ctxc (np : nat) (ctx : list (aname * option il)) : bool :=
  match ctx with
  | [] => true
  | (_, None) :: ctx' => ctxc np ctx'
  | (_, Some b) :: ctx' => ctxc np ctx' && iclosed (length ctx' + np) b
  end.

Lemma iclosed_Icase k ci pars pr c brs : iclosed k (Icase ci pars pr c brs) =
  forallb (iclosed k) pars && iclosed (length (ci_pnames ci) + k) pr && iclosed k c &&
  forallb (fun br => ctxc (length pars) (fst br) && iclosed (length (fst br) + k) (snd br)) brs.
Proof.
  cbn [iclosed]. f_equal. apply forallb_ext. intros br. f_equal.
  induction (fst br) as [|[? [?|]] ? IH]; cbn; rewrite ?IH; reflexivity.
Qed.

Section Unfold.
Variables (Σ : E.global_declarations) (lvl : nat).
Local Abbreviation fo := (fixok_at lvl Σ).
Lemma fo_cast t c t2 : fo (T.tCast t c t2) = fo t. Proof. destruct lvl; reflexivity. Qed.
Lemma fo_prod na A B : fo (T.tProd na A B) = fo A && fo B. Proof. destruct lvl; reflexivity. Qed.
Lemma fo_lambda na A B : fo (T.tLambda na A B) = fo A && fo B. Proof. destruct lvl; reflexivity. Qed.
Lemma fo_letin na b A t : fo (T.tLetIn na b A t) = fo b && fo A && fo t. Proof. destruct lvl; reflexivity. Qed.
Lemma fo_app f args : fo (T.tApp f args) = fo f && forallb fo args. Proof. destruct lvl; reflexivity. Qed.
Lemma fo_proj p c : fo (T.tProj p c) = fo c. Proof. destruct lvl; reflexivity. Qed.
Lemma fo_fix mfix i : fo (T.tFix mfix i) =
  Nat.ltb i #|mfix| && forallb (fun d => tele_okb d.(B.rarg) d.(B.dtype) && fo d.(B.dtype) && fo d.(B.dbody)) mfix.
Proof. destruct lvl; reflexivity. Qed.
Lemma fo_cofix mfix i : fo (T.tCoFix mfix i) = forallb (fun d => fo d.(B.dtype) && fo d.(B.dbody)) mfix.
Proof. destruct lvl; reflexivity. Qed.
Lemma fo_case ci p c brs : fo (T.tCase ci p c brs) =
  forallb fo p.(T.pparams) && match p.(T.pinvert) with Some l => forallb fo l | None => true end &&
  fo p.(T.preturn) && fo c && forallb (fun br => fo br.(T.bbody)) brs &&
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => true
      | S l => forallb (fun ctx => forallb (fun x => match snd x with Some b => fixok_at l Σ b | None => true end) ctx) ctxs
      end
  | None => true
  end.
Proof. destruct lvl; reflexivity. Qed.

Lemma lv_case_full d ci p c brs : leaves_at lvl Σ d (T.tCase ci p c brs) =
  Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs)) :: Linst p.(T.puinst) (ninv p) ::
  concat (map (leaves_at lvl Σ d) p.(T.pparams)) ++
  match p.(T.pinvert) with Some l => concat (map (leaves_at lvl Σ d) l) | None => [] end ++
  leaves_at lvl Σ (#|p.(T.pcontext)| + d) p.(T.preturn) ++ leaves_at lvl Σ d c ++
  concat (map (fun br => leaves_at lvl Σ (#|br.(T.bcontext)| + d) br.(T.bbody)) brs) ++
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => [Lbad]
      | S l => concat (map (ctx_leaves (leaves_at l Σ) (#|p.(T.pparams)| + #|case_indices p|)) ctxs)
      end
  | None => []
  end.
Proof. destruct lvl; reflexivity. Qed.
End Unfold.

Section Code.
Variables (Σ : E.global_declarations) (tb : tables) (A : gidx -> Prop).

(** A leaf is fine: never [Lbad], an atom whose index satisfies [A]. *)
Definition LOK (l : leaf) : Prop := match l with Lbad => False | Latom a => A (tb_atom tb a) | _ => True end.

Definition CG (d : nat) (c : il) : Prop :=
  iclosed d c = true /\ ifix_ok c = true /\ forall g, In g (atoms_of c) -> A g.

Definition QC (lvl : nat) (π : policy) (t : T.term) : Prop :=
  forall d, Forall LOK (leaves_at lvl Σ d t) -> fixok_at lvl Σ t = true -> CG d (trans_at Σ tb lvl π d t).

Lemma Forall_concat_map {X Y} (P : Y -> Prop) (f : X -> list Y) l :
  Forall P (concat (map f l)) <-> forall x, In x l -> Forall P (f x).
Proof.
  induction l as [|x l IH]; cbn; [split; [intros _ x []|constructor]|].
  split.
  - intros H. apply List.Forall_app in H as [H1 H2]. intros y [<-|Hy]; [exact H1|apply IH; assumption].
  - intros H. rewrite List.Forall_app. split; [apply H; left; reflexivity|apply IH; intros y Hy; apply H; right; exact Hy].
Qed.

Lemma CG_atom d g : A g -> CG d (Iatom g).
Proof. intros H. split; [reflexivity|split; [reflexivity|intros g' [<-|[]]; exact H]]. Qed.

(** The argument list of an application or a cofixpoint encoding. *)
Lemma CG_list d (l : list il) : (forall c, In c l -> CG d c) ->
  forallb (iclosed d) l = true /\ forallb ifix_ok l = true /\ forall g c, In c l -> In g (atoms_of c) -> A g.
Proof.
  intros H. split; [|split].
  - apply forallb_forall. intros c Hc. apply (H c Hc).
  - apply forallb_forall. intros c Hc. apply (H c Hc).
  - intros g c Hc Hg. apply (H c Hc), Hg.
Qed.

Lemma CG_mkIApps d f l : CG d f -> (forall c, In c l -> CG d c) -> CG d (mkIApps f l).
Proof.
  intros [H1 [H2 H3]] Hl. destruct (CG_list d l Hl) as (L1 & L2 & L3).
  split; [rewrite iclosed_mkIApps, H1, L1; reflexivity|split; [rewrite ifix_ok_mkIApps, H2, L2; reflexivity|]].
  intros g Hg. apply atoms_of_mkIApps in Hg as [Hg|(c & Hc & Hg)]; [apply H3, Hg|apply (L3 g c Hc Hg)].
Qed.

Lemma CG_delay π a d p : CG d p -> CG d (delay π a p).
Proof. intros (H1 & H2 & H3). split; [rewrite iclosed_delay; exact H1|split; [rewrite ifix_ok_delay; exact H2|rewrite atoms_of_delay; exact H3]]. Qed.

End Code.

Section CodeOk.
Variables (Σ : E.global_declarations) (tb : tables) (A : gidx -> Prop).
Local Abbreviation LOK := (LOK tb A).
Local Abbreviation CG := (CG A).
Local Abbreviation QC := (QC Σ tb A).

Lemma length_ctx_trans f np ctx : length (ctx_trans f np ctx) = length ctx.
Proof. induction ctx as [|[na b] ctx IH]; cbn; [reflexivity|]. f_equal. exact IH. Qed.

Lemma ctx_trans_cons f np na b ctx :
  ctx_trans f np ((na, b) :: ctx) = (na, option_map (f (#|ctx| + np)) b) :: ctx_trans f np ctx.
Proof. reflexivity. Qed.

Lemma ctx_leaves_cons f np na b ctx :
  ctx_leaves f np ((na, b) :: ctx) = match b with Some b => f (#|ctx| + np) b | None => [] end ++ ctx_leaves f np ctx.
Proof. destruct b; reflexivity. Qed.

Lemma ctx_ok l np (IHl : forall π t, QC l π t) ctx :
  Forall LOK (ctx_leaves (leaves_at l Σ) np ctx) ->
  forallb (fun x => match snd x with Some b => fixok_at l Σ b | None => true end) ctx = true ->
  ctxc np (ctx_trans (trans_at Σ tb l strict_policy) np ctx) = true /\
  forallb (fun d => match snd d with Some b => ifix_ok b | None => true end) (ctx_trans (trans_at Σ tb l strict_policy) np ctx) = true /\
  forall g, In g (flat_map (fun d => match snd d with Some b => atoms_of b | None => [] end)
                   (ctx_trans (trans_at Σ tb l strict_policy) np ctx)) -> A g.
Proof.
  induction ctx as [|[na [b|]] ctx IH]; intros HL Hf.
  - split; [reflexivity|split; [reflexivity|intros g []]].
  - rewrite ctx_leaves_cons in HL. rewrite ctx_trans_cons. cbn [forallb snd] in Hf |- *. cbn [option_map ctxc flat_map snd].
    apply List.Forall_app in HL as [HL1 HL2]. apply andb_true_iff in Hf as [Hf1 Hf2].
    destruct (IH HL2 Hf2) as (I1 & I2 & I3).
    destruct (IHl strict_policy b (#|ctx| + np) HL1 Hf1) as (C1 & C2 & C3).
    rewrite length_ctx_trans, I1, C1, C2, I2. split; [reflexivity|split; [reflexivity|]].
    intros g Hg. apply in_app_iff in Hg as [Hg|Hg]; [apply C3, Hg|apply I3, Hg].
  - rewrite ctx_leaves_cons in HL. rewrite ctx_trans_cons. cbn [forallb snd] in Hf |- *. cbn [option_map ctxc flat_map snd app].
    cbn [app] in HL. apply (IH HL Hf).
Qed.

Definition CX (np : nat) (ctx : list (aname * option il)) : Prop :=
  ctxc np ctx = true /\ forallb (fun d => match snd d with Some b => ifix_ok b | None => true end) ctx = true /\
  forall g, In g (flat_map (fun d => match snd d with Some b => atoms_of b | None => [] end) ctx) -> A g.

Lemma brs_ok (trb : nat -> T.term -> il) d np (brs : list (T.branch T.term)) ctxs :
  Forall2 (fun (br : T.branch T.term) ctx => map fst ctx = br.(T.bcontext)) brs ctxs ->
  (forall ctx, In ctx ctxs -> CX np ctx) ->
  (forall br, In br brs -> CG (#|br.(T.bcontext)| + d) (trb (#|br.(T.bcontext)| + d) br.(T.bbody))) ->
  let L := combine ctxs (map (fun br => trb (#|br.(T.bcontext)| + d) br.(T.bbody)) brs) in
  forallb (fun br => ctxc np (fst br) && iclosed (length (fst br) + d) (snd br)) L = true /\
  forallb (fun br => forallb (fun d => match snd d with Some b => ifix_ok b | None => true end) (fst br) && ifix_ok (snd br)) L = true /\
  forall g, In g (flat_map (fun br => flat_map (fun d => match snd d with Some b => atoms_of b | None => [] end) (fst br)
                          ++ atoms_of (snd br)) L) -> A g.
Proof.
  intros H. induction H as [|br ctx brs ctxs E _ IH]; intros Hc Hb; cbn.
  - split; [reflexivity|split; [reflexivity|intros g []]].
  - destruct (Hc ctx (or_introl eq_refl)) as (X1 & X2 & X3).
    destruct (Hb br (or_introl eq_refl)) as (B1 & B2 & B3).
    destruct IH as (I1 & I2 & I3); [intros; apply Hc; right; assumption|intros; apply Hb; right; assumption|].
    replace (length ctx) with #|br.(T.bcontext)| by (rewrite <- E, length_map; reflexivity).
    rewrite X1, B1, X2, B2, I1, I2. split; [reflexivity|split; [reflexivity|]].
    intros g Hg. rewrite !in_app_iff in Hg. destruct Hg as [[Hg|Hg]|Hg]; [apply X3, Hg|apply B3, Hg|apply I3, Hg].
Qed.

Lemma CX_names np (names : list aname) : CX np (map (fun na => (na, None)) names).
Proof.
  induction names as [|na names IH]; [split; [reflexivity|split; [reflexivity|intros g []]]|].
  destruct IH as (I1 & I2 & I3). split; [exact I1|split; [exact I2|exact I3]].
Qed.

Lemma Forall_LOK_case_parts lvl d ci p c brs : Forall LOK (leaves_at lvl Σ d (T.tCase ci p c brs)) ->
  LOK (Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs))) /\
  (forall x, In x p.(T.pparams) -> Forall LOK (leaves_at lvl Σ d x)) /\
  (forall l x, p.(T.pinvert) = Some l -> In x l -> Forall LOK (leaves_at lvl Σ d x)) /\
  Forall LOK (leaves_at lvl Σ (#|p.(T.pcontext)| + d) p.(T.preturn)) /\
  Forall LOK (leaves_at lvl Σ d c) /\
  (forall br, In br brs -> Forall LOK (leaves_at lvl Σ (#|br.(T.bcontext)| + d) br.(T.bbody))) /\
  (forall ctxs, case_view Σ ci p brs = Some ctxs -> match lvl with 0 => False | S l =>
     forall ctx, In ctx ctxs -> Forall LOK (ctx_leaves (leaves_at l Σ) (#|p.(T.pparams)| + #|case_indices p|) ctx) end).
Proof.
  rewrite lv_case_full. intros H. inversion H as [|? ? H0 H1]; subst. inversion H1 as [|? ? _ H2]; subst.
  rewrite !List.Forall_app in H2. destruct H2 as (Hp & Hi & Hr & Hc & Hb & Hx).
  split; [exact H0|]. split; [apply Forall_concat_map, Hp|]. split.
  { intros l x E Hx'. rewrite E in Hi. apply Forall_concat_map with (x := x) in Hi; assumption. }
  split; [exact Hr|]. split; [exact Hc|]. split; [apply (Forall_concat_map _ (fun br => leaves_at lvl Σ (#|br.(T.bcontext)| + d) br.(T.bbody))), Hb|].
  intros ctxs E. rewrite E in Hx. destruct lvl as [|l].
  - inversion Hx as [|? ? Hbad _]. exact Hbad.
  - apply Forall_concat_map, Hx.
Qed.

Theorem code_ok : forall lvl π t, QC lvl π t.
Proof.
  intros lvl. induction lvl as [lvl IHl] using lt_wf_ind. intros π t.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros d HL Hf.
  (* declined constructors *)
  all: try solve [exfalso; destruct lvl; cbn in HL; inversion HL as [|? ? Hb _]; exact Hb].
  - rewrite tr_rel. rewrite lv_rel in HL. destruct (Nat.ltb_spec n d).
    + split; [apply Nat.ltb_lt; exact H|split; [reflexivity|intros g []]].
    + inversion HL as [|? ? Ha _]. apply CG_atom, Ha.
  - rewrite tr_sort. rewrite lv_sort in HL. inversion HL as [|? ? Ha _]. apply CG_atom, Ha.
  - assert (E : trans_at Σ tb lvl π d (T.tCast t1 c t2) = trans_at Σ tb lvl π d t1) by (destruct lvl; reflexivity).
    assert (E' : leaves_at lvl Σ d (T.tCast t1 c t2) = leaves_at lvl Σ d t1) by (destruct lvl; reflexivity).
    rewrite E. rewrite E' in HL. rewrite fo_cast in Hf. apply IHt1; assumption.
  - rewrite tr_prod. rewrite lv_prod in HL. rewrite fo_prod in Hf. apply List.Forall_app in HL as [H1 H2].
    apply andb_true_iff in Hf as [F1 F2]. destruct (IHt1 d H1 F1) as (A1 & B1 & C1). destruct (IHt2 (S d) H2 F2) as (A2 & B2 & C2).
    split; [cbn; rewrite A1, A2; reflexivity|split; [cbn; rewrite B1, B2; reflexivity|]].
    intros g Hg. cbn in Hg. apply in_app_iff in Hg as [Hg|Hg]; auto.
  - rewrite tr_lambda. rewrite lv_lambda in HL. rewrite fo_lambda in Hf. apply List.Forall_app in HL as [H1 H2].
    apply andb_true_iff in Hf as [F1 F2]. destruct (IHt1 d H1 F1) as (A1 & B1 & C1). destruct (IHt2 (S d) H2 F2) as (A2 & B2 & C2).
    split; [cbn; rewrite A1, A2; reflexivity|split; [cbn; rewrite B1, B2; reflexivity|]].
    intros g Hg. cbn in Hg. apply in_app_iff in Hg as [Hg|Hg]; auto.
  - rewrite tr_letin. rewrite lv_letin in HL. rewrite fo_letin in Hf. rewrite !List.Forall_app in HL. destruct HL as (H1 & H2 & H3).
    apply andb_true_iff in Hf as [[F1 F2]%andb_true_iff F3].
    destruct (CG_delay A π t1 d _ (IHt1 d H1 F1)) as (A1 & B1 & C1). destruct (IHt2 d H2 F2) as (A2 & B2 & C2).
    destruct (IHt3 (S d) H3 F3) as (A3 & B3 & C3).
    split; [cbn; rewrite A1, A2, A3; reflexivity|split; [cbn; rewrite B1, B2, B3; reflexivity|]].
    intros g Hg. cbn in Hg. rewrite !in_app_iff in Hg. destruct Hg as [Hg|[Hg|Hg]]; auto.
  - rewrite tr_app. rewrite lv_app in HL. rewrite fo_app in Hf. apply List.Forall_app in HL as [H1 H2].
    apply andb_true_iff in Hf as [F1 F2]. apply CG_mkIApps; [apply IHt; assumption|].
    intros c Hc. apply in_map_iff in Hc as (a & <- & Ha). apply CG_delay.
    destruct (All_In _ _ _ Ha X) as [Ha']. apply Ha'.
    + apply (proj1 (Forall_concat_map _ _ _) H2), Ha.
    + rewrite forallb_forall in F2. apply F2, Ha.
  - rewrite tr_const. rewrite lv_const in HL. inversion HL as [|? ? Ha _]. apply CG_atom, Ha.
  - rewrite tr_ind. rewrite lv_ind in HL. inversion HL as [|? ? Ha _]. apply CG_atom, Ha.
  - rewrite tr_construct. split; [reflexivity|split; [reflexivity|intros g []]].
  - (* case *)
    destruct (Forall_LOK_case_parts lvl d ci p0 t l HL) as (_ & Hp & Hi & Hr & Hc & Hb & Hx).
    rewrite fo_case in Hf. apply andb_true_iff in Hf as [Hf Fx]. apply andb_true_iff in Hf as [Hf Fb].
    apply andb_true_iff in Hf as [Hf Fc]. apply andb_true_iff in Hf as [Hf Fr]. apply andb_true_iff in Hf as [Fp Fi].
    destruct X as (Xp & Xr & Xi).
    rewrite tr_case.
    set (pars := map (trans_at Σ tb lvl π d) p0.(T.pparams) ++ match p0.(T.pinvert) with Some l => map (trans_at Σ tb lvl π d) l | None => [] end).
    assert (HP : forall c, In c pars -> CG d c).
    { intros c' Hc'. unfold pars in Hc'. apply in_app_iff in Hc' as [Hc'|Hc'].
      - apply in_map_iff in Hc' as (x & <- & Hx'). destruct (All_In _ _ _ Hx' Xp) as [Hx'']. apply Hx''; [apply Hp, Hx'|].
        rewrite forallb_forall in Fp. apply Fp, Hx'.
      - destruct (T.pinvert p0) as [inds|] eqn:Einv; [|destruct Hc'].
        apply in_map_iff in Hc' as (x & <- & Hx'). cbn in Xi. destruct (All_In _ _ _ Hx' Xi) as [Hx''].
        apply Hx''; [apply (Hi inds x eq_refl Hx')|]. rewrite forallb_forall in Fi. apply Fi, Hx'. }
    destruct (CG_list A d pars HP) as (P1 & P2 & P3).
    destruct (Xr (#|T.pcontext p0| + d) Hr Fr) as (R1 & R2 & R3).
    destruct (IHt d Hc Fc) as (C1 & C2 & C3).
    assert (Hnp : #|pars| = #|T.pparams p0| + #|case_indices p0|).
    { unfold pars, case_indices. rewrite length_app, length_map. destruct (T.pinvert p0); [rewrite length_map|]; reflexivity. }
    assert (HX : forall ctx, In ctx (case_ctxs Σ tb lvl ci p0 l) -> CX #|pars| ctx).
    { intros ctx Hctx. unfold case_ctxs in Hctx. destruct (case_view Σ ci p0 l) as [ctxs|] eqn:Ecv.
      - destruct lvl as [|l']; [unfold names_ctxs in Hctx; apply in_map_iff in Hctx as (br & <- & _); apply CX_names|].
        apply in_map_iff in Hctx as (ctx0 & <- & Hctx0). rewrite Hnp.
        apply (ctx_ok l' _ (IHl l' ltac:(lia))).
        + apply (Hx ctxs eq_refl), Hctx0.
        + rewrite forallb_forall in Fx. apply Fx, Hctx0.
      - unfold names_ctxs in Hctx; apply in_map_iff in Hctx as (br & <- & _); apply CX_names. }
    assert (HB : forall br, In br l -> CG (#|br.(T.bcontext)| + d) (trans_at Σ tb lvl π (#|br.(T.bcontext)| + d) br.(T.bbody))).
    { intros br Hbr. destruct (All_In _ _ _ Hbr X0) as [Hbr']. apply Hbr'; [apply Hb, Hbr|].
      rewrite forallb_forall in Fb. apply Fb, Hbr. }
    destruct (brs_ok (trans_at Σ tb lvl π) d #|pars| l _ (case_ctxs_names Σ tb lvl ci p0 l) HX HB) as (B1 & B2 & B3).
    split; [|split].
    + rewrite iclosed_Icase. cbn [ci_pnames cinfo_of]. fold pars. rewrite P1, R1, C1, B1. reflexivity.
    + cbn [ifix_ok]. fold pars. rewrite P2, R2, C2, B2. reflexivity.
    + intros g Hg. cbn [atoms_of] in Hg. fold pars in Hg. rewrite !in_app_iff in Hg.
      destruct Hg as [Hg|[Hg|[Hg|Hg]]].
      * apply in_flat_map in Hg as (c' & Hc' & Hg). apply (P3 g c' Hc' Hg).
      * apply R3, Hg.
      * apply C3, Hg.
      * apply B3, Hg.
  - rewrite tr_proj. rewrite lv_proj in HL. rewrite fo_proj in Hf. inversion HL as [|? ? _ HL1]. inversion HL1 as [|? ? _ HL2].
    destruct (IHt d HL2 Hf) as (A1 & B1 & C1). split; [exact A1|split; [exact B1|exact C1]].
  - (* fix *)
    rewrite tr_fix. rewrite lv_fix in HL. rewrite fo_fix in Hf. apply andb_true_iff in Hf as [Hi Hm].
    set (mf := map (fun df => (df.(B.dname), trans_at Σ tb lvl π d df.(B.dtype), df.(B.rarg),
                                trans_at Σ tb lvl π (#|m| + d) df.(B.dbody))) m).
    assert (Hd : forall df, In df m -> CG d (trans_at Σ tb lvl π d df.(B.dtype)) /\
               CG (#|m| + d) (trans_at Σ tb lvl π (#|m| + d) df.(B.dbody)) /\ tele_okb df.(B.rarg) df.(B.dtype) = true).
    { intros df Hdf. destruct (All_In _ _ _ Hdf X) as [[Xt Xb]].
      apply (proj1 (Forall_concat_map _ _ _) HL) in Hdf as Hl. apply List.Forall_app in Hl as [Hl1 Hl2].
      rewrite forallb_forall in Hm. apply Hm in Hdf as Hm'. apply andb_true_iff in Hm' as [[Ht Hft]%andb_true_iff Hfb].
      split; [apply Xt; assumption|split; [apply Xb; assumption|exact Ht]]. }
    split; [|split].
    + cbn [iclosed]. apply forallb_forall. intros x Hx. unfold mf in Hx. apply in_map_iff in Hx as (df & <- & Hdf).
      destruct (Hd df Hdf) as ((T1 & _) & (D1 & _) & _). unfold mf. rewrite length_map, T1, D1. reflexivity.
    + cbn [ifix_ok]. unfold fix_hdr_ok. rewrite andb_true_iff, andb_true_iff. split; [split|].
      * unfold mf. rewrite length_map. exact Hi.
      * apply forallb_forall. intros x Hx. unfold mf in Hx. apply in_map_iff in Hx as (df & <- & Hdf).
        destruct (Hd df Hdf) as (_ & _ & Ht). unfold fd_tele_ok. cbn. apply tele_okb_itele, Ht.
      * apply forallb_forall. intros x Hx. unfold mf in Hx. apply in_map_iff in Hx as (df & <- & Hdf).
        destruct (Hd df Hdf) as ((_ & T2 & _) & (_ & D2 & _) & _). cbn. rewrite T2, D2. reflexivity.
    + intros g Hg. cbn [atoms_of] in Hg. apply in_flat_map in Hg as (x & Hx & Hg). unfold mf in Hx.
      apply in_map_iff in Hx as (df & <- & Hdf). destruct (Hd df Hdf) as ((_ & _ & T3) & (_ & _ & D3) & _).
      cbn in Hg. apply in_app_iff in Hg as [Hg|Hg]; auto.
  - (* cofix *)
    rewrite tr_cofix. rewrite lv_cofix in HL. rewrite fo_cofix in Hf.
    inversion HL as [|? ? Hco HL1]. inversion HL1 as [|? ? Hho HL2]. apply List.Forall_app in HL2 as [_ HL2].
    apply CG_mkIApps; [apply CG_atom, Hco|].
    intros c Hc. apply in_concat in Hc as (cs & Hcs & Hc). apply in_map_iff in Hcs as (df & <- & Hdf).
    destruct (All_In _ _ _ Hdf X) as [Hx]. destruct Hx as [Xt Xb].
    apply (proj1 (Forall_concat_map _ _ _) HL2) in Hdf as Hl. apply List.Forall_app in Hl as [Hl1 Hl2].
    rewrite forallb_forall in Hf. apply Hf in Hdf as Hf'. apply andb_true_iff in Hf' as [Ft Fb].
    destruct Hc as [<-|[<-|[]]].
    + apply CG_delay, Xt; assumption.
    + destruct (Xb (#|m| + d) Hl2 Fb) as (D1 & D2 & D3). split; [|split].
      * rewrite hole_lams_iclosed. exact D1.
      * rewrite hole_lams_ifix. exact D2.
      * intros g Hg. apply hole_lams_atoms in Hg as [->|Hg]; [exact Hho|apply D3, Hg].
Qed.

End CodeOk.

(** ** 2. The search: termination and post-order *)

Section IterUntil.
Context {X : Type} (done : X -> bool) (f : X -> X).

Lemma iter_until_full p s : done (iter_until done f p s) = false -> iter_until done f p s = Nat.iter (Pos.to_nat p) f s.
Proof.
  revert s. induction p as [q IH|q IH|]; intros s H; cbn in H |- *.
  - destruct (done (f s)) eqn:E0; [rewrite E0 in H; discriminate|].
    destruct (done (iter_until done f q (f s))) eqn:E1; [rewrite E1 in H; discriminate|].
    rewrite (IH (iter_until done f q (f s)) H), (IH (f s) E1). rewrite Pos2Nat.inj_xI, <- !Nat.iter_add.
    rewrite <- Nat.iter_succ_r. f_equal. lia.
  - destruct (done (iter_until done f q s)) eqn:E1; [rewrite E1 in H; discriminate|].
    rewrite (IH _ H), (IH s E1). rewrite Pos2Nat.inj_xO, <- Nat.iter_add. f_equal. lia.
  - reflexivity.
Qed.

Lemma iter_until_done p s : done (Nat.iter (Pos.to_nat p) f s) = true -> done (iter_until done f p s) = true.
Proof.
  intros H. destruct (done (iter_until done f p s)) eqn:E; [reflexivity|].
  rewrite (iter_until_full p s E) in E. congruence.
Qed.

Lemma iter_stable (Hst : forall s, done s = true -> f s = s) n s : done s = true -> Nat.iter n f s = s.
Proof. intros H. induction n as [|n IH]; [reflexivity|]. rewrite Nat.iter_succ, IH. apply Hst, H. Qed.

(** The fuel-driven search ([closure_iter], WP-V7 step 1b): [n + 1]
    chunks of [closure_bound] steps. *)
Lemma closure_iter_done n s : done (Nat.iter (Pos.to_nat closure_bound * S n) f s) = true ->
  done (closure_iter done f n s) = true.
Proof.
  revert s. induction n as [|n IH]; intros s H; cbn [closure_iter];
    destruct (done (iter_until done f closure_bound s)) eqn:E; try exact E.
  - rewrite (iter_until_full closure_bound s E) in E. rewrite Nat.mul_1_r in H. congruence.
  - apply IH. rewrite (iter_until_full closure_bound s E), <- Nat.iter_add.
    replace (Pos.to_nat closure_bound * S n + Pos.to_nat closure_bound)%nat with (Pos.to_nat closure_bound * S (S n))%nat by lia.
    exact H.
Qed.

End IterUntil.

Section Search.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (t : T.term).
Variables (R : list latom) (rank : latom -> nat).
Local Abbreviation step := (closure_step Σ Γ lvl).
Local Abbreviation kids a := (akids Σ Γ lvl a).

(** The rank does not increase along the children, and decreases below
    an atom with a δ body (an inductive's children include its block's
    inductives, of the same rank). *)
Hypothesis HRroot : forall c, In c (rootkids Σ lvl t) -> In c R.
Hypothesis HRclosed : forall a c, In a R -> In c (kids a) -> In c R.
Hypothesis HRrank : forall a c, In a R -> In c (kids a) -> rank c <= rank a.
Hypothesis HRstrict : forall a v c, In a R -> atom_body Σ Γ a = Some v -> In c (kids a) -> rank c < rank a.

Record Inv2 (s : cstate) : Prop := {
  j_inv : Inv Σ Γ lvl t s;
  j_inR : forall a b, In (a, b) (pushed s) -> In a R;
  j_chain : forall pre fr cs post, cs_stack s = pre ++ (fr, cs) :: post ->
    (fr = None -> post = []) /\
    (forall a b, fr = Some (a, b) -> forall a' b' cs', In (Some (a', b'), cs') post -> rank a <= rank a');
  j_sorted : forall pre a v post, cs_out s = pre ++ (a, Some v) :: post -> forall c, In c (kids a) -> In c (map fst post)
}.

Lemma Inv2_cs0 : Inv2 (cs0 Σ lvl t).
Proof.
  split.
  - apply Inv_cs0.
  - intros a b [].
  - intros pre fr cs post E. cbn in E. destruct pre as [|x pre]; cbn in E.
    + inversion E; subst. split; [reflexivity|intros a b [=]].
    + inversion E as [[E1 E2]]. destruct pre; discriminate.
  - intros pre a b post E. cbn in E. destruct pre; discriminate.
Qed.

Lemma frame_kids_R s fr cs c : Inv2 s -> In (fr, cs) (cs_stack s) -> In c cs -> In c R.
Proof.
  intros H2 Hin Hc. destruct (iv_frames _ _ _ _ _ (j_inv _ H2) fr cs Hin) as (pre & E & _).
  assert (Hk : In c (fkids Σ Γ lvl t fr)) by (rewrite E; apply in_app_iff; right; exact Hc).
  destruct fr as [[a b]|]; cbn in Hk; [|apply HRroot, Hk].
  assert (Hp : In (a, b) (pushed s)).
  { unfold pushed. apply in_app_iff. right. apply in_concat. exists [(a, b)]. split; [|left; reflexivity].
    apply in_map_iff. exists (Some (a, b), cs). split; [reflexivity|exact Hin]. }
  pose proof (j_inR _ H2 a b Hp) as HaR.
  apply (HRclosed a); [exact HaR|exact Hk].
Qed.

Lemma in_pushed_frame s fr cs a b : In (fr, cs) (cs_stack s) -> fr = Some (a, b) -> In (a, b) (pushed s).
Proof.
  intros Hin ->. unfold pushed. apply in_app_iff. right. apply in_concat. exists [(a, b)]. split; [|left; reflexivity].
  apply in_map_iff. exists (Some (a, b), cs). split; [reflexivity|exact Hin].
Qed.

Lemma in_pushed_inv s x : In x (pushed s) -> In x (cs_out s) \/ exists cs, In (Some x, cs) (cs_stack s).
Proof.
  unfold pushed. rewrite in_app_iff. intros [H|H]; [left; exact H|right].
  apply in_concat in H as (l & Hl & Hx). apply in_map_iff in Hl as ([fr cs] & <- & Hin).
  unfold frame_pair in Hx. cbn in Hx. destruct fr as [ab|]; [|destruct Hx]. destruct Hx as [<-|[]]. exists cs. exact Hin.
Qed.

Lemma Inv2_pop s fr rest : Inv2 s -> cs_stack s = (fr, []) :: rest -> Inv2 (step s).
Proof.
  intros H2 Estk. pose proof (j_inv _ H2) as HI. rewrite closure_step_eq; unfold closure_step0. rewrite Estk.
  split.
  - pose proof (Inv_step Σ Γ lvl t s HI) as H. rewrite closure_step_eq in H; unfold closure_step0 in H. rewrite Estk in H. exact H.
  - intros a b H. apply (j_inR _ H2 a b). cbn in H. unfold pushed in H |- *. rewrite Estk.
    destruct fr as [ab|]; cbn in H |- *; rewrite !in_app_iff in *; cbn in *; tauto.
  - intros pre fr' cs' post E. cbn in E. apply (j_chain _ H2 ((fr, []) :: pre) fr' cs' post). rewrite Estk, E. reflexivity.
  - intros pre a v post E c Hc. cbn in E. destruct fr as [[a0 b0]|].
    2:{ apply (j_sorted _ H2 pre a v post E c Hc). }
    destruct pre as [|x pre]; cbn in E.
    2:{ injection E as _ E. apply (j_sorted _ H2 pre a v post E c Hc). }
    injection E as Ea Eb' Epost. subst a0 b0 post. set (b := Some v).
    assert (Hab : In (a, b) (pushed s)) by (eapply in_pushed_frame; [rewrite Estk; left; reflexivity|reflexivity]).
    assert (HaR := j_inR _ H2 a b Hab). pose proof (iv_body _ _ _ _ _ HI a b Hab) as Eb.
    destruct (iv_frames _ _ _ _ _ HI (Some (a, b)) [] ltac:(rewrite Estk; left; reflexivity)) as (pre0 & Epre & Hseen).
    rewrite app_nil_r in Epre. cbn in Epre.
    assert (Hs : seen s c) by (apply Hseen; rewrite <- Epre; exact Hc).
    assert (Hrk : rank c < rank a) by (apply (HRstrict a v); [exact HaR|symmetry; exact Eb|exact Hc]).
    apply (iv_seen _ _ _ _ _ HI) in Hs. apply in_map_iff in Hs as ([c' b'] & Ec & Hs). cbn in Ec. subst c'.
    apply in_pushed_inv in Hs as [Hs|(cs & Hs)].
    + apply in_map_iff. exists (c, b'). split; [reflexivity|exact Hs].
    + exfalso. rewrite Estk in Hs. destruct Hs as [E|Hs].
      * injection E as -> _ _. lia.
      * destruct (j_chain _ H2 [] (Some (a, b)) [] rest ltac:(rewrite Estk; reflexivity)) as [_ Hch].
        specialize (Hch a b eq_refl c b' cs Hs). lia.
Qed.

Lemma Inv2_skip s fr c cs rest : Inv2 s -> cs_stack s = (fr, c :: cs) :: rest ->
  aset_mem akey eqb_latom c (cs_seen s) = true -> Inv2 (step s).
Proof.
  intros H2 Estk Ec. pose proof (j_inv _ H2) as HI. rewrite closure_step_eq; unfold closure_step0. rewrite Estk, Ec.
  assert (Hp : pushed (mkcstate (cs_seen s) (cs_out s) ((fr, cs) :: rest) (cs_st s)) = pushed s)
    by (unfold pushed; rewrite Estk; reflexivity).
  split.
  - pose proof (Inv_step Σ Γ lvl t s HI) as H. rewrite closure_step_eq in H; unfold closure_step0 in H. rewrite Estk, Ec in H. exact H.
  - rewrite Hp. apply (j_inR _ H2).
  - intros pre fr' cs' post E. cbn in E. destruct pre as [|x pre]; cbn in E.
    + injection E as E1 E2 E3. subst fr' cs' post. apply (j_chain _ H2 [] fr (c :: cs) rest). rewrite Estk. reflexivity.
    + injection E as Ex E. subst x. apply (j_chain _ H2 ((fr, c :: cs) :: pre) fr' cs' post). rewrite Estk, E. reflexivity.
  - apply (j_sorted _ H2).
Qed.

Lemma Inv2_push s fr c cs rest : Inv2 s -> cs_stack s = (fr, c :: cs) :: rest ->
  aset_mem akey eqb_latom c (cs_seen s) = false -> Inv2 (step s).
Proof.
  intros H2 Estk Ec. pose proof (j_inv _ H2) as HI.
  assert (HcR : In c R) by (apply (frame_kids_R s fr (c :: cs)); [exact H2|rewrite Estk; left; reflexivity|left; reflexivity]).
  pose proof (Inv_step Σ Γ lvl t s HI) as HI'.
  rewrite closure_step_eq in HI' |- *; unfold closure_step0 in HI' |- *. rewrite Estk, Ec in HI' |- *.
  split.
  - exact HI'.
  - intros a b H. unfold pushed in H. cbn in H. rewrite !in_app_iff in H. cbn in H.
    destruct H as [H|[[= -> _]|H]]; [|exact HcR|].
    + apply (j_inR _ H2 a b). unfold pushed. apply in_app_iff. left. exact H.
    + apply (j_inR _ H2 a b). unfold pushed. rewrite Estk. apply in_app_iff. right. exact H.
  - intros pre fr' cs' post E. cbn in E. destruct pre as [|x pre]; cbn in E.
    + injection E as <- <- <-. split; [discriminate|]. intros a b [= <- <-] a' b' cs'' Hin.
      destruct Hin as [E|Hin].
      * injection E as -> _. (* the parent frame *)
        destruct (iv_frames _ _ _ _ _ HI (Some (a', b')) (c :: cs) ltac:(rewrite Estk; left; reflexivity)) as (pre0 & Epre & _).
        assert (Hab : In (a', b') (pushed s)) by (eapply in_pushed_frame; [rewrite Estk; left; reflexivity|reflexivity]).
        cbn in Epre.
        apply HRrank; [apply (j_inR _ H2 a' b' Hab)|]. rewrite Epre. apply in_app_iff. right. left. reflexivity.
      * destruct fr as [[a0 b0]|].
        -- destruct (iv_frames _ _ _ _ _ HI (Some (a0, b0)) (c :: cs) ltac:(rewrite Estk; left; reflexivity)) as (pre0 & Epre & _).
           assert (Hab : In (a0, b0) (pushed s)) by (eapply in_pushed_frame; [rewrite Estk; left; reflexivity|reflexivity]).
           cbn in Epre.
           assert (rank c <= rank a0).
           { apply HRrank; [apply (j_inR _ H2 a0 b0 Hab)|]. rewrite Epre. apply in_app_iff. right. left. reflexivity. }
           destruct (j_chain _ H2 [] (Some (a0, b0)) (c :: cs) rest ltac:(rewrite Estk; reflexivity)) as [_ Hch].
           specialize (Hch a0 b0 eq_refl a' b' cs'' Hin). lia.
        -- destruct (j_chain _ H2 [] None (c :: cs) rest ltac:(rewrite Estk; reflexivity)) as [Hn _].
           rewrite (Hn eq_refl) in Hin. destruct Hin.
    + injection E as _ E. destruct pre as [|y pre]; cbn in E.
      * injection E as E1 E2 E3. subst fr' cs' post. apply (j_chain _ H2 [] fr (c :: cs) rest). rewrite Estk. reflexivity.
      * injection E as Ey E. subst y. apply (j_chain _ H2 ((fr, c :: cs) :: pre) fr' cs' post). rewrite Estk, E. reflexivity.
  - apply (j_sorted _ H2).
Qed.

Lemma Inv2_step s : Inv2 s -> Inv2 (step s).
Proof.
  intros H. destruct (cs_stack s) as [|[fr [|c cs]] rest] eqn:Estk.
  - rewrite closure_step_eq; unfold closure_step0. rewrite Estk. exact H.
  - exact (Inv2_pop s fr rest H Estk).
  - destruct (aset_mem akey eqb_latom c (cs_seen s)) eqn:Ec;
      [exact (Inv2_skip s fr c cs rest H Estk Ec)|exact (Inv2_push s fr c cs rest H Estk Ec)].
Qed.

(** *** The measure *)

Definition wsum (sn : latom -> bool) : list latom -> nat :=
  fix go l := match l with [] => 0 | a :: l => (if sn a then 0 else 2 + #|kids a|) + go l end.

Definition meas (s : cstate) : nat :=
  fold_right (fun fr n => S #|snd fr| + n) 0 (cs_stack s) + wsum (fun a => aset_mem akey eqb_latom a (cs_seen s)) R.

Lemma wsum_mono (sn sn' : latom -> bool) l : (forall a, sn a = true -> sn' a = true) -> wsum sn' l <= wsum sn l.
Proof.
  intros H. induction l as [|a l IH]; cbn; [lia|].
  destruct (sn a) eqn:E; [rewrite (H a E)|destruct (sn' a)]; lia.
Qed.

Lemma wsum_add (sn sn' : latom -> bool) c l : (forall a, sn' a = true <-> a = c \/ sn a = true) -> sn c = false -> In c l ->
  wsum sn' l + (2 + #|kids c|) <= wsum sn l.
Proof.
  intros H Hc. induction l as [|a l IH]; cbn; [intros []|]. intros [->|Hin].
  - rewrite Hc. rewrite (proj2 (H c) (or_introl eq_refl)).
    assert (wsum sn' l <= wsum sn l) by (apply wsum_mono; intros a Ha; apply H; right; exact Ha). lia.
  - specialize (IH Hin). destruct (sn a) eqn:E.
    + rewrite (proj2 (H a) (or_intror E)). lia.
    + destruct (sn' a); lia.
Qed.

Lemma meas_step s : Inv2 s -> cs_done s = false -> meas (step s) < meas s.
Proof.
  intros H2 Hd. unfold cs_done in Hd. destruct (cs_stack s) as [|[fr [|c cs]] rest] eqn:Estk; [discriminate| |].
  - rewrite closure_step_eq; unfold meas, closure_step0. rewrite Estk. cbn. lia.
  - rewrite closure_step_eq; unfold meas, closure_step0. rewrite Estk. destruct (aset_mem akey eqb_latom c (cs_seen s)) eqn:Ec; cbn [cs_stack cs_seen fold_right snd length].
    + lia.
    + assert (HcR : In c R) by (apply (frame_kids_R s fr (c :: cs)); [exact H2|rewrite Estk; left; reflexivity|left; reflexivity]).
      assert (Hw := wsum_add (fun a => aset_mem akey eqb_latom a (cs_seen s)) (fun a => aset_mem akey eqb_latom a (aset_add akey c (cs_seen s))) c R
        ltac:(intros a; cbn beta; rewrite (aset_mem_add akey eqb_latom eqb_latom_iff), orb_true_iff, eqb_latom_iff; reflexivity) Ec HcR).
      change (atom_kids Σ c (aleaves Σ Γ lvl c)) with (akids Σ Γ lvl c). lia.
Qed.

Lemma step_done s : cs_done s = true -> step s = s.
Proof. unfold cs_done, closure_step. destruct (cs_stack s); [reflexivity|discriminate]. Qed.

Lemma meas_done n : forall s, Inv2 s -> meas s <= n -> cs_done (Nat.iter n step s) = true.
Proof.
  induction n as [|n IH]; intros s H2 Hm.
  - cbn. unfold cs_done. unfold meas in Hm. destruct (cs_stack s); [reflexivity|cbn in Hm; lia].
  - destruct (cs_done s) eqn:Hd.
    + rewrite (iter_stable cs_done step step_done (S n) s Hd). exact Hd.
    + rewrite Nat.iter_succ_r. apply IH; [apply Inv2_step, H2|]. pose proof (meas_step s H2 Hd). lia.
Qed.

Definition closure_cost : nat := S #|rootkids Σ lvl t| + wsum (fun _ => false) R.

Lemma wsum_ext (sn sn' : latom -> bool) l : (forall a, sn a = sn' a) -> wsum sn l = wsum sn' l.
Proof. intros H. induction l as [|a l IH]; cbn; [reflexivity|]. rewrite H, IH. reflexivity. Qed.

Lemma meas_cs0 : meas (cs0 Σ lvl t) = closure_cost.
Proof.
  unfold meas, closure_cost, cs0. cbn [cs_stack cs_seen fold_right snd]. rewrite Nat.add_0_r. f_equal.

Qed.

(** The search finishes within the bound, and emits children first. *)
Theorem closure_done n : closure_cost <= Pos.to_nat closure_bound * S n -> cs_done (closure n Σ Γ lvl t) = true.
Proof.
  intros Hc. unfold closure. rewrite leaves_acc_nil, st_fold_eq. fold (cs0 Σ lvl t). destruct (cs_done (cs0 Σ lvl t)) eqn:E; [exact E|].
  assert (Hdn : cs_done (Nat.iter closure_cost step (cs0 Σ lvl t)) = true)
    by (apply meas_done; [apply Inv2_cs0|rewrite meas_cs0; lia]).
  apply closure_iter_done.
  replace (Pos.to_nat closure_bound * S n)%nat with ((Pos.to_nat closure_bound * S n - closure_cost) + closure_cost)%nat by lia.
  rewrite Nat.iter_add, (iter_stable cs_done step step_done _ _ Hdn). exact Hdn.
Qed.

Lemma Inv2_iter n : Inv2 (Nat.iter n step (cs0 Σ lvl t)).
Proof. induction n as [|n IH]; [apply Inv2_cs0|rewrite Nat.iter_succ; apply Inv2_step, IH]. Qed.

Lemma Inv2_closure p : Inv2 (closure p Σ Γ lvl t).
Proof.
  unfold closure. rewrite leaves_acc_nil, st_fold_eq. fold (cs0 Σ lvl t). destruct (cs_done (cs0 Σ lvl t)); [apply Inv2_cs0|].
  destruct (closure_iter_iter cs_done step p (cs0 Σ lvl t)) as [n ->]. apply Inv2_iter.
Qed.

End Search.

(** ** 3. The front end answers on good input *)

Lemma checks_go_intro ng l : forall g0, (forall g c, nth_error l g = Some (Some c) ->
  iscoped ng 0 c = true /\ forall g', In g' (atoms_of c) -> gidx_to_nat g' < gidx_to_nat g0 + g) ->
  checks_go ng g0 l = true.
Proof.
  induction l as [|[c0|] l IH]; intros g0 H; cbn; [reflexivity|..].
  - destruct (H 0 c0 eq_refl) as [H1 H2]. rewrite H1. cbn.
    rewrite (proj2 (forallb_forall _ _));
      [|intros g' Hg'; rewrite gidx_ltb_spec; apply Nat.ltb_lt; specialize (H2 g' Hg'); lia].
    apply IH. intros g c E. destruct (H (S g) c E) as [A B]. split; [exact A|]. intros g' Hg'.
    specialize (B g' Hg'). rewrite gidx_to_nat_succ. lia.
  - apply IH. intros g c E. destruct (H (S g) c E) as [A B]. split; [exact A|]. intros g' Hg'.
    specialize (B g' Hg'). rewrite gidx_to_nat_succ. lia.
Qed.

Lemma index_of_firstn {X} (eqa : X -> X -> bool) (Heq : forall a b, eqa a b = true <-> a = b) x l g :
  In x (firstn g l) -> index_of eqa x l < g.
Proof.
  revert g. induction l as [|y l IH]; intros g H; destruct g as [|g]; cbn in H; try contradiction.
  destruct H as [<-|H]; cbn.
  - rewrite (proj2 (Heq y y) eq_refl). lia.
  - destruct (eqa x y); [lia|]. specialize (IH g H). lia.
Qed.

Record front_input (Σ : E.global_declarations) (Γ : E.context) (t : T.term) (R : list latom) (rank : latom -> nat) : Prop := {
  fi_root : forall c, In c (rootkids Σ (front_level Σ) t) -> In c R;
  fi_closed : forall a c, In a R -> In c (akids Σ Γ (front_level Σ) a) -> In c R;
  fi_rank : forall a c, In a R -> In c (akids Σ Γ (front_level Σ) a) -> rank c <= rank a;
  fi_strict : forall a v c, In a R -> atom_body Σ Γ a = Some v -> In c (akids Σ Γ (front_level Σ) a) -> rank c < rank a;
  fi_goal_leaves : forall l, In l (leaves_at (front_level Σ) Σ 0 t) -> l <> Lbad;
  fi_goal_fix : fixok_at (front_level Σ) Σ t = true;
  fi_body_leaves : forall a v l, In a R -> atom_body Σ Γ a = Some v -> In l (leaves_at (front_level Σ) Σ 0 v) -> l <> Lbad;
  fi_body_fix : forall a v, In a R -> atom_body Σ Γ a = Some v -> fixok_at (front_level Σ) Σ v = true
}.

Section Answer.
Variables (Σ : E.global_declarations) (Γ : E.context) (t : T.term) (R : list latom) (rank : latom -> nat).
Hypothesis HF : front_input Σ Γ t R rank.
Local Abbreviation lvl := (front_level Σ).
Variable C : cstate.
Hypothesis H2 : Inv2 Σ Γ lvl t R rank C.
Hypothesis Hdone : cs_done C = true.
Local Abbreviation P := (prog_of Σ Γ lazy_policy t C).
Local Abbreviation ab := (clo_out C).
Local Abbreviation Ls := (lp_lists P).
Local Abbreviation tb := (lp_tb P).
Local Abbreviation HI := (j_inv _ _ _ _ _ _ _ H2).

Lemma an_inR a b : In (a, b) ab -> In a R.
Proof.
  intros H. apply (j_inR _ _ _ _ _ _ _ H2 a b). rewrite (pushed_done C Hdone). apply in_rev, H.
Qed.

Lemma an_nobad : st_bad (cs_st C) = false.
Proof.
  destruct (st_bad (cs_st C)) eqn:E; [|reflexivity]. exfalso.
  apply (so_bad _ _ (clo_st Σ Γ lvl t C HI Hdone)) in E as [H|(a & b & H1 & H2')].
  - exact (fi_goal_leaves _ _ _ _ _ HF Lbad H eq_refl).
  - pose proof (clo_body Σ Γ lvl t C HI Hdone a b H1) as Eb. unfold aleaves in H2'. rewrite <- Eb in H2'.
    apply in_app_iff in H2' as [H2'|H2']; [|exact (type_leaves_nobad _ _ _ H2')].
    destruct b as [v|]; [|destruct H2'].
    exact (fi_body_leaves _ _ _ _ _ HF a v Lbad (an_inR a (Some v) H1) (eq_sym Eb) H2' eq_refl).
Qed.

Lemma an_atom_lt a : In a (map fst ab) -> gidx_to_nat (tb_atom tb a) < lp_ng P.
Proof. intros H. change tb with (lazy_tables Ls). change (lp_ng P) with #|ab|. rewrite <- (length_map fst ab). apply tb_atom_lt, H. Qed.

Lemma an_LOK_ng v (Hm : forall a, In (Latom a) (leaves_at lvl Σ 0 v) -> In a (map fst ab)) :
  (forall l, In l (leaves_at lvl Σ 0 v) -> l <> Lbad) -> Forall (LOK tb (fun g => gidx_to_nat g < lp_ng P)) (leaves_at lvl Σ 0 v).
Proof.
  intros Hb. apply Forall_forall. intros l Hl. destruct l; cbn; auto; [apply an_atom_lt, Hm, Hl|exact (Hb _ Hl eq_refl)].
Qed.

Lemma an_code : iscoped (gidx_of_nat (lp_ng P)) 0 (lp_code P) = true.
Proof.
  assert (H : Forall (LOK tb (fun g => gidx_to_nat g < lp_ng P)) (leaves_at lvl Σ 0 t)).
  { apply an_LOK_ng; [|apply (fi_goal_leaves _ _ _ _ _ HF)].
    intros a Ha. apply (clo_root Σ Γ lvl t C HI Hdone). apply leaf_kids_in, Ha. }
  destruct (code_ok Σ tb (fun g => gidx_to_nat g < lp_ng P) lvl lazy_policy t 0 H (fi_goal_fix _ _ _ _ _ HF)) as (A1 & A2 & A3).
  change (lp_code P) with (trans_at Σ tb lvl lazy_policy 0 t). unfold iscoped. rewrite A1, A2. cbn.
  apply forallb_forall. intros g Hg. rewrite gidx_ltb_of_nat. apply Nat.ltb_lt, A3, Hg.
Qed.

Lemma an_checks : checks_go (gidx_of_nat (lp_ng P)) gidx_first
  (map (fun x => option_map (trans_at Σ tb lvl lazy_policy 0) (snd x)) ab) = true.
Proof.
  apply checks_go_intro. intros g c E. rewrite nth_error_map in E.
  destruct (nth_error ab g) as [[a [v|]]|] eqn:Eg; cbn in E; try discriminate. injection E as <-.
  assert (Hin : In (a, Some v) ab) by (eapply nth_error_In, Eg).
  pose proof (clo_body Σ Γ lvl t C HI Hdone a (Some v) Hin) as Eb.
  assert (HaR := an_inR a (Some v) Hin).
  assert (Hb : forall l, In l (leaves_at lvl Σ 0 v) -> l <> Lbad)
    by (intros l Hl; apply (fi_body_leaves _ _ _ _ _ HF a v l HaR (eq_sym Eb) Hl)).
  assert (Hf := fi_body_fix _ _ _ _ _ HF a v HaR (eq_sym Eb)).
  assert (Hm : forall c, In (Latom c) (leaves_at lvl Σ 0 v) -> In c (map fst ab)).
  { intros c Hc. apply (clo_kids Σ Γ lvl t C HI Hdone a (Some v) c Hin). apply (body_kids_in Σ Γ lvl a v c (eq_sym Eb) Hc). }
  split.
  - destruct (code_ok Σ tb (fun g => gidx_to_nat g < lp_ng P) lvl lazy_policy v 0 (an_LOK_ng v Hm Hb) Hf) as (A1 & A2 & A3).
    unfold iscoped. apply andb_true_iff; split; [apply andb_true_iff; split; [exact A1|exact A2]|].
    apply forallb_forall. intros g' Hg'. rewrite gidx_ltb_of_nat. apply Nat.ltb_lt, A3, Hg'.
  - (* the post-order *)
    assert (Hdec : ab = firstn g ab ++ (a, Some v) :: skipn (S g) ab).
    { rewrite <- (firstn_skipn g ab) at 1. f_equal.
      clear -Eg. revert g Eg. induction ab as [|x l IH]; intros [|g] E; cbn in E |- *; try discriminate.
      - injection E as ->. reflexivity.
      - apply IH, E. }
    assert (Hout : cs_out C = List.rev (skipn (S g) ab) ++ (a, Some v) :: List.rev (firstn g ab)).
    { unfold clo_out in Hdec. rewrite <- (rev_involutive (cs_out C)), Hdec, rev_app_distr. cbn. rewrite <- app_assoc. reflexivity. }
    assert (Hkid : forall c, In (Latom c) (leaves_at lvl Σ 0 v) -> gidx_to_nat (tb_atom tb c) < g).
    { intros c Hc. pose proof (j_sorted _ _ _ _ _ _ _ H2 _ _ _ _ Hout c (body_kids_in Σ Γ lvl a v c (eq_sym Eb) Hc)) as Hp.
      rewrite map_rev, <- in_rev in Hp.
      change tb with (lazy_tables Ls). rewrite tb_atom_mem, gidx_to_of by (apply Hm, Hc). change (l_atoms Ls) with (map fst ab).
      apply (index_of_firstn _ eqb_latom_iff). rewrite firstn_map. exact Hp. }
    assert (HL : Forall (LOK tb (fun g' => gidx_to_nat g' < g)) (leaves_at lvl Σ 0 v)).
    { apply Forall_forall. intros l Hl. destruct l; cbn; auto; [apply Hkid, Hl|exact (Hb _ Hl eq_refl)]. }
    destruct (code_ok Σ tb (fun g' => gidx_to_nat g' < g) lvl lazy_policy v 0 HL Hf) as (_ & _ & A3).
    intros g' Hg'. specialize (A3 g' Hg'). cbn beta in A3. rewrite gidx_to_nat_first. lia.
Qed.

Lemma an_ok : lp_ok P = true.
Proof.
  cbn [prog_of lp_ok]. rewrite lazy_checks_eq. rewrite an_nobad, Hdone.
  change (iscoped _ 0 (trans_at Σ _ _ lazy_policy 0 t)) with (iscoped (gidx_of_nat (lp_ng P)) 0 (lp_code P)). rewrite an_code.
  cbn. exact an_checks.
Qed.

End Answer.

(** The front end answers [Some] on good input, with its interface. *)
Theorem lazy_front_some Σ Γ t R rank p : front_input Σ Γ t R rank ->
  closure_cost Σ Γ (front_level Σ) t R <= Pos.to_nat closure_bound * S p ->
  exists P, lazy_front p Σ Γ t = Some P /\ front_facts Σ Γ t P.
Proof.
  intros HF Hc. rewrite lazy_front_eq.
  pose proof (Inv2_closure Σ Γ (front_level Σ) t R rank (fi_root _ _ _ _ _ HF) (fi_closed _ _ _ _ _ HF) (fi_rank _ _ _ _ _ HF)
    (fi_strict _ _ _ _ _ HF) p) as H2.
  pose proof (closure_done Σ Γ (front_level Σ) t R rank (fi_root _ _ _ _ _ HF) (fi_closed _ _ _ _ _ HF) (fi_rank _ _ _ _ _ HF)
    (fi_strict _ _ _ _ _ HF) p Hc) as Hd.
  revert H2 Hd. generalize (closure p Σ Γ (front_level Σ) t). intros C H2 Hd.
  pose proof (an_ok Σ Γ t R rank HF C H2 Hd) as Hok. rewrite Hok.
  eexists. split; [reflexivity|]. apply prog_of_facts; [exact (j_inv _ _ _ _ _ _ _ H2)|exact Hok].
Qed.
