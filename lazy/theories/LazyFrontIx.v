(* Distributed under the terms of the MIT license. *)
(** * LazyFrontIx.v — the sweep over per-atom lists reads as Σ (E3b)

    [LazyFront] §9 states the sweep and the program over per-atom lists
    [ev a] / per-inductive lists [iv i].  Every function of the front end
    reads [Σ] only through [tred_lookup] (the [*_lk] lemmas), so lists
    with [Σ]'s lookups ([lk_eq]) give the program over [Σ]
    ([prog_of_sweep_ix_eq], [mk_lazy_prog_at_eq]).  The short lists
    [fe_env lookup ns Σ] are such lists whenever [lookup] finds what
    [tred_lookup Σ] finds ([fe_env_lk], [mk_lazy_prog_lk_eq]), whatever
    the names collected ([kns_acc]) are: a name missed only costs a walk
    of [Σ].  The extracted [mk_lazy_prog] uses [Σ] itself
    ([mk_lazy_prog_ix]); E3B instantiates [lookup]. *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine Thunk.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect LazyFrontTotal.
Import ListNotations.

Set Default Goal Selector "!".

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Lemma fold_right_leaves {A} (F : A -> list leaf -> list leaf) (G : A -> list leaf) acc l :
  Forall (fun a => forall acc, F a acc = G a ++ acc) l -> fold_right F acc l = concat (map G l) ++ acc.
Proof.
  induction 1 as [|a l Ha _ IH]; [reflexivity|]. cbn. rewrite IH, Ha, app_assoc. reflexivity.
Qed.

Lemma ctx_leaves_acc_app F G np ctx acc : (forall d t acc, F d t acc = G d t ++ acc) ->
  ctx_leaves_acc F np ctx acc = ctx_leaves G np ctx ++ acc.
Proof.
  intros H. unfold ctx_leaves_acc, ctx_leaves.
  induction ctx as [|[na [b|]] ctx IH]; cbn; [reflexivity| |exact IH].
  rewrite IH, H, app_assoc. reflexivity.
Qed.

Section LeavesAcc.
Variables (lvl : nat) (Σ : E.global_declarations).
Local Notation la := (leaves_acc lvl Σ).

Lemma la_app d f args acc : la d (T.tApp f args) acc = la d f (fold_right (la d) acc args).
Proof. destruct lvl; reflexivity. Qed.
Lemma la_fix d mfix i acc : la d (T.tFix mfix i) acc =
  fold_right (fun df r => la d df.(B.dtype) (la (#|mfix| + d) df.(B.dbody) r)) acc mfix.
Proof. destruct lvl; reflexivity. Qed.
Lemma la_case d ci p c brs acc : la d (T.tCase ci p c brs) acc =
  let cv := case_view Σ ci p brs in
  let tail := match cv with
              | Some ctxs => match lvl with
                             | 0 => Lbad :: acc
                             | S l => fold_right (fun ctx acc => ctx_leaves_acc (leaves_acc l Σ)
                                        (#|p.(T.pparams)| + #|case_indices p|) ctx acc) acc ctxs
                             end
              | None => acc
              end in
  let tail := fold_right (fun br r => la (#|br.(T.bcontext)| + d) br.(T.bbody) r) tail brs in
  let tail := la (#|p.(T.pcontext)| + d) p.(T.preturn) (la d c tail) in
  let tail := match p.(T.pinvert) with Some l => fold_right (la d) tail l | None => tail end in
  Lind ci.(ci_ind) (is_frozen cv) :: Linst p.(T.puinst) (ninv p) :: fold_right (la d) tail p.(T.pparams).
Proof. destruct lvl; reflexivity. Qed.

Lemma lv_case_eq d ci p c brs : leaves_at lvl Σ d (T.tCase ci p c brs) =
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

End LeavesAcc.

Lemma leaves_acc_app lvl : forall Σ t d acc, leaves_acc lvl Σ d t acc = leaves_at lvl Σ d t ++ acc.
Proof.
  induction lvl as [|l IHl]; intros Σ t; induction t using ast_ind; intros d acc.
  all: lazymatch goal with |- leaves_acc ?L _ _ _ _ = _ =>
       lazymatch goal with
       | |- context [T.tApp _ _] =>
           rewrite la_app, (fold_right_leaves _ (leaves_at L Σ d))
             by (eapply List.Forall_impl; [|eassumption]; intros a Ha acc'; apply Ha);
           rewrite IHt, lv_app, app_assoc; reflexivity
       | |- context [T.tFix _ _] =>
           rewrite la_fix, lv_fix;
           apply (fold_right_leaves _ (fun df => leaves_at L Σ d df.(B.dtype) ++ leaves_at L Σ (#|mfix| + d) df.(B.dbody)));
           eapply List.Forall_impl; [|eassumption]; intros df [H1 H2] acc'; rewrite H2, H1, app_assoc; reflexivity
       | |- context [T.tCase _ _ _ _] => idtac
       | |- context [T.tRel ?n] => cbn -[Nat.ltb]; destruct (Nat.ltb n d); reflexivity
       | _ => cbn; rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt, ?app_assoc; reflexivity
       end end.
  all: lazymatch goal with |- leaves_acc ?L _ _ _ _ = _ => set (LL := L) end.
  all: rewrite la_case, lv_case_eq; cbn zeta; cbn [app]; do 2 f_equal.
  all: rewrite (fold_right_leaves _ (leaves_at LL Σ d)) by (eapply List.Forall_impl; [|eassumption]; intros a Ha acc'; apply Ha).
  all: rewrite <- app_assoc; f_equal.
  all: destruct (T.pinvert p) as [li|] eqn:Ei;
    [rewrite (fold_right_leaves _ (leaves_at LL Σ d)) by (eapply List.Forall_impl; [|exact (H0 li eq_refl)]; intros a Ha acc'; apply Ha);
     rewrite <- app_assoc; f_equal|cbn [app]].
  all: rewrite IHt, IHt0.
  all: rewrite (fold_right_leaves _ (fun br => leaves_at LL Σ (#|br.(T.bcontext)| + d) br.(T.bbody)))
         by (eapply List.Forall_impl; [|eassumption]; intros a Ha acc'; apply Ha).
  all: destruct (case_view Σ ci p brs) as [ctxs|]; subst LL; cbn [app].
  all: try rewrite (fold_right_leaves _ (ctx_leaves (leaves_at l Σ) _))
         by (apply Forall_forall; intros ctx _ acc'; apply ctx_leaves_acc_app; intros; apply IHl).
  all: rewrite <- ?app_assoc; reflexivity.
Qed.

Lemma leaves_acc_nil lvl Σ d t : leaves_acc lvl Σ d t [] = leaves_at lvl Σ d t.
Proof. rewrite leaves_acc_app. apply app_nil_r. Qed.

(** ** The index reads as [Σ] *)

Definition lk_eq (Σ1 Σ2 : E.global_declarations) : Prop := forall kn, tred_lookup Σ1 kn = tred_lookup Σ2 kn.

Lemma tred_lookup_app pre rest kn :
  tred_lookup (pre ++ rest) kn = match tred_lookup pre kn with Some d => Some d | None => tred_lookup rest kn end.
Proof. induction pre as [|[k d] pre IH]; cbn; [reflexivity|]. destruct (eqb k kn); [reflexivity|exact IH]. Qed.

(** The short lists read as [Σ] when [lookup] finds what [tred_lookup Σ] finds. *)
Lemma fe_env_lk lookup Σ ns : (forall kn, lookup kn = tred_lookup Σ kn) -> lk_eq (fe_env lookup ns Σ) Σ.
Proof.
  intros Hl kn. induction ns as [|k ns IH]; [reflexivity|]. cbn [fe_env fold_right].
  change (fold_right _ Σ ns) with (fe_env lookup ns Σ).
  destruct (lookup k) as [d|] eqn:E; [|exact IH].
  cbn [tred_lookup]. destruct (eqb k kn) eqn:Ek; [|exact IH].
  apply eqb_eq in Ek. subst k. rewrite <- Hl. now rewrite E.
Qed.

Lemma ctx_leaves_lk_ext f g np ctx : (forall n t, f n t = g n t) -> ctx_leaves f np ctx = ctx_leaves g np ctx.
Proof.
  intros H. induction ctx as [|[na [b|]] ctx IH]; [reflexivity| |exact IH].
  change (ctx_leaves f np ((na, Some b) :: ctx)) with (f (#|ctx| + np) b ++ ctx_leaves f np ctx).
  change (ctx_leaves g np ((na, Some b) :: ctx)) with (g (#|ctx| + np) b ++ ctx_leaves g np ctx).
  rewrite IH, H. reflexivity.
Qed.

Section Lk.
Variables (Σ1 Σ2 : E.global_declarations).
Hypothesis H : lk_eq Σ1 Σ2.

Lemma lz_lookup_lk kn : lz_lookup Σ1 kn = lz_lookup Σ2 kn.
Proof. apply H. Qed.

Lemma lz_inductive_lk i : lz_inductive Σ1 i = lz_inductive Σ2 i.
Proof. unfold lz_inductive, tred_inductive. now rewrite H. Qed.

Lemma lz_constructor_lk i k : lz_constructor Σ1 i k = lz_constructor Σ2 i k.
Proof. unfold lz_constructor. now rewrite lz_inductive_lk. Qed.

Lemma case_view_lk ci p brs : case_view Σ1 ci p brs = case_view Σ2 ci p brs.
Proof. unfold case_view. now rewrite lz_inductive_lk. Qed.

Lemma leaves_at_lk : forall lvl t d, leaves_at lvl Σ1 d t = leaves_at lvl Σ2 d t.
Proof.
  induction lvl as [|l IHl]; intros t; induction t using ast_ind; intros d; autorewrite with lv;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try (f_equal; f_equal; apply map_ext_Forall; fmp; now rewrite Hx).
  all: try (f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: try (do 2 f_equal; f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: try (do 4 f_equal; apply map_ext_Forall; fmp; destruct Hx as [h1 h2]; now rewrite h1, h2).
  all: match goal with |- context [leaves_at ?L Σ1] =>
    assert (Hm : forall l0 dd, Forall (fun x => forall d, leaves_at L Σ1 d x = leaves_at L Σ2 d x) l0 ->
      map (leaves_at L Σ1 dd) l0 = map (leaves_at L Σ2 dd) l0) by (intros; apply map_ext_Forall; fmp; apply Hx);
    rewrite case_view_lk, IHt0, (Hm _ _ H0);
    rewrite (@map_ext_Forall _ _ (fun br => leaves_at L Σ1 (#|T.bcontext br| + d) (T.bbody br))
                                (fun br => leaves_at L Σ2 (#|T.bcontext br| + d) (T.bbody br)) brs) by (fmp; apply Hx)
  end.
  all: destruct (T.pinvert p) as [l0|] eqn:Ei; [rewrite (Hm l0) by (apply H1; reflexivity)|].
  all: unfold case_leaves; rewrite case_view_lk; destruct (case_view Σ2 ci p brs); try reflexivity.
  all: do 2 f_equal; repeat (apply f_equal2; [reflexivity|]); f_equal; apply map_ext; intros ctx; apply ctx_leaves_lk_ext; intros; apply IHl.
Qed.

Lemma leaves_acc_lk lvl d t acc : leaves_acc lvl Σ1 d t acc = leaves_acc lvl Σ2 d t acc.
Proof. now rewrite !leaves_acc_app, leaves_at_lk. Qed.

Lemma fbe {A} (f g : A -> bool) l : Forall (fun x => f x = g x) l -> forallb f l = forallb g l.
Proof. induction 1; cbn; congruence. Qed.

Lemma fixok_at_lk : forall lvl t, fixok_at lvl Σ1 t = fixok_at lvl Σ2 t.
Proof.
  induction lvl as [|l IHl]; intros t; induction t using ast_ind;
    rewrite ?fo_cast, ?fo_prod, ?fo_lambda, ?fo_letin, ?fo_app, ?fo_proj, ?fo_fix, ?fo_case;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try match goal with Hf : Forall _ ?l |- context [forallb _ ?l] =>
         first [ now rewrite (fbe _ _ _ Hf)
               | f_equal; apply fbe; eapply Forall_impl; [exact Hf|]; intros x [h1 h2]; now rewrite h1, h2
               | apply fbe; eapply Forall_impl; [exact Hf|]; intros x [h1 h2]; now rewrite h1, h2 ] end.
  all: rewrite case_view_lk, (fbe _ _ _ H0), IHt0,
         (fbe (fun br => fixok_at _ Σ1 (T.bbody br)) (fun br => fixok_at _ Σ2 (T.bbody br)) brs) by (fmp; apply Hx).
  all: destruct (T.pinvert p); [rewrite (fbe _ _ _ (H1 _ eq_refl))|]; try reflexivity.
  all: destruct (case_view Σ2 ci p brs); try reflexivity.
  all: f_equal; apply forallb_ext; intros ctx; apply forallb_ext; intros [? [b|]]; [apply IHl|reflexivity].
Qed.

Lemma atom_body_lk Γ a : atom_body Σ1 Γ a = atom_body Σ2 Γ a.
Proof. destruct a; cbn; rewrite ?H; reflexivity. Qed.

Lemma atom_dterms_lk a : atom_dterms Σ1 a = atom_dterms Σ2 a.
Proof. destruct a; unfold atom_dterms; rewrite ?H, ?lz_inductive_lk; reflexivity. Qed.

Lemma atom_marks_lk a : atom_marks Σ1 a = atom_marks Σ2 a.
Proof. destruct a; unfold atom_marks; rewrite ?lz_inductive_lk; reflexivity. Qed.

Lemma atom_kids_lk a ls : atom_kids Σ1 a ls = atom_kids Σ2 a ls.
Proof. destruct a; unfold atom_kids; rewrite ?lz_inductive_lk; reflexivity. Qed.

Lemma anctors_lk a : anctors Σ1 a = anctors Σ2 a.
Proof. destruct a; unfold anctors; rewrite ?lz_inductive_lk; reflexivity. Qed.

Lemma atom_leaves_lk lvl a b : atom_leaves Σ1 lvl a b = atom_leaves Σ2 lvl a b.
Proof.
  unfold atom_leaves, atom_type_leaves. rewrite atom_marks_lk, atom_dterms_lk.
  rewrite (map_ext (fun x => leaves_acc lvl Σ1 (fst x) (snd x) []) (fun x => leaves_acc lvl Σ2 (fst x) (snd x) []))
    by (intros; apply leaves_acc_lk).
  destruct b; rewrite ?leaves_acc_lk; reflexivity.
Qed.

Lemma kid_add_lk hb s c : kid_add Σ1 hb s c = kid_add Σ2 hb s c.
Proof. unfold kid_add. now rewrite anctors_lk. Qed.

Lemma fold_kid_add_lk hb l s : fold_left (kid_add Σ1 hb) l s = fold_left (kid_add Σ2 hb) l s.
Proof. revert s; induction l; intros s; cbn; rewrite ?kid_add_lk; auto. Qed.

Lemma sproc_lk lvl s x : sproc Σ1 lvl s x = sproc Σ2 lvl s x.
Proof. unfold sproc. now rewrite atom_leaves_lk, atom_kids_lk, fold_kid_add_lk. Qed.

Lemma sroot_lk ls : sroot Σ1 ls = sroot Σ2 ls.
Proof. unfold sroot. now rewrite fold_kid_add_lk. Qed.

Lemma inert_lk Γ lvl a : inert Σ1 Γ lvl a = inert Σ2 Γ lvl a.
Proof. unfold inert. now rewrite atom_body_lk, atom_leaves_lk. Qed.

Lemma sshapes_lk a n : sshapes Σ1 a n = sshapes Σ2 a n.
Proof. destruct a; unfold sshapes; rewrite ?lz_inductive_lk; reflexivity. Qed.

Lemma ctor_shape_lk x : ctor_shape Σ1 x = ctor_shape Σ2 x.
Proof. destruct x as [[i k] u]. unfold ctor_shape. now rewrite lz_constructor_lk. Qed.

End Lk.

(** ** The sweep and the program over the short lists *)

Section Ix.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat).
Variable ev : latom -> E.global_declarations.
Hypothesis Hev : forall a, lk_eq (ev a) Σ.

Lemma fold_sproc_ix l s : fold_left (sproc_ix ev lvl) l s = fold_left (sproc Σ lvl) l s.
Proof. revert s; induction l; intros s; cbn [fold_left]; [reflexivity|]. unfold sproc_ix at 2. now rewrite (sproc_lk _ _ (Hev _)), IHl. Qed.

Lemma sround_ix_eq P k s : sround_ix ev Γ lvl P k s = sround Σ Γ lvl P k s.
Proof.
  unfold sround_ix, sround. destruct (bres _ _) as [g nb]. destruct g; [reflexivity|].
  rewrite (map_ext (fun a => (a, atom_body (ev a) Γ a)) (fun a => (a, atom_body Σ Γ a))) by (intros; now rewrite (atom_body_lk _ _ (Hev _))).
  now rewrite fold_sproc_ix.
Qed.

Lemma sround2_ix_eq kn s : sround2_ix ev Γ lvl kn s = sround2 Σ Γ lvl kn s.
Proof. unfold sround2_ix, sround2. rewrite !sround_ix_eq. destruct (sround _ _ _ _ _ s); rewrite ?sround_ix_eq; reflexivity. Qed.

Lemma shyps_ix_eq j Γr s : shyps_ix ev Γ lvl j Γr s = shyps Σ Γ lvl j Γr s.
Proof. revert j s; induction Γr; intros j s; cbn; [reflexivity|]. now rewrite IHΓr, sround_ix_eq. Qed.

Lemma sdecls_ix_eq Σr s : sdecls_ix ev Γ lvl Σr s = sdecls Σ Γ lvl Σr s.
Proof.
  revert s; induction Σr as [|[kn d] Σr IH]; intros s; cbn; destruct (ss_npend s); try reflexivity.
  now rewrite IH, sround2_ix_eq.
Qed.

End Ix.

Lemma lazy_mreadings_ix_eq Σ iv Ls rd : (forall i, lk_eq (iv i) Σ) ->
  lazy_mreadings_ix iv Ls rd = lazy_mreadings Σ Ls rd.
Proof.
  intros Hiv. unfold lazy_mreadings_ix, lazy_mreadings.
  rewrite (map_ext (fun x : latom * nat => sshapes (match fst x with AInd i _ => iv i | _ => [] end) (fst x) (snd x))
                   (fun x => sshapes Σ (fst x) (snd x)))
    by (intros [a n]; destruct a; cbn [fst snd]; rewrite ?(sshapes_lk _ _ (Hiv _)); reflexivity).
  rewrite (map_ext (fun x : inductive * nat * Instance.t => ctor_shape (iv (fst (fst x))) x) (ctor_shape Σ))
    by (intros x; apply ctor_shape_lk, Hiv).
  reflexivity.
Qed.

Lemma prog_of_sweep_ix_eq ev iv s Σ Γ π t : (forall a, lk_eq (ev a) Σ) -> (forall i, lk_eq (iv i) Σ) ->
  prog_of_sweep_ix ev iv s Σ Γ π t = prog_of_sweep s Σ Γ π t.
Proof.
  intros Hev Hiv. unfold prog_of_sweep_ix, prog_of_sweep. cbv zeta.
  rewrite (lazy_mreadings_ix_eq Σ) by exact Hiv.
  rewrite (forallb_ext (fun a => inert (ev a) Γ (front_level Σ) a) (inert Σ Γ (front_level Σ)))
    by (intros a; apply inert_lk, Hev).
  erewrite (forallb_ext (fun x => match snd x with Some v => fixok_at (front_level Σ) (ev (fst x)) v | None => true end));
    [reflexivity|].
  intros [a [v|]]; cbn [fst snd]; [apply fixok_at_lk, Hev|reflexivity].
Qed.

(** The builder over lists that read as [Σ] is the builder over [Σ] alone. *)
Lemma mk_lazy_prog_at_eq Σt ev iv Σ Γ π t :
  lk_eq Σt Σ -> (forall a, lk_eq (ev a) Σ) -> (forall i, lk_eq (iv i) Σ) ->
  mk_lazy_prog_at Σt ev iv Σ Γ π t =
  prog_of_sweep (sweep Σ Γ (front_level Σ) (leaves_acc (front_level Σ) Σ 0 t [])) Σ Γ π t.
Proof.
  intros Ht Hev Hiv. unfold mk_lazy_prog_at, sweep. cbv zeta.
  rewrite prog_of_sweep_ix_eq by assumption.
  rewrite (sdecls_ix_eq Σ), (shyps_ix_eq Σ) by exact Hev.
  rewrite (leaves_acc_lk _ _ Ht), (sroot_lk _ _ Ht). reflexivity.
Qed.

(** The builder over [lookup]'s short lists (E3B: the carried index's find). *)
Lemma mk_lazy_prog_lk_eq lookup Σ Γ π t : (forall kn, lookup kn = tred_lookup Σ kn) ->
  mk_lazy_prog_lk lookup Σ Γ π t =
  prog_of_sweep (sweep Σ Γ (front_level Σ) (leaves_acc (front_level Σ) Σ 0 t [])) Σ Γ π t.
Proof. intros Hl. apply mk_lazy_prog_at_eq; intros; apply fe_env_lk, Hl. Qed.

(** The extracted builder is the builder over [Σ] alone. *)
Lemma mk_lazy_prog_ix Σ Γ π t :
  mk_lazy_prog Σ Γ π t = prog_of_sweep (sweep Σ Γ (front_level Σ) (leaves_acc (front_level Σ) Σ 0 t [])) Σ Γ π t.
Proof. apply mk_lazy_prog_at_eq; repeat intro; reflexivity. Qed.
