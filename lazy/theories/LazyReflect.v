(* Distributed under the terms of the MIT license. *)
(** * LazyReflect.v — reflection of the IL calculus into [red1t] (WP-D1)

    il2's [TransRed.v] ([red1_trans], [ired_trans]) and [TransSN.sn_cred]
    restated on Rocq4All's erased syntax: the IL image of an [Ast.term] is
    the lazy front end's translation [LazyFront.trans_at], the reduction on
    the source side is C1's [TemplateRed.red1t], open in a de Bruijn
    context [Γ] (a free [tRel k] at depth [d] is the hypothesis atom
    [AHyp (k - d)]).  See [## WP-D1 notes] in LAZY_PORT_PLAN.md for the
    hypotheses ([front_hyps]) that WP-D2 discharges. *)

From Stdlib Require Import List Arith Lia Bool Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Create HintDb tr.
Create HintDb lv.

(** ** 1. Unfolding equations of the front end's recursive functions *)

Definition names_ctxs (brs : list (T.branch T.term)) : list (list (aname * option il)) :=
  map (fun br => map (fun na => (na, None)) br.(T.bcontext)) brs.

Definition case_ctxs (Σ : E.global_declarations) (tb : tables) (lvl : nat) ci (p : T.predicate T.term) brs
  : list (list (aname * option il)) :=
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => names_ctxs brs
      | S l => map (ctx_trans (trans_at Σ tb l strict_policy) (#|p.(T.pparams)| + #|case_indices p|)) ctxs
      end
  | None => names_ctxs brs
  end.

Definition case_pars (f : T.term -> il) (p : T.predicate T.term) : list il :=
  map f p.(T.pparams) ++ match p.(T.pinvert) with Some l => map f l | None => [] end.




Section Eqs.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat) (π : policy).
Local Abbreviation tr := (trans_at Σ tb lvl π).

Lemma tr_rel d k : tr d (tRel k) = if Nat.ltb k d then Irel k else Iatom (tb_atom tb (AHyp (k - d))).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_sort d s : tr d (tSort s) = Iatom (tb_atom tb (ASort s)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_cast d t k v : tr d (tCast t k v) = tr d t.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_prod d na A B : tr d (tProd na A B) = Iprod na (tr d A) (tr (S d) B).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_lam d na A b : tr d (tLambda na A b) = Ilam na (tr d A) (tr (S d) b).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_let d na b A t : tr d (tLetIn na b A t) = Ilet na (delay π b (tr d b)) (tr d A) (tr (S d) t).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_app d f args : tr d (tApp f args) = mkIApps (tr d f) (map (fun a => delay π a (tr d a)) args).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_const d c u : tr d (tConst c u) = Iatom (tb_atom tb (AConst c u)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_ind d i u : tr d (tInd i u) = Iatom (tb_atom tb (AInd i u)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_ctor d i k u : tr d (tConstruct i k u) = Ictor (tb_ctor tb i k u).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_case d ci p c brs : tr d (tCase ci p c brs) =
  Icase (cinfo_of tb ci p (is_frozen (case_view Σ ci p brs))) (case_pars (tr d) p)
        (tr (#|p.(T.pcontext)| + d) p.(T.preturn)) (tr d c)
        (combine (case_ctxs Σ tb lvl ci p brs) (map (fun br => tr (#|br.(T.bcontext)| + d) br.(T.bbody)) brs)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_proj d p c : tr d (tProj p c) = Iproj (tb_proj tb p) (tr d c).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_fix d mfix i : tr d (tFix mfix i) =
  Ifix (map (fun df => (df.(B.dname), tr d df.(B.dtype), df.(B.rarg), tr (#|mfix| + d) df.(B.dbody))) mfix) i.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_cofix d mfix i : tr d (tCoFix mfix i) =
  mkIApps (Iatom (tb_atom tb (ACofix (cofix_meta mfix) i)))
    (concat (map (fun df => [delay π df.(B.dtype) (tr d df.(B.dtype));
                             hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole))
                               (tr (#|mfix| + d) df.(B.dbody))]) mfix)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_var d id : tr d (tVar id) = Iatom 0.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_evar d ev args : tr d (tEvar ev args) = Iatom 0.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_int d i : tr d (tInt i) = Iatom 0.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_float d f : tr d (tFloat f) = Iatom 0.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_string d s : tr d (tString s) = Iatom 0.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_array d u arr def ty : tr d (tArray u arr def ty) = Iatom 0.
Proof. destruct lvl; reflexivity. Qed.
End Eqs.

#[global] Hint Rewrite tr_rel tr_sort tr_cast tr_prod tr_lam tr_let tr_app tr_const tr_ind tr_ctor
  tr_case tr_proj tr_fix tr_cofix tr_var tr_evar tr_int tr_float tr_string tr_array : tr.

Definition case_leaves (Σ : E.global_declarations) (lvl : nat) ci (p : T.predicate T.term) brs : list leaf :=
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => [Lbad]
      | S l => concat (map (ctx_leaves (leaves_at l Σ) (#|p.(T.pparams)| + #|case_indices p|)) ctxs)
      end
  | None => []
  end.

Section LEqs.
Variables (Σ : E.global_declarations) (lvl : nat).
Local Abbreviation lv := (leaves_at lvl Σ).

Lemma lv_rel d k : lv d (tRel k) = if Nat.ltb k d then [] else [Latom (AHyp (k - d))].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_sort d s : lv d (tSort s) = [Latom (ASort s)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_cast d t k v : lv d (tCast t k v) = lv d t.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_prod d na A B : lv d (tProd na A B) = lv d A ++ lv (S d) B.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_lam d na A b : lv d (tLambda na A b) = lv d A ++ lv (S d) b.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_let d na b A t : lv d (tLetIn na b A t) = lv d b ++ lv d A ++ lv (S d) t.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_app d f args : lv d (tApp f args) = lv d f ++ concat (map (lv d) args).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_const d c u : lv d (tConst c u) = [Latom (AConst c u)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_ind d i u : lv d (tInd i u) = [Latom (AInd i u)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_ctor d i k u : lv d (tConstruct i k u) = [Lctor i k u; Lind i false].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_case d ci p c brs : lv d (tCase ci p c brs) =
  Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs)) :: Linst p.(T.puinst) (ninv p) ::
  concat (map (lv d) p.(T.pparams)) ++
  match p.(T.pinvert) with Some l => concat (map (lv d) l) | None => [] end ++
  lv (#|p.(T.pcontext)| + d) p.(T.preturn) ++ lv d c ++
  concat (map (fun br => lv (#|br.(T.bcontext)| + d) br.(T.bbody)) brs) ++
  case_leaves Σ lvl ci p brs.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_proj d p c : lv d (tProj p c) = Lproj p :: Lind p.(proj_ind) false :: lv d c.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_fix d mfix i : lv d (tFix mfix i) =
  concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_cofix d mfix i : lv d (tCoFix mfix i) =
  Latom (ACofix (cofix_meta mfix) i) :: Latom AHole ::
  concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_var d id : lv d (tVar id) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_evar d ev args : lv d (tEvar ev args) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_int d i : lv d (tInt i) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_float d f : lv d (tFloat f) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_string d s : lv d (tString s) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_array d u arr def ty : lv d (tArray u arr def ty) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
End LEqs.

#[global] Hint Rewrite lv_rel lv_sort lv_cast lv_prod lv_lam lv_let lv_app lv_const lv_ind lv_ctor
  lv_case lv_proj lv_fix lv_cofix lv_var lv_evar lv_int lv_float lv_string lv_array : lv.

(** ** 2. Laziness markers: the calculus sees the strict translation *)

Lemma combine_map {A B C D} (f : A -> C) (g : B -> D) (l1 : list A) (l2 : list B) :
  map (fun x => (f (fst x), g (snd x))) (combine l1 l2) = combine (map f l1) (map g l2).
Proof. revert l2; induction l1 as [|a l1 IH]; intros [|b l2]; cbn; f_equal; auto. Qed.

Definition strip_ctx (ctx : list (aname * option il)) : list (aname * option il) :=
  map (fun d => (fst d, option_map strip (snd d))) ctx.

Lemma strip_delay π a p : strip (delay π a p) = strip p.
Proof. unfold delay. destruct (π a); reflexivity. Qed.

Lemma strip_hole_lams k na h b : strip (hole_lams k na h b) = hole_lams k na (strip h) (strip b).
Proof. induction k; cbn; congruence. Qed.

Lemma ctx_trans_strip (f g : nat -> T.term -> il) np ctx :
  (forall d t, strip (f d t) = g d t) -> strip_ctx (ctx_trans f np ctx) = ctx_trans g np ctx.
Proof.
  intros H. induction ctx as [|[na [b|]] ctx IH]; cbn; [reflexivity| |]; unfold strip_ctx in *; cbn; f_equal; auto.
  now rewrite H.
Qed.

Lemma strip_tr : forall lvl Σ tb π t d, strip (trans_at Σ tb lvl π d t) = trans_at Σ tb lvl strict_policy d t.
Proof.
  induction lvl as [|l IHl]; intros Σ tb π t; induction t using ast_ind; intros d;
    autorewrite with tr; cbn [strip]; rewrite ?strip_delay, ?strip_mkIApps; f_equal; auto.
  all: try (rewrite !map_map; apply map_ext_Forall; fmp; rewrite strip_delay; auto).
  all: try (unfold case_pars; rewrite map_app, !map_map; f_equal;
            [apply map_ext_Forall; fmp; auto|destruct (T.pinvert p) eqn:E; [rewrite map_map; apply map_ext_Forall; fmp; auto|reflexivity]]).
  all: try (change (fun br : list (aname * option il) * il => (map (fun d => (fst d, option_map strip (snd d))) (fst br), strip (snd br)))
              with (fun br : list (aname * option il) * il => (strip_ctx (fst br), strip (snd br)));
            rewrite combine_map; f_equal;
            [unfold case_ctxs; destruct (case_view Σ ci p brs); [|unfold names_ctxs, strip_ctx; rewrite !map_map; apply map_ext; intros br; rewrite map_map; reflexivity]
            |rewrite map_map; apply map_ext_Forall; fmp; auto]).
  all: try (rewrite !map_map; apply map_ext_Forall; fmp; destruct x; cbn in *; destruct Hx; f_equal; [f_equal|]; auto).
  all: try (rewrite map_map, flat_map_concat_map; f_equal; apply map_ext_Forall; fmp; destruct x; cbn in *; destruct Hx;
            rewrite strip_delay, strip_hole_lams; f_equal; [|f_equal]; auto).
Show.
Abort.
