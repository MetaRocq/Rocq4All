(* Distributed under the terms of the MIT license. *)
(** * ValueView.v — WP-V3 run 2: the kernel view on values, and its meaning

    [vview P v]: the head and the frames of a weak-head value, innermost
    frame first (kernel: the [(fterm, stack)] pair [eqwhnf] matches on;
    il2: the accumulator nest flattened, probe P1's [vspine]).  The
    children are values: the ones the value holds, or SUSPENSIONS of the
    codes it holds in their environments ([vsusp]: a domain, a parameter,
    a fixpoint's type), or CLOSURES of a body under its binders ([vclos]:
    a λ's or a product's own closure, a fixpoint's bodies, a case's return
    clause and branches).  [vhead_val] is the head as a value of its own
    (kernel: the [hd] of [whd_stack]), [vplug] the frames re-run on a new
    head (kernel: [zip] then [knr]).

    [view_means] (VL4): on a held weak-head value, the view decodes back.
    The proof walks the nest with the canonical code of a typed subterm at
    each position (the readback of a held value IS the code of a typed
    term, [held_canon]); every case is an equation on [trbw]/[il_to_tterm],
    the typed subterm only giving the ranges of variables and the shape of
    a cofixpoint encoding.  The annotated subterms at the view's positions
    are produced on the way ([vparts]), which is what the G11
    reformulation of [view_holds] will consume. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILStepCalc.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs ValueDepth.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueInstance ValueOps.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ILLazyMachine.

(** ** 1. The decode of a view, from a decode of values (the spec's
    [decode_head]/[decode_frames], verbatim, over any [dec]) *)

Section Dec.
Variable dec : nat -> tvalue -> option Ast.term.

Definition xdecodes (d : nat) (vs : list tvalue) : option (list Ast.term) := monad_map (dec d) vs.

Definition xdecode_closure (d k : nat) (v : tvalue) : option Ast.term :=
  match dec d v with Some t => strip_lams k t | None => None end.

Definition xdecode_branches (d : nat) (brs : list (list aname * tvalue)) : option (list (Ast.branch Ast.term)) :=
  monad_map (fun '(names, b) =>
    match xdecode_closure d #|names| b with
    | Some body => Some {| Ast.bcontext := names; Ast.bbody := body |}
    | None => None
    end) brs.

Definition xdecode_case (d : nat) (ci : case_info) (u : Instance.t)
  (pars : list tvalue) (pinv : option (list tvalue)) (pnames : list aname) (pred : tvalue)
  (c : Ast.term) (brs : list (list aname * tvalue)) : option Ast.term :=
  match xdecodes d pars, xdecode_closure d #|pnames| pred, xdecode_branches d brs with
  | Some pars', Some pred', Some brs' =>
    let pinv' := match pinv with Some l => xdecodes d l | None => Some [] end in
    match pinv' with
    | Some pinv'' =>
      Some (Ast.tCase ci {| Ast.pparams := pars'; Ast.puinst := u; Ast.pcontext := pnames;
                            Ast.preturn := pred'; Ast.pinvert := option_map (fun _ => pinv'') pinv |}
              c brs')
    | None => None
    end
  | _, _, _ => None
  end.

Definition xdecode_fix (d : nat) (mfix : list (aname * tvalue * nat * tvalue))
  : option (TemplateBasicAst.mfixpoint Ast.term) :=
  monad_map (fun '(na, ty, rarg, body) =>
    match dec d ty, xdecode_closure d #|mfix| body with
    | Some ty', Some body' =>
      Some {| TemplateBasicAst.dname := na; TemplateBasicAst.dtype := ty';
              TemplateBasicAst.dbody := body'; TemplateBasicAst.rarg := rarg |}
    | _, _ => None
    end) mfix.

Definition xdecode_head (d : nat) (h : vhead tvalue) : option Ast.term :=
  match h with
  | HSort s => Some (Ast.tSort s)
  | HProd na dom cod =>
    match dec d dom, xdecode_closure d 1 cod with
    | Some A, Some B => Some (Ast.tProd na A B) | _, _ => None end
  | HLambda na dom body =>
    match dec d dom, xdecode_closure d 1 body with
    | Some A, Some b => Some (Ast.tLambda na A b) | _, _ => None end
  | HInd i u => Some (Ast.tInd i u)
  | HConstruct i k u => Some (Ast.tConstruct i k u)
  | HLevel l => if Nat.ltb l d then Some (Ast.tRel (d - 1 - l)) else None
  | HConst c u => Some (Ast.tConst c u)
  | HFix mfix idx => option_map (fun m => Ast.tFix m idx) (xdecode_fix d mfix)
  | HCoFix mfix idx => option_map (fun m => Ast.tCoFix m idx) (xdecode_fix d mfix)
  | HCase ci u pars pinv pnames pred c brs =>
    match dec d c with
    | Some c' => xdecode_case d ci u pars pinv pnames pred c' brs
    | None => None
    end
  end.

Definition xdecode_frame (d : nat) (F : vframe tvalue) (x : Ast.term) : option Ast.term :=
  match F with
  | FApp args => option_map (Ast.mkApps x) (xdecodes d args)
  | FCase ci u pars pinv pnames pred brs => xdecode_case d ci u pars pinv pnames pred x brs
  | FProj p => Some (Ast.tProj p x)
  | FFix fixapp => option_map (fun f => Ast.mkApps f [x]) (dec d fixapp)
  end.

Fixpoint xdecode_frames (d : nat) (K : list (vframe tvalue)) (x : Ast.term) : option Ast.term :=
  match K with
  | [] => Some x
  | F :: K => match xdecode_frame d F x with Some y => xdecode_frames d K y | None => None end
  end.

End Dec.

(** ** 2. The view *)

Definition vanon : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** A λ-nest of [k] binders over a body (the domains are never read: a
    closure child is applied, or decoded under its binders). *)
Fixpoint lams (k : nat) (b : IL.il) : IL.il :=
  match k with 0 => b | S k => IL.Ilam vanon (IL.Ictor 0) (lams k b) end.

Section View.
Variable P : vprog.
Local Abbreviation P0 := (vp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ng := (LazyFront.lp_ng P0).
Local Abbreviation nctx := #|vp_ctx P|.

(** A suspension of a code in an environment, at the program's fuel. *)
Definition vsusp (c : IL.il) (env : list tvalue) : tvalue :=
  Tthunk (None, c, env)
    (Thunk.Thunk.delay (fun _ => whnf (LazyFront.lp_F P0) (LazyFront.lp_mr P0) (vp_fuel P) (vlink (vp_fuel P) P0) c env)).

(** A closure of [k] binders over a code in an environment. *)
Definition vclos (k : nat) (c : IL.il) (env : list tvalue) : tvalue :=
  match k with 0 => vsusp c env | _ => Tclos (lams k c) env end.

Definition cons_app (args : list tvalue) (K : list (vframe tvalue)) : list (vframe tvalue) :=
  match args with [] => K | _ => FApp args :: K end.

(** The components of an inert cofixpoint from its encoding's arguments
    (type, encoded body, per component), and the arguments left over. *)
Fixpoint cofix_split (meta : list (aname * nat)) (args : list tvalue)
  : list (aname * tvalue * nat * tvalue) * list tvalue :=
  match meta, args with
  | (na, ra) :: meta', ty :: body :: args' =>
      let '(ds, rest) := cofix_split meta' args' in ((na, ty, ra, body) :: ds, rest)
  | _, _ => ([], args)
  end.

Definition vdummy : vhead tvalue := HSort Sort.type0.

Definition atom_view (g : nat) (args : list tvalue) (acc : list (vframe tvalue))
  : vhead tvalue * list (vframe tvalue) :=
  if Nat.leb ng g then (HLevel (nctx + (g - ng)), cons_app args acc)
  else match LazyFront.tb_atom_of T g with
       | LazyFront.AHyp j => (HLevel (nctx - 1 - j), cons_app args acc)
       | LazyFront.ASort s => (HSort s, cons_app args acc)
       | LazyFront.AConst c u => (HConst c u, cons_app args acc)
       | LazyFront.AInd i u => (HInd i u, FApp args :: acc)
       | LazyFront.ACofix meta i =>
           let '(ds, rest) := cofix_split meta args in (HCoFix ds i, cons_app rest acc)
       | LazyFront.AHole => (vdummy, acc)
       end.

Definition fix_vals (mfix : list (aname * IL.il * nat * IL.il)) (rho : list tvalue) : list (aname * tvalue * nat * tvalue) :=
  map (fun '(na, ty, ra, b) => (na, vsusp ty rho, ra, vclos #|mfix| b rho)) mfix.

(** A case node's pieces as values: the Template case info, the instance,
    the parameters and the stored indices (split as the readback splits
    them, [case_term]), the predicate and branch closures. *)
Definition case_info_of (ci : IL.cinfo) : case_info :=
  {| ci_ind := fst (LazyFront.tb_ind_of T (IL.ci_ind_i ci)); ci_npar := IL.ci_npar_i ci; ci_relevance := IL.ci_rel_i ci |}.

Definition split_pars (o : option nat) (vals : list tvalue) : list tvalue * option (list tvalue) :=
  match o with
  | Some m => let n := #|vals| - m in (firstn n vals, Some (skipn n vals))
  | None => (vals, None)
  end.

(** The return clause's closure carries the whole case's code in its
    first binder's domain (never read by the decode, which strips the
    binders): [vplug] re-runs the case from it. *)
Definition case_pred (ci : IL.cinfo) (pars : list IL.il) (pr : IL.il)
  (brs : list (list (aname * option IL.il) * IL.il)) (rho : list tvalue) : tvalue :=
  match #|IL.ci_pnames ci| with
  | 0 => vsusp pr rho
  | S k => Tclos (IL.Ilam vanon (IL.Icase ci pars pr (IL.Ictor 0) brs) (lams k pr)) rho
  end.

Definition case_frame (ci : IL.cinfo) (pars : list IL.il) (pr : IL.il)
  (brs : list (list (aname * option IL.il) * IL.il)) (rho : list tvalue) : vframe tvalue :=
  let '(u, o) := LazyFront.tb_inst_of T (IL.ci_inst_i ci) in
  let '(pv, pinv) := split_pars o (map (fun p => vsusp p rho) pars) in
  FCase (case_info_of ci) u pv pinv (IL.ci_pnames ci) (case_pred ci pars pr brs rho)
    (map (fun br => (map fst (fst br), vclos #|fst br| (snd br) rho)) brs).

Definition case_head (ci : IL.cinfo) (pars : list IL.il) (pr : IL.il) (sc : tvalue)
  (brs : list (list (aname * option IL.il) * IL.il)) (rho : list tvalue) : vhead tvalue :=
  match case_frame ci pars pr brs rho with
  | FCase ci' u pv pinv pn pred bv => HCase ci' u pv pinv pn pred sc bv
  | _ => vdummy
  end.

Definition frozen (ci : IL.cinfo) : bool := snd (LazyFront.tb_ind_of T (IL.ci_ind_i ci)).

Fixpoint vspine (v : tvalue) (acc : list (vframe tvalue)) {struct v} : vhead tvalue * list (vframe tvalue) :=
  match v with
  | Taccu a args =>
      match a with
      | TAid g => atom_view g args acc
      | TActor r => let '(i, k, u) := LazyFront.tb_ctor_of T r in (HConstruct i k u, FApp args :: acc)
      | TAclos w => vspine w (cons_app args acc)
      | TAapp w => vspine w (cons_app args acc)
      | TAlet _ _ _ _ _ => (vdummy, acc)
      | TAfix r fp => vspine r (FFix fp :: cons_app args acc)
      | TAproj p w => vspine w (FProj (LazyFront.tb_proj_of T p) :: cons_app args acc)
      | TAswitch ci pars pr w brs rho =>
          if frozen ci then (case_head ci pars pr w brs rho, cons_app args acc)
          else vspine w (case_frame ci pars pr brs rho :: cons_app args acc)
      end
  | Tblock r np bt prho fs =>
      let '(i, k, u) := LazyFront.tb_ctor_of T r in
      (HConstruct i k u, FApp (map (fun p => vsusp p prho) (tblock_pars np bt) ++ fs) :: acc)
  | Tclos t rho =>
      match t with
      | IL.Ilam na A b => (HLambda na (vsusp A rho) v, acc)
      | _ => (vdummy, acc)
      end
  | Tpap f args skip =>
      match f, skip with
      | Tclos t rho, false =>
          match LazyReadback.drop_lams #|args| t with
          | IL.Ilam na A b => (HLambda na (vsusp A (List.rev args ++ rho)) v, acc)
          | _ => (vdummy, acc)
          end
      | Tfix mfix rho i, true =>
          match nth_error mfix i with
          | Some d =>
              match LazyReadback.drop_lams #|args| (IL.fd_body d) with
              | IL.Ilam na A b => (HLambda na (vsusp A (List.rev args ++ tfix_env_from mfix rho #|mfix|)) v, acc)
              | _ => (vdummy, acc)
              end
          | None => (vdummy, acc)
          end
      | Tfix mfix rho i, false => (HFix (fix_vals mfix rho) i, cons_app args acc)
      | _, _ => (vdummy, acc)
      end
  | Tfix mfix rho i => (HFix (fix_vals mfix rho) i, acc)
  | Tprod na vA vB => (HProd na vA vB, acc)
  | Tthunk _ _ | Tbot => (vdummy, acc)
  end.

Definition vview (v : tvalue) : vhead tvalue * list (vframe tvalue) := vspine v [].

End View.

(** ** 3. Decode equations *)

Section DecEqs.
Variables (P : vprog) (d : nat).
Local Abbreviation tb := (vtbd P d).
Local Abbreviation img := (LazyReadback.il_to_tterm tb 0).
Local Abbreviation dec := (vdec P).

Lemma dec_val w x : LazyReadback.trbw w = Some x -> dec d w = Some (img x).
Proof. intros H. unfold vdec, vdecode. rewrite H. reflexivity. Qed.

Lemma decs_vals : forall ws xs, LazyReadback.trbws ws = Some xs -> xdecodes dec d ws = Some (map img xs).
Proof.
  induction ws as [|w ws IH]; intros xs H.
  - rewrite LazyReadbackFacts.trbws_nil in H. injection H as <-. reflexivity.
  - rewrite LazyReadbackFacts.trbws_cons in H. destruct (LazyReadback.trbw w) as [x|] eqn:Ex; [|discriminate].
    destruct (LazyReadback.trbws ws) as [xs'|] eqn:Exs; [|discriminate]. injection H as <-.
    unfold xdecodes in *. cbn. rewrite (dec_val w x Ex), (IH xs' eq_refl). reflexivity.
Qed.

Lemma dec_susp c env es : LazyReadback.trbws env = Some es -> dec d (vsusp P c env) = Some (img (ILDecode.dsubst es 0 c)).
Proof. intros H. unfold vdec, vdecode, vsusp. rewrite LazyReadbackFacts.trbw_thunk, H. reflexivity. Qed.

Lemma dsubst_lams es : forall m k b, ILDecode.dsubst es k (lams m b) = lams m (ILDecode.dsubst es (m + k) b).
Proof.
  induction m as [|m IH]; intros k b; cbn [lams]; [reflexivity|].
  rewrite ILStepCalc.dsubst_lam, IH. f_equal. do 2 f_equal. lia.
Qed.

Lemma strip_img_lams : forall m D X,
  ValueSpec.strip_lams m (LazyReadback.il_to_tterm tb D (lams m X)) = Some (LazyReadback.il_to_tterm tb (m + D) X).
Proof.
  induction m as [|m IH]; intros D X; cbn [lams]; [reflexivity|].
  cbn [LazyReadback.il_to_tterm ValueSpec.strip_lams]. rewrite IH. f_equal. f_equal. lia.
Qed.

Lemma decclos k c env es : LazyReadback.trbws env = Some es ->
  xdecode_closure dec d k (vclos P k c env) = Some (LazyReadback.il_to_tterm tb k (ILDecode.dsubst es k c)).
Proof.
  intros H. unfold xdecode_closure. destruct k as [|k].
  - cbn [vclos]. rewrite (dec_susp c env es H). reflexivity.
  - unfold vclos. unfold vdec, vdecode. rewrite LazyReadbackFacts.trbw_clos, H, dsubst_lams.
    rewrite strip_img_lams, !Nat.add_0_r. reflexivity.
Qed.

(** A closure whose first binder's domain is arbitrary decodes the same. *)
Lemma decclos_dom k D c env es : LazyReadback.trbws env = Some es ->
  xdecode_closure dec d (S k) (Tclos (IL.Ilam vanon D (lams k c)) env) =
    Some (LazyReadback.il_to_tterm tb (S k) (ILDecode.dsubst es (S k) c)).
Proof.
  intros H. unfold xdecode_closure, vdec, vdecode. rewrite LazyReadbackFacts.trbw_clos, H, ILStepCalc.dsubst_lam, dsubst_lams.
  cbn [LazyReadback.il_to_tterm ValueSpec.strip_lams]. rewrite strip_img_lams.
  f_equal; f_equal; try f_equal; lia.
Qed.

End DecEqs.
