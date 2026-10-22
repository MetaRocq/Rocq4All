(* Distributed under the terms of the MIT license. *)
(** * VGView.v — the flag-generic copy of [ValueView.v] (suspensions run
    at [vF P]; the walk reads values well formed at [vF P]).  The original
    header follows.

    ValueView.v — WP-V3 run 2: the kernel view on values, and its meaning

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
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono ILStepCalc.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyEngine LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReflect
  LazyFrontOk LazyFrontFacts LazyEngineProofs LazyAstLemmas LazyEngineFrag LazyEngineTyped LazyReadbackWhnf ValueDepth.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin VGInstance VGOps.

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
  match k with 0 => b | S k => IL.Ilam vanon (IL.Ictor GIdx.gidx_first) (lams k b) end.

Section View.
Variable P : vprog.
Local Abbreviation P0 := (vp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ng := (LazyFront.lp_ng P0).
Local Abbreviation ngi := (LazyFront.lp_ngi P0).
Local Abbreviation nctx := #|vp_ctx P|.

(** A suspension of a code in an environment, at the program's fuel. *)
Definition vsusp (c : IL.il) (env : list tvalue) : tvalue :=
  Tthunk (None, c, env)
    (Thunk.Thunk.delay (fun _ => whnf (vF P) (LazyFront.lp_mr P0) (vp_fuel P) (vp_G P) c env)).

(** A closure of [k] binders over a code in an environment.  The body is
    wrapped in [Iforce] (erased by [strip]) so that the machine's
    [bind_nest] stops at the [k] binders: a body that is itself a λ (a
    fixpoint body, a branch returning a function) would otherwise absorb
    the arguments into one under-applied nest whose dummy domains no
    typed term's code has (run 7, ValueClosHolds' finding). *)
Definition vclos (k : nat) (c : IL.il) (env : list tvalue) : tvalue :=
  match k with 0 => vsusp c env | _ => Tclos (lams k (IL.Iforce c)) env end.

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

(** A cofixpoint component's body in the view: a closure of [k] binders
    (the block's size) over the body of the READBACK code of the
    encoding's body argument, in the empty environment (DEPARTURE,
    packet §13, the pattern of [pap_dom]).  The encoding's own closure
    [hole_lams k na (Iatom hole) (ts k body)] has arity [k + 1] when the
    body is a λ, so applying it to [k] arguments gives an under-applied
    nest whose decoding has the hole atom as a domain (no typed term's
    code; counterexample [cofix f (n : nat) : Stream := Cons n (f (S n))]).
    Kernel: the body is the closure [FCLOS (body, subs)]; here its forced
    state is not shared and the readback is paid per cofix-head view. *)
Definition cofix_body (k : nat) (b : tvalue) : tvalue :=
  match LazyReadback.trbw b with
  | Some U => vclos k (LazyReadback.drop_lams k U) []
  | None => Tbot
  end.

Definition cofix_bodies (k : nat) (ds : list (aname * tvalue * nat * tvalue)) : list (aname * tvalue * nat * tvalue) :=
  map (fun '(na, ty, ra, b) => (na, ty, ra, cofix_body k b)) ds.

Definition atom_view (g : GIdx.gidx) (args : list tvalue) (acc : list (vframe tvalue))
  : vhead tvalue * list (vframe tvalue) :=
  if GIdx.gidx_leb ngi g then (HLevel (nctx + GIdx.gidx_diff g ngi), cons_app args acc)
  else match LazyFront.tb_atom_of T g with
       | LazyFront.AHyp j => (HLevel (nctx - 1 - j), cons_app args acc)
       | LazyFront.ASort s => (HSort s, cons_app args acc)
       | LazyFront.AConst c u => (HConst c u, cons_app args acc)
       | LazyFront.AInd i u => (HInd i u, cons_app args acc)
       | LazyFront.ACofix meta i =>
           let '(ds, rest) := cofix_split meta args in (HCoFix (cofix_bodies #|meta| ds) i, cons_app rest acc)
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
  | S k => Tclos (IL.Ilam vanon (IL.Icase ci pars pr (IL.Ictor GIdx.gidx_first) brs) (lams k pr)) rho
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

(** The domain of an under-applied λ-nest ([Tpap]): a suspension of the
    domain of the value's READBACK code (closed), not of the code's
    domain over the arguments and the environment (DEPARTURE, packet
    §13: the witness of the domain is then the held term's own domain;
    the arguments' forced state is not shared with the domain). *)
Definition pap_dom (v : tvalue) : tvalue :=
  match LazyReadback.trbw v with Some (IL.Ilam _ A _) => vsusp A [] | _ => Tbot end.

(* [TAfix]'s relevant frame: the pending fixpoint as an under-applied
   [Tpap] with [skip = false] (the machine's accumulator stores it with
   [skip = true] and [#|pre| = rarg], which is not [twf] as a value of its
   own); plugging re-enters it through [enter_fix]'s recursive-argument
   test, the kernel's [zip] (run 7, packet §13).
   WP-KP: [VGDecl.vhandle] follows this function's path and
   [VGDecl.vhandle_spine] mirrors its cases one by one (every [TA*] row): a
   change here must be mirrored there. *)
Fixpoint vspine (v : tvalue) (acc : list (vframe tvalue)) {struct v} : vhead tvalue * list (vframe tvalue) :=
  match v with
  | Taccu a args =>
      match a with
      | TAid g => atom_view g args acc
      | TActor r => let '(i, k, u) := LazyFront.tb_ctor_of T r in (HConstruct i k u, cons_app args acc)
      | TAclos w => vspine w (cons_app args acc)
      | TAapp w => vspine w (cons_app args acc)
      | TAlet _ _ _ _ _ => (vdummy, acc)
      | TAfix r fp =>
          match fp with
          | Tpap (Tfix mfix rho i) pre true =>
              if ILRed.fix_rel_ok mfix i then vspine r (FFix (Tpap (Tfix mfix rho i) pre false) :: cons_app args acc)
              else (HFix (fix_vals mfix rho) i, cons_app (pre ++ r :: args) acc)
          | _ => vspine r (FFix fp :: cons_app args acc)
          end
      | TAproj p w => vspine w (FProj (LazyFront.tb_proj_of T p) :: cons_app args acc)
      | TAswitch ci pars pr w brs rho =>
          if frozen ci then (case_head ci pars pr w brs rho, cons_app args acc)
          else vspine w (case_frame ci pars pr brs rho :: cons_app args acc)
      end
  | Tblock r np bt prho fs =>
      let '(i, k, u) := LazyFront.tb_ctor_of T r in
      (HConstruct i k u, cons_app (map (fun p => vsusp p prho) (tblock_pars np bt) ++ fs) acc)
  | Tclos t rho =>
      match t with
      | IL.Ilam na A b => (HLambda na (vsusp A rho) v, acc)
      | _ => (vdummy, acc)
      end
  | Tpap f args skip =>
      match f, skip with
      | Tclos t rho, false =>
          match LazyReadback.drop_lams #|args| t with
          | IL.Ilam na _ _ => (HLambda na (pap_dom v) v, acc)
          | _ => (vdummy, acc)
          end
      | Tfix mfix rho i, true =>
          match nth_error mfix i with
          | Some d =>
              match LazyReadback.drop_lams #|args| (IL.fd_body d) with
              | IL.Ilam na _ _ => (HLambda na (pap_dom v) v, acc)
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

(** ** 4. Readback of environments *)

Lemma trbws_rev : forall l xs, LazyReadback.trbws l = Some xs -> LazyReadback.trbws (List.rev l) = Some (List.rev xs).
Proof.
  induction l as [|v l IH]; intros xs H.
  - rewrite LazyReadbackFacts.trbws_nil in H. injection H as <-. reflexivity.
  - rewrite LazyReadbackFacts.trbws_cons in H. destruct (LazyReadback.trbw v) as [x|] eqn:Ex; [|discriminate].
    destruct (LazyReadback.trbws l) as [xs'|] eqn:Exs; [|discriminate]. injection H as <-.
    cbn [List.rev]. apply (LazyReadbackFacts.trbws_app _ _ _ _ (IH xs' eq_refl)).
    rewrite LazyReadbackFacts.trbws_cons, Ex, LazyReadbackFacts.trbws_nil. reflexivity.
Qed.

Lemma trbws_fix_env mfix rho es : LazyReadback.trbws rho = Some es ->
  forall k, LazyReadback.trbws (tfix_env_from mfix rho k) =
    Some ((fix go (k : nat) : list IL.il :=
             match k with O => es | S k' => ILDecode.dsubst es 0 (IL.Ifix mfix k') :: go k' end) k).
Proof.
  intros H k. induction k as [|k IH]; [exact H|]. cbn [tfix_env_from].
  rewrite LazyReadbackFacts.trbws_cons, LazyReadbackFacts.trbw_fix, H, IH. reflexivity.
Qed.

Lemma trbws_fix_env_dec mfix rho es : LazyReadback.trbws rho = Some es ->
  LazyReadback.trbws (tfix_env_from mfix rho #|mfix|) = Some (LazyReadback.fix_env_dec mfix es).
Proof. intros H. exact (trbws_fix_env mfix rho es H #|mfix|). Qed.

(** ** 5. The heads that end the walk *)

Section Heads.
Variables (P : vprog) (d : nat).
Local Abbreviation tb := (vtbd P d).
Local Abbreviation img := (LazyReadback.il_to_tterm tb 0).
Local Abbreviation dec := (vdec P).

(** A λ-node read back from its own decode. *)
Lemma head_lam na A b es env :
  LazyReadback.trbws env = Some es -> forall v,
  dec d v = Some (img (ILDecode.dsubst es 0 (IL.Ilam na A b))) ->
  xdecode_head dec d (HLambda na (vsusp P A env) v) = Some (img (ILDecode.dsubst es 0 (IL.Ilam na A b))).
Proof.
  intros H v Hv. cbn [xdecode_head]. rewrite (dec_susp P d A env es H).
  unfold xdecode_closure. rewrite Hv. rewrite ILStepCalc.dsubst_lam. reflexivity.
Qed.

Lemma head_clos na A b rho y : LazyReadback.trbw (Tclos (IL.Ilam na A b) rho) = Some y ->
  xdecode_head dec d (HLambda na (vsusp P A rho) (Tclos (IL.Ilam na A b) rho)) = Some (img y).
Proof.
  intros H. pose proof H as H'. rewrite LazyReadbackFacts.trbw_clos in H'.
  destruct (LazyReadback.trbws rho) as [es|] eqn:E; [|discriminate]. injection H' as <-.
  apply (head_lam na A b es rho E). exact (dec_val P d _ _ H).
Qed.

(** The head of an under-applied λ-nest, from its readback (a stripped
    λ-code). *)
Lemma head_pap na v A b : LazyReadback.trbw v = Some (IL.Ilam na A b) -> IL.strip A = A ->
  xdecode_head dec d (HLambda na (pap_dom P v) v) = Some (img (IL.Ilam na A b)).
Proof.
  intros H HA. cbn [xdecode_head]. unfold pap_dom. rewrite H.
  rewrite (dec_susp P d A [] [] eq_refl). unfold ILDecode.dsubst. rewrite IL.isubst_nil, HA.
  unfold xdecode_closure. rewrite (dec_val P d v _ H). reflexivity.
Qed.

Lemma dec_fix_vals_gen rho es m : LazyReadback.trbws rho = Some es -> forall l,
  monad_map (fun '(na, ty, rarg, body) =>
    match dec d ty, xdecode_closure dec d m body with
    | Some ty', Some body' =>
      Some {| TemplateBasicAst.dname := na; TemplateBasicAst.dtype := ty';
              TemplateBasicAst.dbody := body'; TemplateBasicAst.rarg := rarg |}
    | _, _ => None
    end) (map (fun '(na, ty, ra, b) => (na, vsusp P ty rho, ra, vclos P m b rho)) l) =
  Some (map (fun '(na, ty, ra, b) =>
      {| TemplateBasicAst.dname := na; TemplateBasicAst.dtype := img (ILDecode.dsubst es 0 ty);
         TemplateBasicAst.dbody := LazyReadback.il_to_tterm tb m (ILDecode.dsubst es m b); TemplateBasicAst.rarg := ra |}) l).
Proof.
  intros H. induction l as [|[[[na ty] ra] b] l IH]; [reflexivity|]. cbn [map monad_map].
  rewrite (dec_susp P d ty rho es H), (decclos P d m b rho es H). rewrite IH. reflexivity.
Qed.

Lemma dec_fix_vals mfix rho es : LazyReadback.trbws rho = Some es ->
  xdecode_fix dec d (fix_vals P mfix rho) = Some (LazyReadbackWhnf.img_fix tb 0 (ILStepCalc.fix_dec es mfix)).
Proof.
  intros H. unfold xdecode_fix, fix_vals. rewrite length_map.
  etransitivity; [exact (dec_fix_vals_gen rho es #|mfix| H mfix)|].
  f_equal. unfold LazyReadbackWhnf.img_fix, ILStepCalc.fix_dec. rewrite map_map, length_map. apply map_ext.
  intros [[[na ty] ra] b]. cbn. rewrite Nat.add_0_r. reflexivity.
Qed.

Lemma head_fix mfix rho i y : LazyReadback.trbw (Tfix mfix rho i) = Some y ->
  xdecode_head dec d (HFix (fix_vals P mfix rho) i) = Some (img y).
Proof.
  intros H. rewrite LazyReadbackFacts.trbw_fix in H. destruct (LazyReadback.trbws rho) as [es|] eqn:E; [|discriminate].
  injection H as <-. cbn [xdecode_head]. rewrite (dec_fix_vals mfix rho es E), ILStepCalc.dsubst_fix. reflexivity.
Qed.

Lemma head_prod na vA t rho y : LazyReadback.trbw (Tprod na vA (Tclos t rho)) = Some y ->
  xdecode_head dec d (HProd na vA (Tclos t rho)) = Some (img y).
Proof.
  intros H. rewrite LazyReadbackFacts.trbw_prod in H.
  destruct (LazyReadback.trbw vA) as [tA|] eqn:EA; [|discriminate].
  destruct (LazyReadback.trbw (Tclos t rho)) as [tB|] eqn:EB; [|discriminate].
  destruct tB as [| | |na' A' B'| | | | | | | |]; try discriminate. injection H as <-.
  cbn [xdecode_head]. rewrite (dec_val P d _ _ EA). unfold xdecode_closure. rewrite (dec_val P d _ _ EB). reflexivity.
Qed.

End Heads.

(** ** 6. A case node *)

Section CaseDec.
Variables (P : vprog) (d : nat).
Local Abbreviation tb := (vtbd P d).
Local Abbreviation img := (LazyReadback.il_to_tterm tb 0).
Local Abbreviation dec := (vdec P).

Lemma decs_susp env es : LazyReadback.trbws env = Some es -> forall l,
  xdecodes dec d (map (fun p => vsusp P p env) l) = Some (map (fun p => img (ILDecode.dsubst es 0 p)) l).
Proof.
  intros H. induction l as [|p l IH]; [reflexivity|]. unfold xdecodes in *. cbn [map monad_map].
  rewrite (dec_susp P d p env es H), IH. reflexivity.
Qed.

Lemma decs_firstn n (l : list tvalue) xs : xdecodes dec d l = Some xs -> xdecodes dec d (firstn n l) = Some (firstn n xs).
Proof.
  revert n xs. induction l as [|v l IH]; intros n xs H; unfold xdecodes in *; cbn in H.
  - injection H as <-. destruct n; reflexivity.
  - destruct (dec d v) as [x|] eqn:Ex; [|discriminate]. destruct (monad_map (dec d) l) as [xs'|] eqn:E; [|discriminate].
    injection H as <-. destruct n; [reflexivity|]. cbn. rewrite Ex, (IH n xs' eq_refl). reflexivity.
Qed.

Lemma decs_skipn n (l : list tvalue) xs : xdecodes dec d l = Some xs -> xdecodes dec d (skipn n l) = Some (skipn n xs).
Proof.
  revert n xs. induction l as [|v l IH]; intros n xs H; unfold xdecodes in *; cbn in H.
  - injection H as <-. destruct n; reflexivity.
  - destruct (dec d v) as [x|] eqn:Ex; [|discriminate]. destruct (monad_map (dec d) l) as [xs'|] eqn:E; [|discriminate].
    injection H as <-. destruct n; [cbn; rewrite Ex, E; reflexivity|]. cbn. exact (IH n xs' eq_refl).
Qed.

Lemma dec_branches rho es : LazyReadback.trbws rho = Some es -> forall (brs : list (list (aname * option IL.il) * IL.il)),
  xdecode_branches dec d (map (fun br => (map fst (fst br), vclos P #|fst br| (snd br) rho)) brs) =
  Some (map (fun (br : list (aname * option IL.il) * IL.il) => {| Ast.bcontext := map fst (fst br);
                          Ast.bbody := LazyReadback.il_to_tterm tb #|fst br| (ILDecode.dsubst es #|fst br| (snd br)) |}) brs).
Proof.
  intros H. induction brs as [|br brs IH]; [reflexivity|]. unfold xdecode_branches in *. cbn [map monad_map].
  rewrite length_map, (decclos P d #|fst br| (snd br) rho es H). rewrite IH. reflexivity.
Qed.

Lemma dec_pred ci pars pr brs rho es : LazyReadback.trbws rho = Some es ->
  xdecode_closure dec d #|IL.ci_pnames ci| (case_pred P ci pars pr brs rho) =
  Some (LazyReadback.il_to_tterm tb #|IL.ci_pnames ci| (ILDecode.dsubst es #|IL.ci_pnames ci| pr)).
Proof.
  intros H. unfold case_pred. destruct #|IL.ci_pnames ci| as [|k].
  - unfold xdecode_closure. rewrite (dec_susp P d pr rho es H). reflexivity.
  - exact (decclos_dom P d k _ pr rho es H).
Qed.

(** The frame's decode is the readback of the switch with its scrutinee. *)
Theorem dec_case_frame ci pars pr brs rho es x : LazyReadback.trbws rho = Some es ->
  xdecode_frame dec d (case_frame P ci pars pr brs rho) (img x) = Some (img (ILDecode.switch_term es ci pars pr x brs)).
Proof.
  intros H. unfold case_frame. cbn [LazyReadback.il_to_tterm ILDecode.switch_term].
  unfold LazyReadback.case_term.
  change (LazyFront.tb_inst_of (vtbd P d)) with (LazyFront.tb_inst_of (LazyFront.lp_tb (vp_P P))).
  change (LazyFront.tb_ind_of (vtbd P d)) with (LazyFront.tb_ind_of (LazyFront.lp_tb (vp_P P))).
  destruct (LazyFront.tb_inst_of (LazyFront.lp_tb (vp_P P)) (IL.ci_inst_i ci)) as [u o].
  pose proof (decs_susp rho es H pars) as Hp.
  assert (Hb : forall br : list (aname * option IL.il) * IL.il,
    {| Ast.bcontext := map fst br.1;
       Ast.bbody := LazyReadback.il_to_tterm tb #|br.1| (ILDecode.dsubst es #|br.1| br.2) |} =
    {| Ast.bcontext := map fst (ILDecode.dctx br.1);
       Ast.bbody := LazyReadback.il_to_tterm tb (#|ILDecode.dctx br.1| + 0) (ILDecode.dsubst es #|br.1| br.2) |}).
  { intros br. unfold ILDecode.dctx. rewrite map_map, length_map, Nat.add_0_r. reflexivity. }
  destruct o as [m|]; cbn [split_pars xdecode_frame]; unfold xdecode_case;
    rewrite (dec_pred ci pars pr brs rho es H), (dec_branches rho es H brs).
  - rewrite (decs_firstn _ _ _ Hp), (decs_skipn _ _ _ Hp). cbn. rewrite !length_map, !map_map, Nat.add_0_r.
    f_equal. f_equal. unfold ILDecode.dbrs. rewrite map_map. apply map_ext. exact Hb.
  - rewrite Hp. cbn. rewrite !map_map, Nat.add_0_r. f_equal. f_equal.
    unfold ILDecode.dbrs. rewrite map_map. apply map_ext. exact Hb.
Qed.

End CaseDec.

(** ** 7. [view_means] *)

Lemma decs_app {dec : nat -> tvalue -> option Ast.term} d l1 l2 xs1 xs2 :
  xdecodes dec d l1 = Some xs1 -> xdecodes dec d l2 = Some xs2 -> xdecodes dec d (l1 ++ l2) = Some (xs1 ++ xs2).
Proof.
  unfold xdecodes. revert xs1. induction l1 as [|v l1 IH]; intros xs1 H1 H2; cbn in *.
  - injection H1 as <-. exact H2.
  - destruct (dec d v) as [x|]; [|discriminate]. destruct (monad_map (dec d) l1) as [xs|] eqn:E; [|discriminate].
    injection H1 as <-. rewrite (IH xs eq_refl H2). reflexivity.
Qed.

Lemma cons_app_dec {dec : nat -> tvalue -> option Ast.term} d args acc Y xs :
  xdecodes dec d args = Some xs ->
  xdecode_frames dec d (cons_app args acc) Y = xdecode_frames dec d acc (Ast.mkApps Y xs).
Proof.
  intros H. destruct args as [|a args].
  - unfold xdecodes in H. cbn in H. injection H as <-. reflexivity.
  - cbn [cons_app xdecode_frames xdecode_frame]. rewrite H. reflexivity.
Qed.

Lemma fapp_dec {dec : nat -> tvalue -> option Ast.term} d args acc Y xs :
  xdecodes dec d args = Some xs ->
  xdecode_frames dec d (FApp args :: acc) Y = xdecode_frames dec d acc (Ast.mkApps Y xs).
Proof. intros H. cbn [xdecode_frames xdecode_frame]. rewrite H. reflexivity. Qed.

Lemma head_case P d ci pars pr w brs rho X : vdec P d w = Some X ->
  xdecode_head (vdec P) d (case_head P ci pars pr w brs rho) = xdecode_frame (vdec P) d (case_frame P ci pars pr brs rho) X.
Proof.
  intros H. unfold case_head, case_frame. destruct (LazyFront.tb_inst_of _ _) as [u o].
  destruct (split_pars o _) as [pv pinv]. cbn [xdecode_head xdecode_frame]. rewrite H. reflexivity.
Qed.

Section Means.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Variables (P : vprog) (Γ : context).
Local Abbreviation P0 := (vp_P P).
Local Abbreviation d := #|Γ|.
Local Abbreviation k := (#|Γ| - #|vp_ctx P|).
Local Abbreviation tb := (vtbd P #|Γ|).
Local Abbreviation L := (vL P #|Γ|).
Local Abbreviation L0 := (LazyFrontFacts.tbl_mem (LazyFront.lp_lists P0)).
Local Abbreviation img := (LazyReadback.il_to_tterm (vtbd P #|Γ|) 0).
Local Abbreviation ts := (LazyFront.trans_at declarations (vtbd P #|Γ|) lvl LazyFront.strict_policy).
Local Abbreviation F := (LazyFront.lp_F P0).
Local Abbreviation FM := (vF P).
Local Abbreviation mr := (LazyFront.lp_mr P0).
Local Abbreviation glob := (LazyFront.lp_glob P0).
Local Abbreviation dec := (vdec P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ng := (LazyFront.lp_ng P0).
Local Abbreviation ngi := (LazyFront.lp_ngi P0).

Hypothesis FO : LazyFrontOk.front_ok declarations (trans_local Γ) lvl tb (LazyFront.lp_rd P0) glob F (LazyFront.lp_body P0) L.
Hypothesis Hng : forall a, L0 (LazyFront.Latom a) -> GIdx.gidx_to_nat (LazyFront.tb_atom T a) < ng.
Hypothesis Hlen : #|vp_ctx P| <= #|Γ|.

Lemma Engi : GIdx.gidx_to_nat ngi = ng.
Proof. rewrite (LazyFront.lp_ngi_eq P0). apply GIdx.gidx_to_of. Qed.

Lemma EF : F = LazyFront.lazy_flags (LazyFront.lp_body P0).
Proof. exact (LazyFrontOk.fo_flags _ _ _ _ _ _ _ _ _ FO). Qed.

(** The machine flags keep every rule but δ. *)
Lemma FM_beta : ILRed.f_beta FM = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite EF; reflexivity. Qed.
Lemma FM_zeta : ILRed.f_zeta FM = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite EF; reflexivity. Qed.
Lemma FM_iota : ILRed.f_iota FM = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite EF; reflexivity. Qed.
Lemma FM_fix : ILRed.f_fix FM = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite EF; reflexivity. Qed.
Lemma FM_proj p : ILRed.f_proj FM p = true.
Proof. unfold vF. destruct (vp_delta P); cbn; rewrite EF; reflexivity. Qed.

Lemma back x D : LazyFrontOk.pfrag declarations x = true -> Forall L (LazyFront.leaves_at lvl declarations D x) ->
  LazyReadback.il_to_tterm tb D (ts D x) = x.
Proof.
  intros pf HL. apply LazyReadbackTrans.il_to_tterm_trans; [exact (LazyFrontOk.pfrag_tfront_clean _ _ pf)|].
  apply (LazyFrontOk.front_ok_LIs _ _ _ _ _ _ _ _ _ FO). intros l Hl. exact (proj1 (Forall_forall _ _) HL l Hl).
Qed.

Lemma back_args (xs : list Ast.term) :
  Forall (fun a => LazyFrontOk.pfrag declarations a = true /\ Forall L (LazyFront.leaves_at lvl declarations 0 a)) xs ->
  map img (map (ts 0) xs) = xs.
Proof. induction 1 as [|x xs [H1 H2] _ IH]; [reflexivity|]. cbn [map]. rewrite (back x 0 H1 H2), IH. reflexivity. Qed.

Lemma L_inv l : L l -> LazyReadbackTrans.leaf_inv tb l.
Proof. intros H. exact (proj1 (LazyFrontOk.fo_leaf _ _ _ _ _ _ _ _ _ FO l H)). Qed.

(** A non-hypothesis atom of the leaves is a loaded atom, read back as itself. *)
Lemma atom_loaded a : L (LazyFront.Latom a) -> (forall j, a <> LazyFront.AHyp j) ->
  LazyFront.tb_atom tb a = LazyFront.tb_atom T a /\ GIdx.gidx_to_nat (LazyFront.tb_atom T a) < ng /\
  LazyFront.tb_atom_of T (LazyFront.tb_atom T a) = a.
Proof.
  intros HL Hn. assert (Ea : LazyFront.tb_atom tb a = LazyFront.tb_atom T a).
  { unfold vtbd. apply (ValueDepth.tb_at_agree T ngi k). exact Hn. }
  assert (HL0 : L0 (LazyFront.Latom a)) by (destruct a; try exact HL; exfalso; exact (Hn j eq_refl)).
  pose proof (Hng _ HL0) as Hg. split; [exact Ea|]. split; [exact Hg|].
  pose proof (L_inv _ HL) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi. rewrite Ea in Hi.
  unfold vtbd in Hi. cbn [ValueDepth.tb_at LazyFront.tb_atom_of] in Hi. rewrite GIdx.gidx_ltb_spec, Engi in Hi.
  destruct (Nat.ltb_spec (GIdx.gidx_to_nat (LazyFront.tb_atom T a)) ng); [|lia].
  destruct (LazyFront.tb_atom_of T (LazyFront.tb_atom T a)); try exact Hi. exfalso. exact (Hn _ (eq_sym Hi)).
Qed.


Lemma strip_img_hole : forall m D na h b,
  ValueSpec.strip_lams m (LazyReadback.il_to_tterm tb D (LazyFront.hole_lams m na h b)) = Some (LazyReadback.il_to_tterm tb (m + D) b).
Proof.
  induction m as [|m IH]; intros D na h b; cbn [LazyFront.hole_lams]; [reflexivity|].
  cbn [LazyReadback.il_to_tterm ValueSpec.strip_lams]. rewrite IH. f_equal. f_equal. lia.
Qed.

Lemma drop_hole_lams : forall m na h b, LazyReadback.drop_lams m (LazyFront.hole_lams m na h b) = b.
Proof. induction m as [|m IH]; intros na h b; [reflexivity|]. exact (IH na h b). Qed.

(** The cofixpoint encoding's arguments split into the components. *)
Lemma cofix_split_ok (tr : nat -> Ast.term -> IL.il) (Hb : forall x D, LazyFrontOk.pfrag declarations x = true ->
    Forall L (LazyFront.leaves_at lvl declarations D x) -> LazyReadback.il_to_tterm tb D (tr D x) = x)
  (Hs : forall D x, IL.strip (tr D x) = tr D x) m :
  forall (l : TemplateBasicAst.mfixpoint Ast.term) args R,
  Forall (fun df => LazyFrontOk.pfrag declarations df.(TemplateBasicAst.dtype) = true /\
                    LazyFrontOk.pfrag declarations df.(TemplateBasicAst.dbody) = true /\
                    Forall L (LazyFront.leaves_at lvl declarations 0 df.(TemplateBasicAst.dtype)) /\
                    Forall L (LazyFront.leaves_at lvl declarations m df.(TemplateBasicAst.dbody))) l ->
  LazyReadback.trbws args = Some (concat (map (fun df => [tr 0 df.(TemplateBasicAst.dtype);
       LazyFront.hole_lams m df.(TemplateBasicAst.dname) (IL.Iatom (LazyFront.tb_atom tb LazyFront.AHole))
         (tr (m + 0)%nat df.(TemplateBasicAst.dbody))]) l) ++ R) ->
  monad_map (fun '(na, ty, rarg, body) =>
    match dec d ty, xdecode_closure dec d m body with
    | Some ty', Some body' =>
      Some {| TemplateBasicAst.dname := na; TemplateBasicAst.dtype := ty';
              TemplateBasicAst.dbody := body'; TemplateBasicAst.rarg := rarg |}
    | _, _ => None
    end) (cofix_bodies P m (fst (cofix_split (LazyFront.cofix_meta l) args))) = Some l /\
  LazyReadback.trbws (snd (cofix_split (LazyFront.cofix_meta l) args)) = Some R /\
  #|fst (cofix_split (LazyFront.cofix_meta l) args)| = #|l|.
Proof.
  induction l as [|df l IH]; intros args R Hl H.
  - cbn in *. split; [reflexivity|]. split; [exact H|reflexivity].
  - inversion Hl as [|? ? (pt & pb & lt & lb) Hl' E]; subst.
    cbn [map concat app] in H.
    destruct args as [|a1 [|a2 args]];
      [rewrite LazyReadbackFacts.trbws_nil in H; discriminate| |].
    { rewrite LazyReadbackFacts.trbws_cons, LazyReadbackFacts.trbws_nil in H.
      destruct (LazyReadback.trbw a1); discriminate. }
    rewrite !LazyReadbackFacts.trbws_cons in H.
    destruct (LazyReadback.trbw a1) as [x1|] eqn:E1; [|discriminate].
    destruct (LazyReadback.trbw a2) as [x2|] eqn:E2; [|discriminate].
    destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate].
    injection H as -> -> Exs'. subst xs.
    destruct (IH args R Hl' Exs) as (H1 & H2 & H3).
    unfold LazyFront.cofix_meta in *. cbn [map cofix_split].
    destruct (cofix_split (map (fun df0 => (TemplateBasicAst.dname df0, TemplateBasicAst.rarg df0)) l) args) as [ds rest] eqn:Es.
    cbn [fst snd] in *. split; [|split; [exact H2|cbn; lia]].
    cbn [monad_map cofix_bodies map] in H1 |- *. unfold cofix_bodies in H1. rewrite H1, (dec_val P d _ _ E1), (Hb _ 0 pt lt).
    unfold cofix_body. rewrite E2, drop_hole_lams, (decclos P d m _ [] [] eq_refl).
    unfold ILDecode.dsubst. rewrite IL.isubst_nil, !Nat.add_0_r, Hs, (Hb _ m pb lb).
    destruct df; reflexivity.
Qed.

Lemma some_eq {A} (a b : A) : Some a = Some b -> a = b.
Proof. congruence. Qed.

Definition VS (w : tvalue) : Prop := forall s B acc, typing Σ Γ s B ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans s)) ->
  ILLazyInv.twf FM (ILRed.f_delta FM) F mr glob w -> ILLazyInv.is_thunk w = false ->
  LazyReadback.trbw w = Some (ts 0 (trans s)) ->
  exists x, xdecode_head dec d (fst (vspine P w acc)) = Some x /\
    xdecode_frames dec d (snd (vspine P w acc)) x = xdecode_frames dec d acc (trans s).

Lemma back_s {s B} : typing Σ Γ s B -> Forall L (LazyFront.leaves_at lvl declarations 0 (trans s)) ->
  img (ts 0 (trans s)) = trans s.
Proof. intros hs HL. exact (back _ 0 (pfrag_of' wfΣ translated hs) HL). Qed.

(** The walk ends at a head with no frame of its own. *)
Lemma vs_leaf w h : (forall acc, vspine P w acc = (h acc, acc)) ->
  (forall y acc, LazyReadback.trbw w = Some y -> xdecode_head dec d (h acc) = Some (img y)) -> VS w.
Proof.
  intros Hv Hh s B acc hs HL _ _ Hy. rewrite Hv. cbn [fst snd].
  exists (trans s). split; [|reflexivity]. rewrite (Hh _ acc Hy). f_equal. exact (back_s hs HL).
Qed.

Lemma vs_clos t rho : VS (Tclos t rho).
Proof.
  intros s B acc hs HL Hw _ Hy. inversion Hw as [? ? _ _ _ Hl| | | | | |]; subst.
  destruct t as [| | |na A b| | | | | | | |]; try discriminate.
  cbn [vspine fst snd]. exists (trans s). split; [|reflexivity].
  rewrite (head_clos P d na A b rho _ Hy). f_equal. exact (back_s hs HL).
Qed.

Lemma vs_fix mfix rho i : VS (Tfix mfix rho i).
Proof.
  intros s B acc hs HL _ _ Hy. cbn [vspine fst snd]. exists (trans s). split; [|reflexivity].
  rewrite (head_fix P d mfix rho i _ Hy). f_equal. exact (back_s hs HL).
Qed.

Lemma vs_prod na vA vB : VS (Tprod na vA vB).
Proof.
  intros s B acc hs HL Hw _ Hy. inversion Hw as [| | | | |? ? t rho _ _|]; subst.
  cbn [vspine fst snd]. exists (trans s). split; [|reflexivity].
  rewrite (head_prod P d na vA t rho _ Hy). f_equal. exact (back_s hs HL).
Qed.

Lemma vs_pap f args skip : VS (Tpap f args skip).
Proof.
  intros s B acc hs HL Hw _ Hy. inversion Hw as [|? ? ? Hf Hargs Hpap| | | | |]; subst.
  pose proof Hy as Hy0. rewrite LazyReadbackFacts.trbw_pap in Hy0.
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate].
  destruct f as [t rho| |mfix rho i| | | | |]; cbn in Hpap; try contradiction.
  - destruct Hpap as (-> & _ & Har).
    destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate].
    destruct (Nat.ltb_spec #|args| (tnest_arity t)); [|lia].
    injection Hy0 as Hy0.
    destruct (LazyReadbackFacts.drop_lams_lam #|args| t Har) as (na & A & b & Ed).
    cbn [vspine fst snd]. rewrite Ed. cbn [fst snd]. exists (trans s). split; [|reflexivity].
    rewrite Ed in Hy0.
    pose proof (LazyReadbackFacts.trbws_app _ _ _ _ (trbws_rev args xs Exs) Ees) as Eenv.
    rewrite ILStepCalc.dsubst_lam in Hy0.
    assert (HA : IL.strip (ILDecode.dsubst (List.rev xs ++ es) 0 A) = ILDecode.dsubst (List.rev xs ++ es) 0 A).
    { assert (Es : IL.strip (ts 0 (trans s)) = ts 0 (trans s)) by apply LazyReflect.strip_tr.
      pose proof (eq_trans Hy (f_equal Some (eq_sym Hy0))) as E1.
      assert (E2 : ts 0 (trans s) = IL.Ilam na _ _) by (apply some_eq; rewrite <- Hy; exact E1).
      rewrite E2 in Es. cbn [IL.strip] in Es. injection Es as Es _. exact Es. }
    rewrite (head_pap P d na _ _ _ (eq_trans Hy (f_equal Some (eq_sym Hy0))) HA).
    f_equal. rewrite Hy0. exact (back_s hs HL).
  - destruct Hpap as (df & Edf & Hsk). destruct skip.
    + destruct Hsk as (_ & _ & _ & (a & Ea & _) & Har).
      destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate]. rewrite Edf in Hy0.
      assert (Hlt : IL.fd_rarg df < #|args|) by (apply nth_error_Some_length in Ea; exact Ea).
      destruct (Nat.ltb_spec (IL.fd_rarg df) #|args|); [|lia]. destruct (Nat.ltb_spec #|args| (tnest_arity (IL.fd_body df))); [|lia].
      cbn [andb] in Hy0. injection Hy0 as Hy0.
      destruct (LazyReadbackFacts.drop_lams_lam #|args| _ Har) as (na & A & b & Ed).
      cbn [vspine fst snd]. rewrite Edf, Ed. cbn [fst snd]. exists (trans s). split; [|reflexivity].
      rewrite Ed in Hy0.
      pose proof (LazyReadbackFacts.trbws_app _ _ _ _ (trbws_rev args xs Exs) (trbws_fix_env_dec mfix rho es Ees)) as Eenv.
      rewrite ILStepCalc.dsubst_lam in Hy0.
      assert (HA : IL.strip (ILDecode.dsubst (List.rev xs ++ LazyReadback.fix_env_dec mfix es) 0 A) = ILDecode.dsubst (List.rev xs ++ LazyReadback.fix_env_dec mfix es) 0 A).
      { assert (Es : IL.strip (ts 0 (trans s)) = ts 0 (trans s)) by apply LazyReflect.strip_tr.
        pose proof (eq_trans Hy (f_equal Some (eq_sym Hy0))) as E1.
        assert (E2 : ts 0 (trans s) = IL.Ilam na _ _) by (apply some_eq; rewrite <- Hy; exact E1).
        rewrite E2 in Es. cbn [IL.strip] in Es. injection Es as Es _. exact Es. }
      rewrite (head_pap P d na _ _ _ (eq_trans Hy (f_equal Some (eq_sym Hy0))) HA).
      f_equal. rewrite Hy0. exact (back_s hs HL).
    + cbn [vspine fst snd].
      destruct (LazyReadback.trbw (Tfix mfix rho i)) as [yf|] eqn:Ef; [|discriminate]. apply some_eq in Hy0.
      exists (img yf). split; [exact (head_fix P d mfix rho i _ Ef)|].
      rewrite (cons_app_dec d args acc _ _ (decs_vals P d args xs Exs)).
      rewrite <- (back_s hs HL), <- Hy0. f_equal.
      rewrite LazyReadbackFacts.trbw_fix in Ef. destruct (LazyReadback.trbws rho) as [es|]; [|discriminate].
      injection Ef as <-. rewrite ILStepCalc.dsubst_fix.
      symmetry. apply LazyReadbackWhnf.img_spine_nonatom; [intros ? ? ?; discriminate|reflexivity].
Qed.

(** A constructor spine. *)
Lemma ctor_finish s B acc r vals args' : typing Σ Γ s B ->
  Forall L (LazyFront.leaves_at lvl declarations 0 (trans s)) ->
  ts 0 (trans s) = IL.mkIApps (IL.Ictor r) args' -> xdecodes dec d vals = Some (map img args') ->
  exists x, xdecode_head dec d (let '(i, k, u) := LazyFront.tb_ctor_of T r in HConstruct i k u) = Some x /\
    xdecode_frames dec d (cons_app vals acc) x = xdecode_frames dec d acc (trans s).
Proof.
  intros hs HL E Hv. pose proof (pfrag_of' wfΣ translated hs) as pf.
  destruct (LazyReflect.ts_inv_ctor declarations tb lvl 0 (trans s) r args' (LazyFrontOk.pfrag_rfrag _ _ pf) E)
    as (i & k0 & u & targs & Es & -> & ->).
  rewrite Es in HL, pf.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L (Ast.tConstruct i k0 u) targs eq_refl pf HL) as (_ & HLh & Hargs).
  rewrite LazyReflect.lv_ctor in HLh. inversion HLh as [|? ? HLc _]; subst.
  pose proof (L_inv _ HLc) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
  change (LazyFront.tb_ctor_of tb) with (LazyFront.tb_ctor_of T) in Hi.
  change (LazyFront.tb_ctor tb) with (LazyFront.tb_ctor T) in Hi |- *. rewrite Hi.
  exists (Ast.tConstruct i k0 u). split; [reflexivity|].
  rewrite (cons_app_dec d vals acc _ _ Hv), (back_args targs Hargs), Es. reflexivity.
Qed.

Lemma vs_block r np bt prho fs : VS (Tblock r np bt prho fs).
Proof.
  intros s B acc hs HL _ _ Hy. rewrite LazyReadbackFacts.trbw_blk in Hy.
  destruct (LazyReadback.trbws prho) as [es|] eqn:Ees; [|discriminate].
  destruct (LazyReadback.trbws fs) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  cbn [vspine]. destruct (LazyFront.tb_ctor_of T r) as [[i k0] u] eqn:Ec. cbn [fst snd].
  pose proof (decs_app d _ _ _ _ (decs_susp P d prho es Ees (tblock_pars np bt)) (decs_vals P d fs xs Exs)) as Hv.
  rewrite <- map_map with (g := img) (f := ILDecode.dsubst es 0), <- map_app in Hv.
  destruct (ctor_finish s B acc r _ _ hs HL (eq_sym Hy) Hv) as (x & Hx1 & Hx2).
  rewrite Ec in Hx1. exists x. split; assumption.
Qed.

(** An atom at the bottom of the spine: a level, a sort, a constant, an
    inductive, or a cofixpoint's encoding. *)
Lemma vs_id g args : VS (Taccu (TAid g) args).
Proof.
  intros s B acc hs HL Hw _ Hy. rewrite LazyReadbackFacts.trbw_accu in Hy. cbn [LazyReadback.trbw_atom] in Hy.
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  pose proof (pfrag_of' wfΣ translated hs) as pf.
  destruct (LazyEngineFrag.ts_atom_spine declarations tb lvl 0 (trans s) g xs (LazyFrontOk.pfrag_rfrag _ _ pf) (eq_sym Hy))
    as (th & targs & Es & Hna & Hfh & [(Eh & Exs' & Hnc)|(mfix & i & -> & Eg & Exs')]).
  - rewrite Es in HL, pf.
    destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf HL) as (_ & HLh & Hargs).
    assert (Hdec : xdecodes dec d args = Some targs) by (rewrite (decs_vals P d args xs Exs), Exs'; exact (f_equal Some (back_args targs Hargs))).
    destruct (LazyEngineFrag.ts_atom_head declarations tb lvl 0 th g Hfh Hna Hnc Eh) as
      [(j & -> & _ & Eg)|[(σ & -> & Eg)|[(c & u & -> & Eg)|(i & u & -> & Eg)]]].
    + rewrite Nat.sub_0_r in Eg. rewrite LazyReflect.lv_rel in HLh. cbn in HLh.
      inversion HLh as [|? ? HLj _]; subst. rewrite Nat.sub_0_r in HLj.
      assert (Hj : j < d).
      { pose proof (LazyEngineTyped.typed_rel wfΣ Γ s B hs j targs) as H.
        rewrite Es in H. specialize (H (LazyEngineFrag.tp_refl _)). unfold trans_local in H. rewrite length_map in H. exact H. }
      cbn [vspine]; unfold atom_view.
      destruct (Nat.ltb_spec j k) as [Hjk|Hjk].
      * assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = GIdx.gidx_add_nat ngi (k - 1 - j)) by exact (ValueDepth.tb_at_binder T ngi k j Hjk).
        rewrite !Eb. rewrite GIdx.gidx_leb_spec, GIdx.gidx_to_nat_add.
        destruct (Nat.leb_spec (GIdx.gidx_to_nat ngi) (GIdx.gidx_to_nat ngi + (k - 1 - j))); [|lia]. cbn [fst snd].
        rewrite GIdx.gidx_diff_spec, GIdx.gidx_to_nat_add.
        exists (Ast.tRel j). split.
        -- cbn [xdecode_head]. destruct (Nat.ltb_spec (#|vp_ctx P| + (GIdx.gidx_to_nat ngi + (k - 1 - j) - GIdx.gidx_to_nat ngi)) d); [|lia].
           f_equal. f_equal. lia.
        -- rewrite (cons_app_dec d args acc _ _ Hdec), Es. reflexivity.
      * assert (Eb : LazyFront.tb_atom tb (LazyFront.AHyp j) = LazyFront.tb_atom T (LazyFront.AHyp (j - k)))
          by exact (ValueDepth.tb_at_hyp T ngi k j Hjk).
        pose proof (L_inv _ HLj) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi.
        rewrite !Eb. cbn in HLj. destruct HLj as [Hlt|[_ HL0]]; [lia|].
        pose proof (Hng _ HL0) as Hg.
        rewrite GIdx.gidx_leb_spec, Engi. destruct (Nat.leb_spec ng (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AHyp (j - k))))); [lia|].
        rewrite Eb in Hi. unfold vtbd in Hi. cbn [ValueDepth.tb_at LazyFront.tb_atom_of] in Hi.
        rewrite GIdx.gidx_ltb_spec, Engi in Hi.
        destruct (Nat.ltb_spec (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AHyp (j - k)))) ng); [|lia].
        destruct (LazyFront.tb_atom_of T (LazyFront.tb_atom T (LazyFront.AHyp (j - k)))) eqn:Ea; try discriminate.
        injection Hi as Hi. cbn [fst snd].
        exists (Ast.tRel j). split.
        -- cbn [xdecode_head]. destruct (Nat.ltb_spec (#|vp_ctx P| - 1 - j0) d); [|lia].
           f_equal. f_equal. lia.
        -- rewrite (cons_app_dec d args acc _ _ Hdec), Es. reflexivity.
    + rewrite LazyReflect.lv_sort in HLh. inversion HLh as [|? ? HLa _]; subst.
      destruct (atom_loaded _ HLa ltac:(discriminate)) as (Ea & Hg & Hi).
      cbn [vspine]; unfold atom_view. rewrite Ea. rewrite GIdx.gidx_leb_spec, Engi. destruct (Nat.leb_spec ng (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.ASort σ)))); [lia|].
      rewrite Hi. cbn [fst snd]. exists (Ast.tSort σ). split; [reflexivity|].
      rewrite (cons_app_dec d args acc _ _ Hdec), Es. reflexivity.
    + rewrite LazyReflect.lv_const in HLh. inversion HLh as [|? ? HLa _]; subst.
      destruct (atom_loaded _ HLa ltac:(discriminate)) as (Ea & Hg & Hi).
      cbn [vspine]; unfold atom_view. rewrite Ea. rewrite GIdx.gidx_leb_spec, Engi. destruct (Nat.leb_spec ng (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AConst c u)))); [lia|].
      rewrite Hi. cbn [fst snd]. exists (Ast.tConst c u). split; [reflexivity|].
      rewrite (cons_app_dec d args acc _ _ Hdec), Es. reflexivity.
    + rewrite LazyReflect.lv_ind in HLh. inversion HLh as [|? ? HLa _]; subst.
      destruct (atom_loaded _ HLa ltac:(discriminate)) as (Ea & Hg & Hi).
      cbn [vspine]; unfold atom_view. rewrite Ea. rewrite GIdx.gidx_leb_spec, Engi. destruct (Nat.leb_spec ng (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.AInd i u)))); [lia|].
      rewrite Hi. cbn [fst snd]. exists (Ast.tInd i u). split; [reflexivity|].
      rewrite (cons_app_dec d args acc _ _ Hdec), Es. reflexivity.
  - rewrite Es in HL, pf.
    destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L (Ast.tCoFix mfix i) targs eq_refl pf HL) as (pfc & HLh & Hargs).
    rewrite LazyReflect.lv_cofix in HLh. inversion HLh as [|? ? HLa HLh']; subst.
    inversion HLh' as [|? ? _ HLc]; subst. apply Forall_app in HLc as [HLall HLc].
    destruct (atom_loaded _ HLa ltac:(discriminate)) as (Ea & Hg & Hi).
    cbn [vspine]; unfold atom_view. rewrite Ea. rewrite GIdx.gidx_leb_spec, Engi. destruct (Nat.leb_spec ng (GIdx.gidx_to_nat (LazyFront.tb_atom T (LazyFront.ACofix (LazyFront.cofix_meta mfix) i)))); [lia|].
    rewrite Hi.
    assert (Hcomp : Forall (fun df => LazyFrontOk.pfrag declarations df.(TemplateBasicAst.dtype) = true /\
                    LazyFrontOk.pfrag declarations df.(TemplateBasicAst.dbody) = true /\
                    Forall L (LazyFront.leaves_at lvl declarations 0 df.(TemplateBasicAst.dtype)) /\
                    Forall L (LazyFront.leaves_at lvl declarations #|mfix| df.(TemplateBasicAst.dbody))) mfix).
    { unfold LazyFrontOk.pfrag in pfc. cbn [LazyAstLemmas.htest] in pfc. apply andb_prop in pfc as [_ pfc].
      apply Forall_forall. intros df Hdf. rewrite forallb_forall in pfc. pose proof (pfc df Hdf) as Hp.
      apply andb_prop in Hp as [Hp1 Hp2].
      apply LazyReflect.Forall_concat_map_inv in HLc. pose proof (proj1 (Forall_forall _ _) HLc df Hdf) as Hl.
      apply Forall_app in Hl as [Hl1 Hl2]. rewrite Nat.add_0_r in Hl2. auto. }
    idtac.
    destruct (cofix_split_ok (fun D x => ts D x) (fun x D => back x D) (fun D x => LazyReflect.strip_tr _ _ _ _ _ _) #|mfix| mfix args _ Hcomp Exs) as (H1 & H2 & H3).
    destruct (cofix_split (LazyFront.cofix_meta mfix) args) as [ds rest] eqn:Esp. cbn [fst snd] in *.
    exists (Ast.tCoFix mfix i). split.
    + assert (Em : #|LazyFront.cofix_meta mfix| = #|mfix|) by (unfold LazyFront.cofix_meta; apply length_map).
      rewrite Em.
      assert (E : xdecode_fix dec d (cofix_bodies P #|mfix| ds) = Some mfix)
        by (unfold xdecode_fix; unfold cofix_bodies at 1; rewrite length_map, H3; exact H1).
      cbn [xdecode_head]. rewrite E. reflexivity.
    + rewrite (cons_app_dec d rest acc _ _ (decs_vals P d rest _ H2)), (back_args targs Hargs), Es. reflexivity.
Qed.

Lemma vs_actor r args : VS (Taccu (TActor r) args).
Proof.
  intros s B acc hs HL _ _ Hy. rewrite LazyReadbackFacts.trbw_accu in Hy. cbn [LazyReadback.trbw_atom] in Hy.
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  cbn [vspine]. destruct (LazyFront.tb_ctor_of T r) as [[i k0] u] eqn:Ec. cbn [fst snd].
  destruct (ctor_finish s B acc r args xs hs HL (eq_sym Hy) (decs_vals P d args xs Exs)) as (x & Hx1 & Hx2).
  rewrite Ec in Hx1. exists x. split; assumption.
Qed.

Lemma vs_aapp w args : VS (Taccu (TAapp w) args).
Proof.
  intros s B acc hs HL Hw _ Hy. inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| | | | | | |na vA vB Hp]; subst. inversion Hp as [| | | | |? ? t rho _ _|]; subst.
  rewrite LazyReadbackFacts.trbw_accu in Hy. cbn [LazyReadback.trbw_atom] in Hy.
  destruct (LazyReadback.trbw (Tprod na vA (Tclos t rho))) as [yw|] eqn:Ew; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  cbn [vspine fst snd]. exists (img yw). split; [exact (head_prod P d na vA t rho _ Ew)|].
  rewrite (cons_app_dec d args acc _ _ (decs_vals P d args xs Exs)), <- (back_s hs HL), <- Hy. f_equal.
  rewrite LazyReadbackFacts.trbw_prod in Ew.
  destruct (LazyReadback.trbw vA); [|discriminate]. destruct (LazyReadback.trbw (Tclos t rho)) as [[| | |? ? ?| | | | | | | |]|]; try discriminate.
  apply some_eq in Ew. subst yw.
  symmetry. apply LazyReadbackWhnf.img_spine_nonatom; [intros ? ? ?; discriminate|reflexivity].
Qed.

Lemma vs_aclos w args : VS (Taccu (TAclos w) args).
Proof.
  intros s B acc hs HL Hw _ Hy. inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| |? ? Hb _| | | | |]; subst. rewrite FM_beta in Hb. discriminate.
Qed.

Lemma vs_alet na d0 A b rho args : VS (Taccu (TAlet na d0 A b rho) args).
Proof.
  intros s B acc hs HL Hw _ Hy. inversion Hw as [| | | | | |? ? Ha Hargs]; subst.
  inversion Ha as [| | |? ? ? ? ? Hz _ _ _| | | |]; subst. rewrite FM_zeta in Hz. discriminate.
Qed.

Lemma vs_proj p w args : VS w -> VS (Taccu (TAproj p w) args).
Proof.
  intros IH s B acc hs HL Hw _ Hy. inversion Hw as [| | | | | |? ? Ha Hwargs]; subst.
  inversion Ha as [| | | | |? ? Hw' Ht' _| |]; subst.
  rewrite LazyReadbackFacts.trbw_accu in Hy. cbn [LazyReadback.trbw_atom] in Hy.
  destruct (LazyReadback.trbw w) as [tw|] eqn:Ew; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  pose proof (pfrag_of' wfΣ translated hs) as pf.
  destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans s) (IL.Iproj p tw) xs (LazyFrontOk.pfrag_rfrag _ _ pf)
    ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym Hy)) as (th & targs & Es & Hna & Eh & Exs').
  pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
  destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & Hargs).
  destruct (LazyEngineFrag.ts_inv_proj declarations tb lvl 0 th p tw (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (pr & c0 & -> & -> & Ep).
  destruct (LazyEngineTyped.origin_spine hs Es eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
  destruct (OriginSyntactic.tred_proj_inv eh) as (u & pars & sx & c1 & -> & ->).
  destruct (PCUICAlphaAdmissible.inversion_tProj (wfΣ := wfΣ) hh) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  rewrite LazyReflect.lv_proj in HLh. apply Forall_cons_iff in HLh as [HLp HLh']. apply Forall_cons_iff in HLh' as [_ HLc].
  destruct (IH c1 _ (FProj (LazyFront.tb_proj_of T p) :: cons_app args acc) hc HLc Hw' Ht' Ew) as (x & Hx1 & Hx2).
  cbn [vspine]. exists x. split; [exact Hx1|]. rewrite Hx2.
  cbn [xdecode_frames xdecode_frame]. rewrite (cons_app_dec d args acc _ _ (decs_vals P d args xs Exs)), Exs', (back_args targs Hargs).
  rewrite Es. f_equal. f_equal.
  pose proof (L_inv _ HLp) as Hi. cbn [LazyReadbackTrans.leaf_inv] in Hi. rewrite Ep.
  change (LazyFront.tb_proj_of T) with (LazyFront.tb_proj_of tb). rewrite Hi. reflexivity.
Qed.

Lemma vs_switch ci pars pr w brs rho args : VS w -> VS (Taccu (TAswitch ci pars pr w brs rho) args).
Proof.
  intros IH s B acc hs HL Hw _ Hy. inversion Hw as [| | | | | |? ? Ha Hwargs]; subst.
  inversion Ha as [| | | | | |? ? ? ? ? ? Hw' Ht' _ _ _ _|]; subst.
  rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_aswitch in Hy.
  destruct (LazyReadback.trbw w) as [tw|] eqn:Ew; [|discriminate].
  destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  assert (Hfin : forall Y, Y = img (ILDecode.switch_term es ci pars pr tw brs) ->
            xdecode_frames dec d (cons_app args acc) Y = xdecode_frames dec d acc (trans s)).
  { intros Y ->. rewrite (cons_app_dec d args acc _ _ (decs_vals P d args xs Exs)), <- (back_s hs HL), <- Hy.
    f_equal. symmetry. apply LazyReadbackWhnf.img_spine_nonatom; [intros ? ? ?; discriminate|reflexivity]. }
  cbn [vspine]. destruct (frozen P ci).
  - cbn [fst snd]. exists (img (ILDecode.switch_term es ci pars pr tw brs)). split; [|apply Hfin; reflexivity].
    rewrite (head_case P d ci pars pr w brs rho _ (dec_val P d _ _ Ew)). exact (dec_case_frame P d ci pars pr brs rho es tw Ees).
  - pose proof (pfrag_of' wfΣ translated hs) as pf.
    destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans s) (ILDecode.switch_term es ci pars pr tw brs) xs
      (LazyFrontOk.pfrag_rfrag _ _ pf)
      ltac:(intros ? ? E; unfold ILDecode.switch_term in E; discriminate E)
      ltac:(intros ? E; unfold ILDecode.switch_term in E; discriminate E) (eq_sym Hy)) as (th & targs & Es & Hna & Eh & _).
    pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
    destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & _).
    unfold ILDecode.switch_term in Eh.
    destruct (LazyEngineFrag.ts_inv_case declarations tb lvl 0 th _ _ _ _ _ (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh)
      as (ci0 & p0 & c0 & brs0 & -> & Ec0 & _).
    destruct (LazyEngineTyped.origin_spine hs Es eq_refl I) as [h [spine [U [-> [eh [_ hh]]]]]].
    destruct (OriginSyntactic.tred_case_inv eh) as (p1 & c1 & brs1 & -> & _ & Ec1 & _).
    pose proof (PCUICNormalCaseComplete.typing_case_scrutinee hh) as hc.
    assert (HLc : Forall L (LazyFront.leaves_at lvl declarations 0 (trans c1))).
    { apply Forall_forall. intros l Hl. apply (proj1 (Forall_forall _ _) HLh). rewrite LazyReflect.lv_case.
      right; right. rewrite !in_app_iff. rewrite Ec1. auto 6. }
    rewrite Ec1 in Ec0.
    destruct (IH c1 _ (case_frame P ci pars pr brs rho :: cons_app args acc) hc HLc Hw' Ht' (eq_trans Ew (f_equal Some Ec0)))
      as (x & Hx1 & Hx2).
    exists x. split; [exact Hx1|]. rewrite Hx2. cbn [xdecode_frames].
    rewrite <- (back (trans c1) 0 (pfrag_of' wfΣ translated hc) HLc), <- Ec0.
    rewrite (dec_case_frame P d ci pars pr brs rho es tw Ees). apply Hfin. reflexivity.
Qed.

Lemma vs_afix r fp args : VS r -> VS (Taccu (TAfix r fp) args).
Proof.
  intros IH s B acc hs HL Hw _ Hy. inversion Hw as [| | | | | |? ? Ha Hwargs]; subst.
  inversion Ha as [| | | |? mfix rho i pre d0 Hr Hfx Hpre Ed Hlpre Hnc| | |]; subst.
  rewrite LazyReadbackFacts.trbw_accu, LazyReadbackFacts.trbw_afix in Hy.
  destruct (LazyReadback.trbw r) as [tr|] eqn:Er; [|discriminate].
  destruct (LazyReadback.trbw (Tfix mfix rho i)) as [yf|] eqn:Ef; [|discriminate].
  destruct (LazyReadback.trbws pre) as [tpre|] eqn:Epre; [|discriminate].
  destruct (LazyReadback.trbws args) as [xs|] eqn:Exs; [|discriminate]. apply some_eq in Hy.
  pose proof Ef as Ef'. rewrite LazyReadbackFacts.trbw_fix in Ef'.
  destruct (LazyReadback.trbws rho) as [es|] eqn:Ees; [|discriminate]. apply some_eq in Ef'. subst yf.
  rewrite ILStepCalc.dsubst_fix in Ef, Hy.
  set (Yf := IL.Ifix (ILStepCalc.fix_dec es mfix) i) in *.
  assert (Hflat : IL.mkIApps (IL.Iapp (IL.mkIApps Yf tpre) tr) xs = IL.mkIApps Yf (tpre ++ tr :: xs)).
  { rewrite <- IL.mkIApps_snoc, <- IL.mkIApps_app, <- app_assoc. reflexivity. }
  rewrite Hflat in Hy.
  assert (Himg : img (IL.mkIApps Yf (tpre ++ tr :: xs)) = Ast.mkApps (img Yf) (map img (tpre ++ tr :: xs)))
    by (apply LazyReadbackWhnf.img_spine_nonatom; [intros ? ? ?; discriminate|reflexivity]).
  cbn [vspine]. unfold ILRed.fix_rel_ok. rewrite Ed. destruct (ILRed.fd_rel_ok d0) eqn:Erel.
  - (* the recursive argument is relevant: descend *)
    destruct (Hnc FM_fix eq_refl) as [_ Hnt].
    pose proof (pfrag_of' wfΣ translated hs) as pf.
    destruct (LazyEngineFrag.ts_spine_inv declarations tb lvl 0 (trans s) Yf _ (LazyFrontOk.pfrag_rfrag _ _ pf)
      ltac:(intros ? ? E; discriminate E) ltac:(intros ? E; discriminate E) (eq_sym Hy)) as (th & targs & Es & Hna & Eh & Etargs).
    pose proof pf as pf'. pose proof HL as HL'. rewrite Es in pf', HL'.
    destruct (LazyEngineFrag.tpos_mkApps_inv declarations lvl L th targs Hna pf' HL') as (pfh & HLh & Hargs).
    pose proof (LazyReadbackFacts.trbws_length _ _ Epre) as Elp.
    assert (Hn : nth_error (map (ts 0) targs) #|pre| = Some tr).
    { rewrite <- Etargs, nth_error_app2 by lia. replace (#|pre| - #|tpre|) with 0 by lia. reflexivity. }
    rewrite nth_error_map in Hn. destruct (nth_error targs #|pre|) as [x0|] eqn:Ex0; [|discriminate].
    cbn [option_map] in Hn. apply some_eq in Hn.
    destruct (LazyReflect.ts_inv_fix declarations tb lvl 0 th _ i (LazyFrontOk.pfrag_rfrag _ _ pfh) Eh) as (mfix0 & -> & _).
    destruct (LazyEngineTyped.origin_spine hs Es eq_refl I) as [h [spine [U [Eh' [eh [ess hh]]]]]].
    rewrite <- ess, nth_error_map in Ex0. destruct (nth_error spine #|pre|) as [arg|] eqn:Earg; [|discriminate].
    cbn [option_map] in Ex0. apply some_eq in Ex0. subst x0.
    rewrite Eh' in hs. pose proof (fst (OriginReady.spine_argument_typing hs Earg)) as harg.
    assert (HLx : Forall L (LazyFront.leaves_at lvl declarations 0 (trans (aa_arg arg)))).
    { rewrite <- ess in Hargs. apply LazyReflect.Forall_map_inv in Hargs.
      exact (proj2 (proj1 (Forall_forall _ _) Hargs arg (nth_error_In _ _ Earg))). }
    destruct (IH (aa_arg arg) _ (FFix (Tpap (Tfix mfix rho i) pre false) :: cons_app args acc) harg HLx Hr Hnt
      (eq_trans Er (f_equal Some (eq_sym Hn)))) as (x & Hx1 & Hx2).
    exists x. split; [exact Hx1|]. rewrite Hx2. cbn [xdecode_frames xdecode_frame].
    assert (Efp : vdec P d (Tpap (Tfix mfix rho i) pre false) = Some (img (IL.mkIApps Yf tpre))).
    { unfold vdec, vdecode. rewrite LazyReadbackFacts.trbw_pap, Epre. rewrite Ef. reflexivity. }
    rewrite Efp. cbn [option_map].
    rewrite (cons_app_dec d args acc _ _ (decs_vals P d args xs Exs)).
    rewrite <- (back (trans (aa_arg arg)) 0 (pfrag_of' wfΣ translated harg) HLx), Hn.
    rewrite (LazyReadbackWhnf.img_spine_nonatom _ Yf tpre ltac:(intros ? ? ?; discriminate) eq_refl).
    rewrite !AstUtils.mkApps_app. f_equal.
    transitivity (img (ts 0 (trans s))); [|exact (back_s (s := s) ltac:(rewrite Eh'; exact hs) HL)].
    rewrite <- Hy, Himg, map_app. reflexivity.
  - (* irrelevant: the fixpoint is the head *)
    cbn [fst snd]. exists (img Yf). split; [exact (head_fix P d mfix rho i _ Ef)|].
    pose proof (decs_app d _ _ _ _ (decs_vals P d pre tpre Epre)
      (decs_app d [r] args [img tr] (map img xs) ltac:(unfold xdecodes; cbn; rewrite (dec_val P d _ _ Er); reflexivity)
        (decs_vals P d args xs Exs))) as Hd.
    rewrite (cons_app_dec d _ acc _ _ Hd), <- (back_s hs HL), <- Hy, Himg, !map_app. reflexivity.
Qed.

Theorem vspine_means : forall w, VS w.
Proof.
  fix IH 1. intros w. destruct w as [t rho|f args skip|mfix rho i|ope th|r np bt prho fs|na vA vB|a args|].
  - apply vs_clos.
  - apply vs_pap.
  - apply vs_fix.
  - intros s B acc _ _ _ Ht. discriminate.
  - apply vs_block.
  - apply vs_prod.
  - destruct a as [g|r|w|na d0 A b rho|r fp|p w|ci pars pr w brs rho|w].
    + apply vs_id.
    + apply vs_actor.
    + apply vs_aclos.
    + apply vs_alet.
    + apply vs_afix, IH.
    + apply vs_proj, IH.
    + apply vs_switch, IH.
    + apply vs_aapp.
  - intros s B acc _ _ Hw. inversion Hw.
Qed.

End Means.

(** ** 8. On held values *)

Section Held.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Local Abbreviation lvl := (LazyFront.front_level declarations).

(** The readback of a held value is the code of a typed term with the
    held term's erasure. *)
Lemma held_canon (HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations)) {P Γ v t} :
  vholds Σ declarations P Γ v t ->
  ∥ ∑ w B, typing Σ Γ w B × (Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations 0 (trans w)) /\
       LazyReadback.trbw v = Some (canon (decls := declarations) (vtbd P #|Γ|) (trans w)) /\ trans w = trans t) ∥.
Proof.
  intros Hh. pose proof HS as (wfΣ & hInj & translated).
  destruct (holds_unpack HS Hh) as (Hc & Hw & [(s & B & [Hd HL] & hs & _)] & Hdec).
  destruct (inst_at HS P Γ Hc (typing_wf_local hs)) as [FO Emr].
  destruct (LazyEngineProofs.trbw_total _ _ _ _ _ _ Hw) as [x Hx].
  destruct (LazyReadbackFacts.trbw_sound _ _ _ _ _ v _ x Hw Hd Hx) as [HR _]. rewrite Emr in HR.
  apply (ired_mono_flags _ _ _ _ (vF_le P)) in HR.
  destruct (canon_ired wfΣ hInj translated Γ _ _ _ _ _ _ FO hs HL HR) as [[w [-> [_ [hw HLw]]]]].
  constructor. exists w, B. split; [exact hw|]. split; [exact HLw|]. split; [exact Hx|].
  unfold vdec, vdecode in Hdec. rewrite Hx in Hdec. apply some_eq in Hdec.
  rewrite <- Hdec. symmetry. exact (canon_back wfΣ translated Γ _ _ _ _ _ _ FO hw HLw).
Qed.

Fixpoint tdepth (v : tvalue) : nat :=
  match v with Tthunk _ th => S (tdepth (Thunk.Thunk.force th)) | _ => 0 end.

Lemma whnf_fixed_not_thunk {n P v} : vwhnf' n P v = Some v -> ILLazyInv.is_thunk v = false.
Proof.
  unfold vwhnf', vwhnf. destruct v as [| | |ope th| | | |]; cbn [force_val]; try reflexivity.
  destruct (is_bot (Thunk.Thunk.force th)) eqn:Eb; [discriminate|]. intros E. apply some_eq in E.
  exfalso. pose proof (f_equal tdepth E) as H. cbn [tdepth] in H. lia.
Qed.

(** **VL4, [view_means]** (under [spec_env]; see the packet for the
    clause's premise). *)
Theorem view_means_env (HS : VGInstance.spec_env (Σ := Σ) (declarations := declarations)) :
  forall n P Γ t v h K,
  vholds Σ declarations P Γ v t -> vwhnf' n P v = Some v -> vview P v = (h, K) ->
  exists x, xdecode_head (vdec P) #|Γ| h = Some x /\ xdecode_frames (vdec P) #|Γ| K x = Some (trans t).
Proof.
  intros n P Γ t v h K Hh Hw Hv. pose proof HS as (wfΣ & hInj & translated).
  destruct (held_canon HS Hh) as [(w & B & hw & HLw & Hx & Et)].
  destruct (holds_unpack HS Hh) as (Hc & Htw & _ & _).
  pose proof Hc as (Ed & Er & _). rewrite Ed in Er.
  destruct (inst_at HS P Γ Hc (typing_wf_local hw)) as [FO Emr].
  pose proof (vspine_means wfΣ translated P Γ FO (f_ng P Er) (vctx_len Hc) v w B [] hw HLw Htw
    (whnf_fixed_not_thunk Hw) Hx) as (x & Hx1 & Hx2).
  unfold vview in Hv. rewrite Hv in Hx1, Hx2. cbn [fst snd] in Hx1, Hx2.
  exists x. split; [exact Hx1|]. rewrite Hx2, <- Et. reflexivity.
Qed.

End Held.
