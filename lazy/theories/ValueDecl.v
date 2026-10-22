(* Distributed under the terms of the MIT license. *)
(** * ValueDecl.v — the declaration views of spec v6.15 on the eager
    instance (WP-KP item 2, branch C)

    [vlookup], [vdecl_of], [vtele], [vdinject]: the instance of
    [ValueSpec]'s [lookup]/[decl_of]/[tele]/[dinject], and their clauses
    ([vlookup_eq] … [vdinject_proj]), stated over [vctx_ok] as the module
    [ValueEager.EagerValueM] exports them.

    The HANDLE of a value is the table entry its head was built from, read
    off the value along the path [ValueView.vspine] takes ([vhandle]): a
    constructor entry [r] ([Tblock r], [Taccu (TActor r)]) or a constant /
    inductive atom [g < ng] ([Taccu (TAid g)]); kernel: the key inside the
    `fconstr` (`FConstruct (pctor, _)`, `FInd`, `FFlex (ConstKey _)`);
    il2: the entry ([Tblock r], [TAid g]).  An entry determines its head
    ([vhandle_spine]: the head is [hhead] of the handle), so equal handles
    give equal heads ([vdecl_handle]).

    Step 1 (this text): every view is computed from the term-level
    declarations ([template_lookup] etc.) at each call; step 2 replaces
    the computation by the program's cache, with the same values. *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require IL ILRed ILLazyMachine.
From MetaRocq.Lazy Require Import ValueSpec.
From MetaRocq.Lazy Require LazyFront ValueInstance ValueView ValueInject.
Import ILLazyMachine ValueInstance.

Set Default Goal Selector "!".

(** ** 1. Handles *)

Inductive hdl : Type := HdCtor (r : nat) | HdAtom (g : nat).

Definition hnum (h : hdl) : nat := match h with HdCtor r => 2 * r | HdAtom g => S (2 * g) end.

Lemma hnum_inj h h' : hnum h = hnum h' -> h = h'.
Proof. destruct h, h'; cbn; intros E; f_equal; lia. Qed.

Section Handle.
Variable P : vprog.
Local Abbreviation T := (LazyFront.lp_tb (vp_P P)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P P)).

(** The head an entry determines. *)
Definition hhead (h : hdl) : vhead tvalue :=
  match h with
  | HdCtor r => let '(i, k, u) := LazyFront.tb_ctor_of T r in HConstruct i k u
  | HdAtom g =>
      match LazyFront.tb_atom_of T g with
      | LazyFront.AConst c u => HConst c u
      | LazyFront.AInd i u => HInd i u
      | _ => ValueView.vdummy
      end
  end.

(** [vspine]'s path, keeping the entry instead of building the view. *)
Fixpoint vhandle (v : tvalue) : option hdl :=
  match v with
  | Taccu a _ =>
      match a with
      | TAid g =>
          if Nat.leb ng g then None
          else match LazyFront.tb_atom_of T g with
               | LazyFront.AConst _ _ | LazyFront.AInd _ _ => Some (HdAtom g)
               | _ => None
               end
      | TActor r => Some (HdCtor r)
      | TAclos w => vhandle w
      | TAapp w => vhandle w
      | TAlet _ _ _ _ _ => None
      | TAfix r fp =>
          match fp with
          | Tpap (Tfix mfix rho i) pre true => if ILRed.fix_rel_ok mfix i then vhandle r else None
          | _ => vhandle r
          end
      | TAproj _ w => vhandle w
      | TAswitch ci _ _ w _ _ => if ValueView.frozen P ci then None else vhandle w
      end
  | Tblock r _ _ _ _ => Some (HdCtor r)
  | _ => None
  end.

Lemma vhandle_spine : forall v acc,
  match vhandle v with
  | Some h => fst (ValueView.vspine P v acc) = hhead h
  | None => head_name (fst (ValueView.vspine P v acc)) = None
  end.
Proof.
  fix IH 1. intros v acc. destruct v as [t rho|f args0 skip| | |r np bt prho fs| |a args|]; cbn [vhandle ValueView.vspine].
  - destruct t; reflexivity.
  - destruct f; try reflexivity; destruct skip; try reflexivity;
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn. destruct (LazyFront.tb_ctor_of _ r) as [[i k] u]. reflexivity.
  - reflexivity.
  - destruct a as [g|r|w|na b0 A0 t0 rho|r fp|p w|ci pars pr w brs rho|w].
    + unfold ValueView.atom_view. destruct (Nat.leb _ g); [reflexivity|].
      destruct (LazyFront.tb_atom_of _ g) eqn:Ea; cbn; rewrite ?Ea; try reflexivity.
      destruct (ValueView.cofix_split _ _). reflexivity.
    + cbn. destruct (LazyFront.tb_ctor_of _ r) as [[i k] u]. reflexivity.
    + apply IH.
    + reflexivity.
    + destruct fp as [|f0 pre b| | | | | |]; try apply IH. destruct f0; try apply IH. destruct b; try apply IH.
      destruct (ILRed.fix_rel_ok _ _); [apply IH|reflexivity].
    + apply IH.
    + destruct (ValueView.frozen P ci); [|apply IH].
      cbn. unfold ValueView.case_head. destruct (ValueView.case_frame _ _ _ _ _ _); reflexivity.
    + apply IH.
  - reflexivity.
Qed.

Lemma vhandle_view v h K : ValueView.vview P v = (h, K) ->
  match vhandle v with Some hd => h = hhead hd | None => head_name h = None end.
Proof.
  intros E. pose proof (vhandle_spine v []) as H. unfold ValueView.vview in E. rewrite E in H. exact H.
Qed.

Lemma vhandle_named v h K c : ValueView.vview P v = (h, K) -> head_name h = Some c ->
  exists hd, vhandle v = Some hd /\ h = hhead hd.
Proof.
  intros E Hn. pose proof (vhandle_view v h K E) as H. destruct (vhandle v) as [hd|].
  - eauto.
  - congruence.
Qed.

End Handle.

(** ** 2. The operations *)

Definition vlookup (P : vprog) (c : kername) : option Ast.Env.global_decl :=
  TemplateConversion.template_lookup (vp_decls P) c.

Definition vdecl_of (P : vprog) (w : tvalue) : option (nat * Ast.Env.global_decl) :=
  match vhandle P w with
  | Some h =>
      match head_name (hhead P h) with
      | Some c => option_map (fun D => (hnum h, D)) (vlookup P c)
      | None => None
      end
  | None => None
  end.

(** The head a declaration reference names (through its value's handle). *)
Definition dhead (P : vprog) (w : tvalue) : option (vhead tvalue) :=
  option_map (hhead P) (vhandle P w).

Definition vtele (P : vprog) (r : dref tvalue) : option Ast.Env.context :=
  match r with
  | DCtor w =>
      match dhead P w with
      | Some (HConstruct i k u) =>
          option_map (fun '(md, cd) => TemplateConversion.template_constructor_telescope i u md cd)
            (TemplateConversion.template_constructor (vp_decls P) i k)
      | _ => None
      end
  | DInd w =>
      match dhead P w with
      | Some (HInd i u) =>
          option_map (fun '(md, id) => TemplateConversion.template_inductive_telescope u md id)
            (TemplateConversion.template_inductive (vp_decls P) i)
      | _ => None
      end
  | DRec w =>
      match dhead P w with
      | Some (HInd i u) =>
          match TemplateConversion.template_inductive (vp_decls P) i with
          | Some (md, id) => option_map (fun cd => TemplateConversion.template_constructor_telescope i u md cd)
              (nth_error id.(Ast.Env.ind_ctors) 0)
          | None => None
          end
      | _ => None
      end
  | DConstTy _ | DProjTy _ _ => None
  end.

Definition vdinject (P : vprog) (r : dref tvalue) (j d : nat) (env : list tvalue) : option tvalue :=
  match r with
  | DConstTy w =>
      match dhead P w, j with
      | Some (HConst c u), 0 =>
          match TemplateConversion.template_lookup (vp_decls P) c with
          | Some (Ast.Env.ConstantDecl cb) => ValueInject.vinject P d env (subst_instance u cb.(Ast.Env.cst_type))
          | _ => None
          end
      | _, _ => None
      end
  | DProjTy w p =>
      match dhead P w, j with
      | Some (HInd i u), 0 =>
          match TemplateConversion.template_inductive (vp_decls P) i with
          | Some (md, id) =>
              match nth_error id.(Ast.Env.ind_projs) p with
              | Some pd => ValueInject.vinject P d env (subst_instance u pd.(Ast.Env.proj_type))
              | None => None
              end
          | None => None
          end
      | _, _ => None
      end
  | _ =>
      match vtele P r with
      | Some tel =>
          match nth_error tel j with
          | Some decl => ValueInject.vinject P d env (decl_term decl)
          | None => None
          end
      | None => None
      end
  end.

(** ** 3. The clauses *)

Section Clauses.
Context {declarations : Ast.Env.global_declarations}.

Local Ltac decls := match goal with H : vctx_ok _ _ _ |- _ => destruct H as (<- & _) end.

Lemma dhead_view P w h K c : ValueView.vview P w = (h, K) -> head_name h = Some c -> dhead P w = Some h.
Proof.
  intros E Hn. destruct (vhandle_named P w h K c E Hn) as (hd & Ehd & ->). unfold dhead. rewrite Ehd. reflexivity.
Qed.

Lemma vlookup_eq P Γ c : vctx_ok declarations P Γ ->
  vlookup P c = TemplateConversion.template_lookup declarations c.
Proof. intros Hc. decls. reflexivity. Qed.

Lemma vdecl_of_eq P Γ w h K c : vctx_ok declarations P Γ -> ValueView.vview P w = (h, K) -> head_name h = Some c ->
  exists r, vdecl_of P w = option_map (fun D => (r, D)) (TemplateConversion.template_lookup declarations c).
Proof.
  intros Hc E Hn. decls. destruct (vhandle_named P w h K c E Hn) as (hd & Ehd & ->).
  exists (hnum hd). unfold vdecl_of. rewrite Ehd, Hn. reflexivity.
Qed.

Lemma vdecl_handle P v w h K h' K' r D D' k k' :
  ValueView.vview P v = (h, K) -> ValueView.vview P w = (h', K') ->
  vdecl_of P v = Some (r, D) -> vdecl_of P w = Some (r, D') ->
  vhead_key h = Some k -> vhead_key h' = Some k' -> k = k'.
Proof.
  intros E E' Hv Hw Hk Hk'. unfold vdecl_of in Hv, Hw.
  pose proof (vhandle_view P v h K E) as H1. pose proof (vhandle_view P w h' K' E') as H2.
  destruct (vhandle P v) as [hd|]; [|discriminate]. destruct (vhandle P w) as [hd'|]; [|discriminate].
  destruct (head_name (hhead P hd)); [|discriminate]. destruct (head_name (hhead P hd')); [|discriminate].
  destruct (vlookup P k0), (vlookup P k1); cbn in Hv, Hw; try discriminate.
  injection Hv as <- _. injection Hw as Ehn _. apply hnum_inj in Ehn. subst. congruence.
Qed.

Lemma vtele_ctor P Γ w i k u K : vctx_ok declarations P Γ -> ValueView.vview P w = (HConstruct i k u, K) ->
  vtele P (DCtor w) = option_map (fun '(md, cd) => TemplateConversion.template_constructor_telescope i u md cd)
    (TemplateConversion.template_constructor declarations i k).
Proof.
  intros Hc E. decls. cbn [vtele]. rewrite (dhead_view P w _ K (inductive_mind i) E eq_refl). reflexivity.
Qed.

Lemma vtele_ind P Γ w i u K : vctx_ok declarations P Γ -> ValueView.vview P w = (HInd i u, K) ->
  vtele P (DInd w) = option_map (fun '(md, id) => TemplateConversion.template_inductive_telescope u md id)
    (TemplateConversion.template_inductive declarations i).
Proof.
  intros Hc E. decls. cbn [vtele]. rewrite (dhead_view P w _ K (inductive_mind i) E eq_refl). reflexivity.
Qed.

Lemma vtele_rec P Γ w i u K : vctx_ok declarations P Γ -> ValueView.vview P w = (HInd i u, K) ->
  vtele P (DRec w) =
    match TemplateConversion.template_inductive declarations i with
    | Some (md, id) => option_map (fun cd => TemplateConversion.template_constructor_telescope i u md cd)
        (nth_error id.(Ast.Env.ind_ctors) 0)
    | None => None
    end.
Proof.
  intros Hc E. decls. cbn [vtele]. rewrite (dhead_view P w _ K (inductive_mind i) E eq_refl). reflexivity.
Qed.

Lemma vdinject_tele P r tel j decl d env :
  vtele P r = Some tel -> nth_error tel j = Some decl ->
  vdinject P r j d env = ValueInject.vinject P d env (decl_term decl).
Proof.
  intros Et Ej. destruct r as [w|w|w|w|w p]; [| | |discriminate|discriminate];
    unfold vdinject; rewrite Et, Ej; reflexivity.
Qed.

Lemma vdinject_const P Γ w c u K cb d env : vctx_ok declarations P Γ -> ValueView.vview P w = (HConst c u, K) ->
  TemplateConversion.template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  vdinject P (DConstTy w) 0 d env = ValueInject.vinject P d env (subst_instance u cb.(Ast.Env.cst_type)).
Proof.
  intros Hc E El. decls. cbn [vdinject]. rewrite (dhead_view P w _ K c E eq_refl), El. reflexivity.
Qed.

Lemma vdinject_proj P Γ w i u K md id p pd d env : vctx_ok declarations P Γ -> ValueView.vview P w = (HInd i u, K) ->
  TemplateConversion.template_inductive declarations i = Some (md, id) ->
  nth_error id.(Ast.Env.ind_projs) p = Some pd ->
  vdinject P (DProjTy w p) 0 d env = ValueInject.vinject P d env (subst_instance u pd.(Ast.Env.proj_type)).
Proof.
  intros Hc E Ei Ep. decls. cbn [vdinject]. rewrite (dhead_view P w _ K (inductive_mind i) E eq_refl), Ei, Ep.
  reflexivity.
Qed.

End Clauses.
