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

    The views are read from the program's declaration cache [vp_dc]
    ([ValueDeclCache]: one suspension per table entry, built at [load],
    forced on first use; [dentry_of_eq]: its entry is [mk_entry], the
    term-level computation), so per constructor layer the driver pays a
    walk to the entry and an array read instead of a scan of the
    declarations, a telescope rebuilt and its types translated.  A
    declared term's cached code is used when the environment has the
    length it was translated at ([dc_use]); otherwise [vinject] runs
    ([dc_use_mk]: both answer the same). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require IL ILRed ILLazyMachine.
From MetaRocq.Lazy Require Import ValueSpec.
From MetaRocq.Lazy Require LazyFront LazyFrontFacts ValueDepth ValueInstance ValueView ValueInject.
From MetaRocq.Lazy Require Import ValueDeclCache.
Import ILLazyMachine ValueInstance.

Set Default Goal Selector "!".

(** ** 1. Handles *)

Definition hnum (h : hdl) : positive := match h with HdCtor r => xO r | HdAtom g => xI g end.

Lemma hnum_inj h h' : hnum h = hnum h' -> h = h'.
Proof. destruct h, h'; cbn; intros E; congruence. Qed.

Section Handle.
Variable P : vprog.
Local Abbreviation T := (LazyFront.lp_tb (vp_P P)).
Local Abbreviation ng := (LazyFront.lp_ng (vp_P P)).
Local Abbreviation ngi := (LazyFront.lp_ngi (vp_P P)).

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
          if GIdx.gidx_leb ngi g then None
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
    + unfold ValueView.atom_view. destruct (GIdx.gidx_leb _ g); [reflexivity|].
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

(** The program's suspension of a closed code (the cache's [susp]). *)
Definition dsusp (P : vprog) (c : IL.il) : tvalue := ValueView.vsusp P c [].

Definition dentry_of (P : vprog) (h : hdl) : dentry :=
  dc_entry (vp_dc P) (mk_entry (vp_decls P) (vp_P P) (dsusp P)) h.

Lemma dentry_of_eq P h : dentry_of P h = mk_entry (vp_decls P) (vp_P P) (dsusp P) h.
Proof. unfold dentry_of. rewrite (vp_dc_eq P). exact (dc_entry_build _ _ _ h). Qed.

(** A cached code at use: the shared suspension for an empty
    environment, the code over [env] at the length it was translated at,
    [vinject] otherwise. *)
Definition dc_use (P : vprog) (dc : dcode) (d : nat) (env : list tvalue) : option tvalue :=
  let '(t, oc) := dc in
  match oc with
  | Some (k, c, s) =>
      if Nat.eqb #|env| k then Some (match env with [] => s | _ => ValueView.vsusp P c env end)
      else ValueInject.vinject P d env t
  | None => ValueInject.vinject P d env t
  end.

Definition vlookup (P : vprog) (c : kername) : option Ast.Env.global_decl :=
  dc_lookup (vp_dc P) (vp_decls P) c.

Definition vdecl_of (P : vprog) (w : tvalue) : option (positive * Ast.Env.global_decl) :=
  match vhandle P w with
  | Some h => option_map (fun D => (hnum h, D)) (de_decl (dentry_of P h))
  | None => None
  end.

Definition vtele (P : vprog) (r : dref tvalue) : option Ast.Env.context :=
  match r with
  | DCtor w => match vhandle P w with Some (HdCtor _ as h) => option_map fst (de_tel (dentry_of P h)) | _ => None end
  | DInd w => match vhandle P w with Some (HdAtom _ as h) => option_map fst (de_tel (dentry_of P h)) | _ => None end
  | DRec w => match vhandle P w with Some (HdAtom _ as h) => option_map fst (de_rec (dentry_of P h)) | _ => None end
  | DConstTy _ | DProjTy _ _ => None
  end.

Definition dcodes_at (cs : option (Ast.Env.context * list dcode)) (j : nat) : option dcode :=
  match cs with Some (_, l) => nth_error l j | None => None end.

Definition vdcode (P : vprog) (r : dref tvalue) (j : nat) : option dcode :=
  match r with
  | DCtor w => match vhandle P w with Some (HdCtor _ as h) => dcodes_at (de_tel (dentry_of P h)) j | _ => None end
  | DInd w => match vhandle P w with Some (HdAtom _ as h) => dcodes_at (de_tel (dentry_of P h)) j | _ => None end
  | DRec w => match vhandle P w with Some (HdAtom _ as h) => dcodes_at (de_rec (dentry_of P h)) j | _ => None end
  | DConstTy w =>
      match vhandle P w, j with Some (HdAtom _ as h), 0 => de_ty (dentry_of P h) | _, _ => None end
  | DProjTy w p =>
      match vhandle P w, j with Some (HdAtom _ as h), 0 => nth_error (de_projs (dentry_of P h)) p | _, _ => None end
  end.

Definition vdinject (P : vprog) (r : dref tvalue) (j d : nat) (env : list tvalue) : option tvalue :=
  match vdcode P r j with Some dc => dc_use P dc d env | None => None end.

(** ** 3. The cached code is [vinject]'s *)

Lemma memb0_at P0 k l : memb0 (LazyFront.lp_lists P0) l = true -> ValueInject.memb_at P0 k l = true.
Proof.
  rewrite ValueInject.memb_at_eq.
  destruct l as [a| | | | |]; [destruct a|..]; cbn; try discriminate; exact id.
Qed.

Lemma dc_use_mk P k t d env :
  dc_use P (dc_mk (vp_decls P) (vp_P P) (dsusp P) k t) d env = ValueInject.vinject P d env t.
Proof.
  unfold dc_mk. destruct (forallb _ _) eqn:Hm; [|reflexivity].
  set (c := LazyFront.trans_at _ _ _ _ k t).
  destruct (IL.iclosed k c && IL.ifix_ok c) eqn:Hc; [|reflexivity]. cbn [dc_use].
  destruct (Nat.eqb_spec #|env| k) as [Ek|]; [|reflexivity]. subst k.
  assert (Ec : ValueInject.icode P d #|env| t = c).
  { unfold ValueInject.icode, vtbd, c. apply tr_nohyp_agree; [apply ValueDepth.tb_at_agree2|].
    rewrite forallb_forall in Hm. apply Forall_forall. intros l Hl. exact (memb0_NH _ _ (Hm l Hl)). }
  unfold ValueInject.vinject. rewrite Ec.
  replace (forallb _ _) with true.
  2:{ symmetry. rewrite forallb_forall in Hm |- *. intros l Hl. apply memb0_at. exact (Hm l Hl). }
  cbn [andb]. rewrite Hc. destruct env; reflexivity.
Qed.

Lemma dc_use_tel P tel j decl d env : nth_error tel j = Some decl ->
  match nth_error (dc_tel (vp_decls P) (vp_P P) (dsusp P) tel) j with
  | Some dc => dc_use P dc d env | None => None end = ValueInject.vinject P d env (decl_term decl).
Proof.
  intros E. unfold dc_tel. rewrite nth_error_mapi, E. cbn. apply dc_use_mk.
Qed.

(** ** 4. The clauses *)

Section Clauses.
Context {declarations : Ast.Env.global_declarations}.

Local Ltac decls := match goal with H : vctx_ok _ _ _ |- _ => destruct H as (<- & _) end.

Lemma de_decl_mk P h c : head_name (hhead P h) = Some c ->
  de_decl (mk_entry (vp_decls P) (vp_P P) (dsusp P) h) = TemplateConversion.template_lookup (vp_decls P) c.
Proof.
  destruct h as [r|g]; cbn [hhead mk_entry].
  - destruct (LazyFront.tb_ctor_of _ r) as [[i k] u]. cbn. intros [= <-]. reflexivity.
  - destruct (LazyFront.tb_atom_of _ g); cbn; try discriminate; intros [= <-]; reflexivity.
Qed.

Lemma vlookup_eq P Γ c : vctx_ok declarations P Γ ->
  vlookup P c = TemplateConversion.template_lookup declarations c.
Proof. intros Hc. decls. unfold vlookup. rewrite (vp_dc_eq P). apply dc_lookup_build. Qed.

Lemma vdecl_of_eq P Γ w h K c : vctx_ok declarations P Γ -> ValueView.vview P w = (h, K) -> head_name h = Some c ->
  exists r, vdecl_of P w = option_map (fun D => (r, D)) (TemplateConversion.template_lookup declarations c).
Proof.
  intros Hc E Hn. decls. destruct (vhandle_named P w h K c E Hn) as (hd & Ehd & ->).
  exists (hnum hd). unfold vdecl_of. rewrite Ehd, dentry_of_eq, (de_decl_mk P hd c Hn). reflexivity.
Qed.

Lemma vdecl_handle P v w h K h' K' r D D' k k' :
  ValueView.vview P v = (h, K) -> ValueView.vview P w = (h', K') ->
  vdecl_of P v = Some (r, D) -> vdecl_of P w = Some (r, D') ->
  vhead_key h = Some k -> vhead_key h' = Some k' -> k = k'.
Proof.
  intros E E' Hv Hw Hk Hk'. unfold vdecl_of in Hv, Hw.
  pose proof (vhandle_view P v h K E) as H1. pose proof (vhandle_view P w h' K' E') as H2.
  destruct (vhandle P v) as [hd|]; [|discriminate]. destruct (vhandle P w) as [hd'|]; [|discriminate].
  destruct (de_decl (dentry_of P hd)), (de_decl (dentry_of P hd')); cbn in Hv, Hw; try discriminate.
  injection Hv as <- _. injection Hw as Ehn _. apply hnum_inj in Ehn. subst. congruence.
Qed.

(** The handle of a value whose view has a constructor / an inductive head. *)
Lemma handle_ctor P w i k u K : ValueView.vview P w = (HConstruct i k u, K) ->
  exists r, vhandle P w = Some (HdCtor r) /\ LazyFront.tb_ctor_of (LazyFront.lp_tb (vp_P P)) r = (i, k, u).
Proof.
  intros E. destruct (vhandle_named P w _ K (inductive_mind i) E eq_refl) as ([r|g] & Ehd & Eh); cbn in Eh.
  - exists r. split; [exact Ehd|]. destruct (LazyFront.tb_ctor_of _ r) as [[i' k'] u']. congruence.
  - destruct (LazyFront.tb_atom_of _ g); discriminate.
Qed.

Lemma handle_atom P w h K c : ValueView.vview P w = (h, K) -> head_name h = Some c ->
  (forall i k u, h <> HConstruct i k u) ->
  exists g, vhandle P w = Some (HdAtom g) /\ h = hhead P (HdAtom g).
Proof.
  intros E Hn Hnc. destruct (vhandle_named P w _ K c E Hn) as ([r|g] & Ehd & Eh).
  - exfalso. cbn in Eh. destruct (LazyFront.tb_ctor_of _ r) as [[i k] u]. exact (Hnc i k u Eh).
  - eauto.
Qed.

Local Ltac atom_case E :=
  let g := fresh "g" in let Ehd := fresh "Ehd" in let Eh := fresh "Eh" in
  destruct (handle_atom _ _ _ _ _ E eq_refl ltac:(intros ? ? ? ?; discriminate)) as (g & Ehd & Eh);
  cbn [hhead] in Eh; destruct (LazyFront.tb_atom_of _ g) eqn:Ea; try discriminate; injection Eh as <- <-.

Lemma vtele_ctor P Γ w i k u K : vctx_ok declarations P Γ -> ValueView.vview P w = (HConstruct i k u, K) ->
  vtele P (DCtor w) = option_map (fun '(md, cd) => TemplateConversion.template_constructor_telescope i u md cd)
    (TemplateConversion.template_constructor declarations i k).
Proof.
  intros Hc E. decls. destruct (handle_ctor P w i k u K E) as (r & Ehd & Er).
  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Er. cbn [de_tel].
  destruct (TemplateConversion.template_constructor _ i k) as [[md cd]|]; reflexivity.
Qed.

Lemma vtele_ind P Γ w i u K : vctx_ok declarations P Γ -> ValueView.vview P w = (HInd i u, K) ->
  vtele P (DInd w) = option_map (fun '(md, id) => TemplateConversion.template_inductive_telescope u md id)
    (TemplateConversion.template_inductive declarations i).
Proof.
  intros Hc E. decls. atom_case E.
  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_tel].
  destruct (TemplateConversion.template_inductive _ i) as [[md id]|]; reflexivity.
Qed.

Lemma vtele_rec P Γ w i u K : vctx_ok declarations P Γ -> ValueView.vview P w = (HInd i u, K) ->
  vtele P (DRec w) =
    match TemplateConversion.template_inductive declarations i with
    | Some (md, id) => option_map (fun cd => TemplateConversion.template_constructor_telescope i u md cd)
        (nth_error id.(Ast.Env.ind_ctors) 0)
    | None => None
    end.
Proof.
  intros Hc E. decls. atom_case E.
  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_rec].
  destruct (TemplateConversion.template_inductive _ i) as [[md id]|]; [|reflexivity].
  destruct (nth_error id.(Ast.Env.ind_ctors) 0); reflexivity.
Qed.

Lemma vdinject_tele P r tel j decl d env :
  vtele P r = Some tel -> nth_error tel j = Some decl ->
  vdinject P r j d env = ValueInject.vinject P d env (decl_term decl).
Proof.
  intros Et Ej. unfold vdinject.
  destruct r as [w|w|w|w|w p]; cbn [vtele] in Et; cbn [vdcode]; try discriminate;
    (destruct (vhandle P w) as [[r|g]|]; try discriminate);
    rewrite dentry_of_eq in Et |- *.
  - destruct (de_tel _) as [[tel' cs]|] eqn:Ed; cbn in Et; [|discriminate]. injection Et as ->.
    apply de_tel_codes in Ed. subst cs. exact (dc_use_tel P tel j decl d env Ej).
  - destruct (de_tel _) as [[tel' cs]|] eqn:Ed; cbn in Et; [|discriminate]. injection Et as ->.
    apply de_tel_codes in Ed. subst cs. exact (dc_use_tel P tel j decl d env Ej).
  - destruct (de_rec _) as [[tel' cs]|] eqn:Ed; cbn in Et; [|discriminate]. injection Et as ->.
    apply de_rec_codes in Ed. subst cs. exact (dc_use_tel P tel j decl d env Ej).
Qed.

Lemma vdinject_const P Γ w c u K cb d env : vctx_ok declarations P Γ -> ValueView.vview P w = (HConst c u, K) ->
  TemplateConversion.template_lookup declarations c = Some (Ast.Env.ConstantDecl cb) ->
  vdinject P (DConstTy w) 0 d env = ValueInject.vinject P d env (subst_instance u cb.(Ast.Env.cst_type)).
Proof.
  intros Hc E El. decls. atom_case E.
  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_ty].
  rewrite El. apply dc_use_mk.
Qed.

Lemma vdinject_proj P Γ w i u K md id p pd d env : vctx_ok declarations P Γ -> ValueView.vview P w = (HInd i u, K) ->
  TemplateConversion.template_inductive declarations i = Some (md, id) ->
  nth_error id.(Ast.Env.ind_projs) p = Some pd ->
  vdinject P (DProjTy w p) 0 d env = ValueInject.vinject P d env (subst_instance u pd.(Ast.Env.proj_type)).
Proof.
  intros Hc E Ei Ep. decls. atom_case E.
  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_projs].
  rewrite Ei, nth_error_map, Ep. cbn. apply dc_use_mk.
Qed.

End Clauses.
