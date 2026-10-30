(* Distributed under the terms of the MIT license. *)
(** * ValueDeclCache.v — the declaration cache of a loaded program
    (WP-KP item 2, branch C; shared by [VGInstance] and [ValueInstance])

    Spec v6.15's declaration views ([lookup], [decl_of], [tele],
    [dinject]) answer, per handle (a constructor entry [r] or an atom [g]
    of the loaded tables), the declaration, the declared telescopes and
    the CODES of the declared terms.  The kernel computes these once per
    environment and memoises them (`Table.lookup`, `cClosure.ml:452`;
    a declared type is `mk_clos`ed from the stored `constr`); il2 reads
    them from its atom tables.  Here they are computed at most once per
    program: [dc_build] makes, at [load], one suspension per entry
    ([Thunk.delay], the existing [Lazy.t] realisation, no new directive),
    forced on the entry's first use, and inside an entry one suspension
    per telescope and declared-type field, so a handle test reads the
    declaration without translating the telescopes
    (WP-KP review 3.4).  The program pins the cache to
    [dc_build] by an erased equation ([vp_dc_eq], the [vp_Gon] pattern),
    so the proofs read [dc_build]'s definition.

    The code of a declared term is translated at depth 0 of the tables
    ([tb_at T ng 0]) once: a term of the environment has no hypothesis
    leaf, and then its translation does not depend on the depth
    ([tr_nohyp_agree], below: the tables at two depths agree off the
    hypotheses, [ValueDepth.tb_at_agree2]); [dc_mk] checks it (no
    hypothesis leaf, every leaf a table entry, [iclosed], [ifix_ok]: the
    checks [vinject] runs at each call) and keeps the term for the
    fallback.  For an entry at position 0 (an empty environment) the
    suspension itself is shared: forced once per program (the kernel's
    shared `fconstr` of a declared type). *)

From Stdlib Require Import List Arith Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Lazy Require Import EnvMap.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From MetaRocq.SafeChecker Require TemplateConversion.
From MetaRocq.LazyLegacy Require TemplateConversionFuel.
From IL2 Require Import IL ILRed.
From IL2 Require ILLazyMachine Thunk.
From MetaRocq.Lazy Require Import LazyFront LazyIndex LazyAstLemmas LazyReflect ValueDepth.
From MetaRocq.Lazy Require ValueSpec.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

(** ** 1. Depth independence of a hypothesis-free translation *)

Definition NH (l : leaf) : Prop := forall j, l <> Latom (AHyp j).

Lemma Forall_app_iff' {A} (P : A -> Prop) l1 l2 : Forall P (l1 ++ l2) -> Forall P l1 /\ Forall P l2.
Proof. intros H. apply Forall_app in H. exact H. Qed.

Lemma Forall_concat_map {A B} (P : B -> Prop) (f : A -> list B) l :
  Forall P (concat (map f l)) -> Forall (fun x => Forall P (f x)) l.
Proof.
  induction l as [|x l IH]; cbn; intros H; constructor.
  - apply Forall_app in H. apply H.
  - apply IH. apply Forall_app in H. apply H.
Qed.

Lemma ctx_leaves_in (f : nat -> T.term -> list leaf) np ctx pre na b post :
  ctx = pre ++ (na, Some b) :: post -> incl (f (#|post| + np) b) (ctx_leaves f np ctx).
Proof.
  intros ->. induction pre as [|[na' [b'|]] pre IH]; cbn.
  - apply incl_appl, incl_refl.
  - apply incl_appr, IH.
  - apply IH.
Qed.

Ltac fsplit := repeat match goal with
  | H : Forall _ (_ ++ _) |- _ => apply Forall_app_iff' in H as [? ?]
  | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
  | H : Forall _ (concat (map _ _)) |- _ => apply Forall_concat_map in H
  end.

Lemma Forall_mp2' {A} (P Q R : A -> Prop) l : Forall P l -> Forall Q l -> (forall x, P x -> Q x -> R x) -> Forall R l.
Proof. intros H1 H2 HR. induction H1; inversion H2; subst; constructor; auto. Qed.

Ltac fmpH := match goal with
  | H1 : Forall (fun _ => _ /\ _) ?l, H2 : Forall (fun _ => Forall NH _) ?l |- Forall _ ?l =>
      eapply (Forall_mp2' _ _ _ l H1 H2); intros x Hx Hx'; cbn beta in Hx, Hx' |- *
  | H1 : Forall (fun _ => forall _, _) ?l, H2 : Forall (fun _ => Forall NH _) ?l |- Forall _ ?l =>
      eapply (Forall_mp2' _ _ _ l H1 H2); intros x Hx Hx'; cbn beta in Hx, Hx' |- *
  end.

Section Agree.
Variable Σ : E.global_declarations.
Variables tb1 tb2 : tables.
Hypothesis HA : tb_agree tb1 tb2.

Local Ltac atoms := rewrite ?(atom_agree tb1 tb2 HA), ?(proj_agree tb1 tb2 HA), ?(ctor_agree tb1 tb2 HA)
  by (intros ? ?; discriminate).

Theorem tr_nohyp_agree : forall lvl π t X, Forall NH (leaves_at lvl Σ X t) ->
  trans_at Σ tb1 lvl π X t = trans_at Σ tb2 lvl π X t.
Proof.
  intros lvl. induction lvl as [lvl IHl] using lt_wf_ind. intros π t.
  induction t using ast_ind; intros X Hl; autorewrite with lv in Hl; autorewrite with tr; fsplit; atoms.
  all: try reflexivity.
  - destruct (Nat.ltb_spec n X); [reflexivity|]. inversion Hl as [|? ? Hn]. exfalso. exact (Hn _ eq_refl).
  - auto.
  - f_equal; auto.
  - f_equal; auto.
  - unfold delay. rewrite IHt1, IHt2, IHt3 by assumption. reflexivity.
  - rewrite IHt by assumption. f_equal. apply map_ext_Forall. fmpH. unfold delay. rewrite Hx by assumption. reflexivity.
  - rewrite (cinfo_agree tb1 tb2 HA). f_equal.
    + unfold case_pars. f_equal; [apply map_ext_Forall; fmpH; auto|].
      destruct (T.pinvert p) as [l|] eqn:E; [|reflexivity]. fsplit. specialize (H0 _ eq_refl).
      apply map_ext_Forall. fmpH. auto.
    + auto.
    + auto.
    + f_equal.
      * unfold case_ctxs. unfold case_leaves in *. destruct (case_view Σ ci p brs) as [ctxs|]; [|reflexivity].
        destruct lvl as [|l]; [reflexivity|]. fsplit. apply map_ext_in. intros ctx Hctx. apply ctx_trans_agree.
        intros pre na b post E. apply IHl; [lia|].
        match goal with H : Forall (fun _ => Forall NH (ctx_leaves _ _ _)) ctxs |- _ =>
          rewrite Forall_forall in H; specialize (H ctx Hctx) end.
        match goal with H : Forall NH (ctx_leaves _ _ ctx) |- _ =>
          rewrite Forall_forall in H |- *; intros x Hx; exact (H x (ctx_leaves_in _ _ _ _ _ _ _ E x Hx)) end.
      * apply map_ext_Forall. fmpH. auto.
  - f_equal. auto.
  - f_equal. apply map_ext_Forall. fmpH. destruct Hx as [Hxt Hxb]. fsplit.
    rewrite Hxt, Hxb by assumption. reflexivity.
Qed.

End Agree.

(** ** 2. Handles *)

(** A table entry a value's head can be built from: a constructor entry
    [r], or an atom [g] (a constant's or an inductive's). *)
Inductive hdl : Type := HdCtor (r : gidx) | HdAtom (g : gidx).

(** ** 3. The cached code of a declared term *)

(** Membership of a non-hypothesis leaf in the loaded program ([memb_at]'s
    other rows, through the program's indexes; E1: a constructor through
    its entry, [ctor_memb]; a hypothesis leaf is refused). *)
Definition memb0 (P0 : lazy_prog) (l : leaf) : bool :=
  let ix := lp_ix P0 in
  match l with
  | Latom (AHyp _) => false
  | Latom a => ix_has akey eqb_latom (ix_atoms ix) a
  | Lctor i n u => ctor_memb P0 i n u
  | Lind i b => ix_has ikey eq_ind (ix_inds ix) (i, b)
  | Linst u o => ix_has ukey eq_inst (ix_insts ix) (u, o)
  | Lproj p => ix_has pkey eq_proj (ix_projs ix) p
  | Lbad => false
  end.

Lemma memb0_NH P0 l : memb0 P0 l = true -> NH l.
Proof. intros H j ->. discriminate. Qed.

(** A declared term with, when the checks pass, its code at [k]
    environment entries, and, for a constant's type only ([sus = true],
    [k = 0]), the suspension of that code in the empty environment
    ([susp]: the program's, shared by every use).  WP-U7f2c (LAZY_URP_NOFUEL
    §2.7 (i)): the telescope entries and the projection types keep their
    code but no suspension — their uses at [k > 0] build [vsusp P c env]
    afresh, and a suspension in the empty environment of an open code is
    never read; as the kernel, a telescope is instantiated with the
    actual arguments, and no declared type is evaluated in an empty
    environment.  A first telescope entry ([k = 0]) is suspended at each
    use. *)
Definition dcode : Type := T.term * option (nat * il * option ILLazyMachine.tvalue).

Definition dc_mk (decls : E.global_declarations) (P0 : lazy_prog) (susp : il -> ILLazyMachine.tvalue)
  (sus : bool) (k : nat) (t : T.term) : dcode :=
  let lvl := front_level decls in
  if forallb (memb0 P0) (leaves_at lvl decls k t) then
    let c := trans_at decls (tb_at (lp_tb P0) (lp_ngi P0) 0) lvl strict_policy k t in
    if iclosed k c && ifix_ok c then (t, Some (k, c, if sus then Some (susp c) else None)) else (t, None)
  else (t, None).

(** A telescope's codes: entry [j] under the [j] entries before it (no suspension). *)
Definition dc_tel (decls : E.global_declarations) (P0 : lazy_prog) (susp : il -> ILLazyMachine.tvalue)
  (tel : E.context) : list dcode :=
  mapi (fun j d => dc_mk decls P0 susp false j (ValueSpec.decl_term d)) tel.

(** ** 4. The entry of a handle *)

(** WP-KP review 3.4: one suspension per telescope / declared-type
    FIELD (forced on the field's first read), so a head comparison, which
    reads [de_decl] only, does not compute the telescopes nor translate
    their positions.  [de_decl] itself stays a plain field: every use of
    an entry reads it (the handle test [vdecl_of] needs it to be [Some]),
    so its own suspension would only add a force per read (measured:
    about half of the per-field version's extra instructions on mul100
    and shared_let).  The readers [de_tel] … [de_projs] force the field;
    they are the old fields' values by conversion ([de_simpl]). *)
Record dentry : Type := mkdentry {
  de_decl    : option E.global_decl;                                 (** the declaration the head names *)
  de_tel_t   : Thunk.Thunk.thunk (option (E.context * list dcode));  (** constructor / inductive telescope *)
  de_rec_t   : Thunk.Thunk.thunk (option (E.context * list dcode));  (** the first constructor's telescope (record η) *)
  de_ty_t    : Thunk.Thunk.thunk (option dcode);                     (** a constant's declared type *)
  de_projs_t : Thunk.Thunk.thunk (list dcode)                        (** a record's projection types *)
}.

Definition de_tel (e : dentry) := Thunk.Thunk.force (de_tel_t e).
Definition de_rec (e : dentry) := Thunk.Thunk.force (de_rec_t e).
Definition de_ty (e : dentry) := Thunk.Thunk.force (de_ty_t e).
Definition de_projs (e : dentry) := Thunk.Thunk.force (de_projs_t e).

(** Reduces the readers of a constructed entry to the fields' values
    (under binders too: the per-field suspensions nest). *)
Ltac de_simpl := cbn [de_tel de_rec de_ty de_projs de_tel_t de_rec_t de_ty_t de_projs_t
  Thunk.Thunk.force Thunk.Thunk.delay Thunk.Thunk.pure].

Definition de_empty : dentry :=
  mkdentry None (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) (Thunk.Thunk.pure []).

Definition mk_entry (decls : E.global_declarations) (P0 : lazy_prog) (susp : il -> ILLazyMachine.tvalue)
  (h : hdl) : dentry :=
  let tel_of tel := (tel, dc_tel decls P0 susp tel) in
  match h with
  | HdCtor r =>
      let '(i, k, u) := tb_ctor_of (lp_tb P0) r in
      mkdentry (TemplateConversion.template_lookup decls (inductive_mind i))
        (Thunk.Thunk.delay (fun _ =>
           option_map (fun '(md, cd) => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
             (TemplateConversion.template_constructor decls i k)))
        (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) (Thunk.Thunk.pure [])
  | HdAtom g =>
      match tb_atom_of (lp_tb P0) g with
      | AConst c u =>
          let D := TemplateConversion.template_lookup decls c in
          mkdentry D (Thunk.Thunk.pure None) (Thunk.Thunk.pure None)
            (Thunk.Thunk.delay (fun _ =>
               match D with
               | Some (E.ConstantDecl cb) => Some (dc_mk decls P0 susp true 0 (subst_instance u cb.(E.cst_type)))
               | _ => None
               end)) (Thunk.Thunk.pure [])
      | AInd i u =>
          let oi := Thunk.Thunk.delay (fun _ => TemplateConversion.template_inductive decls i) in
          mkdentry (TemplateConversion.template_lookup decls (inductive_mind i))
            (Thunk.Thunk.delay (fun _ =>
               option_map (fun '(md, id) => tel_of (TemplateConversion.template_inductive_telescope u md id))
                 (Thunk.Thunk.force oi)))
            (Thunk.Thunk.delay (fun _ =>
               match Thunk.Thunk.force oi with
               | Some (md, id) => option_map (fun cd => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
                                    (nth_error id.(E.ind_ctors) 0)
               | None => None
               end))
            (Thunk.Thunk.pure None)
            (Thunk.Thunk.delay (fun _ =>
               match Thunk.Thunk.force oi with
               | Some (md, id) => map (fun pd => dc_mk decls P0 susp false (S md.(E.ind_npars)) (subst_instance u pd.(E.proj_type)))
                                    id.(E.ind_projs)
               | None => []
               end))
      | _ => de_empty
      end
  end.

(** ** 5. The cache *)

Record dcache : Type := mkdcache {
  dc_ctors : arr (Thunk.Thunk.thunk dentry);   (** per constructor entry *)
  dc_atoms : arr (Thunk.Thunk.thunk dentry);   (** per atom *)
  dc_names : EnvMap.t (Thunk.Thunk.thunk (option E.global_decl))  (** the loaded names *)
}.

(** The names the loaded tables mention (constants, inductives). *)
Definition dc_keys (Ls : lists) : list kername :=
  flat_map (fun a => match a with AConst c _ => [c] | AInd i _ => [inductive_mind i] | _ => [] end) (l_atoms Ls)
  ++ map (fun x => inductive_mind (fst x)) (l_inds Ls).

Definition dc_names_of (decls : E.global_declarations) (ks : list kername)
  : EnvMap.t (Thunk.Thunk.thunk (option E.global_decl)) :=
  fold_left (fun m c => EnvMap.add c (Thunk.Thunk.delay (fun _ => TemplateConversion.template_lookup decls c)) m)
    ks EnvMap.empty.

(** Built at [load]: one suspension per entry, nothing forced. *)
Definition dc_build (decls : E.global_declarations) (P0 : lazy_prog) (susp : il -> ILLazyMachine.tvalue) : dcache :=
  mkdcache
    (arr_of (map (fun r => Thunk.Thunk.delay (fun _ => mk_entry decls P0 susp (HdCtor r)))
               (gidx_seq #|l_ctors (lp_lists P0)|)))
    (arr_of (map (fun g => Thunk.Thunk.delay (fun _ => mk_entry decls P0 susp (HdAtom g)))
               (gidx_seq (lp_ng P0))))
    (dc_names_of decls (dc_keys (lp_lists P0))).

(** The reads: the cached entry, or the entry computed (off the tables). *)
Definition dc_entry (C : dcache) (fallback : hdl -> dentry) (h : hdl) : dentry :=
  match h with
  | HdCtor r => match arr_get (dc_ctors C) r with Some th => Thunk.Thunk.force th | None => fallback h end
  | HdAtom g => match arr_get (dc_atoms C) g with Some th => Thunk.Thunk.force th | None => fallback h end
  end.

Definition dc_lookup (C : dcache) (decls : E.global_declarations) (c : kername) : option E.global_decl :=
  match EnvMap.lookup c (dc_names C) with Some th => Thunk.Thunk.force th | None => TemplateConversion.template_lookup decls c end.

Lemma nth_error_seq_eq s n r x : nth_error (seq s n) r = Some x -> x = s + r.
Proof.
  induction n in s, r |- *; cbn; [destruct r; discriminate|].
  destruct r; cbn; [intros [= <-]; lia|]. intros H. apply IHn in H. lia.
Qed.

Lemma nth_error_gidx_seq n k x : nth_error (gidx_seq n) k = Some x -> x = gidx_of_nat k.
Proof.
  rewrite gidx_seq_spec, nth_error_map. destruct (nth_error (seq 0 n) k) as [y|] eqn:E; cbn; [|discriminate].
  intros [= <-]. apply nth_error_seq_eq in E. subst. reflexivity.
Qed.

Lemma dc_entry_build decls P0 susp h :
  dc_entry (dc_build decls P0 susp) (mk_entry decls P0 susp) h = mk_entry decls P0 susp h.
Proof.
  destruct h as [r|g]; cbn [dc_entry dc_build dc_ctors dc_atoms]; rewrite arr_get_of, nth_error_map.
  - destruct (nth_error (gidx_seq _) (gidx_to_nat r)) as [x|] eqn:E; [|reflexivity]. apply nth_error_gidx_seq in E. cbn.
    rewrite ?Thunk.Thunk.force_delay. rewrite gidx_of_to in E. subst. reflexivity.
  - destruct (nth_error (gidx_seq _) (gidx_to_nat g)) as [x|] eqn:E; [|reflexivity]. apply nth_error_gidx_seq in E. cbn.
    rewrite ?Thunk.Thunk.force_delay. rewrite gidx_of_to in E. subst. reflexivity.
Qed.

Lemma dc_names_of_spec decls ks c th : EnvMap.lookup c (dc_names_of decls ks) = Some th ->
  Thunk.Thunk.force th = TemplateConversion.template_lookup decls c.
Proof.
  unfold dc_names_of.
  enough (forall m, (forall th, EnvMap.lookup c m = Some th -> Thunk.Thunk.force th = TemplateConversion.template_lookup decls c) ->
    forall th, EnvMap.lookup c (fold_left (fun m c => EnvMap.add c (Thunk.Thunk.delay (fun _ => TemplateConversion.template_lookup decls c)) m) ks m) = Some th ->
    Thunk.Thunk.force th = TemplateConversion.template_lookup decls c) as H.
  { apply H. intros th' E. unfold EnvMap.lookup, EnvMap.empty in E. rewrite KernameMapFact.F.empty_o in E. discriminate. }
  induction ks as [|k ks IH]; intros m Hm; cbn; [exact Hm|]. apply IH.
  intros th' E. destruct (Kername.eq_dec c k) as [->|Hne].
  - rewrite EnvMap.lookup_add in E. injection E as <-. rewrite ?Thunk.Thunk.force_delay. reflexivity.
  - rewrite EnvMap.lookup_add_other in E by exact Hne. exact (Hm _ E).
Qed.

Lemma dc_lookup_build decls P0 susp c : dc_lookup (dc_build decls P0 susp) decls c = TemplateConversion.template_lookup decls c.
Proof.
  unfold dc_lookup. cbn [dc_build dc_names]. destruct (EnvMap.lookup c _) as [th|] eqn:E; [|reflexivity].
  exact (dc_names_of_spec _ _ _ _ E).
Qed.

(** The codes of an entry's telescopes are the telescopes' [dc_tel]. *)
Local Ltac codes_tac := intros E; repeat (cbn in E; match type of E with
  | context [match ?x with _ => _ end] => destruct x
  | context [option_map _ ?x] => destruct x
  end); cbn in E; try discriminate; inversion E; subst; reflexivity.

Lemma de_tel_codes decls P0 susp h tel cs :
  de_tel (mk_entry decls P0 susp h) = Some (tel, cs) -> cs = dc_tel decls P0 susp tel.
Proof. destruct h as [r|g]; cbn [mk_entry]; codes_tac. Qed.

Lemma de_rec_codes decls P0 susp h tel cs :
  de_rec (mk_entry decls P0 susp h) = Some (tel, cs) -> cs = dc_tel decls P0 susp tel.
Proof. destruct h as [r|g]; cbn [mk_entry]; codes_tac. Qed.
