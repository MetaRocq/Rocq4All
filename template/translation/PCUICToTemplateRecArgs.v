(* Distributed under the terms of the MIT license. *)
(** The independence of the recursive arguments of a constructor
    ([ind_rec_args_independent], the condition [onRecArgsIndependent] of
    [on_inductive]) reads only syntax retained by Template, so it is decided
    on a Template declaration: [template_rec_args_independentb kn raw] equals
    the PCUIC condition of every block erasing to [raw].

    A Template constructor is open over the arities of its block: the own
    occurrences of the block at its declaration instance are variables, the
    others keep their names.  [template_no_block_occ] rejects both. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence
  PCUICToTemplateVariance PCUICToTemplateMovable.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** No occurrence of the block [kn], by name or as one of the [ninds]
    arity variables starting at [k]. *)
Fixpoint template_no_block_occ (kn : kername) (ninds k : nat) (t : Ast.term) : bool :=
  match t with
  | Ast.tRel i => Nat.ltb i k || Nat.leb (k + ninds) i
  | Ast.tVar _ | Ast.tSort _ | Ast.tConst _ _
  | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ => true
  | Ast.tNat ind _ => negb (kn == ind.(inductive_mind))
  | Ast.tStr n _ e => forallb (fun k => negb (kn == k)) (string_names_blocks n)
      && template_no_block_occ kn ninds k e
  | Ast.tEvar _ args => forallb (template_no_block_occ kn ninds k) args
  | Ast.tCast t _ A => template_no_block_occ kn ninds k t && template_no_block_occ kn ninds k A
  | Ast.tProd _ A B | Ast.tLambda _ A B =>
      template_no_block_occ kn ninds k A && template_no_block_occ kn ninds (S k) B
  | Ast.tLetIn _ b A t => template_no_block_occ kn ninds k b && template_no_block_occ kn ninds k A
      && template_no_block_occ kn ninds (S k) t
  | Ast.tApp f args => template_no_block_occ kn ninds k f
      && forallb (template_no_block_occ kn ninds k) args
  | Ast.tInd ind _ | Ast.tConstruct ind _ _ => negb (kn == ind.(inductive_mind))
  | Ast.tCase ci p c brs => negb (kn == ci.(ci_ind).(inductive_mind))
      && forallb (template_no_block_occ kn ninds k) p.(Ast.pparams)
      && (match p.(Ast.pinvert) with
          | Some indices => forallb (template_no_block_occ kn ninds k) indices
          | None => true
          end)
      && template_no_block_occ kn ninds (#|p.(Ast.pcontext)| + k) p.(Ast.preturn)
      && template_no_block_occ kn ninds k c
      && forallb (fun b => template_no_block_occ kn ninds (#|b.(Ast.bcontext)| + k) b.(Ast.bbody)) brs
  | Ast.tProj p c => negb (kn == p.(proj_ind).(inductive_mind)) && template_no_block_occ kn ninds k c
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
      forallb (fun d => template_no_block_occ kn ninds k d.(TemplateBasicAst.dtype)
        && template_no_block_occ kn ninds (#|defs| + k) d.(TemplateBasicAst.dbody)) defs
  | Ast.tArray _ arr def ty => forallb (template_no_block_occ kn ninds k) arr
      && template_no_block_occ kn ninds k def && template_no_block_occ kn ninds k ty
  end.

Lemma template_no_block_occ_mkApps kn ninds k f args :
  template_no_block_occ kn ninds k (Ast.mkApps f args) =
  template_no_block_occ kn ninds k f && forallb (template_no_block_occ kn ninds k) args.
Proof.
  destruct args as [|a args]; [cbn; now rw Bool.andb_true_r|].
  destruct f; cbn; try reflexivity.
  rw forallb_app. now rw Bool.andb_assoc.
Qed.

Lemma forallb_All_eq {A} (p q : A -> bool) l :
  All (fun x => p x = q x) l -> forallb p l = forallb q l.
Proof. induction 1; cbn; [reflexivity|]. now rw p0 IHX. Qed.

(** Abstraction turns exactly the block's own occurrences into arity
    variables, and moves no other variable into their range. *)
Lemma template_no_block_occ_abstract kn ninds u t k :
  template_no_block_occ kn ninds k (abstract_inductive_block kn ninds k u t) =
  template_no_ind_occ kn t.
Proof.
  induction t in k |- * using template_term_ind;
    cbn [abstract_inductive_block template_no_block_occ template_no_ind_occ]; try reflexivity.
  all: rw ?template_no_block_occ_mkApps ?forallb_map ?length_map.
  all: cbn [template_no_block_occ TemplateBasicAst.dtype TemplateBasicAst.dbody TemplateBasicAst.map_def
    Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.bcontext Ast.bbody Ast.puinst].
  - destruct (Nat.leb_spec k n) as [h|h]; apply Bool.orb_true_iff;
      [right; apply Nat.leb_le; lia|left; apply Nat.ltb_lt; lia].
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. apply hx.
  - now rw IHt1 IHt2.
  - now rw IHt1 IHt2.
  - now rw IHt1 IHt2.
  - now rw IHt1 IHt2 IHt3.
  - rw IHt. f_equal. apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. apply hx.
  - destruct (eqb_spec (inductive_mind ind) kn) as [e|ne]; cbn [andb]; [|reflexivity].
    destruct (Nat.ltb_spec (inductive_ind ind) ninds) as [hl|hl]; cbn [andb]; [|reflexivity].
    destruct (eqb_spec u0 u) as [eu|neu]; [|reflexivity].
    cbn [template_no_block_occ]. subst kn. rw eqb_refl. cbn [negb].
    apply Bool.orb_false_iff. split; [apply Nat.ltb_ge; lia|apply Nat.leb_gt; lia].
  - destruct X as [hpar [hret hinv]]. cbn in hret.
    rw IHt hret. repeat (apply (f_equal2 andb)); try reflexivity.
    + apply forallb_All_eq. eapply All_impl; [exact hpar|]. intros x hx. apply hx.
    + destruct (Ast.pinvert p) as [l|]; cbn in *; [|reflexivity].
      rw forallb_map. apply forallb_All_eq. eapply All_impl; [exact hinv|]. intros x hx. apply hx.
    + apply forallb_All_eq. eapply All_impl; [exact X0|]. intros x hx. cbn. apply hx.
  - now rw IHt.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x [h1 h2]. cbn. now rw h1 h2.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x [h1 h2]. cbn. now rw h1 h2.
  - rw IHt1 IHt2. repeat (apply (f_equal2 andb)); try reflexivity.
    apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. apply hx.
  - now rw IHt.
Qed.

Lemma template_no_block_occ_abstract_trans kn ninds u t k :
  template_no_block_occ kn ninds k (abstract_inductive_block kn ninds k u (trans t)) =
  no_ind_occ kn t.
Proof. now rw template_no_block_occ_abstract no_ind_occ_trans. Qed.

(** Abstraction does not touch the variables below its insertion point. *)
Lemma template_noccur_plain_abstract kn ninds u t i n k :
  i + n <= k ->
  template_noccur_plain i n (abstract_inductive_block kn ninds k u t) =
  template_noccur_plain i n t.
Proof.
  induction t in i, k |- * using template_term_ind; intros le;
    cbn [abstract_inductive_block template_noccur_plain]; try reflexivity.
  all: rw ?template_noccur_plain_mkApps ?forallb_map ?length_map.
  all: cbn [template_noccur_plain TemplateBasicAst.dtype TemplateBasicAst.dbody TemplateBasicAst.map_def
    Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.bcontext Ast.bbody Ast.puinst].
  - destruct (Nat.leb_spec k n0) as [h|h]; [|reflexivity].
    transitivity true; [|symmetry]; apply Bool.orb_true_iff; right; apply Nat.leb_le; lia.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. now apply hx.
  - rw IHt1 // IHt2 //.
  - rw IHt1 // IHt2 //. lia.
  - rw IHt1 // IHt2 //. lia.
  - rw IHt1 // IHt2 // IHt3 //. lia.
  - rw IHt //. f_equal. apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. now apply hx.
  - destruct (_ && _ && _); [|reflexivity]. cbn [template_noccur_plain].
    apply Bool.orb_true_iff; right; apply Nat.leb_le; lia.
  - destruct X as [hpar [hret hinv]]. cbn in hret.
    rw IHt // hret; [lia|]. repeat (apply (f_equal2 andb)); try reflexivity.
    + apply forallb_All_eq. eapply All_impl; [exact hpar|]. intros x hx. now apply hx.
    + apply forallb_All_eq. eapply All_impl; [exact X0|]. intros x hx. cbn. apply hx. lia.
  - now rw IHt.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x [h1 h2].
    unfold TemplateBasicAst.test_def. cbn. rw h1 // h2 //. lia.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x [h1 h2].
    unfold TemplateBasicAst.test_def. cbn. rw h1 // h2 //. lia.
  - rw IHt1 // IHt2 //. repeat (apply (f_equal2 andb)); try reflexivity.
    apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. now apply hx.
Qed.

(** Abstraction does not touch the variables below its insertion point. *)
Lemma template_noccur_plain_idx_abstract kn ninds u t i n k :
  i + n <= k ->
  template_noccur_plain_idx i n (abstract_inductive_block kn ninds k u t) =
  template_noccur_plain_idx i n t.
Proof.
  induction t in i, k |- * using template_term_ind; intros le;
    cbn [abstract_inductive_block template_noccur_plain_idx]; try reflexivity.
  all: rw ?template_noccur_plain_idx_mkApps ?forallb_map ?length_map.
  all: cbn [template_noccur_plain_idx TemplateBasicAst.dtype TemplateBasicAst.dbody TemplateBasicAst.map_def
    Ast.pparams Ast.pinvert Ast.pcontext Ast.preturn Ast.bcontext Ast.bbody Ast.puinst].
  - destruct (Nat.leb_spec k n0) as [h|h]; [|reflexivity].
    transitivity true; [|symmetry]; apply Bool.orb_true_iff; right; apply Nat.leb_le; lia.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. now apply hx.
  - rw IHt1 // IHt2 //.
  - rw IHt1 // IHt2 //. lia.
  - rw IHt1 // IHt2 //. lia.
  - rw IHt1 // IHt2 // IHt3 //. lia.
  - rw IHt //. f_equal. apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. now apply hx.
  - destruct (_ && _ && _); [|reflexivity]. cbn [template_noccur_plain_idx].
    apply Bool.orb_true_iff; right; apply Nat.leb_le; lia.
  - destruct X as [hpar [hret hinv]]. cbn in hret.
    rw IHt // hret; [lia|]. repeat (apply (f_equal2 andb)); try reflexivity.
    + apply forallb_All_eq. eapply All_impl; [exact hpar|]. intros x hx. now apply hx.
    + destruct (Ast.pinvert p) as [l|]; cbn in *; [|reflexivity].
      rw forallb_map. apply forallb_All_eq. eapply All_impl; [exact hinv|]. intros x hx. now apply hx.
    + apply forallb_All_eq. eapply All_impl; [exact X0|]. intros x hx. cbn. apply hx. lia.
  - now rw IHt.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x [h1 h2].
    unfold TemplateBasicAst.test_def. cbn. rw h1 // h2 //. lia.
  - apply forallb_All_eq. eapply All_impl; [exact X|]. intros x [h1 h2].
    unfold TemplateBasicAst.test_def. cbn. rw h1 // h2 //. lia.
  - rw IHt1 // IHt2 //. repeat (apply (f_equal2 andb)); try reflexivity.
    apply forallb_All_eq. eapply All_impl; [exact X|]. intros x hx. now apply hx.
  - now apply IHt.
Qed.

(** * The test on Template constructor arguments

    The declaration at depth [k] of a constructor sees the arities of its
    block at the variables [k .. k + ninds - 1]. *)
Definition template_decl_is_rec_arg kn ninds k (d : Ast.Env.context_decl) : bool :=
  match d.(TemplateBasicAst.decl_body) with
  | None => negb (template_no_block_occ kn ninds k d.(TemplateBasicAst.decl_type))
  | Some _ => false
  end.

Definition template_decl_noccur_var (i : nat) (d : Ast.Env.context_decl) : bool :=
  template_noccur_plain_idx i 1 d.(TemplateBasicAst.decl_type)
  && option_default (template_noccur_plain_idx i 1) d.(TemplateBasicAst.decl_body) true.

Fixpoint template_rec_vars_absent kn ninds base (i : nat) (Γ : Ast.Env.context)
    (d : Ast.Env.context_decl) : bool :=
  match Γ with
  | [] => true
  | e :: Γ =>
    (if template_decl_is_rec_arg kn ninds (base + #|Γ|) e then template_decl_noccur_var i d else true)
    && template_rec_vars_absent kn ninds base (S i) Γ d
  end.

Fixpoint template_ctx_rec_args_independent kn ninds base (Γ : Ast.Env.context) : bool :=
  match Γ with
  | [] => true
  | d :: Γ =>
    option_default (template_no_block_occ kn ninds (base + #|Γ|)) d.(TemplateBasicAst.decl_body) true
    && template_rec_vars_absent kn ninds base 0 Γ d
    && template_ctx_rec_args_independent kn ninds base Γ
  end.

(** The checker's decision of [ind_rec_args_independent]. *)
Definition template_rec_args_independentb (kn : kername) (raw : Ast.Env.mutual_inductive_body) : bool :=
  forallb (fun b => forallb (fun c =>
      template_ctx_rec_args_independent kn #|raw.(Ast.Env.ind_bodies)| #|raw.(Ast.Env.ind_params)|
        c.(Ast.Env.cstr_args)) b.(Ast.Env.ind_ctors))
    raw.(Ast.Env.ind_bodies).

#[global] Arguments template_rec_args_independentb : simpl never.

Lemma template_decl_is_rec_arg_abstract kn ninds u k e :
  template_decl_is_rec_arg kn ninds k
    (TemplateBasicAst.map_decl (abstract_inductive_block kn ninds k u) (trans_decl e)) =
  decl_is_rec_arg kn e.
Proof.
  destruct e as [na [b|] ty srt]; unfold template_decl_is_rec_arg, decl_is_rec_arg; cbn;
    [reflexivity|]. now rw template_no_block_occ_abstract_trans.
Qed.

Lemma template_decl_noccur_var_abstract kn ninds u k i d :
  i < k ->
  template_decl_noccur_var i
    (TemplateBasicAst.map_decl (abstract_inductive_block kn ninds k u) (trans_decl d)) =
  decl_noccur_var i d.
Proof.
  intros lt. destruct d as [na [b|] ty srt]; unfold template_decl_noccur_var, decl_noccur_var; cbn.
  all: rw ?template_noccur_plain_idx_abstract; try lia.
  all: now rw ?noccur_plain_idx_trans.
Qed.

Lemma template_rec_vars_absent_abstract kn ninds base u k i Γ d :
  i + #|Γ| <= k ->
  template_rec_vars_absent kn ninds base i
    (abstract_block_context kn ninds base u (trans_local Γ))
    (TemplateBasicAst.map_decl (abstract_inductive_block kn ninds k u) (trans_decl d)) =
  rec_vars_absent kn i Γ d.
Proof.
  induction Γ as [|e Γ IH] in i |- *; intros le; [reflexivity|].
  cbn [trans_local map]. rw abstract_block_context_cons. cbn [template_rec_vars_absent rec_vars_absent].
  rw abstract_block_context_length template_decl_is_rec_arg_abstract.
  cbn in le. rw template_decl_noccur_var_abstract; [lia|].
  rw IH; [lia|]. reflexivity.
Qed.

Lemma template_ctx_rec_args_independent_abstract kn ninds base u Γ :
  template_ctx_rec_args_independent kn ninds base
    (abstract_block_context kn ninds base u (trans_local Γ)) =
  ctx_rec_args_independent kn Γ.
Proof.
  induction Γ as [|d Γ IH]; [reflexivity|].
  cbn [trans_local map]. rw abstract_block_context_cons.
  cbn [template_ctx_rec_args_independent ctx_rec_args_independent].
  rw abstract_block_context_length IH template_rec_vars_absent_abstract.
  { unfold trans_local. rw length_map. lia. }
  f_equal. f_equal.
  destruct d as [na [b|] ty srt]; cbn; [|reflexivity].
  apply template_no_block_occ_abstract_trans.
Qed.

Lemma template_rec_args_bodies_trans kn ninds npars u ds bs :
  map_option_out (List.map (trans_one_ind_body kn ninds npars u) ds) = Some bs ->
  forallb (fun b => forallb (fun c =>
      template_ctx_rec_args_independent kn ninds npars c.(Ast.Env.cstr_args)) b.(Ast.Env.ind_ctors)) bs =
  forallb (fun idecl => forallb (fun cdecl => ctx_rec_args_independent kn cdecl.(cstr_args))
      idecl.(ind_ctors)) ds.
Proof.
  induction ds as [|d ds ih] in bs |- *; cbn [List.map map_option_out].
  - intros [= <-]. reflexivity.
  - destruct (trans_one_ind_body kn ninds npars u d) as [b|] eqn:hd; [|discriminate].
    destruct (map_option_out _) as [bs'|] eqn:hds; [|discriminate]. intros [= <-].
    cbn [forallb]. rw (ih _ eq_refl). f_equal.
    unfold trans_one_ind_body in hd. destruct (ind_kelim d); cbn in hd; [|discriminate].
    injection hd as <-. cbn. rw forallb_map. apply forallb_ext => c. cbn.
    apply template_ctx_rec_args_independent_abstract.
Qed.

(** The Template decision agrees with the condition of every PCUIC block
    erasing to the declaration. *)
Theorem template_rec_args_independentb_trans kn md raw :
  trans_minductive_body kn md = Some raw ->
  template_rec_args_independentb kn raw = ind_rec_args_independent kn md.
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bs|] eqn:hbs; cbn; [|discriminate]. intros [= <-].
  unfold template_rec_args_independentb, ind_rec_args_independent; cbn.
  have hlen : #|bs| = #|ind_bodies md|.
  { rw -(map_option_out_length _ _ hbs). now rw length_map. }
  rw hlen. unfold trans_local. rw length_map.
  exact (template_rec_args_bodies_trans _ _ _ _ _ _ hbs).
Qed.
