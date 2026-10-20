(* Distributed under the terms of the MIT license. *)
(** * Export format: terms

    Terms are printed as a table of nodes, one line per node, in the style
    of lean4export:

<<
    tline  ::= t id node NL                  id: the next free id, from 0
    node   ::= rel nat | sort sort | cast ref castkind ref
             | prod aname ref ref | lam aname ref ref | let aname ref ref ref
             | app ref (list ref) | const kername inst | ind ind inst
             | cstr ind nat inst
             | case caseinfo pred ref (list branch)
             | proj proj ref | fix (list def) nat | cofix (list def) nat
    caseinfo ::= ind nat rel                 ci_ind ci_npar ci_relevance
    pred   ::= inst (list ref) (list aname) ref (option (list ref))
                                             puinst pparams pcontext preturn pinvert
    branch ::= (list aname) ref              bcontext bbody
    def    ::= aname ref ref nat             dname dtype dbody rarg
    ref    ::= nat                           the id of an earlier line
>>

    A reference may point to any earlier line, so the format can share
    subterms (a DAG).  The parser is a non-recursive step per line over a
    table from ids to the terms read so far; the verified printer prints
    trees (no sharing), children before parents.

    [tVar], [tEvar] and the primitive literals [tInt], [tFloat],
    [tString], [tArray] have no production ([exportable]).  They have no
    node either: the total printer prints them as a line [t id ?], which
    no production accepts, and [print_term_file_checked] refuses them.
    Conversely, every parsed term is exportable
    ([parse_term_file_exportable]).

    The line machinery ([run], [Runs], [prints]) is generic in the state
    of the line parser, so that [ExportEnv] can interleave term lines with
    declaration lines. *)
From Stdlib Require Import List NArith Lia.
From MetaRocq.Utils Require Import utils bytestring.
From Stdlib Require Import FMapPositive.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Export ExportAtoms.
Import ListNotations.

(** ** Exportable terms *)

Fixpoint exportable (t : term) : bool :=
  match t with
  | tVar _ | tEvar _ _ | tInt _ | tFloat _ | tString _ | tArray _ _ _ _ => false
  | tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ => true
  | tCast a _ b | tProd _ a b | tLambda _ a b => exportable a && exportable b
  | tLetIn _ a b c => exportable a && exportable b && exportable c
  | tApp f args => exportable f && forallb exportable args
  | tCase _ p c brs =>
    forallb exportable p.(pparams) && exportable p.(preturn) &&
    match p.(pinvert) with None => true | Some l => forallb exportable l end &&
    exportable c && forallb (fun b => exportable b.(bbody)) brs
  | tProj _ c => exportable c
  | tFix mfix _ | tCoFix mfix _ =>
    forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) mfix
  end.

(** A nested induction principle for Template terms (the one in the
    safechecker drags in PCUIC). *)
Definition option_Forall {A} (P : A -> Prop) (o : option (list A)) : Prop :=
  match o with None => True | Some l => Forall P l end.

Section TermInd.
  Context (P : term -> Prop).
  Context (hRel : forall n, P (tRel n))
    (hVar : forall i, P (tVar i))
    (hEvar : forall n l, Forall P l -> P (tEvar n l))
    (hSort : forall s, P (tSort s))
    (hCast : forall a k b, P a -> P b -> P (tCast a k b))
    (hProd : forall na a b, P a -> P b -> P (tProd na a b))
    (hLambda : forall na a b, P a -> P b -> P (tLambda na a b))
    (hLetIn : forall na a b c, P a -> P b -> P c -> P (tLetIn na a b c))
    (hApp : forall f args, P f -> Forall P args -> P (tApp f args))
    (hConst : forall kn u, P (tConst kn u))
    (hInd : forall i u, P (tInd i u))
    (hConstruct : forall i k u, P (tConstruct i k u))
    (hCase : forall ci p c brs, Forall P p.(pparams) -> P p.(preturn) ->
       option_Forall P p.(pinvert) -> P c -> Forall (fun b => P b.(bbody)) brs ->
       P (tCase ci p c brs))
    (hProj : forall p c, P c -> P (tProj p c))
    (hFix : forall mfix k, Forall (fun d => P d.(dtype) /\ P d.(dbody)) mfix -> P (tFix mfix k))
    (hCoFix : forall mfix k, Forall (fun d => P d.(dtype) /\ P d.(dbody)) mfix -> P (tCoFix mfix k))
    (hInt : forall i, P (tInt i))
    (hFloat : forall f, P (tFloat f))
    (hString : forall s, P (tString s))
    (hArray : forall u l d ty, Forall P l -> P d -> P ty -> P (tArray u l d ty)).

  Fixpoint term_export_ind (t : term) : P t :=
    let fix list_ind (l : list term) : Forall P l :=
      match l with
      | [] => Forall_nil _
      | x :: l => Forall_cons _ (term_export_ind x) (list_ind l)
      end in
    match t with
    | tRel n => hRel n
    | tVar i => hVar i
    | tEvar n l => hEvar n l (list_ind l)
    | tSort s => hSort s
    | tCast a k b => hCast a k b (term_export_ind a) (term_export_ind b)
    | tProd na a b => hProd na a b (term_export_ind a) (term_export_ind b)
    | tLambda na a b => hLambda na a b (term_export_ind a) (term_export_ind b)
    | tLetIn na a b c => hLetIn na a b c (term_export_ind a) (term_export_ind b) (term_export_ind c)
    | tApp f args => hApp f args (term_export_ind f) (list_ind args)
    | tConst kn u => hConst kn u
    | tInd i u => hInd i u
    | tConstruct i k u => hConstruct i k u
    | tCase ci p c brs =>
      hCase ci p c brs (list_ind p.(pparams)) (term_export_ind p.(preturn))
        (match p.(pinvert) as o return option_Forall P o with
         | None => I
         | Some l => list_ind l
         end)
        (term_export_ind c)
        ((fix brs_ind (brs : list (branch term)) : Forall (fun b => P b.(bbody)) brs :=
            match brs with
            | [] => Forall_nil _
            | b :: brs => Forall_cons _ (term_export_ind b.(bbody)) (brs_ind brs)
            end) brs)
    | tProj p c => hProj p c (term_export_ind c)
    | tFix mfix k =>
      hFix mfix k
        ((fix defs_ind (ds : mfixpoint term) : Forall (fun d => P d.(dtype) /\ P d.(dbody)) ds :=
            match ds with
            | [] => Forall_nil _
            | d :: ds => Forall_cons _ (conj (term_export_ind d.(dtype)) (term_export_ind d.(dbody))) (defs_ind ds)
            end) mfix)
    | tCoFix mfix k =>
      hCoFix mfix k
        ((fix defs_ind (ds : mfixpoint term) : Forall (fun d => P d.(dtype) /\ P d.(dbody)) ds :=
            match ds with
            | [] => Forall_nil _
            | d :: ds => Forall_cons _ (conj (term_export_ind d.(dtype)) (term_export_ind d.(dbody))) (defs_ind ds)
            end) mfix)
    | tInt i => hInt i
    | tFloat f => hFloat f
    | tString s => hString s
    | tArray u l d ty => hArray u l d ty (list_ind l) (term_export_ind d) (term_export_ind ty)
    end.
End TermInd.

(** ** Nodes: one level of a term, children of type [T] *)

Inductive node (T : Type) : Type :=
| nRel (n : nat)
| nSort (s : sort)
| nCast (a : T) (k : cast_kind) (b : T)
| nProd (na : aname) (a b : T)
| nLambda (na : aname) (a b : T)
| nLetIn (na : aname) (a b c : T)
| nApp (f : T) (args : list T)
| nConst (kn : kername) (u : Instance.t)
| nInd (i : inductive) (u : Instance.t)
| nConstruct (i : inductive) (k : nat) (u : Instance.t)
| nCase (ci : case_info) (p : predicate T) (c : T) (brs : list (branch T))
| nProj (p : projection) (c : T)
| nFix (mfix : mfixpoint T) (k : nat)
| nCoFix (mfix : mfixpoint T) (k : nat).

Arguments nRel {T}. Arguments nSort {T}. Arguments nCast {T}. Arguments nProd {T}.
Arguments nLambda {T}. Arguments nLetIn {T}. Arguments nApp {T}. Arguments nConst {T}.
Arguments nInd {T}. Arguments nConstruct {T}. Arguments nCase {T}. Arguments nProj {T}.
Arguments nFix {T}. Arguments nCoFix {T}.

Definition term_of_node (nd : node term) : term :=
  match nd with
  | nRel n => tRel n
  | nSort s => tSort s
  | nCast a k b => tCast a k b
  | nProd na a b => tProd na a b
  | nLambda na a b => tLambda na a b
  | nLetIn na a b c => tLetIn na a b c
  | nApp f args => tApp f args
  | nConst kn u => tConst kn u
  | nInd i u => tInd i u
  | nConstruct i k u => tConstruct i k u
  | nCase ci p c brs => tCase ci p c brs
  | nProj p c => tProj p c
  | nFix mfix k => tFix mfix k
  | nCoFix mfix k => tCoFix mfix k
  end.

(** ** Codecs for nodes, parametric in the codec of children *)

Definition c_case_info : lcodec case_info :=
  c_lview (c_lpair c_inductive (c_lpair c_nat c_relevance))
    (fun ci => (ci_ind ci, (ci_npar ci, ci_relevance ci)))
    (fun p => Some {| ci_ind := fst p; ci_npar := fst (snd p); ci_relevance := snd (snd p) |})
    (fun ci => match ci with mk_case_info _ _ _ => eq_refl end).

Section NodeCodec.
  Context {B A : Type} {R : B -> A -> Prop} (cT : codec R).

  Definition pred_tuple {T} (p : predicate T) :=
    (puinst p, (pparams p, (pcontext p, (preturn p, pinvert p)))).
  Definition pred_of_tuple {T} (x : Instance.t * (list T * (list aname * (T * option (list T))))) :
    predicate T :=
    {| puinst := fst x; pparams := fst (snd x); pcontext := fst (snd (snd x));
       preturn := fst (snd (snd (snd x))); pinvert := snd (snd (snd (snd x))) |}.

  Definition c_predicate :=
    c_iso (c_pair c_instance (c_pair (c_list cT) (c_pair (c_llist c_aname) (c_pair cT (c_option (c_list cT))))))
      pred_tuple pred_tuple pred_of_tuple (fun p => match p with mk_predicate _ _ _ _ _ => eq_refl end).

  Definition pred_rel (b : predicate B) (a : predicate A) : Prop :=
    prod_rel eq (prod_rel (Forall2 R) (prod_rel eq (prod_rel R (option_rel (Forall2 R)))))
      (pred_tuple b) (pred_tuple a).

  Definition c_branch :=
    c_iso (c_pair (c_llist c_aname) cT)
      (fun b => (bcontext b, bbody b)) (fun b => (bcontext b, bbody b))
      (fun x => {| bcontext := fst x; bbody := snd x |})
      (fun b => match b with mk_branch _ _ => eq_refl end).

  Definition branch_rel (b : branch B) (a : branch A) : Prop :=
    prod_rel eq R (bcontext b, bbody b) (bcontext a, bbody a).

  Definition def_tuple {T} (d : def T) := (dname d, (dtype d, (dbody d, rarg d))).

  Definition c_def :=
    c_iso (c_pair c_aname (c_pair cT (c_pair cT c_nat))) def_tuple def_tuple
      (fun x => {| dname := fst x; dtype := fst (snd x); dbody := fst (snd (snd x)); rarg := snd (snd (snd x)) |})
      (fun d => match d with mkdef _ _ _ _ => eq_refl end).

  Definition def_rel (b : def B) (a : def A) : Prop :=
    prod_rel eq (prod_rel R (prod_rel R eq)) (def_tuple b) (def_tuple a).

  (** The fields of each node kind, as one codec each. *)
  Definition f_cast := c_pair cT (c_pair c_cast_kind cT).
  Definition f_bind := c_pair c_aname (c_pair cT cT).
  Definition f_letin := c_pair c_aname (c_pair cT (c_pair cT cT)).
  Definition f_app := c_pair cT (c_list cT).
  Definition f_const := c_pair c_kername c_instance.
  Definition f_ind := c_pair c_inductive c_instance.
  Definition f_construct := c_pair c_inductive (c_pair c_nat c_instance).
  Definition f_case := c_pair c_case_info (c_pair c_predicate (c_pair cT (c_list c_branch))).
  Definition f_proj := c_pair c_projection cT.
  Definition f_fix := c_pair (c_list c_def) c_nat.

  Definition node_rel (b : node B) (a : node A) : Prop :=
    match b, a with
    | nRel n, nRel n' => n = n'
    | nSort s, nSort s' => s = s'
    | nCast t k u, nCast t' k' u' => prod_rel R (prod_rel eq R) (t, (k, u)) (t', (k', u'))
    | nProd na t u, nProd na' t' u' => prod_rel eq (prod_rel R R) (na, (t, u)) (na', (t', u'))
    | nLambda na t u, nLambda na' t' u' => prod_rel eq (prod_rel R R) (na, (t, u)) (na', (t', u'))
    | nLetIn na t u v, nLetIn na' t' u' v' =>
      prod_rel eq (prod_rel R (prod_rel R R)) (na, (t, (u, v))) (na', (t', (u', v')))
    | nApp f args, nApp f' args' => prod_rel R (Forall2 R) (f, args) (f', args')
    | nConst kn u, nConst kn' u' => prod_rel eq eq (kn, u) (kn', u')
    | nInd i u, nInd i' u' => prod_rel eq eq (i, u) (i', u')
    | nConstruct i k u, nConstruct i' k' u' => prod_rel eq (prod_rel eq eq) (i, (k, u)) (i', (k', u'))
    | nCase ci p c brs, nCase ci' p' c' brs' =>
      prod_rel eq (prod_rel pred_rel (prod_rel R (Forall2 branch_rel))) (ci, (p, (c, brs))) (ci', (p', (c', brs')))
    | nProj p c, nProj p' c' => prod_rel eq R (p, c) (p', c')
    | nFix mfix k, nFix mfix' k' => prod_rel (Forall2 def_rel) eq (mfix, k) (mfix', k')
    | nCoFix mfix k, nCoFix mfix' k' => prod_rel (Forall2 def_rel) eq (mfix, k) (mfix', k')
    | _, _ => False
    end.

  Definition enc_node (nd : node B) (rest : list token) : list token :=
    match nd with
    | nRel n => TKw KtRel :: enc c_nat n rest
    | nSort s => TKw KtSort :: enc c_sort s rest
    | nCast t k u => TKw KtCast :: enc f_cast (t, (k, u)) rest
    | nProd na t u => TKw KtProd :: enc f_bind (na, (t, u)) rest
    | nLambda na t u => TKw KtLambda :: enc f_bind (na, (t, u)) rest
    | nLetIn na t u v => TKw KtLetIn :: enc f_letin (na, (t, (u, v))) rest
    | nApp f args => TKw KtApp :: enc f_app (f, args) rest
    | nConst kn u => TKw KtConst :: enc f_const (kn, u) rest
    | nInd i u => TKw KtInd :: enc f_ind (i, u) rest
    | nConstruct i k u => TKw KtConstruct :: enc f_construct (i, (k, u)) rest
    | nCase ci p c brs => TKw KtCase :: enc f_case (ci, (p, (c, brs))) rest
    | nProj p c => TKw KtProj :: enc f_proj (p, c) rest
    | nFix mfix k => TKw KtFix :: enc f_fix (mfix, k) rest
    | nCoFix mfix k => TKw KtCoFix :: enc f_fix (mfix, k) rest
    end.

  Definition dec_with {X Y} (d : list token -> option (X * list token)) (f : X -> Y)
    (toks : list token) : option (Y * list token) :=
    match d toks with
    | Some (x, toks) => Some (f x, toks)
    | None => None
    end.

  Definition dec_node (toks : list token) : option (node A * list token) :=
    match toks with
    | TKw KtRel :: toks => dec_with (dec c_nat) nRel toks
    | TKw KtSort :: toks => dec_with (dec c_sort) nSort toks
    | TKw KtCast :: toks => dec_with (dec f_cast) (fun x => nCast (fst x) (fst (snd x)) (snd (snd x))) toks
    | TKw KtProd :: toks => dec_with (dec f_bind) (fun x => nProd (fst x) (fst (snd x)) (snd (snd x))) toks
    | TKw KtLambda :: toks => dec_with (dec f_bind) (fun x => nLambda (fst x) (fst (snd x)) (snd (snd x))) toks
    | TKw KtLetIn :: toks =>
      dec_with (dec f_letin) (fun x => nLetIn (fst x) (fst (snd x)) (fst (snd (snd x))) (snd (snd (snd x)))) toks
    | TKw KtApp :: toks => dec_with (dec f_app) (fun x => nApp (fst x) (snd x)) toks
    | TKw KtConst :: toks => dec_with (dec f_const) (fun x => nConst (fst x) (snd x)) toks
    | TKw KtInd :: toks => dec_with (dec f_ind) (fun x => nInd (fst x) (snd x)) toks
    | TKw KtConstruct :: toks =>
      dec_with (dec f_construct) (fun x => nConstruct (fst x) (fst (snd x)) (snd (snd x))) toks
    | TKw KtCase :: toks =>
      dec_with (dec f_case) (fun x => nCase (fst x) (fst (snd x)) (fst (snd (snd x))) (snd (snd (snd x)))) toks
    | TKw KtProj :: toks => dec_with (dec f_proj) (fun x => nProj (fst x) (snd x)) toks
    | TKw KtFix :: toks => dec_with (dec f_fix) (fun x => nFix (fst x) (snd x)) toks
    | TKw KtCoFix :: toks => dec_with (dec f_fix) (fun x => nCoFix (fst x) (snd x)) toks
    | _ => None
    end.

  Lemma enc_node_app nd l rest : enc_node nd (l ++ rest) = enc_node nd l ++ rest.
  Proof. destruct nd; cbn [enc_node]; enc_app_tac. Qed.

  Lemma dec_with_enc {X Y} {RX : X -> Y -> Prop} (c : codec RX) {Z} (f : Y -> Z) x y rest :
    RX x y -> dec_with (dec c) f (enc c x rest) = Some (f y, rest).
  Proof. intros h. unfold dec_with. now rewrite (enc_dec c _ _ _ h). Qed.

  Lemma enc_dec_node b a rest : node_rel b a -> dec_node (enc_node b rest) = Some (a, rest).
  Proof.
    destruct b, a; cbn [node_rel]; try contradiction; intros h; cbn [enc_node dec_node];
      try (subst; reflexivity);
      match goal with
      | |- dec_with (dec ?c) ?f (enc ?c ?x _) = _ => rewrite (dec_with_enc c f x _ _ h); reflexivity
      end.
  Qed.

  Definition c_node : codec node_rel := mk_codec enc_node dec_node enc_node_app enc_dec_node.
End NodeCodec.

(** ** Parsed nodes: their children satisfy every invariant of the child parser *)

Section NodeInv.
  Context {B A : Type} {R : B -> A -> Prop} (cT : codec R) (P : A -> Prop) (hT : dec_inv P (dec cT)).

  Definition node_inv (nd : node A) : Prop :=
    match nd with
    | nRel _ | nSort _ | nConst _ _ | nInd _ _ | nConstruct _ _ _ => True
    | nCast a _ b | nProd _ a b | nLambda _ a b => P a /\ P b
    | nLetIn _ a b c => P a /\ P b /\ P c
    | nApp f args => P f /\ Forall P args
    | nCase _ p c brs =>
      (Forall P (pparams p) /\ P (preturn p) /\ option_Forall P (pinvert p)) /\
      P c /\ Forall (fun b => P (bbody b)) brs
    | nProj _ c => P c
    | nFix mfix _ | nCoFix mfix _ => Forall (fun d => P (dtype d) /\ P (dbody d)) mfix
    end.

  Lemma dec_inv_predicate :
    dec_inv (fun p => Forall P (pparams p) /\ P (preturn p) /\ option_Forall P (pinvert p))
      (dec (c_predicate cT)).
  Proof.
    eapply dec_inv_impl; [dec_inv_auto|]. intros p hp. dec_inv_clean.
    repeat split; assumption.
  Qed.

  Lemma dec_inv_branch : dec_inv (fun b => P (bbody b)) (dec (c_branch cT)).
  Proof. eapply dec_inv_impl; [dec_inv_auto|]. intros b hb. dec_inv_clean. assumption. Qed.

  Lemma dec_inv_def : dec_inv (fun d => P (dtype d) /\ P (dbody d)) (dec (c_def cT)).
  Proof.
    eapply dec_inv_impl; [dec_inv_auto|]. intros d hd. dec_inv_clean. split; assumption.
  Qed.

  Lemma dec_inv_node : dec_inv node_inv (dec (c_node cT)).
  Proof.
    pose proof dec_inv_predicate. pose proof dec_inv_branch. pose proof dec_inv_def.
    intros toks nd toks' e. cbn [dec c_node dec_node] in e.
    destruct toks as [|[| |k|] toks]; try discriminate. destruct k; try discriminate;
      cbn [dec_node] in e; unfold dec_with in e;
      lazymatch type of e with context [dec ?c toks] => destruct (dec c toks) as [[x t]|] eqn:ex end;
      try discriminate;
      injection e as <- <-; (refine (dec_inv_use _ _ _ _ _ _ _ ex _); [dec_inv_auto|]);
      intros hx; dec_inv_clean; cbn [node_inv]; repeat split; assumption.
  Qed.
End NodeInv.

Lemma forallb_Forall {X} (f : X -> bool) l : Forall (fun x => f x = true) l -> forallb f l = true.
Proof. induction 1; cbn; [reflexivity|]. now apply andb_true_intro. Qed.

Lemma node_inv_exportable nd :
  node_inv (fun t => exportable t = true) nd -> exportable (term_of_node nd) = true.
Proof.
  destruct nd; cbn [node_inv term_of_node exportable]; intros h;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat (apply andb_true_intro; split);
    try reflexivity; try assumption; try (now apply forallb_Forall);
    try (lazymatch goal with |- context [pinvert ?p] =>
           destruct (pinvert p); [now apply forallb_Forall|reflexivity] end);
    apply forallb_Forall; eapply Forall_impl; try eassumption; intros d []; now apply andb_true_intro.
Qed.

Arguments pred_rel {B A} R b a.
Arguments branch_rel {B A} R b a.
Arguments def_rel {B A} R b a.
Arguments node_rel {B A} R b a.

(** ** The table of the parser *)

Record table := mk_table { tb_next : N; tb_map : PositiveMap.t term }.

Definition empty_table : table := mk_table 0 (PositiveMap.empty term).

Definition lookup (tb : table) (n : N) : option term := PositiveMap.find (N.succ_pos n) (tb_map tb).

Definition insert (tb : table) (t : term) : table :=
  mk_table (N.succ (tb_next tb)) (PositiveMap.add (N.succ_pos (tb_next tb)) t (tb_map tb)).

(** Only ids below [tb_next] are bound. *)
Definition table_wf (tb : table) : Prop := forall n, (tb_next tb <= n)%N -> lookup tb n = None.

Definition table_ext (tb tb' : table) : Prop := forall n t, lookup tb n = Some t -> lookup tb' n = Some t.

Lemma table_ext_refl tb : table_ext tb tb.
Proof. now intros n t. Qed.

Lemma table_ext_trans tb1 tb2 tb3 : table_ext tb1 tb2 -> table_ext tb2 tb3 -> table_ext tb1 tb3.
Proof. intros h1 h2 n t e. now apply h2, h1. Qed.

Lemma succ_pos_inj n m : N.succ_pos n = N.succ_pos m -> n = m.
Proof.
  intros e. apply N.succ_inj. rewrite <- !N.succ_pos_spec, e. reflexivity.
Qed.

Lemma lookup_insert tb t n :
  lookup (insert tb t) n = if N.eqb n (tb_next tb) then Some t else lookup tb n.
Proof.
  unfold lookup, insert; cbn. destruct (N.eqb_spec n (tb_next tb)) as [->|ne].
  - apply PositiveMap.gss.
  - apply PositiveMap.gso. intros e. now apply ne, succ_pos_inj.
Qed.

Lemma empty_table_wf : table_wf empty_table.
Proof. intros n _. apply PositiveMap.gempty. Qed.

Lemma insert_wf tb t : table_wf tb -> table_wf (insert tb t).
Proof.
  intros wf n hn. cbn in hn. rewrite lookup_insert.
  destruct (N.eqb_spec n (tb_next tb)); [lia|]. apply wf. lia.
Qed.

Lemma insert_ext tb t : table_wf tb -> table_ext tb (insert tb t).
Proof.
  intros wf n u e. rewrite lookup_insert. destruct (N.eqb_spec n (tb_next tb)) as [->|]; [|exact e].
  rewrite wf in e; [discriminate|lia].
Qed.

Definition lookup_rel (tb : table) (n : N) (t : term) : Prop := lookup tb n = Some t.

Definition dec_ref (tb : table) (toks : list token) : option (term * list token) :=
  match toks with
  | TNum n :: toks =>
    match lookup tb n with
    | Some t => Some (t, toks)
    | None => None
    end
  | _ => None
  end.

Lemma enc_dec_ref tb n t rest : lookup_rel tb n t -> dec_ref tb (TNum n :: rest) = Some (t, rest).
Proof. unfold lookup_rel. intros e. cbn. now rewrite e. Qed.

Definition c_ref (tb : table) : codec (lookup_rel tb) :=
  mk_codec (fun n rest => TNum n :: rest) (dec_ref tb) (fun n l rest => eq_refl) (enc_dec_ref tb).

(** One term line, after its keyword [t]. *)
Definition parse_term_line (tb : table) (toks : list token) : option (table * list token) :=
  match toks with
  | TNum id :: toks =>
    if N.eqb id (tb_next tb) then
      match dec (c_node (c_ref tb)) toks with
      | Some (nd, TNl :: toks) => Some (insert tb (term_of_node nd), toks)
      | _ => None
      end
    else None
  | _ => None
  end.

(** ** The printer

    The printer state is the next free id and the output so far, in
    reverse, so that appending a line is cheap and the whole file is
    produced tail-recursively. *)

Record wstate := mk_wstate { w_next : N; w_out : list token }.

Definition empty_wstate : wstate := mk_wstate 0 [].

(** The printer prints references as numbers, independently of any table. *)
Definition enc_node_line (nd : node N) (rest : list token) : list token := enc (c_node c_num) nd rest.

Lemma enc_node_line_ref tb nd rest : enc (c_node (c_ref tb)) nd rest = enc_node_line nd rest.
Proof. reflexivity. Qed.

Definition node_line (id : N) (nd : node N) : list token :=
  TKw KTerm :: TNum id :: enc_node_line nd [TNl].

Definition emit_tokens (L : list token) (ws : wstate) : wstate * N :=
  (mk_wstate (N.succ (w_next ws)) (List.rev_append L (w_out ws)), w_next ws).

Definition emit (nd : node N) (ws : wstate) : wstate * N := emit_tokens (node_line (w_next ws) nd) ws.

(** The line of a term outside the format: no production accepts it. *)
Definition emit_unsupported (ws : wstate) : wstate * N :=
  emit_tokens [TKw KTerm; TNum (w_next ws); TKw KtUnsupported; TNl] ws.

(** Writer combinators. *)
Definition pairW {X Y} (f : wstate -> wstate * X) (g : wstate -> wstate * Y) (ws : wstate) :
  wstate * (X * Y) :=
  let '(ws, x) := f ws in let '(ws, y) := g ws in (ws, (x, y)).

Definition mapW {X Y} (h : X -> Y) (f : wstate -> wstate * X) (ws : wstate) : wstate * Y :=
  let '(ws, x) := f ws in (ws, h x).

Definition retW {X} (x : X) (ws : wstate) : wstate * X := (ws, x).

Fixpoint listW {X Y} (f : X -> wstate -> wstate * Y) (l : list X) (ws : wstate) : wstate * list Y :=
  match l with
  | [] => (ws, [])
  | x :: l => let '(ws, y) := f x ws in let '(ws, ys) := listW f l ws in (ws, y :: ys)
  end.

Definition optW {X Y} (f : X -> wstate -> wstate * Y) (o : option X) (ws : wstate) : wstate * option Y :=
  match o with
  | None => (ws, None)
  | Some x => let '(ws, y) := f x ws in (ws, Some y)
  end.

Definition emitW (f : wstate -> wstate * node N) (ws : wstate) : wstate * N :=
  let '(ws, nd) := f ws in emit nd ws.

Definition predW {X} (f : X -> wstate -> wstate * N) (p : predicate X) : wstate -> wstate * predicate N :=
  mapW (fun x => {| puinst := puinst p; pparams := fst x; pcontext := pcontext p;
                    preturn := fst (snd x); pinvert := snd (snd x) |})
    (pairW (listW f (pparams p)) (pairW (f (preturn p)) (optW (listW f) (pinvert p)))).

Definition branchW {X} (f : X -> wstate -> wstate * N) (b : branch X) : wstate -> wstate * branch N :=
  mapW (fun i => {| bcontext := bcontext b; bbody := i |}) (f (bbody b)).

Definition defW {X} (f : X -> wstate -> wstate * N) (d : def X) : wstate -> wstate * def N :=
  mapW (fun x => {| dname := dname d; dtype := fst x; dbody := snd x; rarg := rarg d |})
    (pairW (f (dtype d)) (f (dbody d))).

(** Post-order: the children's lines, then the node's line; returns the
    id of the root. *)
Fixpoint print_term (t : term) (ws : wstate) {struct t} : wstate * N :=
  match t with
  | tRel n => emitW (retW (nRel n)) ws
  | tSort s => emitW (retW (nSort s)) ws
  | tCast a k b => emitW (mapW (fun x => nCast (fst x) k (snd x)) (pairW (print_term a) (print_term b))) ws
  | tProd na a b => emitW (mapW (fun x => nProd na (fst x) (snd x)) (pairW (print_term a) (print_term b))) ws
  | tLambda na a b => emitW (mapW (fun x => nLambda na (fst x) (snd x)) (pairW (print_term a) (print_term b))) ws
  | tLetIn na a b c =>
    emitW (mapW (fun x => nLetIn na (fst x) (fst (snd x)) (snd (snd x)))
             (pairW (print_term a) (pairW (print_term b) (print_term c)))) ws
  | tApp f args => emitW (mapW (fun x => nApp (fst x) (snd x)) (pairW (print_term f) (listW print_term args))) ws
  | tConst kn u => emitW (retW (nConst kn u)) ws
  | tInd i u => emitW (retW (nInd i u)) ws
  | tConstruct i k u => emitW (retW (nConstruct i k u)) ws
  | tCase ci p c brs =>
    emitW (mapW (fun x => nCase ci (fst x) (fst (snd x)) (snd (snd x)))
             (pairW (predW print_term p) (pairW (print_term c) (listW (branchW print_term) brs)))) ws
  | tProj p c => emitW (mapW (nProj p) (print_term c)) ws
  | tFix mfix k => emitW (mapW (fun ds => nFix ds k) (listW (defW print_term) mfix)) ws
  | tCoFix mfix k => emitW (mapW (fun ds => nCoFix ds k) (listW (defW print_term) mfix)) ws
  | tVar _ | tEvar _ _ | tInt _ | tFloat _ | tString _ | tArray _ _ _ _ => emit_unsupported ws
  end.

Lemma emitW_next f ws : w_next (fst (emitW f ws)) = N.succ (snd (emitW f ws)).
Proof. unfold emitW. destruct (f ws). reflexivity. Qed.

Lemma print_term_next t ws : w_next (fst (print_term t ws)) = N.succ (snd (print_term t ws)).
Proof. destruct t; cbn [print_term]; first [apply emitW_next|reflexivity]. Qed.

(** ** Running line parsers *)

Section Lines.
  Context {S : Type} (step : S -> list token -> option (S * list token)).

  (** Every line consumes at least one token, so the input itself is
      enough fuel: [run] peels one token of [ticks] per line. *)
  Fixpoint run (ticks : list token) (st : S) (toks : list token) : option S :=
    match toks with
    | [] => Some st
    | _ :: _ =>
      match ticks with
      | [] => None
      | _ :: ticks =>
        match step st toks with
        | Some (st, toks) => run ticks st toks
        | None => None
        end
      end
    end.

  (** [Runs st L st']: the lines [L] take the parser from [st] to [st'],
      using at most [length L] steps. *)
  Definition Runs (st : S) (L : list token) (st' : S) : Prop :=
    exists n, n <= length L /\
      forall ticks rest, n <= length ticks -> run ticks st (L ++ rest) = run (skipn n ticks) st' rest.

  Lemma Runs_nil st : Runs st [] st.
  Proof. exists 0. split; [cbn; lia|]. reflexivity. Qed.

  Lemma Runs_app st1 L1 st2 L2 st3 : Runs st1 L1 st2 -> Runs st2 L2 st3 -> Runs st1 (L1 ++ L2) st3.
  Proof.
    intros (n1 & hn1 & h1) (n2 & hn2 & h2). exists (n1 + n2). split; [rewrite length_app; lia|].
    intros ticks rest hn. rewrite <- List.app_assoc, h1 by lia.
    rewrite h2 by (rewrite length_skipn; lia). now rewrite skipn_skipn, Nat.add_comm.
  Qed.

  Lemma Runs_step st L st' :
    L <> [] -> (forall rest, step st (L ++ rest) = Some (st', rest)) -> Runs st L st'.
  Proof.
    intros hL h. exists 1. split; [destruct L; [contradiction|cbn; lia]|].
    intros ticks rest hn. specialize (h rest). destruct L as [|x L]; [contradiction|].
    destruct ticks as [|t ticks]; [cbn in hn; lia|].
    cbn [run skipn]. cbn [List.app] in h |- *. now rewrite h.
  Qed.

  Lemma Runs_run st L st' : Runs st L st' -> run L st L = Some st'.
  Proof.
    intros (n & hn & h). specialize (h L [] hn).
    rewrite List.app_nil_r in h. rewrite h. destruct (skipn n L); reflexivity.
  Qed.

  (** Invariants of the line parser are invariants of [run]. *)
  Lemma run_inv (I : S -> Prop) :
    (forall st toks st' toks', I st -> step st toks = Some (st', toks') -> I st') ->
    forall ticks st toks st', I st -> run ticks st toks = Some st' -> I st'.
  Proof.
    intros hstep ticks. induction ticks as [|t ticks ih]; intros st toks st' hst e;
      destruct toks as [|x toks]; cbn in e; try discriminate; try (now injection e as <-).
    destruct (step st (x :: toks)) as [[st1 toks1]|] eqn:es; [|discriminate].
    eapply ih; [|exact e]. eapply hstep; eassumption.
  Qed.
End Lines.

Lemma rev_append_app {X} (l1 l2 acc : list X) :
  List.rev_append (l1 ++ l2) acc = List.rev_append l2 (List.rev_append l1 acc).
Proof. rewrite !List.rev_append_rev, List.rev_app_distr, List.app_assoc. reflexivity. Qed.

(** ** The printer specification

    [prints R f a]: from any parser state that agrees with the printer
    state on the next id, the printer [f] emits lines [L] (and nothing
    else), running the parser over [L] only extends its table, and the
    printer's result [b] is related to [a] by [R] in every extension of
    the final table. *)
(** The state of a line parser: it contains a term table, and term lines
    only update that table. *)
Class LineState (S : Type) := {
  ls_table : S -> table;
  ls_update : S -> table -> S;
  ls_step : S -> list token -> option (S * list token);
  ls_table_update : forall st tb, ls_table (ls_update st tb) = tb;
  ls_update_update : forall st tb tb', ls_update (ls_update st tb) tb' = ls_update st tb';
  ls_update_table : forall st, ls_update st (ls_table st) = st;
  ls_step_term : forall st toks, ls_step st (TKw KTerm :: toks) =
    match parse_term_line (ls_table st) toks with
    | Some (tb, toks) => Some (ls_update st tb, toks)
    | None => None
    end }.

Section Prints.
  Context {S : Type} {LS : LineState S}.
  Local Abbreviation tbl := ls_table.
  Local Abbreviation upd := ls_update.
  Local Abbreviation step := ls_step.
  Local Abbreviation tbl_upd := ls_table_update.
  Local Abbreviation upd_upd := ls_update_update.
  Local Abbreviation upd_tbl := ls_update_table.
  Local Abbreviation step_term := ls_step_term.

  Definition prints {B A} (R : table -> B -> A -> Prop) (f : wstate -> wstate * B) (a : A) : Prop :=
    forall ws st, tb_next (tbl st) = w_next ws -> table_wf (tbl st) ->
    exists L ws' b tb',
      f ws = (ws', b) /\ w_out ws' = List.rev_append L (w_out ws) /\
      Runs step st L (upd st tb') /\ tb_next tb' = w_next ws' /\ table_wf tb' /\
      table_ext (tbl st) tb' /\ (forall tb'', table_ext tb' tb'' -> R tb'' b a).

  Ltac split7 := split; [|split; [|split; [|split; [|split; [|split]]]]].

  Lemma prints_ret {B A} (R : table -> B -> A -> Prop) b a :
    (forall tb, R tb b a) -> prints R (retW b) a.
  Proof.
    intros h ws st hn hwf. exists [], ws, b, (tbl st). split7; try reflexivity; auto.
    - rewrite upd_tbl. apply Runs_nil.
    - apply table_ext_refl.
  Qed.

  Lemma prints_pair {B1 A1 B2 A2} (R1 : table -> B1 -> A1 -> Prop) (R2 : table -> B2 -> A2 -> Prop)
    f1 f2 a1 a2 :
    prints R1 f1 a1 -> prints R2 f2 a2 ->
    prints (fun tb => prod_rel (R1 tb) (R2 tb)) (pairW f1 f2) (a1, a2).
  Proof.
    intros h1 h2 ws st hn hwf.
    destruct (h1 ws st hn hwf) as (L1 & ws1 & b1 & tb1 & e1 & o1 & r1 & n1 & wf1 & x1 & h1').
    destruct (h2 ws1 (upd st tb1)) as (L2 & ws2 & b2 & tb2 & e2 & o2 & r2 & n2 & wf2 & x2 & h2');
      [now rewrite tbl_upd|now rewrite tbl_upd|].
    rewrite tbl_upd, upd_upd in *.
    exists (L1 ++ L2), ws2, (b1, b2), tb2. unfold pairW. rewrite e1, e2. split7; auto.
    - now rewrite o2, o1, rev_append_app.
    - now apply Runs_app with (upd st tb1).
    - now apply table_ext_trans with tb1.
    - intros tb'' hext. split; cbn [fst snd]; [|now apply h2'].
      apply h1'. now apply table_ext_trans with tb2.
  Qed.

  Lemma prints_map {B A B' A'} (R : table -> B -> A -> Prop) (R' : table -> B' -> A' -> Prop)
    f (h : B -> B') a a' :
    prints R f a -> (forall tb b, R tb b a -> R' tb (h b) a') -> prints R' (mapW h f) a'.
  Proof.
    intros hf hr ws st hn hwf.
    destruct (hf ws st hn hwf) as (L & ws' & b & tb' & e & o & r & n & wf & x & hb).
    exists L, ws', (h b), tb'. unfold mapW. rewrite e. split7; auto.
  Qed.

  Lemma prints_list {X B} (R : table -> B -> X -> Prop) (f : X -> wstate -> wstate * B) l :
    Forall (fun x => prints R (f x) x) l -> prints (fun tb => Forall2 (R tb)) (listW f l) l.
  Proof.
    induction 1 as [|x l hx hl ih].
    - apply prints_ret. constructor.
    - intros ws st hn hwf.
      destruct (prints_pair R (fun tb => Forall2 (R tb)) (f x) (listW f l) x l hx ih ws st hn hwf)
        as (L & ws' & b & tb' & e & o & r & n & wf & ext & hb).
      exists L, ws', (fst b :: snd b), tb'. unfold pairW in e. cbn [listW].
      destruct (f x ws) as [ws1 y]. destruct (listW f l ws1) as [ws2 ys].
      injection e as <- <-. split7; auto.
      intros tb'' hext. destruct (hb tb'' hext) as [hy hys]. now constructor.
  Qed.

  Lemma prints_option {X B} (R : table -> B -> X -> Prop) (f : X -> wstate -> wstate * B) o :
    match o with None => True | Some x => prints R (f x) x end ->
    prints (fun tb => option_rel (R tb)) (optW f o) o.
  Proof.
    destruct o as [x|]; intros h.
    - apply (prints_map R _ (f x) Some x (Some x) h). now intros.
    - apply prints_ret. now intros.
  Qed.

  Lemma prints_emit (f : wstate -> wstate * node N) (nd : node term) :
    prints (fun tb => node_rel (lookup_rel tb)) f nd ->
    prints lookup_rel (emitW f) (term_of_node nd).
  Proof.
    intros hf ws st hn hwf.
    destruct (hf ws st hn hwf) as (L & ws1 & nb & tb1 & e & o & r & n & wf & x & hb).
    set (tb2 := insert tb1 (term_of_node nd)).
    exists (L ++ node_line (w_next ws1) nb), (fst (emit nb ws1)), (w_next ws1), tb2.
    unfold emitW. rewrite e. split7.
    - reflexivity.
    - cbn. now rewrite o, rev_append_app.
    - apply Runs_app with (upd st tb1); [exact r|].
      rewrite <- (upd_upd st tb1 tb2). apply Runs_step; [discriminate|].
      intros rest. unfold node_line. cbn [List.app]. rewrite step_term, tbl_upd.
      cbn [parse_term_line]. rewrite <- n, N.eqb_refl.
      rewrite <- (enc_node_line_ref tb1), <- enc_app. cbn [List.app].
      rewrite (enc_dec (c_node (c_ref tb1)) nb nd (TNl :: rest)); [reflexivity|].
      apply hb, table_ext_refl.
    - cbn. now rewrite n.
    - now apply insert_wf.
    - apply table_ext_trans with tb1; [exact x|]. now apply insert_ext.
    - intros tb'' hext. apply hext. unfold tb2. rewrite lookup_insert, n, N.eqb_refl. reflexivity.
  Qed.

  (** Predicates, branches and fixpoint bodies. *)
  Section Pieces.
    Context (f : term -> wstate -> wstate * N).
    Abbreviation printsT t := (prints lookup_rel (f t) t).

    Lemma prints_pred (p : predicate term) :
      Forall (fun t => printsT t) (pparams p) -> printsT (preturn p) ->
      match pinvert p with None => True | Some l => Forall (fun t => printsT t) l end ->
      prints (fun tb => pred_rel (lookup_rel tb)) (predW f p) p.
    Proof.
      intros hpars hret hinv. unfold predW.
      eapply (prints_map _ _ _ _ (pparams p, (preturn p, pinvert p))).
      - apply prints_pair; [now apply prints_list|].
        apply prints_pair; [exact hret|].
        apply prints_option. destruct (pinvert p); [now apply prints_list|exact I].
      - intros tb [pars [ret inv]] [h1 [h2 h3]]. cbn [fst snd] in *.
        destruct p; cbn. repeat split; assumption.
    Qed.

    Lemma prints_branch (b : branch term) :
      printsT (bbody b) -> prints (fun tb => branch_rel (lookup_rel tb)) (branchW f b) b.
    Proof.
      intros h. unfold branchW. eapply (prints_map _ _ _ _ (bbody b)); [exact h|].
      intros tb i hi. destruct b; cbn. split; [reflexivity|exact hi].
    Qed.

    Lemma prints_def (d : def term) :
      printsT (dtype d) -> printsT (dbody d) -> prints (fun tb => def_rel (lookup_rel tb)) (defW f d) d.
    Proof.
      intros h1 h2. unfold defW. eapply (prints_map _ _ _ _ (dtype d, dbody d)); [apply prints_pair; [exact h1|exact h2]|].
      intros tb [i j] [hi hj]. destruct d; cbn in *. repeat split; assumption.
    Qed.
  End Pieces.

  Lemma Forall_exportable {X} (g : X -> bool) (P : X -> Prop) l :
    Forall (fun t => g t = true -> P t) l -> forallb g l = true -> Forall P l.
  Proof.
    induction 1 as [|x l hx hl ih]; cbn; [constructor|].
    intros h. apply andb_prop in h as [h1 h2]. constructor; auto.
  Qed.

  Lemma Forall_exportable_map {X} (g : X -> bool) (P Q : X -> Prop) l :
    Forall P l -> forallb g l = true ->
    (forall x, g x = true -> P x -> Q x) -> Forall Q l.
  Proof.
    induction 1 as [|x l hx hl ih]; cbn; [constructor|].
    intros h hq. apply andb_prop in h as [h1 h2]. constructor; auto.
  Qed.

  Lemma prints_emit' g f (nd : node term) t :
    (forall ws, g ws = emitW f ws) -> t = term_of_node nd ->
    prints (fun tb => node_rel (lookup_rel tb)) f nd -> prints lookup_rel g t.
  Proof.
    intros hg -> hf ws st hn hwf. rewrite hg. now apply prints_emit.
  Qed.

  Ltac emit_node nd :=
    eapply (prints_emit' _ _ nd); [intros ?ws; cbn [print_term]; reflexivity|reflexivity|].

  (** ** The table invariant of the term printer *)
  Theorem print_term_prints t : exportable t = true -> prints lookup_rel (print_term t) t.
  Proof.
    induction t using term_export_ind; cbn [exportable]; intros hex; try discriminate;
      repeat match goal with h : _ && _ = true |- _ => apply andb_prop in h as [? ?] end.
    - emit_node (@nRel term n). apply prints_ret. reflexivity.
    - emit_node (@nSort term s). apply prints_ret. reflexivity.
    - emit_node (nCast t1 k t2). eapply (prints_map _ _ _ _ (t1, t2)); [apply prints_pair; eauto|].
      intros tb [i j] [hi hj]. cbn in *. repeat split; assumption.
    - emit_node (nProd na t1 t2). eapply (prints_map _ _ _ _ (t1, t2)); [apply prints_pair; eauto|].
      intros tb [i j] [hi hj]. cbn in *. repeat split; assumption.
    - emit_node (nLambda na t1 t2). eapply (prints_map _ _ _ _ (t1, t2)); [apply prints_pair; eauto|].
      intros tb [i j] [hi hj]. cbn in *. repeat split; assumption.
    - emit_node (nLetIn na t1 t2 t3).
      eapply (prints_map _ _ _ _ (t1, (t2, t3))); [apply prints_pair; [|apply prints_pair]; eauto|].
      intros tb [i [j k]] [hi [hj hk]]. cbn in *. repeat split; assumption.
    - emit_node (nApp t args).
      eapply (prints_map _ _ _ _ (t, args)); [apply prints_pair; [eauto|apply prints_list; eapply Forall_exportable; eauto]|].
      intros tb [i js] [hi hjs]. cbn in *. repeat split; assumption.
    - emit_node (@nConst term kn u). apply prints_ret. intros; split; reflexivity.
    - emit_node (@nInd term i u). apply prints_ret. intros; split; reflexivity.
    - emit_node (@nConstruct term i k u). apply prints_ret. intros; repeat split; reflexivity.
    - emit_node (nCase ci p t brs).
      eapply (prints_map _ _ _ _ (p, (t, brs))); [apply prints_pair; [|apply prints_pair]|].
      + apply prints_pred; eauto.
        * eapply Forall_exportable; eauto.
        * destruct (pinvert p); [|exact I]. eapply Forall_exportable; eauto.
      + eauto.
      + apply (prints_list (fun tb => branch_rel (lookup_rel tb))).
        eapply (Forall_exportable_map (fun b => exportable (bbody b))
                  (fun b => exportable (bbody b) = true -> prints lookup_rel (print_term (bbody b)) (bbody b)));
          [eassumption|eassumption|].
        intros b hbex hb. apply prints_branch; auto.
      + intros tb [p' [i brs']] [hp [hi hbrs]]. split; [reflexivity|split; [exact hp|split; [exact hi|exact hbrs]]].
    - emit_node (nProj p t). eapply (prints_map _ _ _ _ t); [eauto|].
      intros tb i hi. split; [reflexivity|exact hi].
    - emit_node (nFix mfix k). eapply (prints_map _ _ _ _ mfix).
      + apply (prints_list (fun tb => def_rel (lookup_rel tb))).
        eapply (Forall_exportable_map (fun d => exportable (dtype d) && exportable (dbody d))
                  (fun d => (exportable (dtype d) = true -> prints lookup_rel (print_term (dtype d)) (dtype d)) /\
                            (exportable (dbody d) = true -> prints lookup_rel (print_term (dbody d)) (dbody d))));
          [eassumption|eassumption|].
        intros d hdex [h1 h2]. apply andb_prop in hdex as [hd1 hd2]. apply prints_def; auto.
      + intros tb ds hds. split; [exact hds|reflexivity].
    - emit_node (nCoFix mfix k). eapply (prints_map _ _ _ _ mfix).
      + apply (prints_list (fun tb => def_rel (lookup_rel tb))).
        eapply (Forall_exportable_map (fun d => exportable (dtype d) && exportable (dbody d))
                  (fun d => (exportable (dtype d) = true -> prints lookup_rel (print_term (dtype d)) (dtype d)) /\
                            (exportable (dbody d) = true -> prints lookup_rel (print_term (dbody d)) (dbody d))));
          [eassumption|eassumption|].
        intros d hdex [h1 h2]. apply andb_prop in hdex as [hd1 hd2]. apply prints_def; auto.
      + intros tb ds hds. split; [exact hds|reflexivity].
  Qed.
End Prints.

(** ** Term files: term lines only, the root is the last line *)

Definition term_step (tb : table) (toks : list token) : option (table * list token) :=
  match toks with
  | TKw KTerm :: toks =>
    match parse_term_line tb toks with
    | Some (tb, toks) => Some (tb, toks)
    | None => None
    end
  | _ => None
  end.

#[local] Instance table_line_state : LineState table :=
  {| ls_table tb := tb; ls_update _ tb := tb; ls_step := term_step;
     ls_table_update _ _ := eq_refl; ls_update_update _ _ _ := eq_refl;
     ls_update_table _ := eq_refl; ls_step_term _ _ := eq_refl |}.

Definition print_term_tokens (t : term) : list token :=
  List.rev' (w_out (fst (print_term t empty_wstate))).

Definition parse_term_tokens (toks : list token) : option term :=
  match run term_step toks empty_table toks with
  | Some tb =>
    match tb_next tb with
    | N0 => None
    | Npos p => lookup tb (Pos.pred_N p)
    end
  | None => None
  end.

Definition print_term_file (t : term) : string := serialize (print_term_tokens t).

Definition parse_term_file (s : string) : option term :=
  match lex s with
  | Some toks => parse_term_tokens toks
  | None => None
  end.

Theorem parse_print_term_tokens t :
  exportable t = true -> parse_term_tokens (print_term_tokens t) = Some t.
Proof.
  intros hex.
  destruct (print_term_prints (LS := table_line_state) t hex empty_wstate empty_table eq_refl empty_table_wf)
    as (L & ws' & b & tb' & e & o & r & n & wf & x & hb).
  cbn [ls_table ls_update ls_step table_line_state] in *.
  unfold print_term_tokens, parse_term_tokens. rewrite e. cbn [fst].
  rewrite o. cbn [w_out empty_wstate]. unfold List.rev'.
  rewrite List.rev_append_rev, List.app_nil_r, <- List.rev_alt, List.rev_involutive.
  rewrite (Runs_run _ _ _ _ r).
  pose proof (print_term_next t empty_wstate) as hnext. rewrite e in hnext. cbn [fst snd] in hnext.
  rewrite n, hnext. destruct b as [|pb]; cbn [N.succ]; [|rewrite Pos.pred_N_succ]; apply hb, table_ext_refl.
Qed.

(** T1: the term round trip, through bytes. *)
Theorem parse_print_term_file t :
  exportable t = true -> parse_term_file (print_term_file t) = Some t.
Proof.
  intros hex. unfold parse_term_file, print_term_file. rewrite lex_serialize.
  now apply parse_print_term_tokens.
Qed.

(** Printing refuses terms outside the format. *)
Definition print_term_file_checked (t : term) : option string :=
  if exportable t then Some (print_term_file t) else None.

Theorem parse_print_term_file_checked t s :
  print_term_file_checked t = Some s -> parse_term_file s = Some t.
Proof.
  unfold print_term_file_checked. destruct (exportable t) eqn:hex; [|discriminate].
  intros [= <-]. now apply parse_print_term_file.
Qed.

(** ** The converse: every parsed term is exportable *)

Definition table_exportable (tb : table) : Prop :=
  forall n t, lookup tb n = Some t -> exportable t = true.

Lemma empty_table_exportable : table_exportable empty_table.
Proof. intros n t e. unfold lookup in e. now rewrite PositiveMap.gempty in e. Qed.

Lemma insert_exportable tb t : table_exportable tb -> exportable t = true -> table_exportable (insert tb t).
Proof.
  intros htb ht n u e. rewrite lookup_insert in e.
  destruct (N.eqb n (tb_next tb)); [now injection e as <-|now apply (htb n)].
Qed.

Lemma dec_inv_ref tb : table_exportable tb -> dec_inv (fun t => exportable t = true) (dec (c_ref tb)).
Proof.
  intros htb toks t toks' e. cbn [dec c_ref dec_ref] in e.
  destruct toks as [|[n| | |] toks]; try discriminate. cbn [dec_ref] in e.
  destruct (lookup tb n) eqn:hl; [|discriminate]. injection e as <- <-. now apply (htb n).
Qed.

Lemma parse_term_line_exportable tb toks tb' toks' :
  table_exportable tb -> parse_term_line tb toks = Some (tb', toks') -> table_exportable tb'.
Proof.
  intros htb e. unfold parse_term_line in e.
  destruct toks as [|[id| | |] toks]; try discriminate.
  destruct (N.eqb id (tb_next tb)); [|discriminate].
  destruct (dec (c_node (c_ref tb)) toks) as [[nd [|[] toks1]]|] eqn:ed; try discriminate.
  injection e as <- <-. apply insert_exportable; [exact htb|].
  apply node_inv_exportable. eapply (dec_inv_node (c_ref tb)); [|exact ed]. now apply dec_inv_ref.
Qed.

Theorem parse_term_file_exportable s t : parse_term_file s = Some t -> exportable t = true.
Proof.
  unfold parse_term_file, parse_term_tokens. destruct (lex s) as [toks|]; [|discriminate].
  destruct (run term_step toks empty_table toks) as [tb|] eqn:er; [|discriminate].
  assert (table_exportable tb) as htb.
  { refine (run_inv term_step table_exportable _ _ _ _ _ empty_table_exportable er).
    intros tb0 toks0 tb1 toks1 h e. unfold term_step in e.
    destruct toks0 as [|[| |[]|] toks0]; try discriminate.
    destruct (parse_term_line tb0 toks0) as [[tb2 toks2]|] eqn:el; [|discriminate].
    injection e as <- <-. eapply parse_term_line_exportable; eassumption. }
  destruct (tb_next tb); [discriminate|]. apply htb.
Qed.
