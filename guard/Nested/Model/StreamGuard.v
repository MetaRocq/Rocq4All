(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateBetaSpine.

Set Default Goal Selector "!".

(** A singleton cofixpoint may generate a constant stream, optionally
    abstracted over one argument. Only the tail may mention the recursive
    binder. Unfolding once and consuming the argument must expose the
    declared constructor and return the very same call as its tail. *)
Module StreamGuard.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Definition stream ds (i : inductive) :=
  match staged_completed_lookup ds i.(inductive_mind) with
  | Some (E.InductiveDecl m) =>
    match i.(inductive_ind), m.(E.ind_finite), m.(E.ind_params), m.(E.ind_bodies) with
    | 0, CoFinite, [], [b] =>
      match b.(E.ind_indices), b.(E.ind_ctors) with
      | [], [c] =>
        match c.(E.cstr_arity), c.(E.cstr_args) with
        | 2, [tail;head] =>
          match tail.(B.decl_body), head.(B.decl_body), tail.(B.decl_type) with
          | None, None, tRel 1 => true
          | _, _, _ => false
          end
        | _, _ => false
        end
      | _, _ => false
      end
    | _, _, _, _ => false
    end
  | _ => false
  end.

Definition check_body ds (d : B.def term) :=
  match d.(B.dtype), d.(B.dbody) with
  | tInd i _, tApp (tConstruct j 0 _) [head;tRel 0] =>
    (i == j) && stream ds j && closedn 0 head
  | tProd _ _ (tInd i _),
    tLambda _ ty (tApp (tConstruct j 0 _) [head;tApp (tRel 1) [tRel 0]]) =>
    (i == j) && stream ds j && closedn 0 ty && closedn 1 head
  | _, _ => false
  end.

Definition check ds (raw : B.mfixpoint term) :=
  match raw with
  | [d] =>
    let self := tCoFix raw 0 in
    closedn 0 self && check_body ds d && eqb_template_term (subst [] 0 self) self
  | _ => false
  end.

(** One observation uses ordinary Template substitution for unfolding
    and, when applied, one beta step. *)
Definition observe (d : B.def term) (args : list term) :=
  let unfolded := subst1 (tCoFix [d] 0) 0 d.(B.dbody) in
  match args, unfolded with
  | [], t => Some t
  | [x], tLambda _ _ body => Some (subst1 x 0 body)
  | _, _ => None
  end.

Inductive prefix ds : nat -> term -> Prop :=
| empty t : prefix ds 0 t
| next n d args i u head tail :
    stream ds i = true ->
    observe d args = Some (tApp (tConstruct i 0 u) [head;tail]) ->
    prefix ds n tail ->
    prefix ds (S n) (mkApps (tCoFix [d] 0) args).

Definition arguments (d : B.def term) args :=
  match d.(B.dtype) with
  | tProd _ _ _ => exists x : term, args = [x]
  | _ => args = []
  end.

Local Lemma tail_beta (d : B.def term) x :
  subst [] 0 (tCoFix [d] 0) = tCoFix [d] 0 ->
  subst [x] 0 (subst [tCoFix [d] 0] 1 (tApp (tRel 1) [tRel 0])) =
    mkApps (tCoFix [d] 0) [x].
Proof.
  intro normal. change (mkApps (subst [x] 0 (lift0 (#|[x]| + 0) (tCoFix [d] 0))) [lift0 0 x] = mkApps (tCoFix [d] 0) [x]).
  rewrite (beta_subst_lift [x] 0 0 0 (tCoFix [d] 0) (le_n _) (le_n _)), normal, !syntax_zero_lift.
  reflexivity.
Qed.

Lemma unfold_once ds d args :
  check ds [d] = true -> arguments d args ->
  exists i u head, stream ds i = true /\
    observe d args = Some (tApp (tConstruct i 0 u) [head;mkApps (tCoFix [d] 0) args]).
Proof.
  cbn [check]. intro ok. apply andb_prop in ok as [ok norm].
  apply andb_prop in ok as [_ checked].
  destruct (eqb_template_term_spec (subst [] 0 (tCoFix [d] 0)) (tCoFix [d] 0)) as [normal|] in norm; [clear norm|discriminate].
  destruct d as [na ty body ar]. unfold check_body in checked. cbn in checked.
  unfold arguments. cbn [B.dtype].
  destruct ty; try discriminate.
  - destruct ty2; try discriminate.
    destruct body; try discriminate.
    destruct body2; try discriminate.
    repeat match type of checked with context [match ?x with _ => _ end] =>
      destruct x; try discriminate end.
    intro supplied. destruct supplied as [x ->].
    apply andb_prop in checked as [ok _]. apply andb_prop in ok as [ok _].
    apply andb_prop in ok as [_ valid].
    eexists _,_,_. split; [exact valid|].
    match goal with
    | |- observe ?d _ = ?rhs => change (Some (tApp (tConstruct ind0 0 u0)
      [subst [x] 0 (subst [tCoFix [d] 0] 1 t);
       subst [x] 0 (subst [tCoFix [d] 0] 1 (tApp (tRel 1) [tRel 0]))]) = rhs) end.
    rewrite (tail_beta _ _ normal). reflexivity.
  - destruct body; try discriminate.
    repeat match type of checked with context [match ?x with _ => _ end] =>
      destruct x; try discriminate end.
    intros ->. apply andb_prop in checked as [ok _]. apply andb_prop in ok as [_ valid].
    eexists _,_,_. split; [exact valid|].
    match goal with
    | |- observe ?d _ = ?rhs => change (Some (tApp (tConstruct ind0 0 u0)
      [subst [tCoFix [d] 0] 0 t;lift0 0 (tCoFix [d] 0)]) = rhs) end.
    rewrite syntax_zero_lift. reflexivity.
Qed.

Theorem productive ds d args :
  check ds [d] = true -> arguments d args ->
  forall n, prefix ds n (mkApps (tCoFix [d] 0) args).
Proof.
  intros ok supplied. destruct (unfold_once _ _ _ ok supplied) as (i & u & head & valid & step).
  induction n; [constructor|]. econstructor; eauto.
Qed.

Definition certificate ds raw :=
  exists d, raw = [d] /\ check ds [d] = true /\
    forall args, arguments d args ->
      forall n, prefix ds n (mkApps (tCoFix [d] 0) args).

Lemma certify ds raw : check ds raw = true -> certificate ds raw.
Proof.
  destruct raw as [|d [|e rest]]; try discriminate.
  intro ok. exists d. split; [reflexivity|]. split; [exact ok|].
  intros args. exact (productive ds d args ok).
Qed.
End StreamGuard.
