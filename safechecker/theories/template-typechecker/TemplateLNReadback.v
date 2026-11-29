(* Distributed under the terms of the MIT license. *)
(** Read a Template term into the LN fragment and verify its closing. *)

From Stdlib Require Import List Arith BinPos.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax
  TemplateLNScopes TemplateLNContexts.
Import ListNotations.
Local Open Scope bool_scope.

Module TemplateLNReadback.
Module L := TemplateLN.
Module C := TemplateLNContexts.

Definition then_read {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

Fixpoint read_at (delta : C.context) (depth : nat) (raw : Ast.term) : option L.term :=
  let read := read_at delta depth in
  let under_binder := read_at delta (S depth) in
  match raw with
  | Ast.tRel i =>
      if Nat.ltb i depth then Some (L.bvar i)
      else option_map (fun d => L.fvar (C.name d)) (nth_error delta (i - depth))
  | Ast.tSort s => Some (L.sort s)
  | Ast.tConst kn u => Some (L.constant kn u)
  | Ast.tInd i u => Some (L.inductive_head i u)
  | Ast.tConstruct i k u => Some (L.constructor i k u)
  | Ast.tNat i n => Some (L.numeral i n)
  | Ast.tProd na A B =>
      then_read (read A) (fun a => option_map (L.prod na a) (under_binder B))
  | Ast.tLambda na A b =>
      then_read (read A) (fun a => option_map (L.lam na a) (under_binder b))
  | Ast.tLetIn na v A b =>
      then_read (read v) (fun value => then_read (read A) (fun a =>
        option_map (L.letin na value a) (under_binder b)))
  | Ast.tProj p c => option_map (L.proj p) (read c)
  | Ast.tApp f args =>
      then_read (read f) (fun head =>
        option_map (L.app head)
          (fold_right (fun arg rest =>
            then_read (read arg) (fun a => option_map (cons a) rest))
            (Some []) args))
  | _ => None
  end.

Definition present (delta : C.context) x : bool :=
  match C.lookup x delta with Some _ => true | None => false end.

Definition validb delta t :=
  Nat.eqb (TemplateLNScopes.loose_range t) 0 &&
    forallb (present delta) (C.free_names t).

Lemma present_sound delta x : present delta x = true -> In x (C.names delta).
Proof.
  unfold present. destruct (C.lookup x delta) as [[n d]|] eqn:selected; [|discriminate].
  intros _. destruct (C.lookup_position x delta n d selected) as [_ [found label]].
  rewrite <- label. apply in_map. now apply nth_error_In in found.
Qed.

Lemma validb_sound delta t : validb delta t = true -> C.valid delta t.
Proof.
  unfold validb, C.valid, C.supported, L.locally_closed.
  rewrite Bool.andb_true_iff, Nat.eqb_eq, forallb_forall.
  intros [range support]. split.
  - apply TemplateLNScopes.loose_range_scoped. now rewrite range.
  - apply Forall_forall. intros x occurs. apply present_sound. now apply support.
Qed.

(** Verifying the boundary also handles ambiguous name assignments and the
    canonical application form expected by Template. *)
Definition read delta raw :=
  then_read (read_at delta 0 raw) (fun t =>
    if validb delta t &&
       eqb_template_term (L.close (C.assignment delta) t) raw
    then Some t else None).

Lemma read_sound delta raw t : read delta raw = Some t ->
  C.valid delta t /\ L.close (C.assignment delta) t = raw.
Proof.
  unfold read, then_read. destruct (read_at delta 0 raw) as [result|]; [|discriminate].
  destruct (validb delta result) eqn:valid; [|discriminate].
  cbn [andb].
  destruct (eqb_template_term_spec (L.close (C.assignment delta) result) raw)
    as [same|different]; [|discriminate].
  intros [= <-]. split; [now apply validb_sound|exact same].
Qed.


(** Issue names from oldest to newest so every declaration is read in
    the context in which it was originally introduced. *)
Fixpoint read_context_from (raw : Ast.Env.context) : option (positive * C.context) :=
  match raw with
  | [] => Some (1%positive, [])
  | d :: tail =>
      then_read (read_context_from tail) (fun '(next, delta) =>
        then_read (read delta (TemplateBasicAst.decl_type d)) (fun A =>
          let label := TemplateBasicAst.decl_name d in
          match TemplateBasicAst.decl_body d with
          | None => Some (Pos.succ next, C.Decl next label None A :: delta)
          | Some value => option_map (fun v =>
              (Pos.succ next, C.Decl next label (Some v) A :: delta))
              (read delta value)
          end))
  end.

Definition read_context raw := option_map snd (read_context_from raw).

Lemma read_context_from_sound raw next delta :
  read_context_from raw = Some (next, delta) ->
  C.ordered delta /\ C.above next delta /\ C.close_context delta = raw.
Proof.
  revert next delta.
  induction raw as [|d tail IH]; intros next delta computed.
  - injection computed as <- <-. repeat split; constructor.
  - cbn [read_context_from then_read] in computed.
    destruct (read_context_from tail) as [[key older]|] eqn:read_tail; [|discriminate].
    destruct (IH key older eq_refl) as [ordered [fresh erased]].
    cbn in computed.
    destruct (read older (TemplateBasicAst.decl_type d)) as [A|] eqn:read_A;
      [|discriminate].
    destruct (read_sound _ _ _ read_A) as [valid_A closed_A].
    destruct d as [label [value|] typ]; cbn in *.
    + destruct (read older value) as [v|] eqn:read_v; [|discriminate].
      destruct (read_sound _ _ _ read_v) as [valid_v closed_v].
      injection computed as <- <-. split; [now apply C.ordered_push|].
      split; [now apply C.above_push|].
      change (TemplateBasicAst.mkdecl label (Some (L.close (C.assignment older) v))
        (L.close (C.assignment older) A) :: C.close_context older =
        TemplateBasicAst.mkdecl label (Some value) typ :: tail).
      now rewrite closed_A, closed_v, erased.
    + injection computed as <- <-. split; [now apply C.ordered_push|].
      split; [now apply C.above_push|].
      change (TemplateBasicAst.mkdecl label None
        (L.close (C.assignment older) A) :: C.close_context older =
        TemplateBasicAst.mkdecl label None typ :: tail).
      now rewrite closed_A, erased.
Qed.

Lemma read_context_sound raw delta :
  read_context raw = Some delta ->
  C.ordered delta /\ C.close_context delta = raw.
Proof.
  unfold read_context.
  destruct (read_context_from raw) as [[next result]|] eqn:read_all; [|discriminate].
  intros [= <-]. destruct (read_context_from_sound _ _ _ read_all) as [ordered [_ erased]].
  now split.
Qed.

End TemplateLNReadback.
