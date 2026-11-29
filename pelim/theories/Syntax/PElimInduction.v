(* Distributed under the terms of the MIT license. *)
(** Induction over PElim syntax, including argument lists and primitive arrays. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PElim Require Import PElimAst.

Import PElimAst.

(** Structural induction also visits the terms stored in argument lists and
    primitive arrays, which the generated induction principle omits. *)
Lemma term_nested_ind : forall P : term -> Type,
  (forall n, P (tRel n)) ->
  (forall name, P (tVar name)) ->
  (forall n args, All P args -> P (tEvar n args)) ->
  (forall s, P (tSort s)) ->
  (forall s s' A, P A -> P (tUp s s' A)) ->
  (forall na sA sB A, P A -> forall B, P B -> P (tProd na sA sB A B)) ->
  (forall na sA sB A, P A -> forall B, P B -> forall body, P body ->
    P (tLambda na sA sB A B body)) ->
  (forall na s value, P value -> forall A, P A -> forall body, P body ->
    forall B, P B -> P (tLetIn na s value A body B)) ->
  (forall na sA sB A, P A -> forall B, P B -> forall f arg, P f -> P arg ->
    P (tApp na sA sB A B f arg)) ->
  (forall kn u, P (tConst kn u)) ->
  (forall ind u args, All P args -> P (tInd ind u args)) ->
  (forall ind constructor u args, All P args -> P (tConstruct ind constructor u args)) ->
  (forall projection u params s value, All P params -> P value ->
    P (tProj projection u params s value)) ->
  (forall ind u s, P (tElim ind u s)) ->
  (forall primitive, tPrimProp P primitive -> P (tPrim primitive)) ->
  (forall T, P T -> forall s f, P f -> P (tUpA T s f)) ->
  (forall ind value, P (tNat ind value)) ->
  forall t, P t.
Proof.
  intros until t. revert t. fix recurse 1.
  move recurse at top.
  destruct t; match goal with H : _ |- _ => apply H end; auto.
  - revert l. fix traverse 1. destruct l; constructor; [|apply traverse]. apply recurse.
  - revert args. fix traverse 1. destruct args; constructor; [|apply traverse]. apply recurse.
  - revert args. fix traverse 1. destruct args; constructor; [|apply traverse]. apply recurse.
  - revert params. fix traverse 1. destruct params; constructor; [|apply traverse]. apply recurse.
  - destruct prim as [tag value]. destruct value; cbn; intuition auto.
    destruct a. cbn. revert array_value.
    fix traverse 1. destruct array_value; constructor; [|apply traverse]. apply recurse.
Defined.

(** Require a property only of eliminator heads that actually occur in a term,
    including its annotations. This avoids imposing laws on malformed raw heads
    that the term and its typing derivation never use. *)
Fixpoint on_eliminator_heads
    (P : inductive -> Instance.t -> sort -> Prop) (t : PElimAst.term) : Prop :=
  let all_heads args :=
    fold_right (fun arg rest => on_eliminator_heads P arg /\ rest) True args in
  match t with
  | PElimAst.tEvar _ args => all_heads args
  | PElimAst.tUp _ _ A => on_eliminator_heads P A
  | PElimAst.tUpA T _ f => on_eliminator_heads P T /\ on_eliminator_heads P f
  | PElimAst.tProd _ _ _ A B => on_eliminator_heads P A /\ on_eliminator_heads P B
  | PElimAst.tLambda _ _ _ A B body =>
      on_eliminator_heads P A /\ on_eliminator_heads P B /\ on_eliminator_heads P body
  | PElimAst.tLetIn _ _ value A body B =>
      on_eliminator_heads P value /\ on_eliminator_heads P A /\
      on_eliminator_heads P body /\ on_eliminator_heads P B
  | PElimAst.tApp _ _ _ A B f arg =>
      on_eliminator_heads P A /\ on_eliminator_heads P B /\
      on_eliminator_heads P f /\ on_eliminator_heads P arg
  | PElimAst.tInd _ _ args | PElimAst.tConstruct _ _ _ args => all_heads args
  | PElimAst.tProj _ _ params _ value => all_heads params /\ on_eliminator_heads P value
  | PElimAst.tElim ind u s => P ind u s
  | PElimAst.tPrim primitive =>
      match primitive.π2 with
      | primArrayModel array =>
          on_eliminator_heads P array.(array_type) /\
          on_eliminator_heads P array.(array_default) /\ all_heads array.(array_value)
      | _ => True
      end
  | _ => True
  end.

(** The folded proposition used by the syntax traversal supplies an [All]
    witness without introducing an additional syntax-specific list predicate. *)
Lemma folded_heads_all P args :
  fold_right (fun arg rest => on_eliminator_heads P arg /\ rest) True args ->
  All (on_eliminator_heads P) args.
Proof.
  induction args as [|arg args IH]; cbn; intros h; constructor.
  - exact (proj1 h).
  - exact (IH (proj2 h)).
Qed.

(** A head property valid for every raw head also holds throughout every term. *)
Lemma on_eliminator_heads_all P :
  (forall ind u s, P ind u s) -> forall t, on_eliminator_heads P t.
Proof.
  intros all_heads.
  assert (list_heads : forall args, All (on_eliminator_heads P) args ->
    fold_right (fun arg rest => on_eliminator_heads P arg /\ rest) True args).
  { intros args heads. induction heads; cbn; tauto. }
  intros t. induction t as
    [i|name|i args IHargs|s|s s' A IHA
    |na sA sB A IHA B IHB
    |na sA sB A IHA B IHB body IHbody
    |na s value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u args IHargs|ind constructor u args IHargs
    |projection u params s value IHparams IHvalue
    |ind u s|primitive IHprimitive|T IHT s f IHf|ind value]
    using term_nested_ind;
    cbn [on_eliminator_heads]; try tauto;
    try solve [apply list_heads; assumption].
  - split; [apply list_heads|]; assumption.
  - apply all_heads.
  - destruct primitive as [tag primitive]. destruct primitive; try exact I.
    destruct a. cbn in *. destruct IHprimitive as [type_heads [default_heads argument_heads]].
    repeat split; try assumption. apply list_heads. exact argument_heads.
Qed.
