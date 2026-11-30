(* Distributed under the terms of the MIT license. *)
(** Full kernel syntax with locally nameless variables. The Template
    constructors carry the original metadata. Below [depth] a relative
    index is bound. Above it, the offset encodes a positive free name. *)
From Stdlib Require Import List Arith BinPos Lia.
From MetaRocq.Template Require Ast TemplateBasicAst.
Import ListNotations.

Module TemplateLNKernelReadback.

Fixpoint map_free (f : nat -> nat) (depth : nat) (raw : Ast.term) : Ast.term :=
  let recur := map_free f in
  let here := recur depth in
  let under := recur (S depth) in
  match raw with
  | Ast.tRel i =>
      Ast.tRel (if i <? depth then i else depth + f (i - depth))
  | Ast.tEvar key args => Ast.tEvar key (map here args)
  | Ast.tCast t kind A => Ast.tCast (here t) kind (here A)
  | Ast.tProd na A B => Ast.tProd na (here A) (under B)
  | Ast.tLambda na A b => Ast.tLambda na (here A) (under b)
  | Ast.tLetIn na v A b => Ast.tLetIn na (here v) (here A) (under b)
  | Ast.tApp h args => Ast.tApp (here h) (map here args)
  | Ast.tCase ci p c branches =>
      Ast.tCase ci (Ast.map_predicate_k id recur depth p) (here c)
        (Ast.map_branches_k recur depth branches)
  | Ast.tProj p c => Ast.tProj p (here c)
  | Ast.tFix defs index =>
      Ast.tFix (map (TemplateBasicAst.map_def here (recur (length defs + depth))) defs) index
  | Ast.tCoFix defs index =>
      Ast.tCoFix (map (TemplateBasicAst.map_def here (recur (length defs + depth))) defs) index
  | Ast.tArray u values default A => Ast.tArray u (map here values) (here default) (here A)
  | atom => atom
  end.

Lemma map_free_cancel f g (inverse : forall i, g (f i) = i) raw :
  forall depth, map_free g depth (map_free f depth raw) = raw.
Proof.
  revert raw. fix ih 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|h args
    |kn u|ind u|ind k u|ci p c branches|p c|defs k|defs k|w|x|str|u values default A|ind n];
    cbn [map_free]; try reflexivity.
  - destruct (i <? depth) eqn:bound; [now rewrite bound|].
    apply Nat.ltb_ge in bound.
    replace (depth + f (i - depth) <? depth) with false by
      (symmetry; apply Nat.ltb_ge; lia).
    replace (depth + f (i - depth) - depth) with (f (i - depth)) by lia.
    rewrite inverse. f_equal. lia.
  - f_equal. rewrite map_map. induction args as [|arg rest tail]; cbn; [reflexivity|].
    now rewrite ih, tail.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - now rewrite !ih.
  - rewrite ih. f_equal. rewrite map_map.
    induction args as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
  - rewrite ih. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k. cbn.
      rewrite ih. f_equal.
      * rewrite map_map. induction params as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite map_map. induction indices as [|arg rest tail]; cbn; [reflexivity|].
        now rewrite ih, tail.
    + rewrite map_map. induction branches as [|[context body] rest tail]; cbn [map];
        [reflexivity|]. rewrite tail. unfold Ast.map_branch; cbn. now rewrite ih.
  - now rewrite ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - f_equal. rewrite length_map, map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] rest tail]; intros size; cbn [map];
      [reflexivity|]. rewrite tail. unfold TemplateBasicAst.map_def; cbn. now rewrite !ih.
  - rewrite !ih. f_equal. rewrite map_map.
    induction values as [|arg rest tail]; cbn; [reflexivity|]. now rewrite ih, tail.
Qed.

(** The free name of the newest of [size] declarations is [size]. Extending
    the context increases both the size and old relative indices by one.
    The second interval retains out-of-scope indices for rejection by the
    checking boundary. Zero is unused by readback. *)
Definition name_index size index :=
  if index <? size then size - index else S index.

Definition relative_index size name :=
  if name =? 0 then size
  else if name <=? size then size - name else Nat.pred name.

Lemma relative_name_index size index :
  relative_index size (name_index size index) = index.
Proof.
  unfold relative_index, name_index.
  destruct (index <? size) eqn:bound.
  - apply Nat.ltb_lt in bound.
    replace (size - index =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (size - index <=? size) with true by (symmetry; apply Nat.leb_le; lia).
    lia.
  - apply Nat.ltb_ge in bound.
    replace (S index <=? size) with false by (symmetry; apply Nat.leb_gt; lia).
    reflexivity.
Qed.

Lemma name_index_weaken size index :
  index < size -> name_index (S size) (S index) = name_index size index.
Proof.
  intro bound. unfold name_index.
  rewrite (proj2 (Nat.ltb_lt index size) bound).
  rewrite (proj2 (Nat.ltb_lt (S index) (S size)) (proj1 (Nat.succ_lt_mono index size) bound)).
  reflexivity.
Qed.

Record term := encode { syntax : Ast.term }.

Definition read_at size depth raw := encode (map_free (name_index size) depth raw).
Definition close_at size depth t := map_free (relative_index size) depth t.(syntax).
Definition read size := read_at size 0.
Definition close size := close_at size 0.

Lemma close_read_at size depth raw : close_at size depth (read_at size depth raw) = raw.
Proof. apply map_free_cancel, relative_name_index. Qed.

Lemma close_read size raw : close size (read size raw) = raw.
Proof. apply close_read_at. Qed.

End TemplateLNKernelReadback.
