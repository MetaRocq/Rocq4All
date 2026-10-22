(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk TemplateEnvCheck
  TemplateIndCheck.
From MetaRocq.Template Require Ast.
From MetaRocq.SetModel Require Import SetTheory SupportedDec.
From MetaRocq.SetModelChecker Require Import CheckedConsistency.

(** * Reading the consistency of a checked environment on its input

    The checker relates each input declaration to the declaration it
    returns ([kn_decl_adaptation]): a constant's input type adapts to the
    translation of the returned type.  Adaptation only drops casts on the
    input side and eta-expands inductive types and constructors, so an input
    constant of type [forall P : s, P] (as Rocq quotes it) is returned at
    that type, and [checked_env_consistent] applies to it. *)

(** ** Adaptation and translation at [forall P : s, P] *)

Lemma mkApps_not_app f args t :
  Ast.mkApps f args = t -> (forall g l, t <> Ast.tApp g l) -> args = [] /\ f = t.
Proof.
  intros e hna. destruct args as [|a args]; [easy|].
  exfalso. cbn in e. destruct f; subst t; eapply hna; reflexivity.
Qed.

Lemma adapt_sort_inv s b : template_adaptation (Ast.tSort s) b -> b = Ast.tSort s.
Proof.
  intros h. remember (Ast.tSort s) as a eqn:ea.
  induction h; try discriminate; [reflexivity|].
  destruct (mkApps_not_app _ _ _ ea ltac:(discriminate)) as [-> ->].
  destruct a; [|discriminate]. cbn. exact (IHh eq_refl).
Qed.

Lemma adapt_rel_inv n b : template_adaptation (Ast.tRel n) b -> b = Ast.tRel n.
Proof.
  intros h. remember (Ast.tRel n) as a eqn:ea.
  induction h; try discriminate; [reflexivity|].
  destruct (mkApps_not_app _ _ _ ea ltac:(discriminate)) as [-> ->].
  destruct a; [|discriminate]. cbn. exact (IHh eq_refl).
Qed.

Lemma adapt_forall_inv na s b :
  template_adaptation (Ast.tProd na (Ast.tSort s) (Ast.tRel 0)) b ->
  b = Ast.tProd na (Ast.tSort s) (Ast.tRel 0).
Proof.
  intros h. remember (Ast.tProd na (Ast.tSort s) (Ast.tRel 0)) as a eqn:ea.
  induction h; try discriminate; [reflexivity| |].
  - injection ea as -> -> ->. now rw (adapt_sort_inv _ _ h1) (adapt_rel_inv _ _ h2).
  - destruct (mkApps_not_app _ _ _ ea ltac:(discriminate)) as [-> ->].
    destruct a; [|discriminate]. cbn. exact (IHh eq_refl).
Qed.

(** A translated term is a sort, a variable or a product exactly when the
    term is. *)
Ltac trans_head_inv :=
  match goal with |- trans ?t = _ -> _ => destruct t; cbn end;
  try discriminate;
  try (match goal with |- (match trans ?f with _ => _ end) = _ -> _ => destruct (trans f); discriminate end);
  try (match goal with |- Ast.mkApps _ (map trans ?args) = _ -> _ => destruct args; cbn; discriminate end);
  try (match goal with p : prim_val |- _ => unfold trans_prim; destruct p as [? []]; discriminate end).

Lemma trans_sort_inv t s : trans t = Ast.tSort s -> t = tSort s.
Proof. trans_head_inv. intros e. now injection e as ->. Qed.

Lemma trans_rel_inv t n : trans t = Ast.tRel n -> t = tRel n.
Proof. trans_head_inv. intros e. now injection e as ->. Qed.

Lemma trans_forall_inv t na s :
  trans t = Ast.tProd na (Ast.tSort s) (Ast.tRel 0) ->
  exists sA sB, t = tProd na sA sB (tSort s) (tRel 0).
Proof.
  trans_head_inv. intros e. injection e as -> hA hB.
  rw (trans_sort_inv _ _ hA) (trans_rel_inv _ _ hB). now eexists _, _.
Qed.

(** ** Finding the returned declaration of an input declaration *)

Lemma All2_In_left {A B} (R : A -> B -> Type) l l' x :
  All2 R l l' -> In x l -> exists y, In y l' /\ ∥ R x y ∥.
Proof.
  induction 1 as [|a b l l' r _ IH]; cbn; [easy|].
  intros [<-|hin].
  - exists b. split; [now left|now constructor].
  - destruct (IH hin) as [y [hy hr]]. exists y. split; [now right|exact hr].
Qed.

(** An input constant is returned, under its name, as a constant whose
    translated type its type adapts to. *)
Lemma checked_constant {cf : checker_flags} raw (result : checked_global_env template_adaptation block_readback raw)
    kn rc :
  In (kn, Ast.Env.ConstantDecl rc) raw.(Ast.Env.declarations) ->
  exists cb, In (kn, ConstantDecl cb) result.π1.(declarations) /\
    ∥ template_adaptation rc.(Ast.Env.cst_type) (trans cb.(cst_type)) ∥.
Proof.
  destruct result as [Σ h]; cbn. destruct h as [[[_ _] _] hall].
  intros hin. destruct (All2_In_left _ _ _ _ hall hin) as [[kn' d] [hin' [[e [had]]]]].
  cbn in e, had. subst kn'.
  destruct d as [cb|mdecl]; cbn in had; [|destruct had].
  exists cb. split; [exact hin'|]. constructor. exact (fst had).
Qed.

Module CheckedConsistencyTemplate (Z : IZFU).
Module Import CC := CheckedConsistency.CheckedConsistency Z.

Theorem checked_raw_no_forall_P_P {cf : checker_flags} (res : elaboration_resources cf) raw result :
  guard_mode = GuardStructural ->
  check_template_environment_bounded res raw = Some result ->
  only_supportedb result.π1 -> safe_axiomsb result.π1 ->
  forall kn rc na s, In (kn, Ast.Env.ConstantDecl rc) raw.(Ast.Env.declarations) ->
  Sort.is_propositional s = true ->
  rc.(Ast.Env.cst_type) = Ast.tProd na (Ast.tSort s) (Ast.tRel 0) -> False.
Proof.
  intros hgs hc hov hna kn rc na s hin hs hty.
  destruct (checked_constant raw result kn rc hin) as [cb [hin' [had]]].
  rw hty in had.
  destruct (trans_forall_inv _ _ _ (adapt_forall_inv _ _ _ had)) as [sA [sB hcb]].
  exact (proj1 (checked_env_consistent res raw result hgs hc hov hna) kn cb na sA sB s hin' hs hcb).
Qed.

Corollary checked_consistentb_raw {cf : checker_flags} (res : elaboration_resources cf) raw :
  checked_consistentb res raw ->
  forall kn rc na s, In (kn, Ast.Env.ConstantDecl rc) raw.(Ast.Env.declarations) ->
  Sort.is_propositional s = true ->
  rc.(Ast.Env.cst_type) = Ast.tProd na (Ast.tSort s) (Ast.tRel 0) -> False.
Proof.
  unfold checked_consistentb.
  destruct (check_template_environment_bounded res raw) as [result|] eqn:hc; [|discriminate].
  intros h. apply andb_and in h as [h hna]. apply andb_and in h as [hgs hov].
  exact (checked_raw_no_forall_P_P res raw result (structural_guardb_spec hgs) hc hov hna).
Qed.

End CheckedConsistencyTemplate.
