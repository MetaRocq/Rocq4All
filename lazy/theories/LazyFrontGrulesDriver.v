(* Distributed under the terms of the MIT license. *)
(** * LazyFrontGrulesDriver.v — the front's readings against the driver (ARCH-B, §2 and §4
    of [LazyFrontGrulesFacts], split off by W3c-1 so that [ValueTypedInst] reaches no
    instance file through [ValueDriverTree]). *)

From Stdlib Require Import List Arith Lia PArith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Common Require Environment.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial.
From IL2 Require Import IL ILRed ILMachine Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront LazyFrontFacts LazyFrontGrules.
From MetaRocq.Lazy Require ValueDriverTree.
From MetaRocq.Lazy Require Import LazyFrontGrulesFacts.

Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.

Local Abbreviation qrel cb u k := (TemplateConversionPartial.TemplatePartial.template_quot_relevance cb u k).


(** ** 2. The driver's tests, verbatim *)

Lemma lz_no_lets_driver Δ : lz_no_lets Δ = ValueDriverTree.vno_lets Δ.
Proof. reflexivity. Qed.

Lemma lz_no_fields_driver Δ : lz_no_fields Δ = ValueDriverTree.vno_fields Δ.
Proof. reflexivity. Qed.

(** [Dsingleton]'s (and [vsingleton]'s) match on the declaration and its
    let test, with the shape read where the step is entered. *)
Lemma sing_body_driver md id : sing_body md id =
  match id.(E.ind_relevance), id.(E.ind_ctors), id.(E.ind_kelim) with
  | Irrelevant, [cd], IntoAny =>
      if ValueDriverTree.vno_lets md.(E.ind_params) && ValueDriverTree.vno_lets id.(E.ind_indices)
         && ValueDriverTree.vno_fields cd.(E.cstr_args)
      then Some (mksing md.(E.ind_npars) #|id.(E.ind_indices)|) else None
  | _, _, _ => None
  end.
Proof. reflexivity. Qed.

(** [Dquot]'s kind and relevance tests: the matched position the machine
    reads ([quot_pos]) is [vquot_matched]'s, with the binder [Relevant]. *)
Lemma quot_role_pos cb u k : role_pos (quot_role cb u) = Some k <->
  ValueDriverTree.vquot_matched cb = Some k /\ qrel cb u k = Some Relevant.
Proof.
  unfold role_pos, quot_role, ValueDriverTree.vquot_matched. destruct (E.cst_quot cb) as [[]|];
    [| |destruct (qrel cb u 5) as [[]|] eqn:E|destruct (qrel cb u 4) as [[]|] eqn:E|];
    (split; [intros H|intros [H H']]); try discriminate H; try (injection H as <-); try (split; [reflexivity|]);
    try congruence.
Qed.

Section Front.
Variables (Σ : E.global_declarations) (Ls : lists).
Local Abbreviation tb := (lazy_tables Ls).
Local Abbreviation gr := (front_grules Σ Ls).

(** The machine's T2 tests ([quot_pos], [quot_mk_arg]'s role) on the front's
    readings: [Dquot]'s matched position and relevance, [vquot_mk]'s kind. *)
Lemma front_quot_pos g k : quot_pos gr (TAid g) = Some k <->
  gidx_to_nat g < length (l_atoms Ls) /\
  exists c u cb, tb_atom_of tb g = AConst c u /\ lz_lookup Σ c = Some (E.ConstantDecl cb) /\
    ValueDriverTree.vquot_matched cb = Some k /\ qrel cb u k = Some Relevant.
Proof.
  change (quot_pos gr (TAid g)) with (role_pos (gr_quot gr g)). rewrite front_gr_quot_of.
  destruct (Nat.ltb_spec (gidx_to_nat g) (length (l_atoms Ls))) as [Hl|Hl].
  - unfold quot_atom. destruct (tb_atom_of tb g) as [| |c u|] eqn:Ea;
      try (split; [discriminate|intros (_ & c' & u' & cb & H & _); discriminate H]).
    destruct (lz_lookup Σ c) as [[cb|md]|] eqn:Ec;
      try (split; [discriminate|intros (_ & c' & u' & cb' & H & H' & _); injection H as <- <-; rewrite Ec in H'; discriminate H']).
    rewrite quot_role_pos. split.
    + intros H. split; [exact Hl|]. exists c, u, cb. auto.
    + intros (_ & c' & u' & cb' & H & H' & H''). injection H as <- <-. rewrite Ec in H'. injection H' as <-. exact H''.
  - split; [discriminate|intros [H _]; lia].
Qed.

End Front.

(** ** 4. The fuelled driver ([ValueDriverBlock], a functor)

    [vsingleton] and [vquot] (and [vquot_mk]) step only where the readings
    say so, and a case or an eliminator without reading is never stepped:
    the k-machine's T1/T2 fire on the same declarations as the driver's
    two rows. *)

From MetaRocq.Lazy Require Import ValueSpec.
From MetaRocq.Lazy Require ValueDriverBlock.

Module GrulesDriverBlock (L : VALUE_OPS with Definition value := ILLazyMachine.tvalue) (G : ValueDriverBlock.VGUARD L).
Module D := ValueDriverBlock.ValueDriverBlock L G.

Lemma vno_lets_block Δ : D.vno_lets Δ = lz_no_lets Δ.
Proof. reflexivity. Qed.

Lemma vno_fields_block Δ : D.vno_fields Δ = lz_no_fields Δ.
Proof. reflexivity. Qed.

Lemma vquot_matched_block cb : D.vquot_matched cb = ValueDriverTree.vquot_matched cb.
Proof. reflexivity. Qed.

(** A singleton step is taken only on a case whose inductive reads a shape. *)
Lemma vsingleton_step_reading U O P n Γv delta w hK r :
  D.vsingleton U O P (S n) Γv delta w hK = Some r -> r <> (w, hK) ->
  exists ci u pars inv pn pred c names b K md id ss,
    hK = (HCase ci u pars (Some inv) pn pred c [(names, b)], K) /\
    D.vinductive P ci.(ci_ind) = Some (md, id) /\ sing_body md id = Some ss.
Proof.
  intros H Hne. rewrite D.vsingleton_S in H.
  destruct hK as [h K]. cbn beta iota zeta in H. destruct h; try (injection H as <-; congruence).
  destruct pinv as [inv|]; [|injection H as <-; congruence].
  destruct brs as [|[names b] [|]]; try (injection H as <-; congruence).
  destruct (D.vinductive P (ci_ind ci)) as [[md id]|] eqn:Ev; [|discriminate H].
  destruct (E.ind_relevance id) eqn:Er; [injection H as <-; congruence|].
  destruct (E.ind_ctors id) as [|cd [|]] eqn:Ec; try (injection H as <-; congruence).
  destruct (E.ind_kelim id) eqn:Ek; try (injection H as <-; congruence).
  destruct (D.vno_lets (E.ind_params md) && D.vno_lets (E.ind_indices id) && D.vno_fields (E.cstr_args cd)) eqn:El;
    [|discriminate H].
  do 13 eexists. split; [reflexivity|]. split; [exact Ev|].
  unfold D.vno_lets, D.vno_fields in El. unfold sing_body, lz_no_lets, lz_no_fields. rewrite Er, Ec, Ek, El. reflexivity.
Qed.

(** A case whose inductive reads no shape: the driver stays (or, on a
    let-bearing singleton, declines). *)
Lemma vsingleton_no_reading U O P n Γv delta w ci u pars inv pn pred c names b K md id :
  D.vinductive P ci.(ci_ind) = Some (md, id) -> sing_body md id = None ->
  D.vsingleton U O P (S n) Γv delta w (HCase ci u pars (Some inv) pn pred c [(names, b)], K)
    = Some (w, (HCase ci u pars (Some inv) pn pred c [(names, b)], K)) \/
  D.vsingleton U O P (S n) Γv delta w (HCase ci u pars (Some inv) pn pred c [(names, b)], K) = None.
Proof.
  intros Ev Es. unfold sing_body in Es. rewrite D.vsingleton_S. cbn beta iota zeta. rewrite Ev.
  destruct (E.ind_relevance id); [left; reflexivity|].
  destruct (E.ind_ctors id) as [|cd [|]]; try (left; reflexivity).
  destruct (E.ind_kelim id); try (left; reflexivity).
  right. change D.vno_lets with lz_no_lets. change D.vno_fields with lz_no_fields.
  destruct (lz_no_lets (E.ind_params md) && lz_no_lets (E.ind_indices id) && lz_no_fields (E.cstr_args cd));
    [discriminate Es|reflexivity].
Qed.

(** A quotient step is taken only on an eliminator whose declaration reads
    [QRlift]/[QRind] at its matched position, with that argument present. *)
Lemma vquot_step_reading U O P n Γv w hK r :
  D.vquot U O P (S n) Γv w hK = Some (Some r) ->
  exists c u K r0 cb k, hK = (HConst c u, K) /\ L.decl_of P w = Some (r0, E.ConstantDecl cb) /\
    role_pos (quot_role cb u) = Some k /\ k < length (D.vapp_args (fst (D.vapp_run K))).
Proof.
  intros H. rewrite D.vquot_S in H. destruct hK as [h K]. cbn beta iota zeta in H. destruct h; try discriminate H.
  destruct (L.decl_of P w) as [[r0 [cb|md]]|] eqn:Ed; try discriminate H.
  destruct (D.vquot_matched cb) as [k|] eqn:Em; [|discriminate H].
  destruct (D.vapp_run K) as [apps K'] eqn:Er.
  destruct (nth_error (D.vapp_args apps) k) as [a|] eqn:Ea; [|discriminate H].
  destruct (qrel cb u k) as [[]|] eqn:Eq; try discriminate H.
  exists c, u, K, r0, cb, k. split; [reflexivity|]. split; [reflexivity|]. split.
  - apply quot_role_pos. split; [exact Em|exact Eq].
  - rewrite Er. cbn [fst]. apply nth_error_Some. congruence.
Qed.

(** The node [vquot] accepts as [Quot.mk] reads [QRmk]. *)
Lemma vquot_mk_reading P a ha m3 : D.vquot_mk P a ha = Some m3 ->
  exists r0 cb, L.decl_of P a = Some (r0, E.ConstantDecl cb) /\ forall u, quot_role cb u = Some QRmk.
Proof.
  unfold D.vquot_mk. intros H. destruct ha as [h Ka]. destruct h; try discriminate H.
  destruct (L.decl_of P a) as [[r0 [cb|md]]|] eqn:Ed;
    destruct (D.vsplit_args (D.vnorm Ka)) as [[|? [|? [|? [|]]]]|]; try discriminate H.
  destruct (E.cst_quot cb) as [[]|] eqn:Ek; try discriminate H.
  exists r0, cb. split; [reflexivity|]. intros u'. apply quot_role_mk. exact Ek.
Qed.

(** An eliminator spine without reading: no step. *)
Lemma vquot_no_reading U O P n Γv w c u K r0 cb :
  L.decl_of P w = Some (r0, E.ConstantDecl cb) -> role_pos (quot_role cb u) = None ->
  D.vquot U O P (S n) Γv w (HConst c u, K) = Some None.
Proof.
  intros Ed Hr. rewrite D.vquot_S. cbn beta iota zeta. rewrite Ed.
  destruct (D.vquot_matched cb) as [k|] eqn:Em; [|reflexivity].
  destruct (D.vapp_run K) as [apps K'].
  destruct (nth_error (D.vapp_args apps) k) as [a|]; [|reflexivity].
  destruct (qrel cb u k) as [[]|] eqn:Eq; try reflexivity.
  exfalso. assert (Hp : role_pos (quot_role cb u) = Some k).
  { apply quot_role_pos. split; [exact Em|exact Eq]. }
  congruence.
Qed.

End GrulesDriverBlock.

