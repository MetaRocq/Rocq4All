(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTranslationLemmas.
From MetaRocq.PCUIC Require PCUICInduction PCUICCumulativitySpec PCUICEraseAnnotations.
From MetaRocq.PElim Require PElimCumulativitySpec PElimEnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICPrimitive.
From MetaRocq.PCUIC Require PCUICCases PCUICTyping PCUICCumulSize PCUICGlobalEnv.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim.

From MetaRocq.Utils Require Import monad_utils.
Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end)
  (at level 10, x pattern, a at level 100, b at level 200).

(** Act on the translated components at the same cutoffs as PCUIC. The
    schema itself was represented in the callback input by binder names. *)
Definition map_translated_predicate_k (f : nat -> PElimAst.term -> PElimAst.term)
    (k : nat) (p : translated_predicate) : translated_predicate :=
  {| case_instance := p.(case_instance); case_sort := p.(case_sort);
     predicate_names := p.(predicate_names);
     case_parameters := map (f k) p.(case_parameters); case_indices := map (f k) p.(case_indices);
     case_return := f (#|p.(predicate_names)| + k) p.(case_return) |}.

Definition map_translated_branch_k (f : nat -> PElimAst.term -> PElimAst.term)
    (k : nat) (br : list aname * PElimAst.term) : list aname * PElimAst.term :=
  (br.1, f (#|br.1| + k) br.2).

Local Lemma sequence_map_commutes {A B C : Type} (f : A -> option B)
    (g : A -> option C) (h : C -> B) xs :
  All (fun x => f x = option_map h (g x)) xs ->
  map_option_out (map f xs) = option_map (map h) (map_option_out (map g xs)).
Proof.
  intro rel. induction rel; cbn; [reflexivity|].
  rewrite p, IHrel. now destruct (g x), (map_option_out (map g l)).
Qed.

Section Translation.
Context (translate_case : PElimAst.PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimAst.PElimEnvironment.global_env_ext ->
  mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Local Abbreviation translate := (translate_term translate_case translate_fix translate_cofix).

Section TargetExtension.
Context (Σ Σ' : PElimAst.PElimEnvironment.global_env_ext).
Hypothesis case_success : forall ci p c brs t,
  translate_case Σ ci p c brs = Some t -> translate_case Σ' ci p c brs = Some t.
Hypothesis fix_success : forall m i t,
  translate_fix Σ m i = Some t -> translate_fix Σ' m i = Some t.
Hypothesis cofix_success : forall m i t,
  translate_cofix Σ m i = Some t -> translate_cofix Σ' m i = Some t.

(** Stability of successful translations reduces to stability of the handlers.
    For instance, a larger target environment may supply a fresh case lookup. *)
Lemma translate_term_preserves_success t tE :
  translate Σ t = Some tE -> translate Σ' t = Some tE.
Proof.
  assert (list_success : forall (A B : Type) (f g : A -> option B) xs,
    All (fun x => forall y, f x = Some y -> g x = Some y) xs ->
    forall ys, map_option_out (map f xs) = Some ys -> map_option_out (map g xs) = Some ys).
  { intros A B f g xs rel. induction rel; cbn.
    - auto.
    - destruct (f x) eqn:hx; [|discriminate].
      destruct (map_option_out (map f l)) eqn:hl; [|discriminate].
      intros ys [= <-]. now rewrite (p _ eq_refl), (IHrel _ eq_refl). }
  induction t as
    [i|name|i args IHargs|s
    |na sA sB A IHA B IHB |na sA sB A IHA B IHB body IHbody
    |na sA value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u args IHargs|ind i u args IHargs
    |ci p IHp c IHc brs IHbrs
    |proj u params s value IHparams IHvalue
    |m i IHm|m i IHm|primitive IHprimitive
    |s s' A IHA|A s' f IHA IHdomains IHf|ind value]
    using PCUICInduction.term_forall_list_ind in tE |- *;
    cbn [translate_term bind option_monad]; try exact (fun h => h).
  all: try solve [apply fix_success | apply cofix_success].
  all: try solve [
    repeat match goal with
    | |- context [translate Σ ?arg] => destruct (translate Σ arg) eqn:?
    | |- context [map_option_out (map (translate Σ) ?args)] =>
      destruct (map_option_out (map (translate Σ) args)) eqn:?
    end; try discriminate; intro h;
    repeat match goal with
    | IH : forall value, Some ?result = Some value ->
        translate Σ' ?arg = Some value |- _ => rewrite (IH result eq_refl)
    | IH : All _ ?args,
      success : map_option_out (map (translate Σ) ?args) = Some ?results |- _ =>
        rewrite (list_success _ _ _ _ args IH _ success)
    end; exact h].
  - destruct IHp as [IHparams [IHindices [_ IHret]]].
    assert (branches :
      All (fun br : PCUICAst.branch PCUICAst.term =>
        forall value, (let* body := translate Σ br.(PCUICAst.bbody) in
          Some (map decl_name br.(PCUICAst.bcontext), body)) = Some value ->
        (let* body := translate Σ' br.(PCUICAst.bbody) in
          Some (map decl_name br.(PCUICAst.bcontext), body)) = Some value) brs).
    { eapply All_impl; [exact IHbrs|].
      intros br [_ IHbody] value.
      destruct (translate Σ br.(PCUICAst.bbody)) as [body|] eqn:hb; cbn; [|discriminate].
      intro result. now rewrite (IHbody _ eq_refl). }
    destruct (map_option_out (map (translate Σ) p.(PCUICAst.pparams))) as [params|] eqn:hp;
      [|discriminate].
    destruct (map_option_out (map (translate Σ) p.(PCUICAst.pindices))) as [indices|] eqn:hi;
      [|discriminate].
    destruct (translate Σ p.(PCUICAst.preturn)) as [result|] eqn:hr; [|discriminate].
    destruct (translate Σ c) as [cE|] eqn:hc; [|discriminate].
    destruct (map_option_out (map (fun br =>
      let* body := translate Σ br.(PCUICAst.bbody) in
      Some (map decl_name br.(PCUICAst.bcontext), body)) brs)) as [brsE|] eqn:hbr;
      [|discriminate].
    rewrite (list_success _ _ _ _ _ IHparams _ hp), (list_success _ _ _ _ _ IHindices _ hi),
      (IHret _ eq_refl), (IHc _ eq_refl), (list_success _ _ _ _ _ branches _ hbr).
    apply case_success.
  - destruct primitive as [tag primitive]. destruct primitive; try exact (fun h => h).
    destruct a. cbn in *. destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    destruct (map_option_out (map (translate Σ) array_value)) as [values|] eqn:hv; [|discriminate].
    destruct (translate Σ array_default) as [defaultE|] eqn:hd; [|discriminate].
    destruct (translate Σ array_type) as [typeE|] eqn:ht; [|discriminate].
    now rewrite (list_success _ _ _ _ _ IHvalues _ hv), (IHdefault _ eq_refl), (IHtype _ eq_refl).
Qed.

(** Context translation inherits the same stability, at any binder depth. *)
Lemma translate_context_preserves_success_at depth Γ ΓE :
  DeclarationTranslation.translate_context (fun _ => translate Σ) depth Γ = Some ΓE ->
  DeclarationTranslation.translate_context (fun _ => translate Σ') depth Γ = Some ΓE.
Proof.
  induction Γ as [|decl Γ IH] in ΓE |- *; cbn [DeclarationTranslation.translate_context].
  - auto.
  - destruct (DeclarationTranslation.translate_context (fun _ => translate Σ) depth Γ)
      as [tail|] eqn:htail; [|discriminate].
    rewrite (IH _ eq_refl).
    unfold DeclarationTranslation.translate_decl.
    destruct (translate Σ decl.(decl_type)) as [ty|] eqn:hty; [|discriminate].
    rewrite (translate_term_preserves_success _ _ hty).
    destruct (decl_body decl) as [body|]; [|auto].
    destruct (translate Σ body) as [value|] eqn:hvalue; [|discriminate].
    now rewrite (translate_term_preserves_success _ _ hvalue).
Qed.

Lemma translate_context_preserves_success Γ ΓE :
  translate_context translate_case translate_fix translate_cofix Σ Γ = Some ΓE ->
  translate_context translate_case translate_fix translate_cofix Σ' Γ = Some ΓE.
Proof. apply translate_context_preserves_success_at. Qed.

End TargetExtension.
Section Lift.
Context (Σ : PElimAst.PElimEnvironment.global_env_ext).
Hypothesis case_lift : forall n k ci p c brs,
  translate_case Σ ci (map_translated_predicate_k (PElimAst.lift n) k p)
    (PElimAst.lift n k c) (map (map_translated_branch_k (PElimAst.lift n) k) brs) =
  option_map (PElimAst.lift n k) (translate_case Σ ci p c brs).
Hypothesis fix_lift : forall n k m i,
  translate_fix Σ (map (map_def (PCUICAst.lift n k) (PCUICAst.lift n (#|m| + k))) m) i =
  option_map (PElimAst.lift n k) (translate_fix Σ m i).
Hypothesis cofix_lift : forall n k m i,
  translate_cofix Σ (map (map_def (PCUICAst.lift n k) (PCUICAst.lift n (#|m| + k))) m) i =
  option_map (PElimAst.lift n k) (translate_cofix Σ m i).

(** Lifting commutes with translation whenever each special handler commutes
    with lifting of its inputs. *)
Lemma translate_term_lift t n k :
  translate Σ (PCUICAst.lift n k t) = option_map (PElimAst.lift n k) (translate Σ t).
Proof.
  assert (lift_list : forall args,
    All (fun arg => forall n k, translate Σ (PCUICAst.lift n k arg) =
      option_map (PElimAst.lift n k) (translate Σ arg)) args ->
    forall n k, map_option_out (map (translate Σ) (map (PCUICAst.lift n k) args)) =
      option_map (map (PElimAst.lift n k)) (map_option_out (map (translate Σ) args))).
  { intros args related n' k'. rewrite map_map. apply sequence_map_commutes.
    eapply All_impl; [exact related|]. intros arg IH. exact (IH n' k'). }
  induction t as
    [i|name|i args IHargs|s
    |na sA sB A IHA B IHB |na sA sB A IHA B IHB body IHbody
    |na sA value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u args IHargs|ind i u args IHargs
    |ci p IHp c IHc brs IHbrs
    |proj u params s value IHparams IHvalue
    |m i IHm|m i IHm|primitive IHprimitive
    |s s' A IHA|A s' f IHA IHdomains IHf|ind value]
    using PCUICInduction.term_forall_list_ind in n, k |- *;
    cbn [PCUICAst.lift translate_term bind option_monad]; try reflexivity.
  all: try solve [apply fix_lift | apply cofix_lift].
  all: try rewrite ?IHA, ?IHB, ?IHbody, ?IHvalue, ?IHf, ?IHarg.
  all: try rewrite (lift_list _ IHargs n k).
  all: try rewrite (lift_list _ IHparams n k).
  all: try solve [repeat match goal with
    | |- context [translate Σ ?arg] => destruct (translate Σ arg)
    | |- context [map_option_out ?choices] => destruct (map_option_out choices)
    end; reflexivity].
  - destruct IHp as [IHparams [IHindices [_ IHret]]].
    cbn [PCUICAst.map_predicate_k PCUICAst.pparams PCUICAst.pindices PCUICAst.preturn PCUICAst.pcontext PCUICAst.psort PCUICAst.puinst].
    rewrite (lift_list _ IHparams n k), (lift_list _ IHindices n k), IHret, IHc.
    rewrite map_map.
    erewrite sequence_map_commutes with
      (g := fun br => let* body := translate Σ br.(PCUICAst.bbody) in
        Some (map decl_name br.(PCUICAst.bcontext), body))
      (h := map_translated_branch_k (PElimAst.lift n) k).
    2: { eapply All_impl; [exact IHbrs|].
         intros br [_ IHbody]. cbn [PCUICAst.map_branch_k PCUICAst.bbody PCUICAst.bcontext].
         rewrite IHbody.
         destruct (translate Σ br.(PCUICAst.bbody)); simpl; unfold map_translated_branch_k; simpl; now rewrite ?length_map. }
    destruct (map_option_out (map (translate Σ) p.(PCUICAst.pparams))),
      (map_option_out (map (translate Σ) p.(PCUICAst.pindices))),
      (translate Σ p.(PCUICAst.preturn)), (translate Σ c),
      (map_option_out (map (fun br => let* body := translate Σ br.(PCUICAst.bbody) in
        Some (map decl_name br.(PCUICAst.bcontext), body)) brs)); try reflexivity.
    rewrite <- case_lift. unfold map_translated_predicate_k; simpl; now rewrite length_map.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    rewrite IHtype, IHdefault, (lift_list _ IHvalues n k).
    destruct (translate Σ array_type), (translate Σ array_default),
      (map_option_out (map (translate Σ) array_value)); reflexivity.
Qed.


Section Substitution.
Context (args : list PCUICAst.term) (argsE : list PElimAst.term).
Hypothesis case_subst : forall k ci p c brs,
  translate_case Σ ci (map_translated_predicate_k (PElimAst.subst argsE) k p)
    (PElimAst.subst argsE k c) (map (map_translated_branch_k (PElimAst.subst argsE) k) brs) =
  option_map (PElimAst.subst argsE k) (translate_case Σ ci p c brs).
Hypothesis fix_subst : forall k m i,
  translate_fix Σ (map (map_def (PCUICAst.subst args k) (PCUICAst.subst args (#|m| + k))) m) i =
  option_map (PElimAst.subst argsE k) (translate_fix Σ m i).
Hypothesis cofix_subst : forall k m i,
  translate_cofix Σ (map (map_def (PCUICAst.subst args k) (PCUICAst.subst args (#|m| + k))) m) i =
  option_map (PElimAst.subst argsE k) (translate_cofix Σ m i).

(** The ordinary variable case uses lifting under the local binders. *)
Lemma translate_term_subst t k :
  All2 (fun arg argE => translate Σ arg = Some argE) args argsE ->
  translate Σ (PCUICAst.subst args k t) = option_map (PElimAst.subst argsE k) (translate Σ t).
Proof.
  intro related.
  assert (subst_list : forall terms,
    All (fun term => forall k, translate Σ (PCUICAst.subst args k term) =
      option_map (PElimAst.subst argsE k) (translate Σ term)) terms ->
    forall k, map_option_out (map (translate Σ) (map (PCUICAst.subst args k) terms)) =
      option_map (map (PElimAst.subst argsE k)) (map_option_out (map (translate Σ) terms))).
  { intros terms IH k'. rewrite map_map. apply sequence_map_commutes.
    eapply All_impl; [exact IH|]. intros term IHterm. exact (IHterm k'). }
  induction t as
    [i|name|i terms IHterms|s
    |na sA sB A IHA B IHB |na sA sB A IHA B IHB body IHbody
    |na sA value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u terms IHterms|ind i u terms IHterms
    |ci p IHp c IHc brs IHbrs
    |proj u params s value IHparams IHvalue
    |m i IHm|m i IHm|primitive IHprimitive
    |s s' A IHA|A s' f IHA IHdomains IHf|ind value]
    using PCUICInduction.term_forall_list_ind in k |- *;
    cbn [PCUICAst.subst translate_term bind option_monad]; try reflexivity.
  all: try solve [apply fix_subst | apply cofix_subst].
  all: try rewrite ?IHA, ?IHB, ?IHbody, ?IHvalue, ?IHf, ?IHarg.
  all: try rewrite (subst_list _ IHterms k).
  all: try rewrite (subst_list _ IHparams k).
  all: try solve [repeat match goal with
    | |- context [translate Σ ?arg] => destruct (translate Σ arg)
    | |- context [map_option_out ?choices] => destruct (map_option_out choices)
    end; reflexivity].
  - destruct (Nat.leb k i) eqn:hle; cbn; rewrite hle; [|reflexivity].
    destruct (nth_error args (i - k)) as [arg|] eqn:harg.
    + destruct (All2_nth_error_Some (i - k) arg related harg)
        as [argE [hargE hterm]].
      now rewrite hargE, translate_term_lift, hterm.
    + apply (All2_nth_error_None (i - k) related) in harg.
      now rewrite harg, (All2_length related).
  - destruct IHp as [IHparams [IHindices [_ IHret]]].
    cbn [PCUICAst.map_predicate_k PCUICAst.pparams PCUICAst.pindices PCUICAst.preturn PCUICAst.pcontext PCUICAst.psort PCUICAst.puinst].
    rewrite (subst_list _ IHparams k), (subst_list _ IHindices k), IHret, IHc.
    rewrite map_map.
    erewrite sequence_map_commutes with
      (g := fun br => let* body := translate Σ br.(PCUICAst.bbody) in
        Some (map decl_name br.(PCUICAst.bcontext), body))
      (h := map_translated_branch_k (PElimAst.subst argsE) k).
    2: { eapply All_impl; [exact IHbrs|].
         intros br [_ IHbody]. cbn [PCUICAst.map_branch_k PCUICAst.bbody PCUICAst.bcontext].
         rewrite IHbody.
         destruct (translate Σ br.(PCUICAst.bbody)); simpl; unfold map_translated_branch_k; simpl; now rewrite ?length_map. }
    destruct (map_option_out (map (translate Σ) p.(PCUICAst.pparams))),
      (map_option_out (map (translate Σ) p.(PCUICAst.pindices))),
      (translate Σ p.(PCUICAst.preturn)), (translate Σ c),
      (map_option_out (map (fun br => let* body := translate Σ br.(PCUICAst.bbody) in
        Some (map decl_name br.(PCUICAst.bcontext), body)) brs)); try reflexivity.
    rewrite <- case_subst. unfold map_translated_predicate_k; simpl; now rewrite length_map.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    rewrite IHtype, IHdefault, (subst_list _ IHvalues k).
    destruct (translate Σ array_type), (translate Σ array_default),
      (map_option_out (map (translate Σ) array_value)); reflexivity.
Qed.

End Substitution.

End Lift.

Section Universes.
Context (Σ : PElimAst.PElimEnvironment.global_env_ext).

Definition map_translated_predicate_universes (v : Instance.t) (p : translated_predicate) :
    translated_predicate :=
  {| case_instance := subst_instance_instance v p.(case_instance);
     case_sort := subst_instance_sort v p.(case_sort);
     predicate_names := p.(predicate_names);
     case_parameters := map (PElimAst.subst_instance_constr v) p.(case_parameters);
     case_indices := map (PElimAst.subst_instance_constr v) p.(case_indices);
     case_return := PElimAst.subst_instance_constr v p.(case_return) |}.

Definition map_translated_branch_universes (v : Instance.t) (br : list aname * PElimAst.term) :
    list aname * PElimAst.term := (br.1, PElimAst.subst_instance_constr v br.2).

Hypothesis case_universes : forall v ci p c brs,
  translate_case Σ ci (map_translated_predicate_universes v p)
    (PElimAst.subst_instance_constr v c) (map (map_translated_branch_universes v) brs) =
  option_map (PElimAst.subst_instance_constr v) (translate_case Σ ci p c brs).
Hypothesis fix_universes : forall v m i,
  translate_fix Σ (map (map_def_su (subst_instance_sort v)
    (PCUICAst.subst_instance_constr v) (PCUICAst.subst_instance_constr v)) m) i =
  option_map (PElimAst.subst_instance_constr v) (translate_fix Σ m i).
Hypothesis cofix_universes : forall v m i,
  translate_cofix Σ (map (map_def_su (subst_instance_sort v)
    (PCUICAst.subst_instance_constr v) (PCUICAst.subst_instance_constr v)) m) i =
  option_map (PElimAst.subst_instance_constr v) (translate_cofix Σ m i).

Lemma translate_term_universes t v :
  translate Σ (PCUICAst.subst_instance_constr v t) =
  option_map (PElimAst.subst_instance_constr v) (translate Σ t).
Proof.
  assert (universe_list : forall args,
    All (fun arg => translate Σ (PCUICAst.subst_instance_constr v arg) =
      option_map (PElimAst.subst_instance_constr v) (translate Σ arg)) args ->
    map_option_out (map (translate Σ) (map (PCUICAst.subst_instance_constr v) args)) =
      option_map (map (PElimAst.subst_instance_constr v)) (map_option_out (map (translate Σ) args))).
  { intros args related. rewrite map_map. apply sequence_map_commutes.
    eapply All_impl; [exact related|]. intros arg IH. exact IH. }
  induction t as
    [i|name|i args IHargs|s
    |na sA sB A IHA B IHB |na sA sB A IHA B IHB body IHbody
    |na sA value IHvalue A IHA body IHbody B IHB
    |na sA sB A IHA B IHB f arg IHf IHarg
    |kn u|ind u args IHargs|ind i u args IHargs
    |ci p IHp c IHc brs IHbrs
    |proj u params s value IHparams IHvalue
    |m i IHm|m i IHm|primitive IHprimitive
    |s s' A IHA|A s' f IHA IHdomains IHf|ind value]
    using PCUICInduction.term_forall_list_ind;
    cbn [PCUICAst.subst_instance_constr translate_term bind option_monad]; try reflexivity.
  all: try solve [apply fix_universes | apply cofix_universes].
  all: try rewrite ?IHA, ?IHB, ?IHbody, ?IHvalue, ?IHf, ?IHarg.
  all: try rewrite (universe_list _ IHargs).
  all: try rewrite (universe_list _ IHparams).
  all: try solve [repeat match goal with
    | |- context [translate Σ ?arg] => destruct (translate Σ arg)
    | |- context [map_option_out ?choices] => destruct (map_option_out choices)
    end; reflexivity].
  - destruct IHp as [IHparams [IHindices [_ IHret]]].
    cbn [PCUICAst.map_predicate PCUICAst.pparams PCUICAst.pindices PCUICAst.preturn PCUICAst.pcontext PCUICAst.psort PCUICAst.puinst].
    rewrite (universe_list _ IHparams), (universe_list _ IHindices), IHret, IHc.
    rewrite map_map.
    erewrite sequence_map_commutes with
      (g := fun br => let* body := translate Σ br.(PCUICAst.bbody) in
        Some (map decl_name br.(PCUICAst.bcontext), body))
      (h := map_translated_branch_universes v).
    2: { eapply All_impl; [exact IHbrs|].
         intros br [_ IHbody]. cbn [PCUICAst.map_branch PCUICAst.bbody PCUICAst.bcontext].
         rewrite IHbody.
         destruct (translate Σ br.(PCUICAst.bbody)); simpl; unfold map_translated_branch_universes; simpl; now rewrite ?length_map. }
    destruct (map_option_out (map (translate Σ) p.(PCUICAst.pparams))),
      (map_option_out (map (translate Σ) p.(PCUICAst.pindices))),
      (translate Σ p.(PCUICAst.preturn)), (translate Σ c),
      (map_option_out (map (fun br => let* body := translate Σ br.(PCUICAst.bbody) in
        Some (map decl_name br.(PCUICAst.bcontext), body)) brs)); try reflexivity.
    rewrite <- case_universes. reflexivity.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. destruct IHprimitive as [IHtype [IHdefault IHvalues]].
    rewrite IHtype, IHdefault, (universe_list _ IHvalues).
    destruct (translate Σ array_type), (translate Σ array_default),
      (map_option_out (map (translate Σ) array_value)); reflexivity.
Qed.
End Universes.

End Translation.

Section Arity.
Context (translate_case : PElimAst.PElimEnvironment.global_env_ext ->
  BasicAst.case_info -> translated_predicate -> PElimAst.term ->
  list (list BasicAst.aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimAst.PElimEnvironment.global_env_ext ->
  BasicAst.mfixpoint Universes.sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PElimAst.PElimEnvironment.global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix Σ).

Lemma translate_context_sort_data Γ ΓE depth :
  DeclarationTranslation.translate_context (fun _ => trans) depth Γ = Some ΓE ->
  PCUICAst.PCUICEnvironment.context_assumptions Γ =
    PElimAst.PElimEnvironment.context_assumptions ΓE /\
  forall s, PCUICAst.PCUICEnvironment.it_sort_of_prod Γ s =
    PElimAst.PElimEnvironment.it_sort_of_prod ΓE s.
Proof.
  induction Γ as [|[name [body|] ty sd] Γ ih] in ΓE |- *;
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl
      decl_name decl_type decl_body decl_sort].
  all: try solve [intros h; injection h as <-; split; reflexivity].
  all: destruct (DeclarationTranslation.translate_context (fun _ => trans) depth Γ)
    as [ΓE'|] eqn:tail; [|cbn; discriminate].
  all: unfold DeclarationTranslation.translate_decl; cbn [decl_name decl_type decl_body decl_sort].
  all: destruct (trans ty) as [tyE|]; [|cbn; discriminate].
  - destruct (trans body) as [bodyE|]; [|cbn; discriminate].
    intros h. injection h as <-.
    destruct (ih _ eq_refl) as [count sorts].
    split.
    + exact count.
    + intro s. apply sorts.
  - intros h. injection h as <-.
    destruct (ih _ eq_refl) as [count sorts].
    split.
    + cbn. now f_equal.
    + intro s. apply sorts.
Qed.

(** Successful translation of an arity exposes the entire target telescope. *)
Lemma translate_arity_fold Γ s t tyE depth :
  trans (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn Γ s t) = Some tyE ->
  ∑ ΓE tE,
    DeclarationTranslation.translate_context (fun _ => trans) depth Γ = Some ΓE ×
    trans t = Some tE ×
    tyE = PElimAst.PElimEnvironment.it_mkProd_or_LetIn ΓE s tE.
Proof.
  induction Γ as [|[na [b|] A sd] Γ IH] in s, t, tyE |- *.
  - intros h. exists [], tyE. repeat split; assumption || reflexivity.
  - intros h.
    cbn [PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn
      PCUICAst.PCUICEnvironment.sort_of_prod_or_LetIn
      PCUICAst.PCUICEnvironment.mkProd_or_LetIn decl_body decl_name decl_sort decl_type] in h.
    change (trans (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn Γ s
      (PCUICAst.tLetIn na sd b A t (PCUICAst.tSort s))) = Some tyE) in h.
    destruct (IH s _ _ h) as [ΓE [inner [contextE [innerE ->]]]].
    cbn [translate_term bind option_monad] in innerE.
    destruct (trans b) as [bE|] eqn:translated_body; [|discriminate].
    destruct (trans A) as [AE|] eqn:translated_type; [|discriminate].
    destruct (trans t) as [tE|]; [|discriminate].
    injection innerE as <-.
    exists (PElimAst.PElimEnvironment.vdef na sd bE AE :: ΓE), tE. repeat split.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl
      decl_name decl_type decl_body decl_sort]. rewrite contextE.
    unfold DeclarationTranslation.translate_decl. cbn [decl_name decl_type decl_body decl_sort].
    try rewrite translated_type; try rewrite translated_body; reflexivity.
  - intros h.
    change (trans (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn Γ
      (Universes.Sort.sort_of_product sd s)
      (PCUICAst.tProd na sd s A t)) = Some tyE) in h.
    destruct (IH _ _ _ h) as [ΓE [inner [contextE [innerE ->]]]].
    cbn [translate_term bind option_monad] in innerE.
    destruct (trans A) as [AE|] eqn:translated_type; [|discriminate].
    destruct (trans t) as [tE|]; [|discriminate].
    injection innerE as <-.
    exists (PElimAst.PElimEnvironment.vass na sd AE :: ΓE), tE. repeat split.
    cbn [DeclarationTranslation.translate_context DeclarationTranslation.translate_decl
      decl_name decl_type decl_body decl_sort]. rewrite contextE.
    unfold DeclarationTranslation.translate_decl. cbn [decl_name decl_type decl_body decl_sort].
    try rewrite translated_type; try rewrite translated_body; reflexivity.
Qed.

End Arity.

Section ApplicationSpines.
Context (translate_case : PElimAst.PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimAst.PElimEnvironment.global_env_ext ->
  mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PElimAst.PElimEnvironment.global_env_ext).
Local Abbreviation translate := (translate_term translate_case translate_fix translate_cofix Σ).

(** The application annotations are translated in the same way as their
    occurrences on individual [tApp] nodes. *)
Definition translate_app_annot (annotation : PCUICAst.app_annot) : option PElimAst.app_annot :=
  let* domain := translate annotation.(PCUICAst.aa_dom) in
  let* codomain := translate annotation.(PCUICAst.aa_cod) in
  let* argument := translate annotation.(PCUICAst.aa_arg) in
  Some (PElimAst.mk_app_annot annotation.(PCUICAst.aa_name)
    annotation.(PCUICAst.aa_sdom) annotation.(PCUICAst.aa_scod) domain codomain argument).

Lemma translate_mkApps head headE annotations annotationsE :
  translate head = Some headE ->
  map_option_out (map translate_app_annot annotations) = Some annotationsE ->
  translate (PCUICAst.mkApps head annotations) =
    Some (PElimAst.mkApps headE annotationsE).
Proof.
  induction annotations as [|annotation annotations ih] in head, headE, annotationsE |- *.
  - cbn. intros translated empty. now injection empty as <-.
  - cbn [PCUICAst.mkApps List.map map_option_out].
    destruct (translate_app_annot annotation) as [annotationE|] eqn:annotation_at;
      [|discriminate].
    destruct (map_option_out (map translate_app_annot annotations)) as [tailE|];
      [|discriminate].
    intros head_at applications. injection applications as <-.
    cbn [PElimAst.mkApps]. apply ih; [|reflexivity].
    unfold translate_app_annot in annotation_at.
    destruct annotation as [na sA sB A B a].
    cbn in annotation_at |- *.
    destruct (translate A), (translate B), (translate a);
      try discriminate.
    inversion annotation_at. now rewrite head_at.
Qed.

Lemma translate_app_annot_argument source target :
  translate_app_annot source = Some target ->
  target.(PElimAst.aa_scod) = source.(PCUICAst.aa_scod) ×
  translate source.(PCUICAst.aa_arg) = Some target.(PElimAst.aa_arg).
Proof.
  unfold translate_app_annot.
  destruct (translate source.(PCUICAst.aa_dom)); [|discriminate].
  destruct (translate source.(PCUICAst.aa_cod)); [|discriminate].
  destruct (translate source.(PCUICAst.aa_arg)); [|discriminate].
  intros h. now injection h as <-.
Qed.

Lemma translate_mkApps_inv annotations head out :
  translate (PCUICAst.mkApps head annotations) = Some out ->
  ∑ annotationsE headE,
    map_option_out (map translate_app_annot annotations) = Some annotationsE ×
    translate head = Some headE ×
    out = PElimAst.mkApps headE annotationsE.
Proof.
  induction annotations as [|annot annotations ih] in head, out |- *.
  - cbn. intros translated. exists [], out. repeat split; assumption.
  - cbn [PCUICAst.mkApps]. intros translated.
    destruct (ih _ _ translated) as [tailE [appliedE [tail_at [application_at result]]]].
    destruct annot as [na sA sB A B a].
    change ((let* AE := translate A in let* BE := translate B in
      let* headE := translate head in let* aE := translate a in
      Some (PElimAst.tApp na sA sB AE BE headE aE)) = Some appliedE) in application_at.
    destruct (translate A) as [AE|] eqn:type_at; [|discriminate].
    destruct (translate B) as [BE|] eqn:codomain_at; [|discriminate].
    destruct (translate head) as [headE|] eqn:head_at; [|discriminate].
    destruct (translate a) as [aE|] eqn:arg_at; [|discriminate].
    injection application_at as <-.
    exists (PElimAst.mk_app_annot na sA sB AE BE aE :: tailE), headE.
    split.
    + assert (annot_at : translate_app_annot (PCUICAst.mk_app_annot na sA sB A B a) =
        Some (PElimAst.mk_app_annot na sA sB AE BE aE)).
      { unfold translate_app_annot. cbn. now rewrite type_at, codomain_at, arg_at. }
      cbn [map map_option_out]. now rewrite annot_at, tail_at.
    + split; [reflexivity|exact result].
Qed.
End ApplicationSpines.

Section TelescopeProducts.
Context (translate_case : PElimAst.PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimAst.PElimEnvironment.global_env_ext ->
  mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PElimAst.PElimEnvironment.global_env_ext).
Local Abbreviation translate := (translate_term translate_case translate_fix translate_cofix Σ).

Lemma translate_it_mkProd_or_LetIn Δ ΔE depth t tE s :
  DeclarationTranslation.translate_context (fun _ => translate) depth Δ = Some ΔE ->
  translate t = Some tE ->
  translate (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn Δ s t) =
  Some (PElimAst.PElimEnvironment.it_mkProd_or_LetIn ΔE s tE).
Proof.
  induction Δ as [|[na [value|] A sd] Δ ih] in ΔE, t, tE, s |- *.
  all: try solve [cbn; intros translated body; now injection translated as <-].
  all: cbn [DeclarationTranslation.translate_context].
  all: destruct (DeclarationTranslation.translate_context (fun _ => translate) depth Δ)
    as [tail|]; [|discriminate].
  all: unfold DeclarationTranslation.translate_decl.
  all: cbn [decl_name decl_type decl_body decl_sort].
  all: destruct (translate A) as [AE|] eqn:domain_at; [|discriminate].
  - destruct (translate value) as [valueE|] eqn:value_at; [|cbn; discriminate].
    cbn. intros translated body_at. injection translated as <-.
    change (translate (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn Δ s
      (PCUICAst.tLetIn na sd value A t (PCUICAst.tSort s))) =
      Some (PElimAst.PElimEnvironment.it_mkProd_or_LetIn tail s
        (PElimAst.tLetIn na sd valueE AE tE (PElimAst.tSort s)))).
    apply ih; [reflexivity|]. cbn. now rewrite domain_at, value_at, body_at.
  - intros translated body_at. injection translated as <-.
    change (translate (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn Δ
      (Sort.sort_of_product sd s) (PCUICAst.tProd na sd s A t)) =
      Some (PElimAst.PElimEnvironment.it_mkProd_or_LetIn tail
        (Sort.sort_of_product sd s) (PElimAst.tProd na sd s AE tE))).
    apply ih; [reflexivity|]. cbn. now rewrite domain_at, body_at.
Qed.

End TelescopeProducts.

Module ContextLemmas := EnvironmentTranslationLemmas
  PCUICAst.PCUICTerm PCUICAst.PCUICEnvironment PElimAst.PElimTerm PElimAst.PElimEnvironment.

Section TelescopeSubstitution.
Context (translate_case : PElimAst.PElimEnvironment.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : PElimAst.PElimEnvironment.global_env_ext ->
  mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : PElimAst.PElimEnvironment.global_env_ext).
Local Abbreviation translate := (translate_term translate_case translate_fix translate_cofix Σ).
Local Abbreviation translate_context_at := (DeclarationTranslation.translate_context (fun _ => translate)).

Lemma translate_context_rev Δ ΔE depth :
  translate_context_at depth Δ = Some ΔE ->
  translate_context_at depth (List.rev Δ) = Some (List.rev ΔE).
Proof.
  intro translated.
  apply (ContextLemmas.translate_context_declarations _ _ _ _).2.
  apply All2_rev.
  exact ((ContextLemmas.translate_context_declarations _ depth _ _).1 translated).
Qed.

(** The telescope uses the term substitution at each declaration's cutoff. *)
Lemma translate_subst_telescope args argsE k Δ ΔE depth :
  (forall t n, translate (PCUICAst.subst args n t) =
    option_map (PElimAst.subst argsE n) (translate t)) ->
  translate_context_at depth Δ = Some ΔE ->
  translate_context_at depth (PCUICAst.PCUICEnvironment.subst_telescope args k Δ) =
    Some (PElimAst.PElimEnvironment.subst_telescope argsE k ΔE).
Proof.
  intros commute translated.
  apply ContextLemmas.translate_context_mapi; [|exact translated].
  intros [name [body|] A s] dE i found;
    unfold ContextLemmas.Translation.translate_decl in found;
    cbn [decl_name decl_type decl_body decl_sort] in found;
    destruct (translate A) as [AE|] eqn:type_at; [|discriminate| |discriminate].
  - destruct (translate body) as [bodyE|] eqn:body_at; [|discriminate].
    injection found as <-.
    unfold ContextLemmas.Translation.translate_decl, map_decl.
    cbn [decl_name decl_type decl_body decl_sort].
    rewrite commute, type_at. cbn [option_map].
    now rewrite commute, body_at.
  - injection found as <-.
    unfold ContextLemmas.Translation.translate_decl, map_decl.
    cbn [decl_name decl_type decl_body decl_sort].
    now rewrite commute, type_at.
Qed.

Lemma translate_context_universes u Δ ΔE depth :
  (forall t, translate (PCUICAst.subst_instance_constr u t) =
    option_map (PElimAst.subst_instance_constr u) (translate t)) ->
  translate_context_at depth Δ = Some ΔE ->
  translate_context_at depth (subst_instance u Δ) = Some (subst_instance u ΔE).
Proof.
  intros commute translated.
  change (translate_context_at depth (List.map (subst_instance u) Δ) =
    Some (List.map (subst_instance u) ΔE)).
  rewrite <- !mapi_cst_map.
  apply ContextLemmas.translate_context_mapi; [|exact translated].
  intros [name [body|] A s] dE i found;
    unfold ContextLemmas.Translation.translate_decl in found;
    cbn [decl_name decl_type decl_body decl_sort] in found;
    destruct (translate A) as [AE|] eqn:type_at; [|discriminate| |discriminate].
  - destruct (translate body) as [bodyE|] eqn:body_at; [|discriminate].
    injection found as <-.
    unfold ContextLemmas.Translation.translate_decl.
    change ((let* typeE := translate (PCUICAst.subst_instance_constr u A) in
      let* value := option_map Some (translate (PCUICAst.subst_instance_constr u body)) in
      Some {| decl_name := name; decl_body := value; decl_type := typeE;
              decl_sort := subst_instance_sort u s |}) =
      Some (PElimAst.PElimEnvironment.vdef name (subst_instance_sort u s)
        (PElimAst.subst_instance_constr u bodyE) (PElimAst.subst_instance_constr u AE))).
    now rewrite !commute, type_at, body_at.
  - injection found as <-.
    unfold ContextLemmas.Translation.translate_decl.
    change ((let* typeE := translate (PCUICAst.subst_instance_constr u A) in
      Some {| decl_name := name; decl_body := None; decl_type := typeE;
              decl_sort := subst_instance_sort u s |}) =
      Some (PElimAst.PElimEnvironment.vass name (subst_instance_sort u s)
        (PElimAst.subst_instance_constr u AE))).
    now rewrite commute, type_at.
Qed.

Lemma translate_context_vass Γ ΓE na s A AE :
  translate_context_at 0 Γ = Some ΓE ->
  translate A = Some AE ->
  translate_context_at 0 (PCUICAst.PCUICEnvironment.vass na s A :: Γ) =
    Some (PElimAst.PElimEnvironment.vass na s AE :: ΓE).
Proof.
  intros context_at type_at.
  cbn [DeclarationTranslation.translate_context].
  rewrite context_at. unfold DeclarationTranslation.translate_decl.
  cbn. now rewrite type_at.
Qed.

Lemma translate_context_vdef Γ ΓE na s value valueE A AE :
  translate_context_at 0 Γ = Some ΓE ->
  translate value = Some valueE ->
  translate A = Some AE ->
  translate_context_at 0 (PCUICAst.PCUICEnvironment.vdef na s value A :: Γ) =
    Some (PElimAst.PElimEnvironment.vdef na s valueE AE :: ΓE).
Proof.
  intros context_at value_at type_at.
  cbn [DeclarationTranslation.translate_context].
  rewrite context_at. unfold DeclarationTranslation.translate_decl.
  cbn. now rewrite type_at, value_at.
Qed.

End TelescopeSubstitution.

From Stdlib Require Import ssreflect.

Module CaseSource := PCUICAst.PCUICEnvironment.
Module CaseTarget := PElimAst.PElimEnvironment.

Section AnnotatedTelescope.
Context (translate_case : CaseTarget.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : CaseTarget.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : CaseTarget.global_env_ext).
Local Abbreviation translate := (translate_term translate_case translate_fix translate_cofix Σ).
Local Abbreviation related := (fun t tE => translate t = Some tE).
Local Abbreviation related_decl :=
  (fun d dE => DeclarationTranslation.translate_decl (fun _ => translate) 0 d = Some dE).
Context (commute_subst : forall args argsE k t, All2 related args argsE ->
  translate (PCUICAst.subst args k t) = option_map (PElimAst.subst argsE k) (translate t)).

Lemma translate_telescope_sort Δ ΔE s :
  All2 related_decl Δ ΔE -> CaseSource.it_sort_of_prod Δ s = CaseTarget.it_sort_of_prod ΔE s.
Proof.
  intro declarations. induction declarations as [|[na [value|] A sd] dE Δ ΔE decl rest ih] in s |- *; [reflexivity| |].
  all: unfold DeclarationTranslation.translate_decl in decl.
  all: cbn [decl_name decl_type decl_body decl_sort] in decl.
  all: destruct (translate A) as [AE|] eqn:domain; [|discriminate].
  all: cbn [bind] in decl.
  - destruct (translate value) as [valueE|] eqn:body; [|discriminate].
    injection decl as <-. exact (ih s).
  - injection decl as <-. exact (ih (Sort.sort_of_product sd s)).
Qed.

(** Translate a lambda telescope, including the zeta-instantiated result
    annotation left by each let binder. *)
Lemma translate_annotated_lambda Δ ΔE T TE s body bodyE :
  All2 related_decl Δ ΔE ->
  related T TE -> related body bodyE ->
  related (CaseSource.it_mkLambda_or_LetIn Δ T s body)
    (CaseTarget.it_mkLambda_or_LetIn ΔE TE s bodyE).
Proof.
  intro declarations. induction declarations as [|[na [value|] A sd] dE Δ ΔE decl rest ih]
    in T, TE, s, body, bodyE |- *; [cbn; auto| |].
  all: unfold DeclarationTranslation.translate_decl in decl.
  all: cbn [decl_name decl_type decl_body decl_sort] in decl.
  all: destruct (translate A) as [AE|] eqn:domain; [|discriminate].
  all: cbn [bind] in decl.
  - destruct (translate value) as [valueE|] eqn:value_at; [|discriminate].
    injection decl as <-. intros type_at body_at.
    change (related (CaseSource.it_mkLambda_or_LetIn Δ (PCUICAst.subst [value] 0 T) s
      (PCUICAst.tLetIn na sd value A body T))
      (CaseTarget.it_mkLambda_or_LetIn ΔE (PElimAst.subst [valueE] 0 TE) s
        (PElimAst.tLetIn na sd valueE AE bodyE TE))).
    apply ih.
    + assert (substitutions : All2 related [value] [valueE]) by (now constructor).
      now rw (commute_subst [value] [valueE] 0 T substitutions) type_at.
    + cbn. now rw domain value_at body_at type_at.
  - injection decl as <-. intros type_at body_at.
    change (related (CaseSource.it_mkLambda_or_LetIn Δ (PCUICAst.tProd na sd s A T)
      (Sort.sort_of_product sd s) (PCUICAst.tLambda na sd s A T body))
      (CaseTarget.it_mkLambda_or_LetIn ΔE (PElimAst.tProd na sd s AE TE)
        (Sort.sort_of_product sd s) (PElimAst.tLambda na sd s AE TE bodyE))).
    apply ih; cbn; now rw domain type_at ?body_at.
Qed.

(** Translate the domain and codomain annotation computed at each
    application, after substituting the preceding telescope arguments. *)
Lemma translate_annotated_spine Δ ΔE T TE s args argsE σ σE :
  All2 related_decl Δ ΔE ->
  All2 related args argsE ->
  All2 related σ σE ->
  related T TE ->
  map_option_out (map (translate_app_annot translate_case translate_fix translate_cofix Σ)
    (CaseSource.app_spine_tel Δ s T σ args)) =
  Some (CaseTarget.app_spine_tel ΔE s TE σE argsE).
Proof.
  intro declarations. induction declarations as [|[na [value|] A sd] dE Δ ΔE decl rest ih]
    in args, argsE, σ, σE |- *; [reflexivity| |].
  all: unfold DeclarationTranslation.translate_decl in decl.
  all: cbn [decl_name decl_type decl_body decl_sort] in decl.
  all: destruct (translate A) as [AE|] eqn:domain; [|discriminate].
  all: cbn [bind] in decl.
  - destruct (translate value) as [valueE|] eqn:value_at; [|discriminate].
    injection decl as <-. intros arguments substitutions type_at. cbn [CaseSource.app_spine_tel CaseTarget.app_spine_tel].
    apply ih; [exact arguments| |exact type_at].
    constructor; [|exact substitutions]. now rw (commute_subst σ σE 0 value substitutions) value_at.
  - injection decl as <-. intros arguments substitutions type_at.
    destruct arguments as [|a aE args argsE arg_at arguments]; [reflexivity|].
    cbn [CaseSource.app_spine_tel CaseTarget.app_spine_tel decl_name decl_sort decl_body decl_type map].
    assert (sort_at : CaseSource.it_sort_of_prod (List.rev Δ) s =
      CaseTarget.it_sort_of_prod (List.rev ΔE) s).
    { apply translate_telescope_sort. now apply All2_rev. }
    assert (product_at : related (CaseSource.it_mkProd_or_LetIn (List.rev Δ) s T)
      (CaseTarget.it_mkProd_or_LetIn (List.rev ΔE) s TE)).
    { eapply translate_it_mkProd_or_LetIn; [|exact type_at].
      apply (ContextLemmas.translate_context_declarations translate 0 _ _).2.
      now apply All2_rev. }
    assert (annot_at : translate_app_annot translate_case translate_fix translate_cofix Σ
      (PCUICAst.mk_app_annot na sd (CaseSource.it_sort_of_prod (List.rev Δ) s)
        (PCUICAst.subst σ 0 A)
        (PCUICAst.subst σ 1 (CaseSource.it_mkProd_or_LetIn (List.rev Δ) s T)) a) =
      Some (PElimAst.mk_app_annot na sd (CaseTarget.it_sort_of_prod (List.rev ΔE) s)
        (PElimAst.subst σE 0 AE)
        (PElimAst.subst σE 1 (CaseTarget.it_mkProd_or_LetIn (List.rev ΔE) s TE)) aE)).
    { unfold translate_app_annot. cbn [PCUICAst.aa_dom PCUICAst.aa_cod PCUICAst.aa_arg
        PCUICAst.aa_name PCUICAst.aa_sdom PCUICAst.aa_scod].
      now rw (commute_subst σ σE 0 A substitutions)
        (commute_subst σ σE 1 _ substitutions) domain product_at arg_at sort_at. }
    rw annot_at. cbn [map_option_out].
    now rw (ih _ _ _ _ arguments (All2_cons arg_at substitutions) type_at).
Qed.

(** The source result type is the predicate abstracted over the instantiated
    index and scrutinee context, applied with that context's annotations. *)
Lemma translate_case_result Δ ΔE p bodyE indices indicesE scrutinee scrutineeE :
  All2 related_decl Δ ΔE ->
  related p.(PCUICAst.preturn) bodyE ->
  All2 related indices indicesE ->
  related scrutinee scrutineeE ->
  let s := p.(PCUICAst.psort) in
  related (PCUICCumulativitySpec.case_type Δ p indices scrutinee)
    (PElimAst.mkApps (CaseTarget.it_mkLambda_or_LetIn ΔE (PElimAst.tSort s) (Sort.super s) bodyE)
      (CaseTarget.app_spine ΔE (Sort.super s) (PElimAst.tSort s) (indicesE ++ [scrutineeE]))).
Proof.
  intros declarations body_at indices_at scrutinee_at s.
  unfold PCUICCumulativitySpec.case_type, PCUICCumulativitySpec.case_motive,
    CaseSource.app_spine, CaseTarget.app_spine.
  apply translate_mkApps.
  - apply translate_annotated_lambda; try assumption. reflexivity.
  - apply translate_annotated_spine.
    + now apply All2_rev.
    + apply All2_app; [exact indices_at|now constructor].
    + constructor.
    + reflexivity.
Qed.

End AnnotatedTelescope.

Section BoundedCaseInversion.
Import PCUICAst PCUICEnvironment PCUICLookup PCUICEnvTyping.
Import PCUICCases PCUICCumulativitySpec PCUICTyping PCUICCumulSize PCUICGlobalEnv.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

(** A case typing can end in conversion rules. The syntax-directed case
    beneath them gives the scrutinee at the case's own parameters and indices. *)
Lemma inversion_case_bounded Γ ci p c brs T (derivation : typing Σ Γ (tCase ci p c brs) T) :
  ∑ mib idecl indices ps,
    let predctx := case_predicate_context ci.(ci_ind) mib idecl p in
    declared_inductive Σ ci.(ci_ind) mib idecl ×
    (∑ sides : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                 mib idecl indices predctx, csc_size (@typing_size' cf gc) sides < typing_size' derivation) ×
    (∑ scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)),
       typing_size' scrutinee < typing_size' derivation) ×
    (∑ result : typing Σ Γ (case_type predctx p indices c) (tSort ps),
       typing_size' result < typing_size' derivation).
Proof.
  depind derivation.
  1: { exists mdecl, idecl, indices, ps.
    split; [exact d|]. repeat split.
    + exists c0. cbn. lia.
    + exists derivation2. cbn. lia.
    + exists derivation3. cbn. lia. }
  all: destruct IHderivation1
    as [mib [idecl [indices [ps [declared [[sides sides_small]
      [[scrutinee scrutinee_small] [result result_small]]]]]]]].
  all: exists mib, idecl, indices, ps; split; [exact declared|]; repeat split.
  all: first [exists sides; cbn; lia
             |exists scrutinee; cbn; lia
             |exists result; cbn; lia].
Qed.

(** Use the stored indices and sort, and the block already selected by the
    comparison, to pin down the judgments needed by the induction hypothesis. *)
Lemma inversion_case_bounded_at_declaration {pc : PositivityCriterion}
    (formed : wf Σ.1) Γ ci p c brs T mib idecl
    (derivation : typing Σ Γ (tCase ci p c brs) T) :
  declared_inductive Σ ci.(ci_ind) mib idecl ->
  let predctx := case_predicate_context ci.(ci_ind) mib idecl p in
  (∑ sides : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
               mib idecl p.(pindices) predctx, csc_size (@typing_size' cf gc) sides < typing_size' derivation) ×
  (∑ scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))),
     typing_size' scrutinee < typing_size' derivation) ×
  (∑ result : typing Σ Γ (case_type predctx p p.(pindices) c) (tSort p.(psort)),
     typing_size' result < typing_size' derivation).
Proof.
  intros declared predctx.
  destruct (inversion_case_bounded _ _ _ _ _ _ derivation)
    as [mib' [idecl' [indices [ps [declared' [[sides sides_small] rest]]]]]].
  pose proof (declared_inductive_to_gen (wfΣ := formed) declared) as found.
  pose proof (declared_inductive_to_gen (wfΣ := formed) declared') as found'.
  destruct (declared_inductive_inj found found') as [<- <-].
  assert (aligned : indices = p.(pindices) /\ ps = p.(psort)).
  { destruct sides. split; symmetry; assumption. }
  destruct aligned as [-> ->]. now split; [exists sides|].
Qed.
End BoundedCaseInversion.

Section MovableTelescope.
Context (translate_case : CaseTarget.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : CaseTarget.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : CaseTarget.global_env_ext).
Local Abbreviation translate := (translate_term translate_case translate_fix translate_cofix Σ).

Local Abbreviation source_erase := PCUICEraseAnnotations.erase_annotations.
Local Abbreviation target_erase := PElimCumulativitySpec.InductiveMovability.erase_annotations.
Local Abbreviation source_entry := PCUICCumulativitySpec.entry_movable.
Local Abbreviation source_tel := PCUICCumulativitySpec.movable_tel.
Local Abbreviation source_other := PCUICCumulativitySpec.other_entry.

(** Interpret the erased shapes accepted by the movable telescope check. *)
Local Definition movable_erased_entry (t : PCUICAst.term) : option PElimAst.term :=
  match t with
  | PCUICAst.tRel j => Some (PElimAst.tRel j)
  | PCUICAst.tSort s => Some (PElimAst.tSort s)
  | PCUICAst.tInd ind u [] => Some (PElimAst.tInd ind u [])
  | PCUICAst.tConstruct ind k u [] => Some (PElimAst.tConstruct ind k u [])
  | PCUICAst.tProd na _ _ (PCUICAst.tRel j) (PCUICAst.tSort s) =>
      Some (PElimAst.tProd na sProp sProp (PElimAst.tRel j) (PElimAst.tSort s))
  | _ => None
  end.

Local Lemma translate_movable_erased_entry t tP entry :
  movable_erased_entry (source_erase t) = Some entry ->
  translate t = Some tP ->
  target_erase tP = entry.
Proof.
  induction t in tP, entry |- *;
    cbn [source_erase movable_erased_entry translate_term bind option_monad];
    try discriminate.
  - intros [= <-] [= <-]. reflexivity.
  - intros [= <-] [= <-]. reflexivity.
  - destruct (translate t) as [child|] eqn:translated;
      [|intros; discriminate].
    intros shape [= <-]. cbn [target_erase]. eapply IHt; eauto.
  - destruct (source_erase t1) eqn:domain_shape; try discriminate.
    destruct (source_erase t2) eqn:codomain_shape; try discriminate.
    destruct (translate t1) as [domain|] eqn:translated_domain;
      [|intros; discriminate].
    destruct (translate t2) as [codomain|] eqn:translated_codomain;
      [|intros; discriminate].
    intros [= <-] [= <-].
    cbn [target_erase]. f_equal.
    + eapply IHt1; eauto.
    + eapply IHt2; eauto.
  - destruct args; cbn; try discriminate. intros [= <-] [= <-]. reflexivity.
  - destruct args; cbn; try discriminate. intros [= <-] [= <-]. reflexivity.
  - destruct (translate t1) as [arity|] eqn:translated_arity;
      [|intros; discriminate].
    destruct (translate t2) as [child|] eqn:translated_child;
      [|intros; discriminate].
    intros shape [= <-]. cbn [target_erase]. eapply IHt2; eauto.
Qed.

(** An earlier sort entry remains a sort at the same de Bruijn position. *)
Local Definition movable_prefix (pre : list PCUICAst.term) (preP : list PElimAst.term) :=
  forall index s, nth_error pre index = Some (PCUICAst.tSort s) ->
  nth_error preP index = Some (PElimAst.tSort s).

Local Lemma translate_movable_entry pre preP t tP :
  movable_prefix pre preP ->
  translate t = Some tP ->
  source_entry pre t = true ->
  PElimCumulativitySpec.InductiveMovability.entry_movable preP tP = true ×
  PElimCumulativitySpec.InductiveMovability.other_entry tP = source_other t.
Proof.
  intros prefix translated movable.
  unfold source_entry in movable.
  destruct (source_erase t) eqn:erased; cbn in movable; try discriminate.
  all: repeat match type of movable with
    | context [match ?raw with _ => _ end] =>
      is_var raw;
      lazymatch type of raw with
      | PCUICAst.term => destruct raw; cbn in movable; try discriminate
      | list PCUICAst.term => destruct raw; cbn in movable; try discriminate
      end
    end.
  all: pose proof (translate_movable_erased_entry t tP _
    ltac:(rewrite erased; reflexivity) translated) as erasedP.
  all: unfold PElimCumulativitySpec.InductiveMovability.entry_movable, PElimCumulativitySpec.InductiveMovability.other_entry,
    source_other; rw erased erasedP; cbn in *.
  all: split; [|reflexivity]; try assumption.
  all: match type of movable with
    | context [nth_error ?entries ?index] =>
      destruct (nth_error entries index) as [entry|] eqn:selected; [|discriminate];
      destruct entry; try discriminate;
      now rewrite (prefix _ _ selected)
    end.
Qed.

Lemma translate_movable_telescope context contextP :
  translate_context translate_case translate_fix translate_cofix Σ context = Some contextP ->
  source_tel [] context = true ->
  PElimCumulativitySpec.InductiveMovability.movable_tel [] contextP = true ×
  All2 (fun decl declP =>
    PElimCumulativitySpec.InductiveMovability.other_entry declP.(decl_type) = source_other decl.(decl_type))
    context contextP.
Proof.
  intros translated.
  pose proof ((ContextLemmas.translate_context_declarations
    translate 0 _ _).1 translated) as related.
  clear translated.
  assert (empty_prefix : movable_prefix [] []).
  { intros index. destruct index; discriminate. }
  generalize empty_prefix. generalize (@nil PElimAst.term) as preP.
  generalize (@nil PCUICAst.term) as pre.
  induction related as [|decl declP tail tailP head rest IH];
    intros pre preP prefix movable; [split; [reflexivity|constructor]|].
  destruct decl as [na [value|] ty sd]; [discriminate|].
  change ((let* tyP := translate ty in Some (CaseTarget.vass na sd tyP)) =
    Some declP) in head.
  destruct (translate ty) as [tyP|] eqn:translated_type; cbn [bind option_monad] in head; [|discriminate].
  injection head as <-.
  cbn [source_tel decl_body decl_type] in movable.
  apply andb_true_iff in movable as [movable_head movable_tail].
  destruct (translate_movable_entry pre preP _ _ prefix translated_type movable_head)
    as [movable_headP other].
  assert (prefix_cons : movable_prefix (source_erase ty :: pre)
    (target_erase tyP :: preP)).
  { intros [|index] s selected; [|exact (prefix index s selected)].
    cbn in *. injection selected as selected.
    f_equal. eapply translate_movable_erased_entry; [|exact translated_type].
    now rewrite selected. }
  destruct (IH _ _ prefix_cons movable_tail) as [movable_tailP tail_other].
  split.
  - cbn [PElimCumulativitySpec.InductiveMovability.movable_tel].
    now rw movable_headP movable_tailP.
  - now constructor.
Qed.

(** A constructor-free block's movability is determined by its parameter and
    index telescopes once coinduction and projections have been excluded. *)
Lemma translate_empty_ind_movable ind mib mibE idecl ideclE :
  translate_context translate_case translate_fix translate_cofix Σ
    (List.rev (idecl.(CaseSource.ind_indices) ++ mib.(CaseSource.ind_params))) =
    Some (List.rev (ideclE.(CaseTarget.ind_indices) ++ mibE.(CaseTarget.ind_params))) ->
  #|idecl.(CaseSource.ind_indices)| = #|ideclE.(CaseTarget.ind_indices)| ->
  mib.(CaseSource.ind_finite) = mibE.(CaseTarget.ind_finite) ->
  idecl.(CaseSource.ind_ctors) = [] ->
  ideclE.(CaseTarget.ind_ctors) = [] ->
  ideclE.(CaseTarget.ind_projs) = [] ->
  PCUICCumulativitySpec.ind_movable ind mib idecl = true ->
  PElimCumulativitySpec.InductiveMovability.ind_movable ind mibE ideclE = true.
Proof.
  intros telescope same_length finite empty emptyE projectionsE movable.
  unfold PCUICCumulativitySpec.ind_movable, PCUICCumulativitySpec.eta_record in movable.
  rw empty in movable.
  cbn in movable.
  destruct mib.(CaseSource.ind_finite) eqn:finiteness; try discriminate.
  all: destruct idecl.(CaseSource.ind_projs) eqn:projections; try discriminate.
  all: apply andb_true_iff in movable as [movable _];
    apply andb_true_iff in movable as [movable other_indices].
  all: destruct (translate_movable_telescope _ _ telescope movable)
    as [movableE other_entries].
  all: apply All2_rev in other_entries; rw !rev_involutive in other_entries.
  all: destruct (All2_app_inv _ _ _ _ _ _ _ same_length other_entries)
    as [related_indices _].
  all: assert (other_indicesE : forallb
    (fun decl => PElimCumulativitySpec.InductiveMovability.other_entry decl.(decl_type))
    ideclE.(CaseTarget.ind_indices) = true).
  all: try solve [
    clear -related_indices other_indices;
    induction related_indices; cbn in *; [reflexivity|];
    apply andb_true_iff in other_indices as [head tail];
    rw r head; cbn; now apply IHrelated_indices].
  all: unfold PElimCumulativitySpec.InductiveMovability.ind_movable, PElimEnvironmentTyping.eta_record;
    rw emptyE projectionsE -finite; try rw finiteness; cbn;
    now rw movableE other_indicesE.
Qed.

End MovableTelescope.

Section ArgumentLifts.
Context (translate_case : CaseTarget.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : CaseTarget.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : CaseTarget.global_env_ext).
Local Abbreviation translate := (translate_term translate_case translate_fix translate_cofix Σ).

(** A structural universe lift remains the same kind of lift after translation. *)
Lemma translate_argument_lifts args args' argsP argsP' :
  All2 PCUICCumulativitySpec.up_shape args args' ->
  map_option_out (map (translate) args) = Some argsP ->
  map_option_out (map (translate) args') = Some argsP' ->
  All2 PElimCumulativitySpec.up_shape argsP argsP'.
Proof.
  induction 1 as [|arg arg' args args' shape rest IH] in argsP, argsP' |- *; cbn.
  - intros [= <-] [= <-]. constructor.
  - destruct (translate arg) as [value|] eqn:translated;
      [|discriminate].
    destruct (translate arg') as [value'|] eqn:translated';
      [|discriminate].
    destruct (map_option_out (map (translate) args))
      as [tail|] eqn:translated_tail; [|discriminate].
    destruct (map_option_out (map (translate) args'))
      as [tail'|] eqn:translated_tail'; [|discriminate].
    intros [= <-] [= <-]. constructor; [|now apply IH].
    destruct shape as [a|s s' a|T s' a].
    + rewrite translated in translated'. injection translated' as <-. constructor.
    + cbn [translate_term bind option_monad] in translated'.
      rewrite translated in translated'. injection translated' as <-. constructor.
    + cbn [translate_term bind option_monad] in translated'.
      destruct (translate T); [|discriminate].
      rewrite translated in translated'. injection translated' as <-. constructor.
Qed.

End ArgumentLifts.
