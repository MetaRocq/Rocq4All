(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelFix ModelAbsSyntax.

(** * Replacing recursive calls, semantically, relative to typing

    [ModelFix.abstract_sem] replaces every call by its induction hypothesis
    at every assignment of the variables.  For a recursive family of
    propositions the two differ at arguments outside their domains, so the
    replacement is only sound where the arguments are typed.  This file
    states the typed replacement property [PabsT0] and the facts its proof
    needs. *)

Module ModelAbsTyped (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Import L.

Set Default Goal Selector "!".

(** ** The model ignores the annotations [erase] forgets *)

Lemma interp_erase_box g v t : Box (forall γ, interp g v γ (erase t) ≡ interp g v γ t).
Proof.
  induction t using term_forall_list_ind; constructor; intros γ; cbn [erase]; try reflexivity.
  - (* tProd *)
    destruct IHt1 as [IHt1], IHt2 as [IHt2]. cbn [interp].
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
    + apply setPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
  - (* tLambda *)
    destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (IHt1 γ)|intros a _; apply IHt3].
  - (* tLetIn *)
    destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn [interp].
    refine (trans (IHt3 _) _). apply interp_ext. intros [|i]; [exact (IHt1 γ)|reflexivity].
  - (* tApp *)
    destruct IHt3 as [IHt3], IHt4 as [IHt4]. cbn [interp]. rw erase_sort_propositional.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - (* tInd *)
    cbn [interp]. apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ).
  - (* tConstruct *)
    cbn [interp]. apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ).
  - (* tCase *)
    destruct X as [hpars _]. destruct IHt as [IHt].
    rw !interp_tCase. cbn [map_predicate psort]. destruct Sort.is_propositional; [reflexivity|].
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + rw map_map. apply map_eqS. eapply All_impl; [exact hpars|]. intros a [h]. constructor. exact (h γ).
    + exact (IHt γ).
    + unfold case_val. apply fequal. rw /map_branches mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k. apply h.
  - (* tProj *)
    destruct IHt as [IHt]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - (* tFix *)
    rw !interp_tFix /fix_tys /fix_bods !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. exact (h γ).
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor.
      intros vals. apply h.
Qed.

Lemma interp_erase g v γ t : interp g v γ (erase t) ≡ interp g v γ t.
Proof. destruct (interp_erase_box g v t) as [h]. apply h. Qed.

(** ** Replacing no call is sound everywhere *)

Lemma abstract_nocall_sem g v nloc nfix nih BaseRel
  (hbase_ext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
    BaseRel Bo Ba -> BaseRel Bo' Ba')
  (hbase_loc : forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i)
  (hbase_out : forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + nih) ≡ Bo i)
  k stk t r Eo Ea so :
  FixShape.abstract nloc nfix nih FixShape.no_call k stk t = Some r -> AgreeE BaseRel k Eo Ea ->
  StkRel g v Eo Ea so stk -> interp g v Ea r ≡ interp g v Eo (mkApps t so).
Proof.
  destruct (abstract_sem g v nloc nfix nih FixShape.no_call BaseRel hbase_ext hbase_loc hbase_out
              (fun _ _ _ _ _ _ _ e => ltac:(discriminate e)) t) as [h].
  exact (h k stk r Eo Ea so).
Qed.

End ModelAbsTyped.
