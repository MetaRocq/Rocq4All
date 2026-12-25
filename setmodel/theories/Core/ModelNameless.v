(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICInduction PCUICNamelessDef.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp.

Module Type InterpT (Z : IZFU).
Include ModelInterp.ModelInterp Z.
End InterpT.

Module ModelNamelessF (Import Z : IZFU) (Import M : InterpT Z).
Import L.
Set Default Goal Selector "!".

(** Erasing binder names preserves the interpretation, including the
    annotations of dependent products, applications and recursive blocks. *)
Lemma interp_nl_box g v t :
  Box (forall E, interp g v E (nl t) ≡ interp g v E t).
Proof.
  induction t using term_forall_list_ind; constructor; intros E; cbn [nl]; try reflexivity.
  - destruct IHt1 as [domain], IHt2 as [codomain].
    cbn [interp].
    destruct (Sort.is_propositional sB) eqn:proof.
    + apply propPi_ext; [exact (domain E)|intros a _; apply codomain].
    + apply InformativeProducts.setPi_ext; [exact (domain E)|intros a _; apply codomain].
  - destruct IHt1 as [domain], IHt3 as [body].
    cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (domain E)|intros a _; apply body].
  - destruct IHt1 as [value], IHt3 as [body].
    cbn [interp]. refine (trans (body _) _).
    apply interp_ext. intros [|i]; [exact (value E)|reflexivity].
  - destruct IHt3 as [function], IHt4 as [argument].
    cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (function E) (argument E)).
  - cbn [interp]. apply fequal. rw map_map. apply map_eqS.
    eapply All_impl; [exact X|]. intros a [argument]. constructor. apply argument.
  - cbn [interp]. apply fequal. rw map_map. apply map_eqS.
    eapply All_impl; [exact X|]. intros a [argument]. constructor. apply argument.
  - destruct X as [params [indices _]]. destruct IHt as [scrutinee].
    rw !interp_tCase. cbn [nl_predicate psort].
    destruct Sort.is_propositional; [reflexivity|].
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).
    + cbn [nl_predicate pparams]. rw map_map. apply map_eqS.
      eapply All_impl; [exact params|]. intros a [argument]. constructor. apply argument.
    + cbn [nl_predicate pindices]. rw map_map. apply map_eqS.
      eapply All_impl; [exact indices|]. intros a [argument]. constructor. apply argument.
    + apply scrutinee.
    + unfold case_val. cbn [nl_predicate puinst]. apply fequal.
      rw mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [body]]. constructor. intros k.
      cbn [nl_branch bcontext bbody]. rw length_map.
      apply body.
  - destruct IHt as [scrutinee]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (scrutinee E)).
  - rw !interp_tFix /fix_tys /fix_bods !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[ty] _].
      constructor. apply ty.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [body]].
      constructor. intros vals. apply body.
  - destruct IHt as [same]. exact (same E).
  - destruct IHt2 as [same]. exact (same E).
  - destruct IHt as [same]. exact (same E).
Qed.

Lemma interp_nl_eq g v E t t' :
  nl t = nl t' -> interp g v E t ≡ interp g v E t'.
Proof.
  intro e. destruct (interp_nl_box g v t) as [left], (interp_nl_box g v t') as [right].
  refine (trans (sym (left E)) _). rw e. apply right.
Qed.

End ModelNamelessF.
