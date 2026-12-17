(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelConstSmall ModelDpi.

(** * Run 273, T1(b): ι on the inductives of the environment prefix

    A [match] on a constructor of an earlier, non-propositional block whose
    constructor arguments are all assumptions reduces to its branch body
    with the constructor arguments substituted ([iotab]).  The equation
    ([iota_sound]) holds in every [genv] whose constructors are the tagged
    encodings of their arguments ([io_ctor]) and whose branch values decode
    them ([io_branch]); the model of an environment prefix has both, and
    its non-propositional inductives have nonempty elements ([io_ne]),
    which the argument normalisation of [ModelNestedAuto] uses.  [iota_eq]
    (run 269) moved here from [ModelContRedex]. *)

Module ModelIota (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelDpi.ModelDpi Z C.
Import L.
Set Default Goal Selector "!".

(** ι: a match on a constructor whose value carries tag [k] denotes branch [k]
    at the branch values (an equation; no guard). *)
Lemma iota_eq g v γ ci (p : predicate term) ind k u args brs br e :
  Sort.is_propositional p.(psort) = false ->
  g.(g_ctor) ind k u v (map (interp g v γ) args) ≡ ⟨ tag k ; e ⟩ ->
  nth_error brs k = Some br ->
  interp g v γ (tCase ci p (tConstruct ind k u args) brs) ≡
  interp g v (ctx_env #|br.(bcontext)| (g.(g_branch) ci.(ci_ind) k p.(puinst) v
      (map (interp g v γ) p.(pparams)) (map (interp g v γ) p.(pindices)) ⟨ tag k ; e ⟩) γ) br.(bbody).
Proof.
  intros hp hc hk. rw interp_tCase hp. unfold case_val. cbn [interp].
  refine (trans (fequal (fun cv => case_sel cv (mapi (fun k br => interp g v (ctx_env #|bcontext br|
     (g_branch g (ci_ind ci) k (puinst p) v (map (interp g v γ) (pparams p)) (map (interp g v γ) (pindices p)) cv) γ) (bbody br)) brs)) hc) _).
  refine (trans (case_sel_ctor k e _ _) _).
  - rw mapi_length. apply nth_error_Some. now rw hk.
  - rw nth_nth_error nth_error_mapi hk. reflexivity.
Qed.

Section Iota.
Context (bf : kername -> option mutual_inductive_body) (kn : kername).

Definition io_ass (d : context_decl) : bool := match d.(decl_body) with None => true | Some _ => false end.

(** An earlier non-propositional inductive with constructors, not of the block [kn]. *)
Definition io_find (ind : inductive) : option (mutual_inductive_body * one_inductive_body) :=
  if ind.(inductive_mind) == kn then None else
  match bf ind.(inductive_mind) with
  | Some md =>
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some idecl =>
      if Sort.is_propositional idecl.(ind_sort) then None else
      match idecl.(ind_ctors) with [] => None | _ :: _ => Some (md, idecl) end
    | None => None
    end
  | None => None
  end.

Definition io_ctor (g : genv) : SProp :=
  forall ind md idecl k u w vs, io_find ind = Some (md, idecl) ->
  g.(g_ctor) ind k u w vs ≡ ⟨ tag k ; enc (skipn md.(ind_npars) vs) ⟩.

Definition io_branch (g : genv) : SProp :=
  forall ind md idecl k cdecl u w pv bs, io_find ind = Some (md, idecl) ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  forallb io_ass cdecl.(cstr_args) ->
  #|bs| = #|cdecl.(cstr_args)| ->
  forall i, forall iv, nth i (g.(g_branch) ind k u w pv iv ⟨ tag k ; enc bs ⟩) ∅ ≡ nth i (List.rev bs) ∅.

Definition io_ne (g : genv) : SProp :=
  forall ind md idecl u w vs x, io_find ind = Some (md, idecl) ->
  x ∈ g.(g_ind) ind u w vs -> exS ZFSet (fun y => y ∈ x).

Definition iota_sem (g : genv) : SProp := io_ctor g ∧ io_branch g ∧ io_ne g.

Definition iotab (t : term) : option term :=
  match t with
  | tCase ci p (tConstruct ind k u args) brs =>
    if Sort.is_propositional p.(psort) then None else
    if ci.(ci_ind) == ind then
      match io_find ind with
      | Some (md, idecl) =>
        match nth_error idecl.(ind_ctors) k, nth_error brs k with
        | Some cdecl, Some br =>
          if forallb io_ass cdecl.(cstr_args) &&
             (#|args| =? md.(ind_npars) + #|cdecl.(cstr_args)|) &&
             (#|br.(bcontext)| =? #|cdecl.(cstr_args)|)
          then Some (subst0 (List.rev (skipn md.(ind_npars) args)) br.(bbody)) else None
        | _, _ => None
        end
      | None => None
      end
    else None
  | _ => None
  end.

Lemma iota_sound g (hc : io_ctor g) (hb : io_branch g) v γ t t' :
  iotab t = Some t' -> interp g v γ t ≡ interp g v γ t'.
Proof.
  intros e. destruct t; cbn [iotab] in e; try discriminate e.
  lazymatch type of e with
  | match ?c with tConstruct _ _ _ _ => _ | _ => _ end = _ => destruct c; try discriminate e
  end.
  destruct (Sort.is_propositional _) eqn:hp; [discriminate e|].
  lazymatch type of e with
  | (if ?ci.(ci_ind) == ?ind then _ else _) = _ => destruct (ci.(ci_ind) == ind) eqn:hci; [|discriminate e]
  end.
  apply eqb_eq in hci.
  lazymatch type of e with
  | match io_find ?ind with _ => _ end = _ => destruct (io_find ind) as [[md idecl]|] eqn:hf; [|discriminate e]
  end.
  lazymatch type of e with context [nth_error (ind_ctors idecl) ?k] =>
    destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|discriminate e] end.
  lazymatch type of e with context [nth_error ?brs ?k] =>
    destruct (nth_error brs k) as [br|] eqn:hbr; [|discriminate e] end.
  destruct (forallb _ _) eqn:ha; [|discriminate e].
  destruct (_ =? _) eqn:hl; [|discriminate e].
  destruct (#|bcontext br| =? _) eqn:hl2; [|discriminate e].
  cbn in e. injection e as <-.
  apply Nat.eqb_eq in hl. apply Nat.eqb_eq in hl2.
  match goal with |- interp _ _ _ (tCase ?ci ?p (tConstruct ?ind ?k ?u ?args) ?brs) ≡ _ =>
    refine (trans (iota_eq g v γ ci p ind k u args brs br
      (enc (skipn (ind_npars md) (map (interp g v γ) args))) hp (hc _ _ _ _ _ _ _ hf) hbr) _) end.
  refine (trans _ (sym (interp_subst_list g v _ _ _))).
  apply interp_ext. intros i. unfold ctx_env.
  have el : #|List.rev (skipn (ind_npars md) args)| = #|bcontext br|.
  { rw List.length_rev List.length_skipn. lia. }
  rw el. destruct (i <? #|bcontext br|); [|reflexivity].
  rw hci. refine (trans (hb _ _ _ _ _ _ _ _ _ hf hk ha _ i _) _).
  - rw List.length_skipn List.length_map. lia.
  - rw List.map_rev map_skipn. reflexivity.
Qed.

Lemma io_find_ne ind md idecl : io_find ind = Some (md, idecl) -> (ind.(inductive_mind) == kn) = false.
Proof. unfold io_find. destruct (inductive_mind ind == kn); [discriminate|reflexivity]. Qed.

End Iota.

Lemma iota_sem_none kn g : iota_sem (fun _ => None) kn g.
Proof.
  split; [|split]; intros ind; unfold io_find; destruct (inductive_mind ind == kn); discriminate.
Qed.

Lemma io_ass_Forall : forall l, forallb io_ass l -> Forall (fun d => d.(decl_body) = None) l.
Proof.
  induction l as [|d l IH]; [constructor|]. cbn [forallb]. move/andP => [hd hl].
  unfold io_ass in hd. constructor; [destruct (decl_body d); [discriminate|reflexivity]|exact (IH hl)].
Qed.

Lemma ctx_ass_len : forall l, forallb io_ass l -> context_assumptions l = #|l|.
Proof.
  induction l as [|d l IH]; [reflexivity|]. cbn [forallb]. move/andP => [hd hl].
  unfold io_ass in hd. cbn. destruct (decl_body d); [discriminate|]. rw IH //.
Qed.

(** [branch_sem] of a constructor with assumption arguments, on its value. *)
Lemma branch_sem_ass g md idecl k cdecl u w pv iv bs i :
  Sort.is_propositional idecl.(ind_sort) = false ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> forallb io_ass cdecl.(cstr_args) ->
  #|bs| = #|cdecl.(cstr_args)| ->
  nth i (branch_sem g md idecl k u w pv iv ⟨ tag k ; enc bs ⟩) ∅ ≡ nth i (List.rev bs) ∅.
Proof.
  intros hp hk ha hl. unfold branch_sem. rw hk.
  destruct (Nat.ltb_spec i #|cdecl.(cstr_args)|) as [h|h].
  - rw nth_map_seq //. rw (branch_fields_rel idecl cdecl iv _ hp). unfold branch_bs. rw hp ctx_ass_len //.
    have ha' : Forall (fun d => d.(decl_body) = None) (ctel cdecl) by (unfold ctel; apply Forall_rev; exact (io_ass_Forall _ ha)).
    refine (trans (fequal (fun z => tenv g _ (ctel cdecl) _ (dec #|cstr_args cdecl| z) i) (psnd_pair _ _)) _).
    rw -hl. refine (trans (fequal (fun l => tenv g _ (ctel cdecl) _ l i) (dec_enc bs)) _).
    refine (trans (tenv_ass g _ (ctel cdecl) _ bs i ha' ltac:(unfold ctel; rw List.length_rev; exact hl)) _).
    unfold ctx_env. have -> : (i <? #|ctel cdecl|) = true by (apply Nat.ltb_lt; unfold ctel; rw List.length_rev; lia). reflexivity.
  - rw !List.nth_overflow; try reflexivity; rw ?List.length_rev ?length_map ?length_seq; lia.
Qed.
End ModelIota.
