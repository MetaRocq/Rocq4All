(* Distributed under the terms of the MIT license. *)
(** * The movability test read on the erasure (TO_REVIEW notes 150 and 153)

    The text that is to replace [entry_movable] ... [ind_movable] of
    [PCUICCumulativitySpec]: every clause reads the erasure of annotations
    [ea] of a declared type, so that the test is a function of what the
    translation to Template keeps.  Kept in a module [Er] until the lemmas
    over it are proved; the names inside are the final ones. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCumulativitySpec PCUICEraseAnnotations.

Set Default Goal Selector "!".

Module Er.

(** Inductive types and constructors at universe closed instances, applied
    to such terms, and variables below [k]. *)
Definition first_order (k : nat) (e : term) : bool :=
  match e with
  | tRel j => Nat.ltb j k
  | tInd _ uj [] | tConstruct _ _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

(** [pre] lists the ERASED declared types of the entries already walked. *)
Definition entry_movable (pre : list term) (ty : term) : bool :=
  match ea ty with
  | tSort _ => true
  | tRel j =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | tProd _ _ _ (tRel j) (tSort _) =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | e => first_order 0 e
  end.

Fixpoint movable_tel (pre : list term) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => entry_movable pre d.(decl_type)
    | Some _ => false
    end && movable_tel (ea d.(decl_type) :: pre) tel
  end.

Definition arity_field_ok (mdecl : mutual_inductive_body) (k : nat) (ty : term) : bool :=
  match ea ty with
  | tApp _ _ _ _ _ (tRel jP) x =>
    first_order k x && Nat.leb k jP &&
    match option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (jP - k)) with
    | Some (tProd _ _ _ (tRel j) (tSort _)) =>
      Nat.ltb ((jP - k) + 1 + j) #|mdecl.(ind_params)|
    | _ => false
    end
  | _ => false
  end.

Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  first_order k (ea ty)
  || arity_field_ok mdecl k ty
  || match ea ty with
     | tRel j =>
       Nat.leb k j &&
       match option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (j - k)) with
       | Some (tSort _) => true
       | _ => false
       end
     | e => own && own_occurrence i mdecl k e
     end.

Fixpoint fields_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => field_ok own i mdecl k d.(decl_type)
    | Some _ => false
    end && fields_ok own i mdecl (S k) tel
  end.

Definition other_entry (ty : term) : bool :=
  match ea ty with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Definition index_ok (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  first_order k (ea t)
  || match ea t with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => other_entry d.(decl_type)
       | None => false
       end
     | _ => false
     end.

Definition ctor_movable (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) : bool :=
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args))
  && forallb (index_ok mdecl #|cdecl.(cstr_args)|) cdecl.(cstr_indices).

(** A parameter entry under which the block's own occurrence is accepted:
    its erased type is a sort or a closed node without argument. *)
Definition own_entry (ty : term) : bool :=
  match ea ty with
  | tSort _ => true
  | tInd _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

Definition own_params (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  match idecl.(ind_indices) with
  | [] => forallb (fun d => match d.(decl_body) with Some _ => false | None => own_entry d.(decl_type) end)
            mdecl.(ind_params)
  | _ :: _ => false
  end.

Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  if isCoFinite mdecl.(ind_finite) then false else
  match idecl.(ind_projs) with
  | [] =>
    movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (own_params mdecl idecl) i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.

(** The test is a function of the erasure of the declared types. *)
Lemma entry_movable_ea pre ty ty' : ea ty = ea ty' -> entry_movable pre ty = entry_movable pre ty'.
Proof. unfold entry_movable. intros ->. reflexivity. Qed.

(** An accepted closed erasure does not change under an instance. *)
Lemma first_order_subst_instance u k e : first_order k e = true -> e@[u] = e.
Proof.
  destruct e; try discriminate; cbn; [reflexivity| |].
  all: match goal with |- context [match ?l with _ => _ end] => destruct l end; try discriminate.
  all: intro h; cbn; f_equal; apply closedu_subst_instance_instance; exact h.
Qed.

Lemma entry_movable_inv pre ty : entry_movable pre ty = true ->
  (∑ l, ea ty = tSort l)
  + (∑ j lA, (ea ty = tRel j) × (nth_error pre j = Some (tSort lA)))
  + (∑ n a b j l lA, (ea ty = tProd n a b (tRel j) (tSort l)) × (nth_error pre j = Some (tSort lA)))
  + ((first_order 0 (ea ty) = true) × (forall l, ea ty <> tSort l)).
Proof.
  unfold entry_movable.
  destruct (ea ty) eqn:E; intro h; try discriminate h.
  all: try solve [right; split; [exact h|intros l0 e0; discriminate e0]].
  - left; left; right.
    destruct (nth_error pre n) as [[]|] eqn:hn; try discriminate h. eexists _, _. split; [reflexivity|exact hn].
  - left; left; left. eexists; reflexivity.
  - match goal with |- context [tProd _ _ _ ?D ?C] =>
      destruct D; try discriminate h; destruct C; try discriminate h end.
    left; right.
    match goal with H : context [nth_error pre ?n] |- _ =>
      destruct (nth_error pre n) as [[]|] eqn:hn; try discriminate h end.
    eexists _, _, _, _, _, _. split; [reflexivity|exact hn].
Qed.

Lemma ind_movable_no_projs i mdecl idecl : ind_movable i mdecl idecl = true ->
  idecl.(ind_projs) = [].
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [reflexivity|discriminate].
Qed.

Lemma ind_movable_no_eta i mdecl idecl : ind_movable i mdecl idecl = true ->
  eta_record idecl = false.
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|reflexivity].
Qed.

Lemma ind_movable_finite i mdecl idecl : ind_movable i mdecl idecl = true ->
  isCoFinite mdecl.(ind_finite) = false.
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|reflexivity].
Qed.

Lemma ind_movable_tel i mdecl idecl : ind_movable i mdecl idecl = true ->
  movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) = true.
Proof.
  unfold ind_movable. destruct (eta_record idecl); [discriminate|].
  destruct (isCoFinite _); [discriminate|].
  destruct (ind_projs idecl); [|discriminate].
  destruct (movable_tel _ _); [reflexivity|discriminate].
Qed.

End Er.

