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
Fixpoint first_order (k : nat) (e : term) : bool :=
  match e with
  | tRel j => Nat.ltb j k
  | tInd _ uj args | tConstruct _ _ uj args =>
    closedu_instance 0 uj && forallb (first_order k) args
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

Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  if isCoFinite mdecl.(ind_finite) then false else
  match idecl.(ind_projs) with
  | [] =>
    movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (match idecl.(ind_indices) with [] => true | _ => false end)
         i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.

(** The test is a function of the erasure of the declared types. *)
Lemma entry_movable_ea pre ty ty' : ea ty = ea ty' -> entry_movable pre ty = entry_movable pre ty'.
Proof. unfold entry_movable. intros ->. reflexivity. Qed.

(** A first order erasure does not change under an instance. *)
Lemma first_order_subst_instance u k e : first_order k e = true -> e@[u] = e.
Proof.
  revert k. induction e using PCUICInduction.term_forall_list_ind; intros k0 h; try discriminate h.
  - reflexivity.
  - cbn in h |- *. apply andb_true_iff in h as [hu ha]. f_equal.
    + apply closedu_subst_instance_instance. exact hu.
    + clear hu. induction X; cbn in *; [reflexivity|].
      apply andb_true_iff in ha as [h1 h2]. f_equal; [exact (p _ h1)|exact (IHX h2)].
  - cbn in h |- *. apply andb_true_iff in h as [hu ha]. f_equal.
    + apply closedu_subst_instance_instance. exact hu.
    + clear hu. induction X; cbn in *; [reflexivity|].
      apply andb_true_iff in ha as [h1 h2]. f_equal; [exact (p _ h1)|exact (IHX h2)].
Qed.

End Er.
