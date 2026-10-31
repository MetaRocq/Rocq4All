(* Distributed under the terms of the MIT license. *)
(** Reflexive transports whose Prop-valued motives need no cumulative check
    once the transport itself has been reduced. *)
Definition transport_inline (P : Prop) (p : P) : P :=
  @eq_rect Prop P (fun X : Prop => X) p P (eq_refl P).
Definition transport_local (P : Prop) (p : P) : P :=
  let e := eq_refl P in @eq_rect Prop P (fun X : Prop => X) p P e.
Module Witness.
Definition transparent_equality (P : Prop) : P = P := eq_refl P.
End Witness.
Definition transport_named (P : Prop) (p : P) : P :=
  @eq_rect Prop P (fun X : Prop => X) p P (Witness.transparent_equality P).
Definition transport_nested (P : Prop) (p : P) : P :=
  @eq_rect Prop P (fun X : Prop => X) (transport_inline P p) P (eq_refl P).
Definition transport_extra (p : forall _ : nat, True) : True :=
  @eq_rect Prop (forall _ : nat, True) (fun X : Prop => X) p
    (forall _ : nat, True) (eq_refl _) O.
Definition transport_data (n : nat) : nat :=
  @eq_rect nat O (fun _ => nat) n O (eq_refl O).
Definition transport_used_let (n : nat) : nat :=
  let x := S n in @eq_rect nat O (fun _ => nat) x O (eq_refl O).
Definition use_transports (P : Prop) (p : P) (q : forall _ : nat, True) (n : nat) : P :=
  let _ := transport_local P p in
  let _ := transport_named P p in
  let _ := transport_nested P p in
  let _ := transport_extra q in
  let _ := transport_data n in
  let _ := transport_used_let n in
  transport_inline P p.

(* Keep the unsupported Prop-motive applications out of the arena acceptance
   roots; export tests separately verify that quotation preserves them. *)
Module Stuck.
  Definition transport_contexts (h : O = O) (n : nat) : nat :=
    Nat.add (let e := eq_refl O in @eq_rect nat O (fun _ => nat) n O e)
            (let e := h in @eq_rect nat O (fun _ => nat) n O e).

  Definition transport_unknown (P Q : Prop) (p : P) (h : P = Q) : Q :=
    @eq_rect Prop P (fun X : Prop => X) p Q h.
  Lemma hidden_equality (P : Prop) : P = P.
  Proof. reflexivity. Qed.
  Definition transport_opaque (P : Prop) (p : P) : P :=
    @eq_rect Prop P (fun X : Prop => X) p P (hidden_equality P).
End Stuck.
