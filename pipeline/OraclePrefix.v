(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import TemplateNatOracleRegistry TemplateDeclarationIndex.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Utils Require Import utils.
From Stdlib Require Import List.
Import ListNotations.

(** Positive registrations are transported by [oracle_ops_registered_prefix]
    and [oracle_ops_registered_empty_prefix]. For the other operations,
    remember only that the corresponding heads are absent. Recompute the
    registry when the next declaration invalidates that observation. *)
Definition missing_heads ind (f : oracle_flags) : list kername :=
  let absent (flag : bool) (name : inductive -> kername) rest := if flag then rest else name ind :: rest in
  absent f.(flag_add) oracle_add
   (absent f.(flag_mul) oracle_mul
    (absent f.(flag_pow) oracle_pow
     (absent f.(flag_shl) oracle_shl
      (absent f.(flag_sub) oracle_sub
       (absent f.(flag_div) oracle_div
        (absent f.(flag_mod) oracle_mod
         (absent f.(flag_shr) oracle_shr []))))))).

Definition heads_absent ds (heads : list kername) :=
  forallb (fun name =>
    match template_shared_lookup ds name with None => true | Some _ => false end) heads.

Definition reusable_heads ds ind (f : oracle_flags) :=
  if f.(flag_beq) && f.(flag_ble) then
    let heads := missing_heads ind f in
    if heads_absent ds heads then Some heads else None
  else None.

Definition keep_heads (kn : kername) (heads : list kername) :=
  forallb (fun name => negb (eqb kn name)) heads.

Lemma reusable_heads_sound ds ind f heads :
  reusable_heads ds ind f = Some heads ->
  f.(flag_beq) && f.(flag_ble) = true /\ heads = missing_heads ind f /\
  heads_absent ds heads = true.
Proof.
  unfold reusable_heads. destruct (flag_beq f && flag_ble f); [|discriminate].
  destruct (heads_absent ds (missing_heads ind f)) eqn:H; [|discriminate].
  intros E. inversion E. auto.
Qed.

Lemma keep_heads_exact ds kn decl heads :
  heads_absent ds heads = true ->
  (heads_absent ((kn, decl) :: ds) heads = true <-> keep_heads kn heads = true).
Proof.
  unfold heads_absent, keep_heads. rewrite !forallb_forall.
  intros absent. split; intros test name member;
    specialize (test name member); specialize (absent name member);
    rewrite template_shared_lookup_correct in absent.
  - rewrite template_shared_lookup_correct in test.
    cbn [template_lookup_list] in test.
    destruct (eqb kn name); [discriminate|reflexivity].
  - rewrite template_shared_lookup_correct. cbn [template_lookup_list].
    destruct (eqb kn name); [discriminate|exact absent].
Qed.
