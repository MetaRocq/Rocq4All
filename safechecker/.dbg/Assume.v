From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateIndCheck TemplateQuoteCheck.
From MetaRocq.Template Require Import Loader.

Print Assumptions check_template_environment_bounded_sound.
Print Assumptions identity_is_accepted.
Print Assumptions nat_is_accepted.

(* Sanity: structural recursion is accepted, cofix rejected. *)
MetaRocq Quote Recursively Definition q_add := Nat.add.
Eval vm_compute in accepted (check_template_environment_bounded quoted_resources q_add.1).

Fixpoint ack (n : nat) : nat -> nat :=
  match n with
  | O => S
  | S p => fix ack' (m : nat) := match m with O => ack p 1 | S q => ack p (ack' q) end
  end.
MetaRocq Quote Recursively Definition q_ack := ack.
Eval vm_compute in accepted (check_template_environment_bounded quoted_resources q_ack.1).

Fixpoint half (n : nat) : nat :=
  match n with S (S m) => S (half m) | _ => O end.
MetaRocq Quote Recursively Definition q_half := half.
Eval vm_compute in accepted (check_template_environment_bounded quoted_resources q_half.1).

CoInductive stream := Cons { hd : nat; tl : stream }.
CoFixpoint zeros := Cons 0 zeros.
MetaRocq Quote Recursively Definition q_zeros := zeros.
Eval vm_compute in accepted (check_template_environment_bounded quoted_resources q_zeros.1).
