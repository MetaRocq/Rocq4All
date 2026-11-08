(* Distributed under the terms of the MIT license. *)
(** Finite-group closure cannot exhaust its structural bound. This concerns
    construction of the emitted recursor, not normalization of its execution.
    No assumption about termination of a source recursor is used. *)
From Stdlib Require Import List Bool Lia.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanMutualTranslate.
Import ListNotations.

Lemma nested_available_decreases (available : list (kername * def term)) kd :
 In kd available -> List.length (mutual_rec_tail (fst kd) available) < List.length available.
Proof.
 induction available as [|child rest IH]; intro present; [contradiction|].
 change (List.length (if Kername.eqb (fst kd) (fst child) then rest
   else mutual_rec_tail (fst kd) rest) < S (List.length rest)).
 destruct present as [same|present].
 - subst child.
   assert (same : Kername.eqb (fst kd) (fst kd) = true) by
     exact (@ReflectEq.eqb_refl kername Kername.reflect_kername (fst kd)).
   rewrite same. cbn. lia.
 - destruct (Kername.eqb (fst kd) (fst child)).
   + cbn. lia.
   + specialize (IH present). lia.
Qed.

Lemma nested_fold_success {A B} (operation : ires B -> A -> ires B) entries :
 (forall entry, In entry entries -> forall body,
    exists result, operation (IOk body) entry = IOk result) ->
 forall body, exists result, fold_left operation entries (IOk body) = IOk result.
Proof.
 induction entries as [|entry entries IH]; intros success body.
 - exists body. reflexivity.
 - destruct (success entry (or_introl eq_refl) body) as [next step].
   cbn [fold_left]. rewrite step. apply IH.
   intros item member value. apply success. now right.
Qed.

Theorem close_mutual_rec_total steps available kd :
 In kd available -> List.length available < steps ->
 exists result, close_mutual_rec steps available kd = IOk result.
Proof.
 revert available kd. induction steps as [|steps IH]; intros available [key definition] present enough;
   [cbn in enough; lia|].
 pose proof (nested_available_decreases available (key,definition) present) as shorter.
 set (rest := mutual_rec_tail key available) in *.
 change (List.length rest < List.length available) in shorter.
 assert (rest_bound : List.length rest < steps) by lia.
 assert (children_total : forall child, In child (List.rev rest) -> forall body,
   exists result,
   ibind (IOk body) (fun body => if nested_occurs (fst child) body then
       ibind (close_mutual_rec steps rest child)
         (fun helper => IOk (nested_replace (fst child) helper 0 body))
       else IOk body) = IOk result).
 { intros child member body. apply (proj2 (List.in_rev rest child)) in member. cbn [ibind].
   destruct (nested_occurs (fst child) body) eqn:occurs.
   - destruct (IH rest child member rest_bound) as [helper closed].
     rewrite closed. eexists. reflexivity.
   - eexists. reflexivity. }
 destruct (nested_fold_success
   (fun acc child => ibind acc (fun value => if nested_occurs (fst child) value then
     ibind (close_mutual_rec steps rest child)
       (fun helper => IOk (nested_replace (fst child) helper 0 value)) else IOk value))
   (List.rev rest) children_total (dbody definition)) as [body closed].
 cbn [close_mutual_rec close_nested_ordered_rec].
 let folded := lazymatch type of closed with ?f = _ => f end in
 change (exists result, ibind folded (fun value =>
   if nested_occurs key value then IOk (tFix [{| dname := dname definition;
     dtype := dtype definition; dbody := nested_replace key (rel 0) 0 (lift0 1 value);
     rarg := rarg definition |}] 0) else IOk value) = IOk result).
 rewrite closed. cbn [ibind].
 destruct (nested_occurs key body); eexists; reflexivity.
Qed.

Corollary close_mutual_rec_group_total available kd :
 In kd available ->
 exists result, close_mutual_rec (S (List.length available)) available kd = IOk result.
Proof. intro present. eapply close_mutual_rec_total; [exact present|lia]. Qed.

Lemma nested_fold_extensional {A B} (f g : B -> A -> B) entries :
 (forall entry, In entry entries -> forall acc, f acc entry = g acc entry) ->
 forall acc, fold_left f entries acc = fold_left g entries acc.
Proof.
 induction entries as [|entry entries IH]; intros same acc; [reflexivity|].
 cbn [fold_left]. rewrite (same entry (or_introl eq_refl) acc).
 apply IH. intros item member value. apply same. now right.
Qed.

Theorem close_mutual_rec_bound_irrelevant first second available kd :
 In kd available -> List.length available < first -> List.length available < second ->
 close_mutual_rec first available kd = close_mutual_rec second available kd.
Proof.
 revert second available kd.
 induction first as [|first IH]; intros [|second] available [key definition] member enough1 enough2;
   try (cbn in enough1, enough2; lia).
 set (rest := mutual_rec_tail key available).
 pose proof (nested_available_decreases available (key,definition) member) as smaller.
 change (List.length rest < List.length available) in smaller.
 assert (bound1 : List.length rest < first) by lia.
 assert (bound2 : List.length rest < second) by lia.
 assert (same : forall child, In child (List.rev rest) -> forall acc,
   ibind acc (fun body => if nested_occurs (fst child) body then
     ibind (close_mutual_rec first rest child)
       (fun helper => IOk (nested_replace (fst child) helper 0 body)) else IOk body) =
   ibind acc (fun body => if nested_occurs (fst child) body then
     ibind (close_mutual_rec second rest child)
       (fun helper => IOk (nested_replace (fst child) helper 0 body)) else IOk body)).
 { intros child inside [body|failure|failure]; cbn [ibind]; try reflexivity.
   apply (proj2 (List.in_rev rest child)) in inside.
   rewrite (IH second rest child inside bound1 bound2). reflexivity. }
 pose proof (nested_fold_extensional _ _ (List.rev rest) same (IOk (dbody definition))) as folded.
 exact (f_equal (fun result => ibind result (fun body =>
   if nested_occurs key body then IOk (tFix [{| dname := dname definition;
     dtype := dtype definition; dbody := nested_replace key (rel 0) 0 (lift0 1 body);
     rarg := rarg definition |}] 0) else IOk body)) folded).
Qed.

Theorem close_mutual_group_total group :
 exists closed,
   imap (close_mutual_rec (S (List.length group)) group) group = IOk closed /\
   Forall2 (fun source target =>
     close_mutual_rec (S (List.length group)) group source = IOk target) group closed.
Proof.
 assert (walk : forall entries, incl entries group -> exists closed,
   imap (close_mutual_rec (S (List.length group)) group) entries = IOk closed /\
   Forall2 (fun source target =>
     close_mutual_rec (S (List.length group)) group source = IOk target) entries closed).
 { induction entries as [|entry entries IH]; intro included.
   - exists []. split; [reflexivity|constructor].
   - destruct (close_mutual_rec_group_total group entry (included entry (or_introl eq_refl))) as [head hhead].
     destruct IH as [tail [htail related]].
     + intros item member. apply included. now right.
     + exists (head::tail). split.
       * cbn [imap]. rewrite hhead. cbn [ibind]. rewrite htail. reflexivity.
       * constructor; assumption. }
 apply walk. intros x h. exact h.
Qed.

(** The real builder uses the source recursor count, while its available list
    is a zip. Even a shorter zip cannot exhaust that construction bound. *)
Corollary close_mutual_zipped_member_total keys bodies kd :
 In kd (combine keys bodies) -> exists body,
 close_mutual_rec (S (List.length keys)) (combine keys bodies) kd = IOk body.
Proof.
 intro member. apply close_mutual_rec_total; [exact member|].
 rewrite length_combine. pose proof (Nat.le_min_l (List.length keys) (List.length bodies)). lia.
Qed.

Corollary close_nested_ordered_rec_total steps available kd :
 In kd available -> List.length available < steps ->
 exists result, close_nested_ordered_rec steps available kd = IOk result.
Proof. exact (close_mutual_rec_total steps available kd). Qed.

Corollary close_nested_ordered_rec_bound_irrelevant first second available kd :
 In kd available -> List.length available < first -> List.length available < second ->
 close_nested_ordered_rec first available kd = close_nested_ordered_rec second available kd.
Proof. exact (close_mutual_rec_bound_irrelevant first second available kd). Qed.
