(* Vendored from the formalisation accompanying
     T. Felicissimo, Y. Leray, L. Pujet, N. Tabareau, É. Tanter, T. Winterhalter,
     "Definitional Proof Irrelevance Made Accessible", LICS 2026,
     https://github.com/thiagofelicissimo/acc-in-sprop (theories/SetModel/library.v),
     archived at https://doi.org/10.5281/zenodo.20213920, licensed CC-BY-4.0.
   Restated in [Prop]; see setmodel/NOTICE. *)

(* Our model construction is supposed to take place in IZF set theory, which is a set of axioms that
   can be put on top of first order logic (FOL). However, we certainly do not want to do a deep
   embedding of FOL in the logic of Rocq!
   Instead, we will use a shallow embedding of HOL into Rocq's logic (by carefully avoiding the use
   of dependent types and universes) and then postulate the skolemised axioms of IZF in HOL. This
   file does the shallow embedding of HOL into Rocq.

   - We use [Prop] as our type of truth values.
   - Dependent function types are not allowed, only universal quantifiers are allowed
     (i.e., we can write [forall] only when writing an inhabitant of [Prop]).
   - We allow prenex polymorphism over [Type], but we do not use universes otherwise.
   - Prop-valued inductive types are used to simulate the logical connectives [∧] [∨] [⊤] [⊥] [∃] [=].
   - They live in [Prop], so [∨] and [∃] have no large elimination.
 *)

(* Conjunction of truth values *)
Inductive andS (A : Prop) (B : Prop) : Prop :=
| mkAndS : A -> B -> andS A B.
Arguments mkAndS {_} {_}.
Notation "A ∧ B" := (andS A B) (at level 80, right associativity).

Lemma fstS {A B} : A ∧ B -> A.
Proof.
  intros [HA HB]. exact HA.
Qed.

Lemma sndS {A B} : A ∧ B -> B.
Proof.
  intros [HA HB]. exact HB.
Qed.

(* Disjunction of truth values *)
Inductive orS (A B : Prop) : Prop :=
| orS_introl : A -> orS A B
| orS_intror : B -> orS A B.
Notation "A ∨ B" := (orS A B) (at level 85, right associativity).

(* False *)
Inductive FalseS : Prop :=.

(* True *)
Inductive TrueS : Prop := ttS.

(* Negation *)
Definition notS : Prop -> Prop := fun A => A -> FalseS.
Notation "¬ A" := (notS A) (at level 75, right associativity).

(* Logical equivalence *)
Definition bi_impl : Prop -> Prop -> Prop := fun A B => (A -> B) ∧ (B -> A).
Notation "A ↔ B" := (bi_impl A B) (at level 95, no associativity).

(* Equality *)
Inductive eqS (A : Type) (a : A) : A -> Prop :=
| eqS_refl : eqS A a a.
Arguments eqS {_}.
Arguments eqS_refl {_}.
Notation "x ≡ y" := (eqS x y) (at level 70, no associativity).

(* Transport *)
Definition transpS {A : Type} (P : A -> Type) {a b : A} : a ≡ b -> P a -> P b.
Proof.
  intros e p. destruct e. exact p.
Qed.

Lemma transp2S {A B : Type} (P : A -> B -> Prop) {a a' : A} {b b' : B} : a ≡ a' -> b ≡ b' -> P a b -> P a' b'.
  intros ea eb t. destruct ea. destruct eb. exact t.
Qed.

(* Function congruence *)
Lemma fequal {A B : Type} (f : A -> B) {a a' : A} : a ≡ a' -> f a ≡ f a'.
  intro e. destruct e. reflexivity.
Qed.

Lemma fequal2 {A B C : Type} (f : A -> B -> C) {a a' : A} {b b' : B} : a ≡ a' -> b ≡ b' -> f a b ≡ f a' b'.
  intros e1 e2. destruct e1. destruct e2. reflexivity.
Qed.

Lemma fequal3 {A B C D : Type} (f : A -> B -> C -> D) {a a' : A} {b b' : B} {c c' : C} : a ≡ a' -> b ≡ b' -> c ≡ c' -> f a b c ≡ f a' b' c'.
  intros e1 e2 e3. destruct e1. destruct e2. destruct e3. reflexivity.
Qed.

(* Symmetry and transitivity *)
Lemma sym {A : Type} {a b : A} : a ≡ b -> b ≡ a.
Proof.
  intro e. destruct e. reflexivity.
Qed.

Lemma trans {A : Type} {a b c : A} : a ≡ b -> b ≡ c -> a ≡ c.
Proof.
  intros e1 e2. apply (transpS (fun c => a ≡ c) e2). exact e1.
Qed.

(* Existential quantifier *)
Inductive exS (A : Type) (B : A -> Prop) : Prop :=
| exS_intro : forall x : A, B x -> exS A B.

(* Unique existence *)
Definition uniqueS {A : Type} (P : A -> Prop) (x : A) :=
  P x ∧ forall (x':A), P x' -> x ≡ x'.

Definition exU (A : Type) (B : A -> Prop) : Prop := exS A (uniqueS B).


