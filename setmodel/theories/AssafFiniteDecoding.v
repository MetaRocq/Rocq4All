(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Bool.

(** A finite-prefix semantic probe of Assaf's code/decoding distinction.
    This uses the host Rocq calculus (including its Prop cumulativity), not
    the existing IZFU interpretation. It is not a model of our full object
    calculus: SProp, inductives, recursive blocks and the unbounded universe
    hierarchy are deliberately outside its scope. *)
Module AssafFiniteDecoding.
Universe u v w.
Constraint u < v.
Constraint v < w.

Inductive kind := kProp | k0 | k1.

Definition below (s t : kind) : Prop :=
  match s, t with
  | k0, kProp | k1, kProp | k1, k0 => False
  | _, _ => True
  end.

Definition product_sort (s t : kind) : kind :=
  match s, t with
  | _, kProp => kProp
  | k1, _ | _, k1 => k1
  | _, _ => k0
  end.

Definition U (s : kind) : Type@{w} :=
  match s with kProp => Prop | k0 => Type@{u} | k1 => Type@{v} end.

Definition El (s : kind) (A : U s) : Type@{v} :=
  match s as k return U k -> Type@{v} with
  | kProp => fun P : Prop => P
  | k0 => fun A : Type@{u} => A
  | k1 => fun A : Type@{v} => A
  end A.

Definition lift {s t} (h : below s t) (A : U s) : U t.
Proof. destruct s, t; cbn in *; try contradiction; exact A. Defined.

Definition pi (s t : kind) (A : U s) (B : El s A -> U t) :
    U (product_sort s t).
Proof. destruct s, t; cbn in *; exact (forall x : A, B x). Defined.

Lemma decode_lift s t h A : El t (@lift s t h A) = El s A.
Proof. destruct s, t; cbn in *; try contradiction; reflexivity. Defined.

Lemma decode_product s t A B :
  El (product_sort s t) (pi s t A B) = (forall x : El s A, El t (B x)).
Proof. destruct s, t; reflexivity. Qed.

Lemma product_codomain_monotone s t t' :
  below t t' -> below (product_sort s t) (product_sort s t').
Proof. destruct s, t, t'; cbn; tauto. Defined.

Lemma product_domain_monotone s s' t :
  below s s' -> below (product_sort s t) (product_sort s' t).
Proof. destruct s, s', t; cbn; tauto. Defined.

Lemma below_transitive s t r : below s t -> below t r -> below s r.
Proof. destruct s, t, r; cbn; tauto. Defined.

Lemma lift_composition s t r h1 h2 A :
  @lift t r h2 (@lift s t h1 A) =
    @lift s r (below_transitive s t r h1 h2) A.
Proof. destruct s, t, r; cbn in *; try contradiction; reflexivity. Qed.

(** Full codomain reflection, with the computed product root on the lift. *)
Lemma codomain_reflection s t t' (h : below t t') A B :
  pi s t' A (fun x => @lift t t' h (B x)) =
  @lift (product_sort s t) (product_sort s t')
    (product_codomain_monotone s t t' h) (pi s t A B).
Proof. destruct s, t, t'; cbn in *; try contradiction; reflexivity. Defined.

(** The reflected domain has the same decoded type. The transport is
    explicit in this meta-level presentation and reduces after case analysis. *)
Definition reflected_family s s' t (h : below s s') A
    (B : El s A -> U t) : El s' (@lift s s' h A) -> U t :=
  fun x => B (eq_rect _ (fun X : Type@{v} => X) x _ (decode_lift s s' h A)).

Lemma domain_reflection s s' t (h : below s s') A B :
  pi s' t (@lift s s' h A) (reflected_family s s' t h A B) =
  @lift (product_sort s t) (product_sort s' t)
    (product_domain_monotone s s' t h) (pi s t A B).
Proof. destruct s, s', t; cbn in *; try contradiction; reflexivity. Qed.

(** Two nontrivial cases of the same equation: the low codomain lift does
    not make a high-domain product a low-universe product. *)
Example prop_codomain_with_low_domain (A : U k0) (B : A -> Prop) :
  pi k0 k0 A (fun x => @lift kProp k0 I (B x)) =
    @lift kProp k0 I (pi k0 kProp A B).
Proof. reflexivity. Qed.

Example prop_codomain_with_high_domain (A : U k1) (B : A -> Prop) :
  pi k1 k0 A (fun x => @lift kProp k0 I (B x)) =
    @lift kProp k1 I (pi k1 kProp A B).
Proof. reflexivity. Qed.

Definition proposition_universe_code : U k1 := Prop.
Definition first_type_universe_code : U k1 := Type@{u}.

Example decode_proposition_universe : El k1 proposition_universe_code = Prop.
Proof. reflexivity. Qed.

Example decode_first_type_universe :
  El k1 first_type_universe_code = Type@{u}.
Proof. reflexivity. Qed.

Definition lam s t A B (f : forall x : El s A, El t (B x)) :
    El (product_sort s t) (pi s t A B).
Proof. destruct s, t; cbn in *; exact f. Defined.

Definition app s t A B (f : El (product_sort s t) (pi s t A B))
    (x : El s A) : El t (B x).
Proof. destruct s, t; cbn in *; exact (f x). Defined.

Lemma beta s t A B f x : app s t A B (lam s t A B f) x = f x.
Proof. destruct s, t; reflexivity. Qed.

Lemma eta s t A B f : lam s t A B (fun x => app s t A B f x) = f.
Proof. destruct s, t; reflexivity. Qed.

Definition raise_term s t (h : below s t) A (x : El s A) :
    El t (@lift s t h A).
Proof. destruct s, t; cbn in *; try contradiction; exact x. Defined.

Definition lower_term s t (h : below s t) A (x : El t (@lift s t h A)) :
    El s A.
Proof. destruct s, t; cbn in *; try contradiction; exact x. Defined.

Lemma lower_raise s t h A x :
  lower_term s t h A (raise_term s t h A x) = x.
Proof. destruct s, t; cbn in *; try contradiction; reflexivity. Qed.

Definition transport_code {s} {A B : U s} (e : A = B) (x : El s A) : El s B :=
  eq_rect A (El s) x B e.

(** Code reflection and element transport agree on actual lambda values,
    including Prop-valued functions. No proof-irrelevance axiom is used. *)
Lemma lambda_codomain_coherence s t t' h A B f :
  transport_code (codomain_reflection s t t' h A B)
    (lam s t' A (fun x => @lift t t' h (B x))
      (fun x => raise_term t t' h (B x) (f x))) =
  raise_term (product_sort s t) (product_sort s t')
    (product_codomain_monotone s t t' h) (pi s t A B) (lam s t A B f).
Proof. destruct s, t, t'; cbn in *; try contradiction; reflexivity. Qed.

Definition recode s t (equal : s = t) (A : U s) : U t.
Proof. destruct s, t; try discriminate; exact A. Defined.

(** An inward presentation is also justified when its root really absorbs
    the domain. The UNRESTRICTED old rule is not being restored here. *)
Lemma inward_when_absorbed s t r (root : below (product_sort s t) r)
    (codomain : below t r) (absorbs : product_sort s r = r) A B :
  @lift (product_sort s t) r root (pi s t A B) =
  recode (product_sort s r) r absorbs
    (pi s r A (fun x => @lift t r codomain (B x))).
Proof. destruct s, t, r; cbn in *; try contradiction; try discriminate; reflexivity. Qed.

End AssafFiniteDecoding.
