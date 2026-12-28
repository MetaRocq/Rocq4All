(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.

(** * Typing obligations of recursive blocks

    A guard may ask the typing rules [type_Fix] and [conv_Fix] to type
    extra terms for a guarded block ([PCUICGuard.guard_obligations]):
    the recursor-shaped guard of [safechecker/theories/GuardChecker/PCUICFixShape.v]
    justifies the recursive calls of a block by typing its branches with the
    calls replaced by induction hypotheses. *)

(** A typing obligation [Γ ,,, ob_ctx |- ob_term : ob_type], where [ob_type]
    has sort [ob_sort].  The typing rule asks for it in its closed form
    [Γ |- ob_lambda : ob_pi], which has the context of [type_Fix] itself, and
    for the sorting [Γ |- ob_pi : tSort ob_pi_sort] of that closed type.  The
    sorting follows from the typing; it is asked, as the rules of annotated
    nodes sort the annotations they carry, so that an induction on typing
    derivations reaches it. *)
Record fix_obligation := mk_fix_obligation
  { ob_ctx : context; ob_term : term; ob_type : term; ob_sort : sort }.

Definition ob_lambda (ob : fix_obligation) : term :=
  it_mkLambda_or_LetIn ob.(ob_ctx) ob.(ob_type) ob.(ob_sort) ob.(ob_term).

Definition ob_pi (ob : fix_obligation) : term :=
  it_mkProd_or_LetIn ob.(ob_ctx) ob.(ob_sort) ob.(ob_type).

Definition ob_pi_sort (ob : fix_obligation) : sort :=
  it_sort_of_prod ob.(ob_ctx) ob.(ob_sort).

(** What the typing rules ask of an obligation, for a typing judgement [P]. *)
Definition on_obligation (P : context -> term -> term -> Type) Γ (ob : fix_obligation) :=
  P Γ (ob_lambda ob) (ob_pi ob) × P Γ (ob_pi ob) (tSort (ob_pi_sort ob)).

(** ** Domain agreement of a body with the type of its definition

    The body of a definition is a nest of lambdas and its type a nest of
    products, possibly under lifts [tUp]; each node carries its own
    annotations, and the typing of the body at the type relates the two
    nests only up to conversion.  [type_Fix] and [conv_Fix] ask, for every
    lambda of the body that faces a product of the type, in the context of
    the TYPE's binders:

    - the product's domain at its recorded sort;
    - the product's variable at the lambda's own domain;
    - the lambda's own codomain at its recorded sort, and the lambda's body
      at that codomain.

    A model whose functions do not determine their domain reads the body at
    arguments taken in the domains of the type, and cannot recover these
    judgements from the typing of the body alone.  The obligations are listed
    with [ob_ctx] relative to the context [Δ] the walk started in; [ob_sort]
    is the sort of [ob_type]. *)
(** A failed shape test: an obligation no typing derivation proves. *)
Definition annotation_mismatch : fix_obligation :=
  mk_fix_obligation [] (tEvar 0 []) (tSort Sort.type0) Sort.type1.

(** [dom_obligations n Δ b T] reads [n] lambdas of [b] against [n] products
    of [T], through the lifts of [T].  The depth [n] is chosen by the guard
    ([PCUICGuard.guard_depth]): it is the number of abstractions of the body
    the guard's justification reads.  A body or a type that is too short
    gives [annotation_mismatch]. *)
Fixpoint dom_obligations (n : nat) (Δ : context) (b T : term) {struct T} : list fix_obligation :=
  match n with
  | 0 => []
  | S n' =>
    match T with
    | tUp _ _ T' => dom_obligations n Δ b T'
    | tProd na s1 _ A B =>
        match b with
        | tLambda _ s1L s2L AL BL b' =>
            let Δ' := Δ ,, vass na s1 A in
            mk_fix_obligation Δ A (tSort s1) (Sort.super s1)
            :: mk_fix_obligation Δ' (tRel 0) (lift0 1 AL) s1L
            :: mk_fix_obligation Δ' BL (tSort s2L) (Sort.super s2L)
            :: mk_fix_obligation Δ' b' BL s2L
            :: dom_obligations n' Δ' b' B
        | _ => [annotation_mismatch]
        end
    | _ => [annotation_mismatch]
    end
  end.

Definition domain_obligations_at (depth : def sort term -> nat) (mfix : mfixpoint)
    : list fix_obligation :=
  flat_map (fun d => dom_obligations (depth d) [] d.(dbody) (lift0 #|mfix| d.(dtype))) mfix.

(** The same walk as a predicate, in the absolute context. *)
Fixpoint dom_agree (P : context -> term -> term -> Type) (n : nat) (Δ : context) (b T : term)
    {struct T} : Type :=
  match n with
  | 0 => unit
  | S n' =>
    match T with
    | tUp _ _ T' => dom_agree P n Δ b T'
    | tProd na s1 _ A B =>
        match b with
        | tLambda _ s1L s2L AL BL b' =>
            let Δ' := Δ ,, vass na s1 A in
            P Δ A (tSort s1) ×
            P Δ' (tRel 0) (lift0 1 AL) ×
            P Δ' BL (tSort s2L) ×
            P Δ' b' BL ×
            dom_agree P n' Δ' b' B
        | _ => False
        end
    | _ => False
    end
  end.

(** The shape the walk asks to the depth [n]: abstractions of the body
    against products of the type, through the lifts of the type.  A guard
    accepts only blocks of the shape of its depth
    ([PCUICGuardObligations.guard_depth_shape]). *)
Fixpoint head_prod (T : term) : option term :=
  match T with
  | tUp _ _ T' => head_prod T'
  | tProd _ _ _ _ B => Some B
  | _ => None
  end.

Fixpoint dom_shape (n : nat) (b T : term) {struct n} : bool :=
  match n with
  | 0 => true
  | S n' =>
    match head_prod T, b with
    | Some B, tLambda _ _ _ _ _ b' => dom_shape n' b' B
    | _, _ => false
    end
  end.

Lemma head_prod_lift m T : forall k,
  head_prod (lift m k T) = option_map (lift m (S k)) (head_prod T).
Proof.
  induction T; intro kk; cbn; try reflexivity.
  apply IHT.
Qed.

Lemma dom_shape_lift n : forall b T m k, dom_shape n b (lift m k T) = dom_shape n b T.
Proof.
  induction n as [|n ih]; intros b T m k; cbn; [reflexivity|].
  rewrite head_prod_lift. destruct (head_prod T); cbn; [|reflexivity].
  destruct b; try reflexivity. apply ih.
Qed.

Lemma dom_obligations_zero Δ b T : dom_obligations 0 Δ b T = [].
Proof. destruct T; reflexivity. Qed.

Lemma domain_obligations_at_zero depth mfix :
  (forall d, depth d = 0) -> domain_obligations_at depth mfix = [].
Proof.
  intro h. unfold domain_obligations_at. generalize #|mfix| as k. intro k.
  induction mfix as [|d l ih]; cbn; [reflexivity|].
  rewrite h. rewrite dom_obligations_zero. exact ih.
Qed.

Local Lemma dom_All_cons_inv {A} (P : A -> Type) x l : All P (x :: l) -> P x × All P l.
Proof. intro h. inversion h; subst. split; assumption. Qed.

Definition mismatch_absurd (P : context -> term -> term -> Type) : Type :=
  forall Γ, P Γ (tEvar 0 []) (tSort Sort.type0) -> False.

Lemma dom_agree_of_obligations (P : context -> term -> term -> Type) Γ n Δ b T :
  mismatch_absurd P ->
  All (fun ob => P (Γ ,,, ob_ctx ob) (ob_term ob) (ob_type ob)) (dom_obligations n Δ b T) ->
  dom_agree P n (Γ ,,, Δ) b T.
Proof.
  intro bad.
  assert (hm : All (fun ob => P (Γ ,,, ob_ctx ob) (ob_term ob) (ob_type ob)) [annotation_mismatch]
               -> False).
  { intro h. apply dom_All_cons_inv in h as [h _]. exact (bad _ h). }
  induction T in n, Δ, b |- *; destruct n as [|n]; cbn; try (intros; exact tt);
    try (intro h; exact (hm h)); try exact (IHT (S n) _ _).
  - destruct b; try (intro h; exact (hm h)).
    intro h. apply dom_All_cons_inv in h as [p1 h]. apply dom_All_cons_inv in h as [p2 h].
    apply dom_All_cons_inv in h as [p3 h]. apply dom_All_cons_inv in h as [p4 h]. cbn in *.
    repeat split; try assumption. now apply (IHT2 n (Δ ,, vass _ _ _)).
Qed.

Lemma dom_obligations_of_agree (P : context -> term -> term -> Type) Γ n Δ b T :
  dom_agree P n (Γ ,,, Δ) b T ->
  All (fun ob => P (Γ ,,, ob_ctx ob) (ob_term ob) (ob_type ob)) (dom_obligations n Δ b T).
Proof.
  induction T in n, Δ, b |- *; destruct n as [|n]; cbn; try solve [intros; constructor];
    try solve [intros []]; try exact (IHT (S n) _ _).
  - destruct b; try solve [intros []].
    intros (? & ? & ? & ? & h).
    constructor; [assumption|]. constructor; [assumption|].
    constructor; [assumption|]. constructor; [assumption|].
    exact (IHT2 n (Δ ,, vass _ _ _) _ h).
Qed.

Lemma dom_agree_impl (P Q : context -> term -> term -> Type) n Δ b T :
  dom_agree P n Δ b T -> (forall Δ t T, P Δ t T -> Q Δ t T) -> dom_agree Q n Δ b T.
Proof.
  intros h f. induction T in n, Δ, b, h |- *; destruct n as [|n]; cbn in *; try exact tt;
    try solve [destruct h]; try exact (IHT (S n) _ _ h).
  - destruct b; try solve [destruct h]. destruct h as (? & ? & ? & ? & h).
    repeat split; auto.
Qed.

(** The form [type_Fix] and [conv_Fix] ask it in, and its view. *)
Lemma domain_obligations_agree (P : context -> term -> term -> Type) depth Γ (mfix : mfixpoint) types :
  mismatch_absurd P ->
  All (fun ob => P (Γ ,,, types ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (domain_obligations_at depth mfix) ->
  All (fun d => dom_agree P (depth d) (Γ ,,, types) d.(dbody) (lift0 #|mfix| d.(dtype))) mfix.
Proof.
  intro bad. unfold domain_obligations_at. generalize #|mfix| as k. intros k h.
  induction mfix as [|d mfix ih]; cbn in *; [constructor|].
  apply All_app in h as [h1 h2]. constructor; [|now apply ih].
  now apply (dom_agree_of_obligations P (Γ ,,, types) _ []).
Qed.

Lemma domain_agree_obligations (P : context -> term -> term -> Type) depth Γ (mfix : mfixpoint) types :
  All (fun d => dom_agree P (depth d) (Γ ,,, types) d.(dbody) (lift0 #|mfix| d.(dtype))) mfix ->
  All (fun ob => P (Γ ,,, types ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (domain_obligations_at depth mfix).
Proof.
  unfold domain_obligations_at. generalize #|mfix| as k. intros k h.
  induction h as [|d mfix hd h ih]; cbn in *; [constructor|].
  apply All_app_inv; [|exact ih].
  now apply (dom_obligations_of_agree P (Γ ,,, types) _ []).
Qed.

(** The obligations depend on the depth function only through its values on
    the block. *)
Lemma domain_obligations_at_ext depth depth' (mfix : mfixpoint) :
  map depth mfix = map depth' mfix ->
  domain_obligations_at depth mfix = domain_obligations_at depth' mfix.
Proof.
  unfold domain_obligations_at. generalize #|mfix| as k. intros k e.
  induction mfix as [|d mfix ih]; cbn in *; [reflexivity|].
  injection e as e1 e2. rewrite e1. f_equal. now apply ih.
Qed.

(** Moving the obligations of a block to another block, definition by
    definition, when the depths agree. *)
Lemma domain_obligations_transport (P Q : context -> term -> term -> Type) depth depth'
    Γ Γ' (mfix mfix' : mfixpoint) types types' :
  mismatch_absurd P ->
  map depth' mfix' = map depth mfix ->
  All2 (fun d d' => forall n,
          dom_agree P n (Γ ,,, types) d.(dbody) (lift0 #|mfix| d.(dtype)) ->
          dom_agree Q n (Γ' ,,, types') d'.(dbody) (lift0 #|mfix'| d'.(dtype))) mfix mfix' ->
  All (fun ob => P (Γ ,,, types ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (domain_obligations_at depth mfix) ->
  All (fun ob => Q (Γ' ,,, types' ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (domain_obligations_at depth' mfix').
Proof.
  intros bad e h2 h.
  apply domain_agree_obligations.
  pose proof (domain_obligations_agree P depth Γ mfix types bad h) as ha. clear h.
  revert e ha h2. generalize #|mfix| as k. generalize #|mfix'| as k'. intros k' k e ha h2.
  induction h2 as [|d d' l l' hd h2 ih] in e, ha |- *; [constructor|].
  cbn in e. injection e as e1 e2. inversion ha; subst.
  constructor; [|now apply ih].
  rewrite e1. now apply hd.
Qed.

(** ** Arguments of a spine against a telescope of products

    [spine_obligations args T] pairs each argument of a spine with the
    domain it must inhabit when the head has the type [T], a telescope of
    products: the domain of the first product, then those of its codomain
    instantiated with the argument.  The quotient computation rules ask the
    arguments of the [Quot.lift] and [Quot.mk] spines at the domains of the
    DECLARED types of these constants, since the annotations of the
    application nodes need not be these domains syntactically. *)
Fixpoint spine_obligations (args : list term) (T : term) {struct args} : list (term × term) :=
  match args with
  | [] => []
  | a :: l =>
      match T with
      | tProd _ _ _ A B => (a, A) :: spine_obligations l (subst1 a 0 B)
      | _ => []
      end
  end.
