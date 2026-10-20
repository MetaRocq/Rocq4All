(** * Thunk.v — the sealed suspension interface of the lazy evaluator (M2b, DESIGN.md §19 C41)

    [THUNK] is the contract the tree evaluator ([ILLazyMachine]) is
    written against: a type of suspensions, [delay], [force], [pure], and
    the two laws.  The Rocq model is call by name ([force (delay f) = f
    tt]); extraction realises the carrier by OCaml's ['a Lazy.t]
    ([il2/extract/Extract.v]), which computes the same function with
    memoisation (call by need).

    **Sealing** (R7 review §5 risk 3).  A transparent [thunk A := unit ->
    A] lets any Rocq term build or apply a thunk directly; mapped to
    ['a Lazy.t] by [Extract Constant], the extractor then bridges the two
    types with [Obj.magic], and [Lazy.force] on a closure block returns
    the block itself.  The seal cannot be an opaque ascription [Module
    Thunk : THUNK]: the evaluator's value type holds [thunk (option
    tvalue)], and the kernel's positivity check rejects a nested
    occurrence under an abstract type constructor ("Non strictly positive
    occurrence"; there is no positivity annotation for a [Parameter]).
    So the carrier is an inductive with one constructor over [unit -> A]
    (strictly positive, so it nests), and the seal is two-fold:

    - [#[private(matching)]]: outside this module no term can [match] on
      a thunk; [force] is the only eliminator;
    - extraction realises the *inductive* ([Extract Inductive thunk_ =>
      "Lazy.t" ["(fun f -> lazy (f ()))"] "(fun k t -> k (fun () ->
      Lazy.force t))"]) and the three operations: the OCaml type is
      ['a Lazy.t] everywhere, a direct use of the constructor extracts to
      [lazy (f ())] and a match (inside this module only) to
      [Lazy.force]; no [Obj.magic] can arise because the extracted types
      agree.

    [dune build @il2/theories/thunkseal] checks that no other file names
    the carrier's constructor or matches on it. *)

Module Type THUNK.
  Parameter thunk : Type -> Type.
  Parameter delay : forall {A : Type}, (unit -> A) -> thunk A.
  Parameter force : forall {A : Type}, thunk A -> A.
  Parameter pure : forall {A : Type}, A -> thunk A.
  Axiom force_delay : forall (A : Type) (f : unit -> A), force (delay f) = f tt.
  Axiom force_pure : forall (A : Type) (a : A), force (pure a) = a.
End THUNK.

Module Thunk <: THUNK.
  #[private(matching)] Inductive thunk_ (A : Type) : Type := delay_ : (unit -> A) -> thunk_ A.
  Definition thunk : Type -> Type := thunk_.
  Definition delay {A : Type} (f : unit -> A) : thunk A := delay_ A f.
  Definition force {A : Type} (t : thunk A) : A := match t with delay_ _ f => f tt end.
  Definition pure {A : Type} (a : A) : thunk A := delay_ A (fun _ => a).
  Lemma force_delay : forall (A : Type) (f : unit -> A), force (delay f) = f tt.
  Proof. reflexivity. Qed.
  Lemma force_pure : forall (A : Type) (a : A), force (pure a) = a.
  Proof. reflexivity. Qed.
End Thunk.
