(** * Environments without primitive values

    [type_Prim] types a primitive value only when the environment's
    retroknowledge names the constant standing for its type.  An
    environment whose retroknowledge is empty therefore types no
    primitive value at all.  The executable checkers of this
    development do not infer or compare primitive values; their
    soundness and completeness statements assume such an environment
    through the class [PrimitiveFree]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitive PCUICWfUniverses.
From Equations.Prop Require Import DepElim.

Definition primitive_free (Σ : global_env) : Prop :=
  Σ.(retroknowledge) = Retroknowledge.empty.

Class PrimitiveFree (Σ : global_env_ext) : Prop :=
  primitive_free_ext : primitive_free Σ.1.

Lemma primitive_free_constant Σ tag :
  primitive_free Σ -> primitive_constant Σ tag = None.
Proof. intro h. unfold primitive_constant. rewrite h. now destruct tag. Qed.

(** The weaker condition the export of a checked environment needs: no
    primitive type is registered, so no primitive value is typable.  Unlike
    [primitive_free], it leaves the other fields of the retroknowledge
    (Lean's quotient interface) free. *)
Definition no_primitive_types (Σ : global_env) : Prop :=
  forall tag, primitive_constant Σ tag = None.

Definition no_primitive_types_retro (r : Retroknowledge.t) : Prop :=
  r.(Retroknowledge.retro_int63) = None /\ r.(Retroknowledge.retro_float64) = None /\
  r.(Retroknowledge.retro_string) = None /\ r.(Retroknowledge.retro_array) = None.

Lemma no_primitive_types_retro_spec Σ :
  no_primitive_types Σ <-> no_primitive_types_retro Σ.(retroknowledge).
Proof.
  unfold no_primitive_types, no_primitive_types_retro, primitive_constant. split.
  - intros h. repeat split; [exact (h primInt)|exact (h primFloat)|exact (h primString)|exact (h primArray)].
  - intros (h1 & h2 & h3 & h4) []; assumption.
Qed.

Lemma primitive_free_no_primitive_types Σ : primitive_free Σ -> no_primitive_types Σ.
Proof. intros h tag. exact (primitive_free_constant Σ tag h). Qed.

Lemma typing_tPrim_absurd {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  {hfree : PrimitiveFree Σ} {Γ p T} : Σ ;;; Γ |- tPrim p : T -> False.
Proof.
  intro h. depind h; [|eauto..].
  rewrite (primitive_free_constant _ _ hfree) in e. discriminate e.
Qed.

(** Extending the declarations keeps the retroknowledge, so the class
    propagates to every environment built by prepending declarations. *)
#[global] Instance primitive_free_add_global_decl (Σ : global_env_ext) d
  {hfree : PrimitiveFree Σ} : PrimitiveFree (add_global_decl Σ.1 d, Σ.2).
Proof. exact hfree. Qed.

#[global] Instance primitive_free_arities_env (Σ : global_env_ext) kn mdecl
  {hfree : PrimitiveFree Σ} : PrimitiveFree (arities_env Σ kn mdecl).
Proof. exact hfree. Qed.

(** ** Well-registered primitives

    A registered primitive constant must be declared with the invariants
    the typing rule [type_Prim] asks for.  A primitive-free environment
    satisfies this vacuously; a checked environment establishes it by
    inspecting the declarations named by its retroknowledge. *)

(** ** Natural number literals

    The retroknowledge may name Lean's [Nat] and [Bool] inductives, and a
    constant may carry a [cst_nat_op] tag naming the [Nat] operation the
    kernel accelerates on literals.  Each such name must have the shape the
    literal rules assume.  The clauses are read on any prefix: a name that
    is not yet declared there constrains nothing. *)

(** The sort of [Nat] and [Bool]: Lean's [Type] is [Sort 1], imported as
    [Sort.type1] (v2.2 §2.2, G2). *)
Definition natlit_sort : sort := Sort.type1.

(** The type of [Nat] literals, [ind] being the registered [Nat]. *)
Definition natlit_natT (ind : inductive) : term := tInd ind [] [].

(** [ind] is the first body of a universe-free ([NatLit.nat_univ_free_ctx]), parameterless, relevant
    inductive in [natlit_sort] with constructors [zero : Nat] and
    [succ : Nat -> Nat].  The constructor argument names [ind] itself.
    Binder sorts are left free: typing pins them only up to cumulativity,
    and Template syntax, which the checker reads, does not carry them.
    Finiteness is not part of the shape ([Finite] or [BiFinite]): the
    literal folds, [case] and [fix] do not depend on it, and a Lean export
    may flag a recursive [Nat] [isRec: false]. *)
Definition natlit_nat_shape (ind : inductive) (mdecl : mutual_inductive_body) : Prop :=
  ind.(inductive_ind) = 0 /\
  mdecl.(ind_finite) <> CoFinite /\ mdecl.(ind_npars) = 0 /\ mdecl.(ind_params) = [] /\
  NatLit.nat_univ_free_ctx mdecl.(ind_universes) = true /\ mdecl.(ind_variance) = None /\
  exists idecl zero succ, mdecl.(ind_bodies) = [idecl] /\
    idecl.(ind_indices) = [] /\ idecl.(ind_sort) = natlit_sort /\
    idecl.(ind_relevance) = Relevant /\
    idecl.(ind_ctors) = [zero; succ] /\
    zero.(cstr_args) = [] /\ zero.(cstr_indices) = [] /\
    (exists na s, succ.(cstr_args) = [vass na s (natlit_natT ind)]) /\ succ.(cstr_indices) = [].

(** [Bool].  As for [Nat], finiteness is not part of the shape: an
    inductive (not coinductive) type, [Finite] or [BiFinite]. *)
Definition natlit_bool_shape (ind : inductive) (mdecl : mutual_inductive_body) : Prop :=
  ind.(inductive_ind) = 0 /\
  mdecl.(ind_finite) <> CoFinite /\ mdecl.(ind_npars) = 0 /\ mdecl.(ind_params) = [] /\
  NatLit.nat_univ_free_ctx mdecl.(ind_universes) = true /\ mdecl.(ind_variance) = None /\
  exists idecl false true, mdecl.(ind_bodies) = [idecl] /\
    idecl.(ind_indices) = [] /\ idecl.(ind_sort) = natlit_sort /\
    idecl.(ind_relevance) = Relevant /\
    idecl.(ind_ctors) = [false; true] /\
    false.(cstr_args) = [] /\ false.(cstr_indices) = [] /\
    true.(cstr_args) = [] /\ true.(cstr_indices) = [].

Definition natlit_op_returns_bool (op : NatLit.nat_op) : bool :=
  match op with NatLit.NatBeq | NatLit.NatBle => true | _ => false end.

(** The type of a constant tagged with [r]: for an operation [RoleOp op],
    [Nat -> Nat -> Nat], or [Nat -> Nat -> Bool] for the two comparisons; for
    the auxiliary [RoleAux AuxPred], [Nat -> Nat].  The clause binds once the
    retroknowledge names [Nat]; the comparisons then also need [Bool].  Before
    [Nat] is named no literal is
    typable, so the tag has nothing to act on.  Requiring the names outright
    would make a tagged constant ill-formed in a primitive-free environment,
    whose retroknowledge is empty, and break [retroknowledge_wellformed_of_free]. *)
Definition natlit_op_type (retro : Retroknowledge.t) (r : NatLit.nat_role) (ty : term) : Prop :=
  forall nat, retro.(Retroknowledge.retro_nat) = Some nat ->
  let natT := natlit_natT (mkInd nat 0) in
  match r with
  | NatLit.RoleOp op =>
    exists res, (if natlit_op_returns_bool op
      then exists bool, retro.(Retroknowledge.retro_bool) = Some bool /\ res = natlit_natT (mkInd bool 0)
      else res = natT) /\
    exists na1 s1 s2 na2 s3 s4, ty = tProd na1 s1 s2 natT (tProd na2 s3 s4 natT res)
  | NatLit.RoleAux NatLit.AuxPred =>
    exists na s1 s2, ty = tProd na s1 s2 natT natT
  end.

Definition natlit_wellformed (Σ : global_env) : Prop :=
  (forall kn mdecl, Σ.(retroknowledge).(Retroknowledge.retro_nat) = Some kn ->
     declared_minductive Σ kn mdecl -> natlit_nat_shape (mkInd kn 0) mdecl) /\
  (forall kn mdecl, Σ.(retroknowledge).(Retroknowledge.retro_bool) = Some kn ->
     declared_minductive Σ kn mdecl -> natlit_bool_shape (mkInd kn 0) mdecl) /\
  (forall c cdecl op, declared_constant Σ c cdecl -> cdecl.(cst_nat_op) = Some op ->
     natlit_op_type Σ.(retroknowledge) op cdecl.(cst_type)).

(** The premise [retroknowledge_wellformed_cons] asks of a new declaration. *)
Definition natlit_decl_wellformed (retro : Retroknowledge.t) (kn : kername) (d : global_decl) : Prop :=
  match d with
  | ConstantDecl cdecl => forall op, cdecl.(cst_nat_op) = Some op -> natlit_op_type retro op cdecl.(cst_type)
  | InductiveDecl mdecl =>
      (retro.(Retroknowledge.retro_nat) = Some kn -> natlit_nat_shape (mkInd kn 0) mdecl) /\
      (retro.(Retroknowledge.retro_bool) = Some kn -> natlit_bool_shape (mkInd kn 0) mdecl)
  end.

Class RetroknowledgeWellformed (Σ : global_env_ext) : Prop := {
  retroknowledge_wellformed : forall tag c cdecl,
    primitive_constant Σ tag = Some c -> declared_constant Σ c cdecl ->
    primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None;
  retroknowledge_natlit_wellformed : natlit_wellformed Σ.1 }.

#[global] Instance retroknowledge_wellformed_of_free (Σ : global_env_ext)
  {hfree : PrimitiveFree Σ} : RetroknowledgeWellformed Σ.
Proof.
  split.
  - intros tag c cdecl h. rewrite (primitive_free_constant _ _ hfree) in h. discriminate h.
  - pose proof (e := hfree : primitive_free Σ.1). unfold primitive_free in e.
    split; [|split]; [intros ? ? h|intros ? ? h|intros ? ? ? ? ? ? h]; rewrite e in h; discriminate h.
Qed.

(** ** Well-formed retroknowledge as an invariant of environment prefixes

    [retroknowledge_wellformed_env] is the class above read on a bare
    environment; it holds of the empty prefix and is preserved by adding a
    declaration that is either not registered or carries the invariants.
    The two hand-built declarations are the elaborations the kernel uses
    for registered constants of the expected shape. *)

Definition retroknowledge_wellformed_env (Σ : global_env) : Prop :=
  (forall tag c cdecl, primitive_constant Σ tag = Some c -> declared_constant Σ c cdecl ->
    primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None) /\
  natlit_wellformed Σ.

Lemma retroknowledge_wellformed_of_env (Σ : global_env_ext) :
  retroknowledge_wellformed_env Σ.1 -> RetroknowledgeWellformed Σ.
Proof. intros [h1 h2]. exact {| retroknowledge_wellformed := h1; retroknowledge_natlit_wellformed := h2 |}. Qed.

(** The class reads [Σ] only through [Σ.1]; since WP1 made it a two-field
    record, this transport replaces the conversion that the single-field
    class used to give for free. *)
Lemma retroknowledge_wellformed_univs (Σ : global_env_ext) univs :
  RetroknowledgeWellformed Σ -> RetroknowledgeWellformed (Σ.1, univs).
Proof. intros [h1 h2]. exact (Build_RetroknowledgeWellformed (Σ.1, univs) h1 h2). Qed.

Lemma retroknowledge_wellformed_nil univs retro :
  retroknowledge_wellformed_env (mk_global_env univs [] retro).
Proof.
  split; [intros tag c cdecl _ h; destruct h|]. cbn.
  split; [|split]; [intros ? ? _ h|intros ? ? _ h|intros ? ? ? h]; destruct h.
Qed.

Lemma retroknowledge_wellformed_cons univs retro ds kn d :
  retroknowledge_wellformed_env (mk_global_env univs ds retro) ->
  (forall tag cdecl, primitive_constant (mk_global_env univs ds retro) tag = Some kn ->
    d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None) ->
  natlit_decl_wellformed retro kn d ->
  retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro).
Proof.
  intros [prefix [hnat [hbool hop]]] new newlit. split.
  { intros tag c cdecl hc [here|there].
    - injection here as e1 e2. subst. exact (new tag cdecl hc eq_refl).
    - exact (prefix tag c cdecl hc there). }
  cbn in *.
  split; [|split].
  - intros kn' mdecl hk [here|there].
    + injection here as -> ->. exact (proj1 newlit hk).
    + exact (hnat kn' mdecl hk there).
  - intros kn' mdecl hk [here|there].
    + injection here as -> ->. exact (proj2 newlit hk).
    + exact (hbool kn' mdecl hk there).
  - intros c cdecl op [here|there] e.
    + injection here as -> ->. exact (newlit op e).
    + exact (hop c cdecl op there e).
Qed.

(** The [Nat]-operation tag [op] is carried through unchanged: typing does
    not look at it, and the checker does not decide it here. *)
Definition prim_scalar_decl (op : option NatLit.nat_role) : constant_body :=
  {| cst_type := tSort Sort.type0; cst_body := None;
     cst_universes := Monomorphic_ctx; cst_relevance := rel_of_Type; cst_quot := None; cst_nat_op := op |}.

Definition prim_array_sort : sort := sType (Universe.of_level (Level.lvar 0)).

Definition prim_array_decl (op : option NatLit.nat_role) : constant_body :=
  {| cst_type := tImpl (Sort.super prim_array_sort) (Sort.super prim_array_sort)
       (tSort prim_array_sort) (tSort prim_array_sort);
     cst_body := None; cst_universes := Polymorphic_ctx array_uctx; cst_relevance := rel_of_Type; cst_quot := None; cst_nat_op := op |}.

Lemma prim_scalar_decl_typed {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) (kn : kername) op :
  on_constant_decl (lift_typing typing) (Σ, Monomorphic_ctx) kn (prim_scalar_decl op).
Proof.
  unfold on_constant_decl. split; [|exact (box I)]. cbn. split; [exact tt|].
  exists (Sort.super Sort.type0). split; [|constructor; split; [exact I|apply relevance_super]].
  apply type_Sort; [constructor|apply wf_sort_type0].
Qed.


Lemma prim_array_sort_wf {cf : checker_flags} (Σ : global_env) :
  wf_sort (Σ, Polymorphic_ctx array_uctx) prim_array_sort.
Proof.
  unfold prim_array_sort. cbn [wf_sort]. intros l hl.
  unfold Universe.of_level in hl. apply LevelExprSet.singleton_spec in hl. subst l. cbn.
  apply LevelSet.union_spec. left. cbn.
  apply LevelSet.add_spec. left. reflexivity.
Qed.

Lemma prim_array_decl_typed {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) (kn : kername) op :
  on_constant_decl (lift_typing typing) (Σ, Polymorphic_ctx array_uctx) kn (prim_array_decl op).
Proof.
  pose proof (wfs := prim_array_sort_wf Σ).
  set (na := {| binder_name := nAnon; binder_relevance := rel_of_Type |}).
  assert (dom : lift_typing typing (Σ, Polymorphic_ctx array_uctx) []
    (j_vass_s na (tSort prim_array_sort) (Sort.super prim_array_sort))).
  { split; [exact tt|]. exists (Sort.super prim_array_sort).
    split; [apply type_Sort; [constructor|exact wfs]|constructor; split; [reflexivity|apply relevance_super]]. }
  unfold on_constant_decl. split; [|exact (box I)]. cbn. split; [exact tt|].
  eexists. split; [|constructor; split; [exact I|]].
  - unfold tImpl. cbn [lift]. eapply type_Prod; [exact dom|].
    apply type_Sort; [|exact wfs]. constructor; [constructor|exact dom].
  - reflexivity.
Qed.

(** Extending the environment by an inductive declaration keeps the retroknowledge
    well formed: the registered constants stay declared as before. *)
#[global] Instance retroknowledge_wellformed_arities_env (Σ : global_env_ext) kn mdecl
  {h : RetroknowledgeWellformed Σ} : RetroknowledgeWellformed (arities_env Σ kn mdecl).
Proof.
Admitted. (* PROTO-ADMIT: S2.  With [Nat] registrable, the arities-only copy of
   the registered [kn] has no constructors and fails [natlit_nat_shape]. *)
