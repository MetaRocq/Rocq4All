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
  intro h. depind h; [|eauto].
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

Definition natlit_nat_shape (mdecl : mutual_inductive_body) : Prop :=
  mdecl.(ind_finite) = Finite /\ mdecl.(ind_npars) = 0 /\ mdecl.(ind_params) = [] /\
  mdecl.(ind_universes) = Monomorphic_ctx /\
  exists idecl zero succ, mdecl.(ind_bodies) = [idecl] /\
    idecl.(ind_indices) = [] /\ idecl.(ind_sort) = Sort.type0 /\
    idecl.(ind_ctors) = [zero; succ] /\
    zero.(cstr_args) = [] /\ zero.(cstr_indices) = [] /\
    (exists na, succ.(cstr_args) = [vass na Sort.type0 (tRel 0)]) /\ succ.(cstr_indices) = [].

Definition natlit_bool_shape (mdecl : mutual_inductive_body) : Prop :=
  mdecl.(ind_finite) = Finite /\ mdecl.(ind_npars) = 0 /\ mdecl.(ind_params) = [] /\
  mdecl.(ind_universes) = Monomorphic_ctx /\
  exists idecl false true, mdecl.(ind_bodies) = [idecl] /\
    idecl.(ind_indices) = [] /\ idecl.(ind_sort) = Sort.type0 /\
    idecl.(ind_ctors) = [false; true] /\
    false.(cstr_args) = [] /\ false.(cstr_indices) = [] /\
    true.(cstr_args) = [] /\ true.(cstr_indices) = [].

Definition natlit_op_returns_bool (op : NatLit.nat_op) : bool :=
  match op with NatLit.NatBeq | NatLit.NatBle => true | _ => false end.

(** The type of a constant tagged with [r]: for an operation [RoleOp op],
    [Nat -> Nat -> Nat], or [Nat -> Nat -> Bool] for the two comparisons; for
    the auxiliary [RoleAux AuxPred], [Nat -> Nat].  The clause binds once the
    retroknowledge names [Nat] (and [Bool]): before that no literal is
    typable, so the tag has nothing to act on.  Requiring the names outright
    would make a tagged constant ill-formed in a primitive-free environment,
    whose retroknowledge is empty, and break [retroknowledge_wellformed_of_free]. *)
Definition natlit_op_type (retro : Retroknowledge.t) (r : NatLit.nat_role) (ty : term) : Prop :=
  forall nat, retro.(Retroknowledge.retro_nat) = Some nat ->
  let natT := tInd (mkInd nat 0) [] [] in
  match r with
  | NatLit.RoleOp op =>
    exists res, (if natlit_op_returns_bool op
      then forall bool, retro.(Retroknowledge.retro_bool) = Some bool -> res = tInd (mkInd bool 0) [] []
      else res = natT) /\
    exists na1 na2, ty = tProd na1 Sort.type0 Sort.type0 natT (tProd na2 Sort.type0 Sort.type0 natT res)
  | NatLit.RoleAux NatLit.AuxPred =>
    exists na, ty = tProd na Sort.type0 Sort.type0 natT natT
  end.

Definition natlit_wellformed (Σ : global_env) : Prop :=
  (* NATLIT-STAGING: removed in WP6.  Until the literal rules and their
     checks exist, no environment registers [Nat] or [Bool]. *)
  (Σ.(retroknowledge).(Retroknowledge.retro_nat) = None /\
   Σ.(retroknowledge).(Retroknowledge.retro_bool) = None) /\
  (forall kn mdecl, Σ.(retroknowledge).(Retroknowledge.retro_nat) = Some kn ->
     declared_minductive Σ kn mdecl -> natlit_nat_shape mdecl) /\
  (forall kn mdecl, Σ.(retroknowledge).(Retroknowledge.retro_bool) = Some kn ->
     declared_minductive Σ kn mdecl -> natlit_bool_shape mdecl) /\
  (forall c cdecl op, declared_constant Σ c cdecl -> cdecl.(cst_nat_op) = Some op ->
     natlit_op_type Σ.(retroknowledge) op cdecl.(cst_type)).

(** The premise [retroknowledge_wellformed_cons] asks of a new declaration. *)
Definition natlit_decl_wellformed (retro : Retroknowledge.t) (kn : kername) (d : global_decl) : Prop :=
  match d with
  | ConstantDecl cdecl => forall op, cdecl.(cst_nat_op) = Some op -> natlit_op_type retro op cdecl.(cst_type)
  | InductiveDecl mdecl =>
      (retro.(Retroknowledge.retro_nat) = Some kn -> natlit_nat_shape mdecl) /\
      (retro.(Retroknowledge.retro_bool) = Some kn -> natlit_bool_shape mdecl)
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
    split; [rewrite e; split; reflexivity|].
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

Lemma retroknowledge_wellformed_nil univs retro :
  (* NATLIT-STAGING: removed in WP6 *)
  retro.(Retroknowledge.retro_nat) = None -> retro.(Retroknowledge.retro_bool) = None ->
  retroknowledge_wellformed_env (mk_global_env univs [] retro).
Proof.
  intros hn hb. split; [intros tag c cdecl _ h; destruct h|].
  split; [split; assumption|]. cbn.
  split; [|split]; [intros ? ? _ h|intros ? ? _ h|intros ? ? ? h]; destruct h.
Qed.

Lemma retroknowledge_wellformed_cons univs retro ds kn d :
  retroknowledge_wellformed_env (mk_global_env univs ds retro) ->
  (forall tag cdecl, primitive_constant (mk_global_env univs ds retro) tag = Some kn ->
    d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None) ->
  natlit_decl_wellformed retro kn d ->
  retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro).
Proof.
  intros [prefix [stage [hnat [hbool hop]]]] new newlit. split.
  { intros tag c cdecl hc [here|there].
    - injection here as e1 e2. subst. exact (new tag cdecl hc eq_refl).
    - exact (prefix tag c cdecl hc there). }
  split; [exact stage|]. cbn in *.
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

(** NATLIT-STAGING: removed in WP6.  The executable test of the staging
    clause of [natlit_wellformed]: neither [Nat] nor [Bool] is registered. *)
Definition natlit_staged (retro : Retroknowledge.t) : bool :=
  match retro.(Retroknowledge.retro_nat), retro.(Retroknowledge.retro_bool) with
  | None, None => true
  | _, _ => false
  end.

Lemma natlit_staged_spec retro :
  natlit_staged retro = true <->
  retro.(Retroknowledge.retro_nat) = None /\ retro.(Retroknowledge.retro_bool) = None.
Proof.
  unfold natlit_staged.
  destruct (Retroknowledge.retro_nat retro), (Retroknowledge.retro_bool retro);
    split; intros h; try discriminate h; try (exact (conj eq_refl eq_refl));
    try reflexivity; destruct h; discriminate.
Qed.

Lemma natlit_staged_env (Σ : global_env) :
  retroknowledge_wellformed_env Σ -> natlit_staged Σ.(retroknowledge) = true.
Proof. intros [_ [stage _]]. now apply natlit_staged_spec. Qed.

(** NATLIT-STAGING: removed in WP6.  While nothing is registered, every
    declaration meets the literal clauses. *)
Lemma natlit_decl_wellformed_staged retro kn d :
  retro.(Retroknowledge.retro_nat) = None -> retro.(Retroknowledge.retro_bool) = None ->
  natlit_decl_wellformed retro kn d.
Proof.
  intros hn hb. destruct d as [cdecl|mdecl]; cbn.
  - intros op _ nat e. rewrite hn in e. discriminate e.
  - split; intros e; [rewrite hn in e|rewrite hb in e]; discriminate e.
Qed.

(** NATLIT-STAGING: removed in WP6.  [retroknowledge_wellformed_cons] with
    the literal premise discharged by the staging clause of the prefix. *)
Lemma retroknowledge_wellformed_cons_staged univs retro ds kn d :
  retroknowledge_wellformed_env (mk_global_env univs ds retro) ->
  (forall tag cdecl, primitive_constant (mk_global_env univs ds retro) tag = Some kn ->
    d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None) ->
  retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro).
Proof.
  intros h new. apply (retroknowledge_wellformed_cons _ _ _ _ _ h new).
  destruct h as [_ [[hn hb] _]]. now apply natlit_decl_wellformed_staged.
Qed.

(** NATLIT-STAGING: removed in WP6.  While nothing is registered, the
    literal clauses hold for every environment. *)
Lemma natlit_wellformed_staged (Σ : global_env) :
  natlit_staged Σ.(retroknowledge) = true -> natlit_wellformed Σ.
Proof.
  intros staged. apply natlit_staged_spec in staged as [hn hb].
  split; [split; assumption|].
  split; [|split].
  - intros kn mdecl e. rewrite hn in e. discriminate e.
  - intros kn mdecl e. rewrite hb in e. discriminate e.
  - intros c cdecl op _ _ nat e. rewrite hn in e. discriminate e.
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
  unfold on_constant_decl. split; [|exact I]. cbn. split; [exact tt|].
  exists (Sort.super Sort.type0). split; [|split; [exact I|apply relevance_super]].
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
    split; [apply type_Sort; [constructor|exact wfs]|split; [reflexivity|apply relevance_super]]. }
  unfold on_constant_decl. split; [|exact I]. cbn. split; [exact tt|].
  eexists. split; [|split; [exact I|]].
  - unfold tImpl. cbn [lift]. eapply type_Prod; [exact dom|].
    apply type_Sort; [|exact wfs]. constructor; [constructor|exact dom].
  - reflexivity.
Qed.

(** Extending the environment by an inductive declaration keeps the retroknowledge
    well formed: the registered constants stay declared as before. *)
#[global] Instance retroknowledge_wellformed_arities_env (Σ : global_env_ext) kn mdecl
  {h : RetroknowledgeWellformed Σ} : RetroknowledgeWellformed (arities_env Σ kn mdecl).
Proof.
  destruct h as [h [[hn hb] [_ [_ hop]]]]. split.
  - intros tag c cdecl hc hd. destruct hd as [here|there].
    + injection here as _ e. discriminate e.
    + exact (h tag c cdecl hc there).
  - (* NATLIT-STAGING: removed in WP6.  Once [Nat] can be registered, the
       arities-only copy of [kn] would have to satisfy the [Nat] shape too. *)
    split; [split; assumption|]. cbn.
    split; [|split]; [intros ? ? h'; rewrite hn in h'; discriminate h'
                     |intros ? ? h'; rewrite hb in h'; discriminate h'|].
    intros c cdecl op [here|there] e.
    + injection here as _ e'. discriminate e'.
    + exact (hop c cdecl op there e).
Qed.
