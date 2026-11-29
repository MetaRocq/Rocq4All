(* Distributed under the terms of the MIT license. *)
(** Typed conversion for PElim with a choice of induction hypotheses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PElim Require Export PElimEnvironmentTyping.
From MetaRocq.PElim Require Import PElimEliminators PElimEliminatorComputation.
From MetaRocq.PElim.Syntax Require Import PElimClosed.
From Equations Require Import Equations.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** Equality of universe instances is pointwise. *)
Definition cmp_universe_instance
    (cmp_univ : Universe.t -> Universe.t -> Prop) : Instance.t -> Instance.t -> Prop :=
  Forall2 cmp_univ.

(** Compare argument lists along one dependent telescope, substituting the
    left arguments into subsequent domains. Local definitions consume no argument. *)
Inductive conv_ctx_inst (cumul : context -> term -> term -> term -> Type)
    (Γ : context) : list term -> list term -> context -> Type :=
| conv_ctx_inst_nil : conv_ctx_inst cumul Γ [] [] []
| conv_ctx_inst_ass na s t i i' inst inst' Δ :
    cumul Γ i i' t ->
    conv_ctx_inst cumul Γ inst inst' (subst_telescope [i] 0 Δ) ->
    conv_ctx_inst cumul Γ (i :: inst) (i' :: inst') (vass na s t :: Δ)
| conv_ctx_inst_def na s b t inst inst' Δ :
    conv_ctx_inst cumul Γ inst inst' (subst_telescope [b] 0 Δ) ->
    conv_ctx_inst cumul Γ inst inst' (vdef na s b t :: Δ).
From MetaRocq.Utils Require Import MRNoConfusion.

Derive Signature NoConfusion for conv_ctx_inst.

(** Typing premises for primitive payloads, shared by typing and conversion. *)
Variant primitive_typing_hyps `{checker_flags}
  (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
  Σ Γ : prim_val -> Type :=
| prim_int_hyps i : primitive_typing_hyps typing Σ Γ (primInt; primIntModel i)
| prim_float_hyps f : primitive_typing_hyps typing Σ Γ (primFloat; primFloatModel f)
| prim_string_hyps s : primitive_typing_hyps typing Σ Γ (primString; primStringModel s)
| prim_array_hyps a
  (wfl : wf_universe Σ a.(array_universe))
  (hty : typing Σ Γ a.(array_type) (tSort (sType a.(array_universe))))
  (hdef : typing Σ Γ a.(array_default) a.(array_type))
  (hvalue : All (fun x => typing Σ Γ x a.(array_type)) a.(array_value)) :
  primitive_typing_hyps typing Σ Γ (primArray; primArrayModel a).
Derive Signature for primitive_typing_hyps.

(** Compute the type of a primitive using its registered type constant. *)
Equations prim_type (p : prim_val) (cst : kername) : term :=
prim_type (primInt; _) cst := tConst cst [];
prim_type (primFloat; _) cst := tConst cst [];
prim_type (primString; _) cst := tConst cst [];

prim_type (primArray; primArrayModel a) cst :=
  let s := sType a.(array_universe) in
  tApp {| binder_name := nAnon; binder_relevance := rel_of_Type |}
    (Sort.super s) (Sort.super s) (tSort s) (tSort s)
    (tConst cst [a.(array_universe)]) a.(array_type).
Transparent prim_type.

(** Compare primitive payloads, including array elements at their element type. *)
Inductive conv_prims (cumul : context -> term -> term -> term -> Type)
  (Re : Universe.t -> Universe.t -> Prop) (Γ : context)
  : prim_val -> prim_val -> Type :=
| conv_prims_int i :
    conv_prims cumul Re Γ (primInt; primIntModel i) (primInt; primIntModel i)
| conv_prims_float f :
    conv_prims cumul Re Γ (primFloat; primFloatModel f) (primFloat; primFloatModel f)
| conv_prims_string s :
    conv_prims cumul Re Γ (primString; primStringModel s) (primString; primStringModel s)
| conv_prims_array a a' :
    Re a.(array_universe) a'.(array_universe) ->
    cumul Γ a.(array_type) a'.(array_type) (tSort (sType a.(array_universe))) ->
    cumul Γ a.(array_default) a'.(array_default) a.(array_type) ->
    All2 (fun x y => cumul Γ x y a.(array_type)) a.(array_value) a'.(array_value) ->
    conv_prims cumul Re Γ (primArray; primArrayModel a) (primArray; primArrayModel a').
Derive Signature for conv_prims.

(** Witness a type with relevant inhabitants. *)
Definition is_relevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * Box (isSortRel s Relevant).

(** Witness a type whose inhabitants are subject to proof irrelevance. *)
Definition is_irrelevant (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) Γ A :=
  ∑ s, typing Σ Γ A (tSort s) * Box (isSortRel s Irrelevant).

(** Project each record argument for the record eta equation. *)
Definition record_projections ind mdecl (idecl : one_inductive_body) u
    (params : list term) (x : term) : list term :=
  mapi (fun i pdecl =>
          tProj (mkProjection ind mdecl.(ind_npars) i) u params
            (subst_instance u pdecl.(proj_sort)) x)
       idecl.(ind_projs).

(** Rebuild a record from its parameters and projections. *)
Definition record_eta ind mdecl idecl (cdecl : constructor_body) u
    (params : list term) (x : term) : term :=
  tConstruct ind 0 u (params ++ record_projections ind mdecl idecl u params x).

Reserved Notation " Σ ;;; Γ ⊢ t ≡ u : A " (at level 50, Γ, t, u at next level).

(** Compare universe instances according to the declaration's variance. *)
Definition cmp_universe_instance_variance (cmp_univ : Universe.t -> Universe.t -> Prop) v u u' :=
  Forall3 (fun variance x y =>
    match variance with
    | Variance.Irrelevant => True
    | Variance.Covariant | Variance.Invariant => cmp_univ x y
    end) v u u'.

Module InductiveMovability.

Fixpoint erase_annotations (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map erase_annotations args)
  | tSort s => tSort s
  | tUp _ _ A => erase_annotations A
  | tUpA _ _ f => erase_annotations f
  | tProd na _ _ A B =>
      tProd na sProp sProp (erase_annotations A) (erase_annotations B)
  | tLambda na _ _ A _ b =>
      tLambda na sProp sProp (erase_annotations A) (tSort sProp) (erase_annotations b)
  | tLetIn na _ b A t _ =>
      tLetIn na sProp (erase_annotations b) (erase_annotations A)
        (erase_annotations t) (tSort sProp)
  | tApp _ _ _ _ _ f a =>
      tApp (mkBindAnn nAnon Relevant) sProp sProp (tSort sProp) (tSort sProp) (erase_annotations f) (erase_annotations a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map erase_annotations args)
  | tConstruct ind k u args => tConstruct ind k u (map erase_annotations args)
  | tElim ind u s => tElim ind u s
  | tProj p _ _ _ c => tProj p Instance.empty [] sProp (erase_annotations c)
  | tPrim p => tPrim (map_prim erase_annotations p)
  | tNat ind value => tNat ind value
  end.

(** The movability test reads the erasure of annotations of each
    declared type, with the same telescope conditions as PCUIC.  A telescope is
    MOVABLE when it has no let entry and each entry erases to a sort, a
    variable bound to an earlier sort entry, an arity over such a variable,
    or a closed node without argument.  [conv_up_Ind] fires only for a block
    whose telescope is movable (TO_REVIEW notes 126 and 127). *)
(** [is_rels k n args]: [args] are the [n] variables above the [k] most
    recent ones, the outermost first. *)
Fixpoint is_rels (k n : nat) (args : list term) : bool :=
  match args, n with
  | [], 0 => true
  | tRel j :: args, S n => Nat.eqb j (k + n) && is_rels k n args
  | _, _ => false
  end.

(** The block's own type at its parameters, under [k] fields. *)
Definition own_occurrence (i : inductive) (mdecl : mutual_inductive_body) (k : nat)
    (ty : term) : bool :=
  match ty with
  | tInd j uj args =>
    eqb j i
    && eqb uj (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))
    && is_rels k #|mdecl.(ind_params)| args
  | _ => false
  end.

(** Inductive types and constructors at universe closed instances, applied
    to such terms, and variables below [k]. *)
Definition first_order (k : nat) (e : term) : bool :=
  match e with
  | tRel j => Nat.ltb j k
  | tInd _ uj [] | tConstruct _ _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

(** [pre] lists the ERASED declared types of the entries already walked. *)
Definition entry_movable (pre : list term) (ty : term) : bool :=
  match erase_annotations ty with
  | tSort _ => true
  | tRel j =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | tProd _ _ _ (tRel j) (tSort _) =>
    match nth_error pre j with Some (tSort _) => true | _ => false end
  | e => first_order 0 e
  end.

Fixpoint movable_tel (pre : list term) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => entry_movable pre d.(decl_type)
    | Some _ => false
    end && movable_tel (erase_annotations d.(decl_type) :: pre) tel
  end.

Definition arity_field_ok (mdecl : mutual_inductive_body) (k : nat) (ty : term) : bool :=
  match erase_annotations ty with
  | tApp _ _ _ _ _ (tRel jP) x =>
    first_order k x && Nat.leb k jP &&
    match option_map (fun d => erase_annotations d.(decl_type)) (nth_error mdecl.(ind_params) (jP - k)) with
    | Some (tProd _ _ _ (tRel j) (tSort _)) =>
      Nat.ltb ((jP - k) + 1 + j) #|mdecl.(ind_params)|
    | _ => false
    end
  | _ => false
  end.

Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  first_order k (erase_annotations ty)
  || arity_field_ok mdecl k ty
  || match erase_annotations ty with
     | tRel j =>
       Nat.leb k j &&
       match option_map (fun d => erase_annotations d.(decl_type)) (nth_error mdecl.(ind_params) (j - k)) with
       | Some (tSort _) => true
       | _ => false
       end
     | e => own && own_occurrence i mdecl k e
     end.

Fixpoint fields_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => field_ok own i mdecl k d.(decl_type)
    | Some _ => false
    end && fields_ok own i mdecl (S k) tel
  end.

Definition other_entry (ty : term) : bool :=
  match erase_annotations ty with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Definition index_ok (mdecl : mutual_inductive_body) (k : nat) (t : term) : bool :=
  first_order k (erase_annotations t)
  || match erase_annotations t with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => other_entry d.(decl_type)
       | None => false
       end
     | _ => false
     end.

Definition ctor_movable (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) : bool :=
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args))
  && forallb (index_ok mdecl #|cdecl.(cstr_args)|) cdecl.(cstr_indices).

(** A parameter entry under which the block's own occurrence is accepted:
    its erased type is a sort or a closed node without argument. *)
Definition own_entry (ty : term) : bool :=
  match erase_annotations ty with
  | tSort _ => true
  | tInd _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

Definition own_params (mdecl : mutual_inductive_body) (idecl : one_inductive_body) : bool :=
  match idecl.(ind_indices) with
  | [] => forallb (fun d => match d.(decl_body) with Some _ => false | None => own_entry d.(decl_type) end)
            mdecl.(ind_params)
  | _ :: _ => false
  end.

Definition ind_movable (i : inductive) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : bool :=
  if eta_record idecl then false else
  if (match mdecl.(ind_finite) with CoFinite => true | _ => false end) then false else
  match idecl.(ind_projs) with
  | [] =>
    movable_tel [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    && forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices)
    && forallb (ctor_movable (own_params mdecl idecl) i mdecl) idecl.(ind_ctors)
  | _ :: _ => false
  end.

End InductiveMovability.
Import InductiveMovability.

(** [up_shape a b]: [b] is [a], or [a] under one explicit lift.  It relates
    the arguments of the two nodes of [conv_up_Ind] (TO_REVIEW note 118). *)
Inductive up_shape : term -> term -> Type :=
| up_shape_id : forall a, up_shape a a
| up_shape_up : forall s s' a, up_shape a (tUp s s' a)
| up_shape_upA : forall T s' a, up_shape a (tUpA T s' a).
Derive Signature for up_shape.

(** Expose one constructor while retaining a binary predecessor. This only
    inspects relevant literal data; it never evaluates a proof or a body. *)
Definition nat_literal_view ind value : term :=
 match NatLit.pred_view value with
 | None => tConstruct ind 0 [] []
 | Some predecessor => tConstruct ind 1 [] [tNat ind predecessor]
 end.

Lemma lift_nat_literal_view n k ind value :
 lift n k (nat_literal_view ind value) = nat_literal_view ind value.
Proof. unfold nat_literal_view;destruct (NatLit.pred_view value);reflexivity. Qed.
Lemma subst_nat_literal_view args k ind value :
 subst args k (nat_literal_view ind value) = nat_literal_view ind value.
Proof. unfold nat_literal_view;destruct (NatLit.pred_view value);reflexivity. Qed.
Lemma instance_nat_literal_view u ind value :
 (nat_literal_view ind value)@[u] = nat_literal_view ind value.
Proof. unfold nat_literal_view;destruct (NatLit.pred_view value);reflexivity. Qed.

(** Project the transformed arguments of an annotated application spine. *)


Inductive convSpec0 {cf : checker_flags}
  (scheme : PElimEliminators.induction_hypothesis_scheme)
  (typing : forall (Σ:global_env_ext) (Γ : context), term -> term -> Type)
  (Σ : global_env_ext) Γ : term -> term -> term -> Type :=

| conv_Trans : forall t u v A,

    All_local_env (lift_typing1 (typing Σ)) Γ ->
    Σ ;;; Γ ⊢ t ≡ u : A ->
    Σ ;;; Γ ⊢ u ≡ v : A ->
    Σ ;;; Γ ⊢ t ≡ v : A

| conv_Sym : forall t u A,
    Σ ;;; Γ ⊢ t ≡ u : A ->
    Σ ;;; Γ ⊢ u ≡ t : A

| conv_Refl : forall t A,
    typing Σ Γ t A ->
    Σ ;;; Γ ⊢ t ≡ t : A

| conv_Conv : forall t u A B s,
    Σ ;;; Γ ⊢ t ≡ u : A ->
    typing Σ Γ B (tSort s) ->
    Σ ;;; Γ ⊢ A ≡ B : tSort s ->
    Σ ;;; Γ ⊢ t ≡ u : B

| conv_Ind : forall i u u' args args' mdecl idecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (eq_universe Σ) u u' ->
    conv_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t ≡ u : A) Γ args args'
      (List.rev (ind_telescope mdecl idecl u)) ->

    Σ ;;; Γ ⊢ tInd i u args ≡ tInd i u' args' : tSort (idecl.(ind_sort)@[u])

| conv_Construct : forall i k u u' args args' mdecl idecl cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (eq_universe Σ) u u' ->
    conv_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t ≡ u : A) Γ args args'
      (List.rev (cstr_telescope i mdecl cdecl u)) ->

    Σ ;;; Γ ⊢ tConstruct i k u args ≡ tConstruct i k u' args'
         : cstr_node_type i mdecl cdecl u args

| conv_Sort : forall s s',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    wf_sort Σ s -> wf_sort Σ s' ->
    eq_sort Σ s s' ->
    Σ ;;; Γ ⊢ tSort s ≡ tSort s' : tSort (Sort.super s')

| conv_Const : forall c decl u u',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constant Σ c decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->

    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (eq_universe Σ) u u' ->
    Σ ;;; Γ ⊢ tConst c u ≡ tConst c u' : decl.(cst_type)@[u]

| conv_App : forall na na' t t' u u' A A' B B' sA sA' sB sB',

    eq_binder_annot na na' ->

    eq_sort Σ sA sA' -> wf_sort Σ sA' ->
    eq_sort Σ sB sB' -> wf_sort Σ sB' ->

    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    Σ ;;; Γ ⊢ A ≡ A' : tSort sA ->
    Σ ;;; Γ ,, vass na sA A ⊢ B ≡ B' : tSort sB ->
    Σ ;;; Γ ⊢ t ≡ t' : tProd na sA sB A B ->
    Σ ;;; Γ ⊢ u ≡ u' : A ->
    Σ ;;; Γ ⊢ tApp na sA sB A B t u ≡ tApp na' sA' sB' A' B' t' u' : B{0 := u}

| conv_Lambda : forall na na' ty ty' codom codom' s s' s2 s2' t t',
    eq_binder_annot na na' ->
    eq_sort Σ s s' -> wf_sort Σ s' ->
    eq_sort Σ s2 s2' -> wf_sort Σ s2' ->

    lift_typing typing Σ Γ (j_vass_s na ty s) ->
    Σ ;;; Γ ⊢ ty ≡ ty' : tSort s ->

    Σ ;;; Γ ,, vass na s ty ⊢ codom ≡ codom' : tSort s2 ->
    Σ ;;; Γ ,, vass na s ty ⊢ t ≡ t' : codom ->
    Σ ;;; Γ ⊢ tLambda na s s2 ty codom t ≡ tLambda na' s' s2' ty' codom' t'
        : tProd na s s2 ty codom

| conv_Prod : forall na na' a a' b b' s1 s1' s2 s2',
    eq_binder_annot na na' ->
    eq_sort Σ s1 s1' -> wf_sort Σ s1' ->
    eq_sort Σ s2 s2' -> wf_sort Σ s2' ->

    lift_typing typing Σ Γ (j_vass_s na a s1) ->
    Σ ;;; Γ ⊢ a ≡ a' : tSort s1 ->
    Σ ;;; Γ ,, vass na s1 a ⊢ b ≡ b' : tSort s2 ->
    Σ ;;; Γ ⊢ tProd na s1 s2 a b ≡ tProd na' s1' s2' a' b'
        : tSort (Sort.sort_of_product s1 s2)

| conv_LetIn : forall na na' t t' ty ty' codom codom' s s' s2 u u',
    eq_binder_annot na na' ->
    eq_sort Σ s s' -> wf_sort Σ s' ->

    lift_typing typing Σ Γ (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
    Σ ;;; Γ ⊢ t ≡ t' : ty ->
    Σ ;;; Γ ⊢ ty ≡ ty' : tSort s ->

    Σ ;;; Γ ,, vdef na s t ty ⊢ codom ≡ codom' : tSort s2 ->
    Σ ;;; Γ ,, vdef na s t ty ⊢ u ≡ u' : codom ->

    Σ ;;; Γ ⊢ tLetIn na s t ty u codom ≡ tLetIn na' s' t' ty' u' codom'
        : codom{0 := t}

| conv_Proj : forall p c c' u u' mdecl idecl cdecl pdecl args args' s s',
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    eq_sort Σ s s' -> wf_sort Σ s' ->

    cmp_universe_instance (eq_universe Σ) u u' ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    #|args| = ind_npars mdecl ->

    typing Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) (tSort s) ->

    conv_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t ≡ u : A) Γ args args'
      (List.rev (subst_instance u (ind_params mdecl : context))) ->
    Σ ;;; Γ ⊢ c ≡ c' : tInd p.(proj_ind) u args ->
    eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ->
    Σ ;;; Γ ⊢ tProj p u args s c ≡ tProj p u' args' s' c'
        : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

| conv_Prim : forall p p' prim_ty cdecl,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
    declared_constant Σ prim_ty cdecl ->
    primitive_invariants (prim_val_tag p) cdecl ->
    primitive_typing_hyps typing Σ Γ p ->
    primitive_typing_hyps typing Σ Γ p' ->
    conv_prims (fun Γ t u A => Σ ;;; Γ ⊢ t ≡ u : A) (eq_universe Σ) Γ p p' ->
    Σ ;;; Γ ⊢ tPrim p ≡ tPrim p' : prim_type p prim_ty

| conv_beta : forall na A t a B sA sB na' A' B' sA' sB',
    (* Mirrors type_Lambda and type_App on the redex: both the lambda and the
       application node record the domain, its sort, the codomain and its sort,
       and all four premises below are premises of those two rules. *)
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    typing Σ (Γ ,, vass na sA A) t B ->
    typing Σ Γ a A ->
    (* The lambda need only have the node's stored product as a type; its own
       annotations may differ from the node's, e.g. by lift placement. *)
    typing Σ Γ (tLambda na' sA' sB' A' B' t) (tProd na sA sB A B) ->
    Σ ;;; Γ ⊢ tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a ≡ t {0 := a}
        : B {0 := a}

(** Let *)
| conv_zeta : forall na A t a B sA sB,

    lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
    typing Σ (Γ ,, vdef na sA a A) t B ->

    typing Σ (Γ ,, vdef na sA a A) B (tSort sB) ->
    Σ ;;; Γ ⊢ tLetIn na sA a A t B ≡ t {0 := a} : B {0 := a}

| conv_rel i body decl :
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    nth_error Γ i = Some decl ->
    decl.(decl_body) = Some body ->
    Σ ;;; Γ ⊢ tRel i ≡ lift0 (S i) body : lift0 (S i) decl.(decl_type)

| conv_delta : forall c decl body (isdecl : declared_constant Σ c decl) u,
    typing Σ Γ (tConst c u) (decl.(cst_type)@[u]) ->
    decl.(cst_body) = Some body ->
    Σ ;;; Γ ⊢ tConst c u ≡ body@[u] : decl.(cst_type)@[u]

| conv_proj : forall p u pars s mdecl idecl cdecl pdecl args u' arg T,
    typing Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
    typing Σ Γ arg T ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->

    declared_projection Σ p mdecl idecl cdecl pdecl ->
    ctx_inst (typing Σ) Γ args
      (List.rev (cstr_telescope p.(proj_ind) mdecl cdecl u)) ->
    cstr_node_type p.(proj_ind) mdecl cdecl u args = tInd p.(proj_ind) u pars ->
    Σ ;;; Γ ⊢ tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)
        ≡ arg : T

| conv_quot_lift : forall lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T,
    declared_constant Σ lift decl ->
    decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' ->
    decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
    fa.(aa_arg) = m3.(aa_arg) ->
    Sort.is_propositional m3.(aa_scod) = false ->
    typing Σ Γ n6.(aa_arg) Tq ->
    is_relevant typing Σ Γ Tq ->
    typing Σ Γ (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
    typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
    Σ ;;; Γ ⊢ mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)
        ≡ mkApps n4.(aa_arg) (fa :: args) : T

| conv_quot_ind : forall ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T,
    declared_constant Σ ind decl ->
    decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' ->
    decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
    fa.(aa_arg) = m3.(aa_arg) ->
    typing Σ Γ n5.(aa_arg) Tq ->
    is_relevant typing Σ Γ Tq ->
    typing Σ Γ (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
    typing Σ Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
    Σ ;;; Γ ⊢ mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)
        ≡ mkApps n4.(aa_arg) (fa :: args) : T

| conv_PI : forall t u A,
    typing Σ Γ t A ->
    typing Σ Γ u A ->
    is_irrelevant typing Σ Γ A ->
    Σ ;;; Γ ⊢ t ≡ u : A

| conv_η_fun : forall na t u A B sA sB,

    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    typing Σ Γ t (tProd na sA sB A B) ->
    typing Σ Γ u (tProd na sA sB A B) ->

    Σ ;;; Γ ,, vass na sA A
      ⊢ tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)
      ≡ tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0) : B ->
    Σ ;;; Γ ⊢ t ≡ u : tProd na sA sB A B

| conv_η_record : forall t u ind mdecl idecl cdecl univ args,

    declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
    eta_record idecl = true ->
    typing Σ Γ t (tInd ind univ args) ->
    typing Σ Γ u (tInd ind univ args) ->

    Σ ;;; Γ ⊢ record_eta ind mdecl idecl cdecl univ args t
         ≡ record_eta ind mdecl idecl cdecl univ args u
         : tInd ind univ args ->
    Σ ;;; Γ ⊢ t ≡ u : tInd ind univ args

(** Eliminator heads compare at a shared type, independently of the
    implementation of their type generator. Arguments use [conv_App]. *)
| conv_Elim : forall ind u u' s s' T,
    typing Σ Γ (tElim ind u s) T ->
    typing Σ Γ (tElim ind u' s') T ->
    cmp_universe_instance (eq_universe Σ) u u' ->
    eq_sort Σ s s' ->
    Σ ;;; Γ ⊢ tElim ind u s ≡ tElim ind u' s' : T

(** A saturated eliminator on a constructor computes to the generated method
    application. Both endpoints have the same type. *)
| conv_eliminator : forall ind u s prefix argument k ctor_u ctor_args
    mib idecl cdecl rhs T,
    declared_constructor Σ (ind, k) mib idecl cdecl ->
    argument.(aa_arg) = tConstruct ind k ctor_u ctor_args ->
    PElimEliminatorComputation.generate_eliminator_reduct scheme Σ ind u s (prefix ++ [argument]) = Some rhs ->
    typing Σ Γ (mkApps (tElim ind u s) (prefix ++ [argument])) T ->
    typing Σ Γ rhs T ->
    Σ ;;; Γ ⊢ mkApps (tElim ind u s) (prefix ++ [argument]) ≡ rhs : T

| conv_Raise : forall t u A s s',
    Σ ;;; Γ ⊢ t ≡ u : A ->
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ ⊢ t ≡ u : tUp s s' A

| conv_Lower : forall t u A s s',
    Σ ;;; Γ ⊢ t ≡ u : tUp s s' A ->
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ ⊢ t ≡ u : A

(* Congruence; the sorts are duplicated data, compared as in [conv_Prod].
   The right node's [leq_sort] is carried, as [conv_Const] carries
   [consistent_instance_ext]. *)
| conv_Up : forall A A' s s' t t',
    wf_sort Σ s -> wf_sort Σ s' -> wf_sort Σ t -> wf_sort Σ t' ->
    eq_sort Σ  s t -> eq_sort Σ  s' t' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σ) t t' ->
    Σ ;;; Γ ⊢ A ≡ A' : tSort s ->
    Σ ;;; Γ ⊢ tUp s s' A ≡ tUp t t' A' : tSort s'

(* A lift between equal sorts is the identity. *)
| conv_up_refl : forall A s s',
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> eq_sort Σ  s s' ->
    Σ ;;; Γ ⊢ tUp s s' A ≡ A : tSort s'

(* Lifts compose. *)
| conv_up_up : forall A s s' s'',
    typing Σ Γ A (tSort s) ->
    wf_sort Σ s' -> wf_sort Σ s'' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    leq_sort (global_ext_constraints Σ) s' s'' ->
    Σ ;;; Γ ⊢ tUp s' s'' (tUp s s' A) ≡ tUp s s'' A : tSort s''

(* A lift on a product goes into the codomain only. *)
| conv_up_Prod : forall na A B sA sB s',
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s' ->
    Σ ;;; Γ ⊢ tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B)
        ≡ tProd na sA s' A (tUp sB s' B) : tSort s'

(* A lift on a product domain moves to the root of the code (Assaf, "A
   Calculus of Constructions with Explicit Subtyping", TYPES 2014, reflecting
   equality: [Π x : ↑A. B ≡ ↑(Π x : A. B)]).  The codomain is typed in both
   binder contexts. *)
| conv_up_dom : forall na A B s1 s1' s2,
    lift_typing typing Σ Γ (j_vass_s na A s1) ->
    typing Σ (Γ ,, vass na s1 A) B (tSort s2) ->
    typing Σ (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2) ->
    wf_sort Σ s1' -> wf_sort Σ (Sort.sort_of_product s1' s2) ->
    leq_sort (global_ext_constraints Σ) s1 s1' ->
    Σ ;;; Γ ⊢ tProd na s1' s2 (tUp s1 s1' A) B
        ≡ tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B)
        : tSort (Sort.sort_of_product s1' s2)


| conv_UpA : forall T T' s' t' f f' sU,
    typing Σ Γ (tUpA T s' f) (arity_up T s') ->
    typing Σ Γ (tUpA T' t' f') (arity_up T s') ->
    Σ ;;; Γ ⊢ T ≡ T' : tSort sU ->
    eq_sort Σ s' t' ->
    Σ ;;; Γ ⊢ f ≡ f' : T ->
    Σ ;;; Γ ⊢ tUpA T s' f ≡ tUpA T' t' f' : arity_up T s'

| conv_upA_beta : forall na sA sB A B na' sA' sB' A' B' s s' f a,
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ->
    typing Σ Γ a A ->
    arity_concl B' = Some s ->
    typing Σ Γ (tUpA (tProd na' sA' sB' A' B') s' f) (tProd na sA sB A B) ->
    typing Σ Γ (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a)) (B {0 := a}) ->
    Σ ;;; Γ ⊢ tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a
        ≡ up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a) : B {0 := a}

| conv_up_Ind : forall i u u' args args' mdecl idecl v s',
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_inductive Σ i mdecl idecl ->
    mdecl.(ind_variance) = Some v ->
    ind_movable i mdecl idecl = true ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
    All2 up_shape args args' ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) (idecl.(ind_sort)@[u]) s' ->
    eq_sort Σ (idecl.(ind_sort)@[u']) s' ->
    Σ ;;; Γ ⊢ tUp (idecl.(ind_sort)@[u]) s' (tInd i u args) ≡ tInd i u' args' : tSort s'

(* Two constructor nodes of a block with a variance: the instance may move
   at the irrelevant positions and the parameters are not compared; the
   fields are compared along the left node's telescope (TO_REVIEW notes 129
   and 132).  Both nodes are typed at the type the rule concludes at; the
   rule does not fire for a block without a variance. *)
| conv_Construct_irr : forall i k u u' pars pars' fields fields' mdecl idecl cdecl v T,
    All_local_env (lift_typing1 (typing Σ)) Γ ->
    declared_constructor Σ (i, k) mdecl idecl cdecl ->
    mdecl.(ind_variance) = Some v ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance_variance (eq_universe Σ) v u u' ->
    #|pars| = mdecl.(ind_npars) ->
    #|pars'| = mdecl.(ind_npars) ->
    typing Σ Γ (tConstruct i k u (pars ++ fields)) T ->
    typing Σ Γ (tConstruct i k u' (pars' ++ fields')) T ->
    conv_ctx_inst (fun Γ t u A => Σ ;;; Γ ⊢ t ≡ u : A) Γ
      (pars ++ fields) (pars ++ fields')
      (List.rev (cstr_telescope i mdecl cdecl u)) ->
    Σ ;;; Γ ⊢ tConstruct i k u (pars ++ fields) ≡ tConstruct i k u' (pars' ++ fields')
        : T
| conv_nat_view : forall ind value T,
    typing Σ Γ (tNat ind value) T ->
    typing Σ Γ (nat_literal_view ind value) T ->
    Σ ;;; Γ ⊢ tNat ind value ≡ nat_literal_view ind value : T

(** Raising an empty motive preserves the fully applied eliminator with
    the canonical annotations of its declaration. *)
| conv_eliminator_motive_up : forall ind u s s' mib idecl names return_type
    params indices scrutinee T,
    declared_inductive Σ ind mib idecl ->
    mib.(ind_bodies) = [idecl] ->
    idecl.(ind_ctors) = [] ->
    closedn_ctx 0 (mib.(ind_params) ,,, idecl.(ind_indices)) ->
    #|params| = context_assumptions mib.(ind_params) ->
    #|indices| = context_assumptions idecl.(ind_indices) ->
    #|names| = #|motive_arguments ind mib idecl u params| ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    typing Σ Γ (empty_case_application ind mib idecl u s' names
      params indices (tUp s s' return_type) scrutinee) T ->
    typing Σ Γ (empty_case_application ind mib idecl u s names
      params indices return_type scrutinee) T ->
    Σ ;;; Γ ⊢ empty_case_application ind mib idecl u s' names
      params indices (tUp s s' return_type) scrutinee
      ≡ empty_case_application ind mib idecl u s names params indices return_type scrutinee : T


where " Σ ;;; Γ ⊢ t ≡ u : A" := (@convSpec0 _ _ _ Σ Γ t u A) : type_scope.

Derive Signature for convSpec0.

(** Typed definitional equality. *)
Definition convSpec {cf : checker_flags}
    (scheme : PElimEliminators.induction_hypothesis_scheme)
    (typing : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type)
    (Σ : global_env_ext) (Γ : context) :=
  convSpec0 scheme typing Σ Γ.
