(* Distributed under the terms of the MIT license. *)
(** * Route (b1): an explicit compiler for MVP nested sources

    [mvp_compile Σ kn target md] compiles a nested source block [md] (named
    [kn], declared after [Σ]) into the mutual target block of
    [NestedMutualDeclarations.v], named [target]:

    - every source body becomes an original body; its fields are renamed
      [kn ↦ target];
    - every distinct nested occurrence [tInd (C,i) u args] of the source
      (the arguments lowered to the parameter context and renamed) gets one
      copy of every body of the container [C]; the occurrence becomes a
      reference to the copy of body [i];
    - a copy field is the container field with the container parameters
      replaced by the occurrence arguments ([subst (List.rev args) q]),
      recursive container references becoming copy references
      ([mvp_classify] mirrors [ModelNestedBlockRealization.classify_field]).

    No reduction, no typing: the compiler is a total function.  Its
    correctness with respect to the M5 certificate [nested_copy_certb] and
    [nested_mvp_targetb] is proved in [NestedMvpCompileCorrect.v]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations.
From Stdlib Require Import ssreflect ssrbool.

(** The canonical parameter references at depth [depth] (as
    [ModelNestedContainerRealization.container_args]). *)
Definition mvp_params_at (n depth : nat) : list term := map (fun p => tRel (depth + (n - S p))) (seq 0 n).

(** Terms as field views: references to the original bodies of [target]
    become [nfv_recursive], products ending in such a reference become
    [nfv_product]; everything else is retained. *)
Fixpoint mvp_view_of_term (target : kername) (t : term) : nested_field_view :=
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then nfv_recursive ind.(inductive_ind) args else nfv_constant t
  | tProd na sA sB A B =>
    if no_ind_occ target A then
      match mvp_view_of_term target B with
      | nfv_constant _ => nfv_constant t
      | v => nfv_product na sA sB A v
      end
    else nfv_constant t
  | _ => nfv_constant t
  end.

(** Classification of a container field (mirrors [classify_field]). *)
Inductive mvp_field_kind := mk_rec (b : nat) | mk_pi (na : aname) (s1 s2 : sort) (X : term) (b : nat) | mk_fixed.

Definition mvp_uniform_rec (C : kername) (uv : Instance.t) (n depth : nat) (t : term) : option nat :=
  match t with
  | tInd ind ui args =>
    if (ind.(inductive_mind) == C) && (ui == uv) && (args == mvp_params_at n depth)
    then Some ind.(inductive_ind) else None
  | _ => None
  end.

Definition mvp_classify (C : kername) (uv : Instance.t) (n depth : nat) (t : term) : mvp_field_kind :=
  match mvp_uniform_rec C uv n depth t with
  | Some b => mk_rec b
  | None =>
    match t with
    | tProd na s1 s2 X B =>
      if Sort.is_propositional s2 then mk_fixed else
      match mvp_uniform_rec C uv n (S depth) B with
      | Some b => mk_pi na s1 s2 X b
      | None => mk_fixed
      end
    | _ => mk_fixed
    end
  end.

Section Compile.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

Definition mvp_rename (k : kername) : kername := if k == kn then target else k.
Definition mvp_npars : nat := #|md.(ind_params)|.
Definition mvp_instance : Instance.t := Instance.of_level_instance (abstract_instance md.(ind_universes)).

(** Lowering a term of depth [q] (not mentioning the [q] innermost locals)
    to the parameter context. *)
Definition mvp_lower (q : nat) (t : term) : term := subst (repeat (tRel 0) q) 0 t.

(** An occurrence: container name, instance, arguments in the target
    parameter context. *)
Definition mvp_key : Type := kername * Instance.t * list term.

Definition mvp_occurrence (q : nat) (t : term) : option (inductive * mvp_key) :=
  if nested_occ Σ kn t then
    match t with
    | tInd ind u args =>
      Some (ind, (ind.(inductive_mind), u, map (fun a => nested_map_names mvp_rename (mvp_lower q a)) args))
    | _ => None
    end
  else None.

Fixpoint mvp_field_keys (q : nat) (T : context) : list mvp_key :=
  match T with
  | [] => []
  | d :: T =>
    match mvp_occurrence q d.(decl_type) with
    | Some (_, k) => k :: mvp_field_keys (S q) T
    | None => mvp_field_keys (S q) T
    end
  end.

Fixpoint mvp_dedup (l : list mvp_key) : list mvp_key :=
  match l with
  | [] => []
  | k :: l => k :: filter (fun k' => negb (k == k')) (mvp_dedup l)
  end.

Definition mvp_keys : list mvp_key :=
  mvp_dedup (concat (map (fun b => concat (map (fun c => mvp_field_keys 0 (List.rev c.(cstr_args)))
    b.(ind_ctors))) md.(ind_bodies))).

Definition mvp_container (k : mvp_key) : option mutual_inductive_body :=
  match lookup_global Σ k.1.1 with Some (InductiveDecl c) => Some c | _ => None end.

Definition mvp_width (k : mvp_key) : nat :=
  match mvp_container k with Some c => #|c.(ind_bodies)| | None => 0 end.

(** The first copy of the occurrence [k] among the copies. *)
Fixpoint mvp_base_in (keys : list mvp_key) (k : mvp_key) : nat :=
  match keys with
  | [] => 0
  | k' :: keys => if k == k' then 0 else mvp_width k' + mvp_base_in keys k
  end.
Definition mvp_base (k : mvp_key) : nat := mvp_base_in mvp_keys k.

(** ** Fields *)

Definition mvp_original_field (q : nat) (t : term) : nested_field_view :=
  match mvp_occurrence q t with
  | Some (ind, k) =>
    nfv_container ind (k.1.2) k.2 (mvp_params_at mvp_npars q) [] (mvp_base k + ind.(inductive_ind))
  | None => mvp_view_of_term target (nested_map_names mvp_rename t)
  end.

Definition mvp_copy_field (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (q : nat) (tc : term)
  : nested_field_view :=
  let n := cmd.(ind_npars) in
  let uv := abstract_instance cmd.(ind_universes) in
  let ref b d := nfv_container (mkInd C b) k.1.2 k.2 (mvp_params_at mvp_npars d) [] (mvp_base k + b) in
  match mvp_classify C uv n q tc with
  | mk_rec b => ref b q
  | mk_pi na s1 s2 X b => nfv_product na s1 s2 (subst (List.rev k.2) q X) (ref b (S q))
  | mk_fixed => mvp_view_of_term target (subst (List.rev k.2) q tc)
  end.

(** ** Constructors and bodies *)

Fixpoint mvp_fields (field : nat -> term -> nested_field_view) (q : nat) (T : context)
  (result : nat -> list term) : nested_constructor_view :=
  match T with
  | [] => ncv_result (result q)
  | d :: T => ncv_argument d.(decl_name) d.(decl_sort) Sort.type0 (field q d.(decl_type))
      (mvp_fields field (S q) T result)
  end.

Definition mvp_original_constructor (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields mvp_original_field 0 (List.rev c.(cstr_args))
     (fun q => mvp_params_at mvp_npars q ++ map (nested_map_names mvp_rename) c.(cstr_indices))).

Definition mvp_elimination (b : one_inductive_body) : allowed_eliminations :=
  match b.(ind_kelim) with Some e => e | None => IntoAny end.

Definition mvp_original_body (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := []; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map mvp_original_constructor b.(ind_ctors) |}.

Definition mvp_copy_constructor C cmd k (c : constructor_body) : ident * nested_constructor_view :=
  (c.(cstr_name), mvp_fields (mvp_copy_field C cmd k) 0 (List.rev c.(cstr_args)) (mvp_params_at mvp_npars)).

Definition mvp_copy_body C cmd k (b : one_inductive_body) : nested_body_view :=
  {| nbv_name := b.(ind_name); nbv_captures := []; nbv_indices := []; nbv_sort := b.(ind_sort);
     nbv_elimination := mvp_elimination b; nbv_relevance := b.(ind_relevance);
     nbv_constructors := map (mvp_copy_constructor C cmd k) b.(ind_ctors) |}.

Definition mvp_copies_of (k : mvp_key) : list nested_body_view :=
  match mvp_container k with
  | Some cmd => map (mvp_copy_body k.1.1 cmd k) cmd.(ind_bodies)
  | None => []
  end.

Definition mvp_param_binder (d : context_decl) : nested_binder :=
  {| nb_name := d.(decl_name); nb_sort := d.(decl_sort); nb_type := d.(decl_type) |}.
Definition mvp_params : list nested_binder := List.rev (map mvp_param_binder md.(ind_params)).
Definition mvp_originals : list nested_body_view := map mvp_original_body md.(ind_bodies).
Definition mvp_copies : list nested_body_view := concat (map mvp_copies_of mvp_keys).

Definition mvp_compile : mutual_inductive_body :=
  nested_declaration_block target md.(ind_universes) mvp_params mvp_originals mvp_copies.

End Compile.
