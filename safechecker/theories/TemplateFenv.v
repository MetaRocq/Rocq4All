(* Distributed under the terms of the MIT license. *)
(** * The indexed checker environment

    [fenv] carries the checked declarations twice: as the plain list
    [fe_list] (newest first), which every specification reads, and as an
    index [fe_index] from kernel names to (position, declaration), which
    the executable reads. Positions count from the oldest declaration
    (position 1); [fe_arr] maps a position back to its declaration and
    [fe_cell] holds per-position data computed once when the declaration is
    added ([cell]: the completed signature of an inductive block, one
    completed signature per body). [fe_quots] lists the registered quotient
    constants and [fe_nats] the [Nat]-tagged ones, maintained incrementally
    instead of rescanning the list.

    Deviation from the kernel. Rocq's [Environ] keeps hashed maps keyed by
    constant and by mutual inductive names ([Cmap_env], [Mindmap_env]) and no
    positions. Here one balanced map ([KernameMap], an AVL tree ordered by
    [Kername.compare]) serves both kinds: Template declarations share one
    name space ([template_lookup] does not distinguish them), and a hash
    table has no pure functional counterpart whose correctness is provable
    here. The AVL tree gives the same logarithmic lookup bound the kernel
    gets in expectation. The positions are kept for the lazy engine.

    Every operation has an [_of] lemma stating that on [fenv_of Σ] it agrees
    with the list function on [Σ]; [fenv_built_pin] identifies every
    environment built by [fe_empty]/[fe_step] with [fenv_of] of its list, so
    statements over lists are specialised to [fe_list] without extensionality.

    [sfenv] is the staged view used while an inductive block is checked: an
    [fenv] of completed declarations and at most one pending signature. *)
From Stdlib Require Import FMapPositive Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateStagedEnvironment.

(** ** The record *)

(** The data stored per position: the completed signature of an inductive
    block, [None] for a constant. *)
Definition cell := option template_mutual_signature.
Definition cell_of (d : Ast.Env.global_decl) : cell :=
  match d with
  | Ast.Env.InductiveDecl md => Some (completed_mutual_signature md)
  | Ast.Env.ConstantDecl _ => None
  end.

Record fenv := mkfenv {
  fe_list  : Ast.Env.global_declarations;                   (* newest first *)
  fe_n     : N;                                              (* #|fe_list| *)
  fe_index : KernameMap.t (positive * Ast.Env.global_decl);  (* newest wins *)
  fe_arr   : PositiveMap.t (kername * Ast.Env.global_decl);  (* 1 = oldest *)
  fe_cell  : PositiveMap.t cell;
  fe_quots : list kername;                                   (* template_quot_names_of fe_list *)
  fe_nats  : list (kername * NatLit.nat_role)                (* template_nat_ops_of fe_list *)
}.

Definition fe_empty : fenv :=
  {| fe_list := []; fe_n := 0%N; fe_index := KernameMap.empty _;
     fe_arr := PositiveMap.empty _; fe_cell := PositiveMap.empty _; fe_quots := []; fe_nats := [] |}.

(** The quotient list after adding one declaration (the step of
    [template_quot_names_of]). *)
Definition quot_step (d : kername * Ast.Env.global_decl) (qs : list kername) : list kername :=
  match d.2 with
  | Ast.Env.ConstantDecl cb => match cb.(Ast.Env.cst_quot) with Some _ => d.1 :: qs | None => qs end
  | _ => qs
  end.

(** natlit: the [Nat]-tagged constants after adding one declaration (the
    step of [template_nat_ops_of]), kept like [fe_quots]. *)
Definition nat_step (d : kername * Ast.Env.global_decl) (ns : list (kername * NatLit.nat_role))
  : list (kername * NatLit.nat_role) :=
  match d.2 with
  | Ast.Env.ConstantDecl cb => match cb.(Ast.Env.cst_nat_op) with Some r => (d.1, r) :: ns | None => ns end
  | _ => ns
  end.

(** Adding one declaration: it gets the next position. *)
Definition fe_step (d : kername * Ast.Env.global_decl) (fe : fenv) : fenv :=
  let p := N.succ_pos fe.(fe_n) in
  {| fe_list := d :: fe.(fe_list);
     fe_n := Npos p;
     fe_index := KernameMap.add d.1 (p, d.2) fe.(fe_index);
     fe_arr := PositiveMap.add p d fe.(fe_arr);
     fe_cell := PositiveMap.add p (cell_of d.2) fe.(fe_cell);
     fe_quots := quot_step d fe.(fe_quots);
     fe_nats := nat_step d fe.(fe_nats) |}.

Definition fenv_of (Σ : Ast.Env.global_declarations) : fenv := fold_right fe_step fe_empty Σ.

(** ** Readers *)

Definition fe_lookup (fe : fenv) (kn : kername) : option Ast.Env.global_decl :=
  option_map snd (KernameMap.find kn fe.(fe_index)).
Definition fe_position (fe : fenv) (kn : kername) : option positive :=
  option_map fst (KernameMap.find kn fe.(fe_index)).
Definition fe_at (fe : fenv) (p : positive) : option (kername * Ast.Env.global_decl) :=
  PositiveMap.find p fe.(fe_arr).
Definition fe_cell_at (fe : fenv) (p : positive) : option cell :=
  PositiveMap.find p fe.(fe_cell).
Definition fe_freshb (fe : fenv) (kn : kername) : bool :=
  match KernameMap.find kn fe.(fe_index) with None => true | Some _ => false end.

(** The bodies of [template_inductive]/[template_constructor] with the
    indexed reader. *)
Definition fe_inductive (fe : fenv) (ind : inductive)
  : option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body) :=
  match fe_lookup fe ind.(inductive_mind) with
  | Some (Ast.Env.InductiveDecl md) =>
      option_map (fun id => (md, id)) (nth_error md.(Ast.Env.ind_bodies) ind.(inductive_ind))
  | _ => None
  end.
Definition fe_constructor (fe : fenv) (ind : inductive) (k : nat)
  : option (Ast.Env.mutual_inductive_body * Ast.Env.constructor_body) :=
  match fe_inductive fe ind with
  | Some (md, id) => option_map (fun cd => (md, cd)) (nth_error id.(Ast.Env.ind_ctors) k)
  | None => None
  end.

(** ** Built environments *)

Inductive fenv_built : fenv -> Prop :=
| built_empty : fenv_built fe_empty
| built_step d fe : fenv_built fe -> fenv_built (fe_step d fe).

Lemma fenv_of_nil : fenv_of [] = fe_empty.
Proof. reflexivity. Qed.

Lemma fenv_of_cons d Σ : fenv_of (d :: Σ) = fe_step d (fenv_of Σ).
Proof. reflexivity. Qed.

Lemma fe_list_of Σ : fe_list (fenv_of Σ) = Σ.
Proof.
  induction Σ as [|d Σ ih]; [reflexivity|].
  rewrite fenv_of_cons. cbn [fe_step fe_list]. now rewrite ih.
Qed.

Lemma succ_pos_to_nat n : Pos.to_nat (N.succ_pos n) = S (N.to_nat n).
Proof.
  change (Pos.to_nat (N.succ_pos n)) with (N.to_nat (Npos (N.succ_pos n))).
  now rewrite N.succ_pos_spec, Nnat.N2Nat.inj_succ.
Qed.

Lemma fe_n_of Σ : N.to_nat (fe_n (fenv_of Σ)) = #|Σ|.
Proof.
  induction Σ as [|d Σ ih]; [reflexivity|].
  rewrite fenv_of_cons. cbn [fe_step fe_n length].
  change (N.to_nat (Npos ?p)) with (Pos.to_nat p). now rewrite succ_pos_to_nat, ih.
Qed.

Lemma fenv_built_of Σ : fenv_built (fenv_of Σ).
Proof. induction Σ; cbn; constructor; auto. Qed.

(** The pinning: a built environment is [fenv_of] of its list (Leibniz). *)
Lemma fenv_built_pin fe : fenv_built fe -> fe = fenv_of (fe_list fe).
Proof.
  induction 1 as [|d fe _ ih]; [reflexivity|].
  change (fe_list (fe_step d fe)) with (d :: fe_list fe). rewrite fenv_of_cons.
  now rewrite <- ih.
Qed.

(** ** Agreement with the list functions *)

Lemma fe_index_of_cons k d Σ kn :
  KernameMap.find kn (fe_index (fenv_of ((k, d) :: Σ))) =
  if eqb k kn then Some (N.succ_pos (fe_n (fenv_of Σ)), d)
  else KernameMap.find kn (fe_index (fenv_of Σ)).
Proof.
  rewrite fenv_of_cons. cbn [fe_step fe_index fst snd].
  destruct (eqb_spec k kn) as [->|ne].
  - apply KernameMapFact.F.add_eq_o. apply Kername.OT.eq_refl.
  - apply KernameMapFact.F.add_neq_o. intros e. apply ne. now apply Kername.compare_eq.
Qed.

Lemma fe_lookup_of Σ kn : fe_lookup (fenv_of Σ) kn = template_lookup Σ kn.
Proof.
  induction Σ as [|[k d] Σ ih]; [reflexivity|].
  unfold fe_lookup in *. rewrite fe_index_of_cons. cbn [template_lookup].
  now destruct (eqb k kn).
Qed.

Lemma fe_freshb_of Σ kn : fe_freshb (fenv_of Σ) kn = forallb (fun kd => negb (eqb kd.1 kn)) Σ.
Proof.
  induction Σ as [|[k d] Σ ih]; [reflexivity|].
  unfold fe_freshb in *. rewrite fe_index_of_cons. cbn [forallb fst].
  now destruct (eqb k kn).
Qed.

Lemma fe_freshb_lookup fe kn :
  fe_freshb fe kn = match fe_lookup fe kn with None => true | Some _ => false end.
Proof. unfold fe_freshb, fe_lookup. now destruct KernameMap.find. Qed.

Lemma fe_inductive_of Σ ind : fe_inductive (fenv_of Σ) ind = template_inductive Σ ind.
Proof. unfold fe_inductive, template_inductive. now rewrite fe_lookup_of. Qed.

Lemma fe_constructor_of Σ ind k : fe_constructor (fenv_of Σ) ind k = template_constructor Σ ind k.
Proof. unfold fe_constructor, template_constructor. now rewrite fe_inductive_of. Qed.

(** Positions. *)

Lemma fe_at_of Σ p : Pos.to_nat p <= #|Σ| -> fe_at (fenv_of Σ) p = nth_error Σ (#|Σ| - Pos.to_nat p).
Proof.
  induction Σ as [|d Σ ih]; [cbn; lia|].
  intros hi. rewrite fenv_of_cons. unfold fe_at in *; cbn [fe_step fe_arr length] in *.
  destruct (Pos.eq_dec p (N.succ_pos (fe_n (fenv_of Σ)))) as [->|ne].
  - rewrite PositiveMap.gss, succ_pos_to_nat, fe_n_of. now replace (S #|Σ| - S #|Σ|) with 0 by lia.
  - assert (Pos.to_nat p <> S #|Σ|).
    { intros e. apply ne. apply Pos2Nat.inj. now rewrite succ_pos_to_nat, fe_n_of. }
    rewrite PositiveMap.gso by exact ne.
    replace (S #|Σ| - Pos.to_nat p) with (S (#|Σ| - Pos.to_nat p)) by lia.
    cbn [nth_error]. apply ih; lia.
Qed.

Lemma fe_cell_at_of Σ p :
  fe_cell_at (fenv_of Σ) p = option_map (fun kd => cell_of kd.2) (fe_at (fenv_of Σ) p).
Proof.
  induction Σ as [|d Σ ih].
  { unfold fe_cell_at, fe_at; cbn. now rewrite !PositiveMap.gempty. }
  rewrite fenv_of_cons. unfold fe_cell_at, fe_at in *; cbn [fe_step fe_arr fe_cell].
  destruct (Pos.eq_dec p (N.succ_pos (fe_n (fenv_of Σ)))) as [->|ne].
  - now rewrite !PositiveMap.gss.
  - rewrite !PositiveMap.gso by exact ne. exact ih.
Qed.

(** The index points at the position holding the declaration. *)
Lemma fe_index_pos Σ kn p d :
  KernameMap.find kn (fe_index (fenv_of Σ)) = Some (p, d) ->
  1 <= Pos.to_nat p <= #|Σ| /\ fe_at (fenv_of Σ) p = Some (kn, d).
Proof.
  induction Σ as [|[k d'] Σ ih] in p, d |- *.
  - cbn. first [discriminate | rewrite KernameMapFact.F.empty_o; discriminate].
  - rewrite fe_index_of_cons. cbn [length]. unfold fe_at in *.
    rewrite fenv_of_cons; cbn [fe_step fe_arr].
    destruct (eqb_spec k kn) as [->|ne].
    + intros e. injection e as <- <-. rewrite succ_pos_to_nat, fe_n_of.
      split; [lia|]. now rewrite PositiveMap.gss.
    + intros e. destruct (ih _ _ e) as [bounds at_p]. split; [lia|].
      rewrite PositiveMap.gso; [exact at_p|].
      intros ->. rewrite succ_pos_to_nat, fe_n_of in bounds. lia.
Qed.

Lemma fe_position_of Σ kn p :
  fe_position (fenv_of Σ) kn = Some p ->
  exists d, 1 <= Pos.to_nat p <= #|Σ| /\ fe_at (fenv_of Σ) p = Some (kn, d) /\
    template_lookup Σ kn = Some d.
Proof.
  unfold fe_position. destruct KernameMap.find as [[p' d]|] eqn:found; cbn; [|discriminate].
  intros [= <-]. exists d. destruct (fe_index_pos _ _ _ _ found) as [b a]. split; [exact b|].
  split; [exact a|]. rewrite <- fe_lookup_of. unfold fe_lookup. now rewrite found.
Qed.

(** Built environments: the same statements through the pin. *)

Lemma fe_lookup_built fe kn : fenv_built fe -> fe_lookup fe kn = template_lookup (fe_list fe) kn.
Proof. intros built. rewrite (fenv_built_pin fe built) at 1. apply fe_lookup_of. Qed.

Lemma fe_freshb_built fe kn : fenv_built fe ->
  fe_freshb fe kn = forallb (fun kd => negb (eqb kd.1 kn)) (fe_list fe).
Proof. intros built. rewrite (fenv_built_pin fe built) at 1. apply fe_freshb_of. Qed.

(** The completed signatures of an inductive, the mutual one read from the
    precomputed cell ([fe_cell]) instead of recomputed. *)
Definition fe_signature (fe : fenv) (ind : inductive)
  : option (template_mutual_signature * template_inductive_signature) :=
  match KernameMap.find ind.(inductive_mind) fe.(fe_index) with
  | Some (p, _) =>
      match fe_cell_at fe p with
      | Some (Some sm) =>
          option_map (fun sb => (sm, sb)) (nth_error sm.(signature_bodies) ind.(inductive_ind))
      | _ => None
      end
  | None => None
  end.

Lemma fe_signature_of Σ ind :
  fe_signature (fenv_of Σ) ind =
  option_map (fun pair => (completed_mutual_signature pair.1, completed_inductive_signature pair.2))
    (template_inductive Σ ind).
Proof.
  unfold fe_signature, template_inductive, template_inductive_with.
  rewrite <- fe_lookup_of. unfold fe_lookup.
  destruct (KernameMap.find (inductive_mind ind) (fe_index (fenv_of Σ))) as [[p d]|] eqn:found;
    cbn [option_map snd]; [|reflexivity].
  apply fe_index_pos in found as [_ at_p].
  rewrite fe_cell_at_of, at_p. cbn [option_map snd].
  destruct d as [cb|md]; [reflexivity|]. cbn [cell_of signature_bodies completed_mutual_signature].
  rewrite nth_error_map.
  destruct (nth_error (Ast.Env.ind_bodies md) (inductive_ind ind)); reflexivity.
Qed.

(** The quotient constants, maintained by [fe_step]. *)
Lemma fe_quots_of Σ : fe_quots (fenv_of Σ) = template_quot_names_of Σ.
Proof.
  induction Σ as [|[k d] Σ ih]; [reflexivity|].
  rewrite fenv_of_cons. cbn [fe_step fe_quots]. rewrite ih.
  unfold quot_step, template_quot_names_of. cbn [filter fst snd].
  destruct d as [cb|md]; [|reflexivity]. now destruct (Ast.Env.cst_quot cb).
Qed.

Lemma fe_quots_built fe : fenv_built fe -> fe_quots fe = template_quot_names_of (fe_list fe).
Proof. intros built. rewrite (fenv_built_pin fe built) at 1. apply fe_quots_of. Qed.

(** The [Nat]-tagged constants, maintained by [fe_step]. *)
Lemma fe_nats_of Σ : fe_nats (fenv_of Σ) = template_nat_ops_of Σ.
Proof.
  induction Σ as [|[k d] Σ ih]; [reflexivity|].
  rewrite fenv_of_cons. cbn [fe_step fe_nats]. rewrite ih.
  unfold nat_step, template_nat_ops_of. cbn [fold_right fst snd].
  destruct d as [cb|md]; [|reflexivity]. now destruct (Ast.Env.cst_nat_op cb).
Qed.

Lemma fe_nats_built fe : fenv_built fe -> fe_nats fe = template_nat_ops_of (fe_list fe).
Proof. intros built. rewrite (fenv_built_pin fe built) at 1. apply fe_nats_of. Qed.

Lemma fe_inductive_built fe ind : fenv_built fe -> fe_inductive fe ind = template_inductive (fe_list fe) ind.
Proof. intros built. rewrite (fenv_built_pin fe built) at 1. apply fe_inductive_of. Qed.

Lemma fe_constructor_built fe ind k : fenv_built fe ->
  fe_constructor fe ind k = template_constructor (fe_list fe) ind k.
Proof. intros built. rewrite (fenv_built_pin fe built) at 1. apply fe_constructor_of. Qed.

(** Extension: the new declaration shadows, everything older is unchanged. *)
Lemma fe_lookup_step d fe kn : fenv_built fe ->
  fe_lookup (fe_step d fe) kn = if eqb d.1 kn then Some d.2 else fe_lookup fe kn.
Proof.
  intros built. rewrite (fenv_built_pin fe built), <- fenv_of_cons, !fe_lookup_of.
  destruct d. reflexivity.
Qed.

(** ** The staged view *)

Record sfenv := mksfenv {
  se_env : fenv;
  se_pending : option (kername * template_mutual_signature)
}.

Definition se_of (fe : fenv) : sfenv := {| se_env := fe; se_pending := None |}.
Definition se_push (fe : fenv) kn s : sfenv := {| se_env := fe; se_pending := Some (kn, s) |}.

(** The staged declarations [se] stands for. *)
Definition se_list (se : sfenv) : template_staged_declarations :=
  match se.(se_pending) with
  | Some (kn, s) => [(kn, template_pending s)]
  | None => []
  end ++ stage_completed (fe_list se.(se_env)).

Definition se_lookup (se : sfenv) (kn : kername) : option template_staged_decl :=
  let completed := option_map template_completed (fe_lookup se.(se_env) kn) in
  match se.(se_pending) with
  | Some (k, s) => if eqb kn k then Some (template_pending s) else completed
  | None => completed
  end.
Definition se_completed_lookup (se : sfenv) kn :=
  match se_lookup se kn with Some (template_completed d) => Some d | _ => None end.
Definition se_signature (se : sfenv) ind : option (template_mutual_signature * template_inductive_signature) :=
  let signature := match se_lookup se ind.(inductive_mind) with
    | Some (template_pending s) => Some s
    | Some (template_completed (Ast.Env.InductiveDecl d)) => Some (completed_mutual_signature d)
    | _ => None end in
  match signature with
  | Some s => option_map (fun b => (s,b)) (nth_error s.(signature_bodies) ind.(inductive_ind))
  | None => None end.
Definition se_completed_inductive (se : sfenv) ind
  : option (Ast.Env.mutual_inductive_body * Ast.Env.one_inductive_body) :=
  match se_completed_lookup se ind.(inductive_mind) with
  | Some (Ast.Env.InductiveDecl d) =>
      option_map (fun b => (d,b)) (nth_error d.(Ast.Env.ind_bodies) ind.(inductive_ind))
  | _ => None end.
Definition se_constructor (se : sfenv) ind k
  : option (Ast.Env.mutual_inductive_body * Ast.Env.constructor_body) :=
  match se_completed_inductive se ind with
  | Some (d,b) => option_map (fun c => (d,c)) (nth_error b.(Ast.Env.ind_ctors) k)
  | None => None end.

Lemma se_list_of Σ : se_list (se_of (fenv_of Σ)) = stage_completed Σ.
Proof. unfold se_list; cbn. now rewrite fe_list_of. Qed.

Lemma se_list_push Σ kn s : se_list (se_push (fenv_of Σ) kn s) = stage_arities Σ kn s.
Proof. unfold se_list, stage_arities; cbn. now rewrite fe_list_of. Qed.

Lemma se_lookup_spec se kn : fenv_built se.(se_env) -> se_lookup se kn = staged_lookup (se_list se) kn.
Proof.
  intros built. unfold se_lookup, se_list. rewrite fe_lookup_built by exact built.
  rewrite <- staged_lookup_completed.
  destruct se.(se_pending) as [[k s]|]; cbn [app staged_lookup]; reflexivity.
Qed.

Lemma se_lookup_of p Σ kn :
  se_lookup {| se_env := fenv_of Σ; se_pending := p |} kn =
  staged_lookup (se_list {| se_env := fenv_of Σ; se_pending := p |}) kn.
Proof. apply se_lookup_spec, fenv_built_of. Qed.

Lemma se_completed_lookup_spec se kn : fenv_built se.(se_env) ->
  se_completed_lookup se kn = staged_completed_lookup (se_list se) kn.
Proof. intros built. unfold se_completed_lookup, staged_completed_lookup. now rewrite se_lookup_spec. Qed.

Lemma se_signature_spec se ind : fenv_built se.(se_env) ->
  se_signature se ind = staged_signature (se_list se) ind.
Proof. intros built. unfold se_signature, staged_signature. now rewrite se_lookup_spec. Qed.

Lemma se_completed_inductive_spec se ind : fenv_built se.(se_env) ->
  se_completed_inductive se ind = staged_completed_inductive (se_list se) ind.
Proof.
  intros built. unfold se_completed_inductive, staged_completed_inductive.
  now rewrite se_completed_lookup_spec.
Qed.

Lemma se_constructor_spec se ind k : fenv_built se.(se_env) ->
  se_constructor se ind k = staged_constructor (se_list se) ind k.
Proof.
  intros built. unfold se_constructor, staged_constructor.
  now rewrite se_completed_inductive_spec.
Qed.
