(* Distributed under the terms of the MIT license. *)
(** * Export format: atoms

    Codecs for everything below terms: names, kernames, universes, sorts,
    instances, universe declarations and the small enumerations.  Grammar
    (every item is a sequence of tokens, [list X] is [n X^n], [option X]
    is [- | + X]):

<<
    ident    ::= str
    name     ::= _ | str                              (nAnon | nNamed)
    rel      ::= R | I
    aname    ::= name rel
    dirpath  ::= list ident                           (stored order)
    modpath  ::= (MF dirpath | MB dirpath ident nat) (list ident)
                                                      (base, then the MPdot chain outermost last)
    kername  ::= modpath ident
    ind      ::= kername nat
    proj     ::= ind nat nat
    level    ::= L0 | LS ident | LV nat
    lexpr    ::= level nat
    univ     ::= list lexpr                           (nonempty, LevelExprSet.elements order)
    sort     ::= SSP | SP | ST univ
    inst     ::= list univ
    ctype    ::= <= | =
    cstr     ::= univ ctype univ
    cstrs    ::= list cstr                            (UnivConstraintSet.elements order)
    levels   ::= list level                           (LevelSet.elements order)
    univdecl ::= M | P (list name) cstrs
    variance ::= VI | VC | VV
    kelim    ::= KS | KP | KA
    finite   ::= F | CF | BF
    castkind ::= VM | NAT | DEF
    ctxset   ::= levels cstrs
    retro    ::= (option kername)^4
>>

    All round trips are exact ([lcodec]) except for the AVL sets
    [LevelSet.t] and [UnivConstraintSet.t], which are read back with
    [of_list (elements s)], a set [Equal] to [s] ([canon_*] below). *)
From Stdlib Require Import List NArith Lia MSetProperties.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames UnivConstraintType Universes Environment.
From MetaRocq.Export Require Export ExportCodec.
Import ListNotations.

(** ** Names *)

Definition c_ident : lcodec ident := c_str.

Definition enc_name (n : name) (rest : list token) : list token :=
  match n with
  | nAnon => TKw KAnon :: rest
  | nNamed s => TStr s :: rest
  end.

Definition dec_name (toks : list token) : option (name * list token) :=
  match toks with
  | TKw KAnon :: toks => Some (nAnon, toks)
  | TStr s :: toks => Some (nNamed s, toks)
  | _ => None
  end.

Lemma enc_dec_name n n' rest : n = n' -> dec_name (enc_name n rest) = Some (n', rest).
Proof. intros <-. now destruct n. Qed.

Definition c_name : lcodec name :=
  mk_codec enc_name dec_name (fun n l rest => match n with nAnon | nNamed _ => eq_refl end) enc_dec_name.

Definition relevance_kw (r : relevance) : keyword :=
  match r with Relevant => KRelevant | Irrelevant => KIrrelevant end.
Definition relevance_of_kw (k : keyword) : option relevance :=
  match k with KRelevant => Some Relevant | KIrrelevant => Some Irrelevant | _ => None end.
Definition c_relevance : lcodec relevance :=
  c_enum relevance_kw relevance_of_kw (fun r => match r with Relevant | Irrelevant => eq_refl end).

Definition c_aname : lcodec aname :=
  c_lview (c_lpair c_name c_relevance)
    (fun na => (binder_name na, binder_relevance na))
    (fun p => Some {| binder_name := fst p; binder_relevance := snd p |})
    (fun na => match na with mkBindAnn _ _ => eq_refl end).

(** ** Kernames *)

Definition c_dirpath : lcodec dirpath := c_llist c_ident.

(** A module path is a base ([MPfile] or [MPbound]) and the chain of
    [MPdot] labels on top of it, so its parser is not recursive. *)
Fixpoint modpath_flatten (mp : modpath) (acc : list ident) : modpath * list ident :=
  match mp with
  | MPdot mp id => modpath_flatten mp (id :: acc)
  | _ => (mp, acc)
  end.

Definition modpath_build (base : modpath) (ids : list ident) : modpath :=
  fold_left MPdot ids base.

Definition enc_mpbase (mp : modpath) (rest : list token) : list token :=
  match mp with
  | MPfile dp => TKw KMPfile :: enc c_dirpath dp rest
  | MPbound dp id n => TKw KMPbound :: enc c_dirpath dp (TStr id :: enc c_nat n rest)
  | MPdot _ _ => rest (* not a base *)
  end.

Definition dec_mpbase (toks : list token) : option (modpath * list token) :=
  match toks with
  | TKw KMPfile :: toks =>
    match dec c_dirpath toks with
    | Some (dp, toks) => Some (MPfile dp, toks)
    | None => None
    end
  | TKw KMPbound :: toks =>
    match dec c_dirpath toks with
    | Some (dp, TStr id :: toks) =>
      match dec c_nat toks with
      | Some (n, toks) => Some (MPbound dp id n, toks)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end.

Definition enc_modpath (mp : modpath) (rest : list token) : list token :=
  let '(base, ids) := modpath_flatten mp [] in
  enc_mpbase base (enc (c_llist c_ident) ids rest).

Definition dec_modpath (toks : list token) : option (modpath * list token) :=
  match dec_mpbase toks with
  | Some (base, toks) =>
    match dec (c_llist c_ident) toks with
    | Some (ids, toks) => Some (modpath_build base ids, toks)
    | None => None
    end
  | None => None
  end.

Lemma modpath_flatten_spec mp acc :
  let '(base, ids) := modpath_flatten mp acc in
  (forall rest, dec_mpbase (enc_mpbase base rest) = Some (base, rest)) /\
  modpath_build base ids = modpath_build mp acc.
Proof.
  induction mp as [dp|dp id n|mp ih id] in acc |- *; cbn [modpath_flatten].
  - split; [|reflexivity]. intros rest. cbn - [enc dec c_dirpath]. now rewrite enc_dec_eq.
  - split; [|reflexivity]. intros rest. cbn - [enc dec c_nat c_dirpath].
    rewrite enc_dec_eq. cbn - [enc dec c_nat]. now rewrite enc_dec_eq.
  - apply ih.
Qed.

Lemma enc_dec_modpath mp mp' rest : mp = mp' -> dec_modpath (enc_modpath mp rest) = Some (mp', rest).
Proof.
  intros <-. unfold enc_modpath, dec_modpath.
  pose proof (modpath_flatten_spec mp []) as h.
  destruct (modpath_flatten mp []) as [base ids]. destruct h as [hb he].
  rewrite hb, enc_dec_eq, he. reflexivity.
Qed.

Lemma enc_mpbase_app mp l rest : enc_mpbase mp (l ++ rest) = enc_mpbase mp l ++ rest.
Proof. destruct mp; cbn - [enc]; enc_app_tac. Qed.

Lemma enc_modpath_app mp l rest : enc_modpath mp (l ++ rest) = enc_modpath mp l ++ rest.
Proof.
  unfold enc_modpath. destruct (modpath_flatten mp []). now rewrite enc_app, enc_mpbase_app.
Qed.

Definition c_modpath : lcodec modpath :=
  mk_codec enc_modpath dec_modpath enc_modpath_app enc_dec_modpath.

Definition c_kername : lcodec kername := c_lpair c_modpath c_ident.

Definition c_inductive : lcodec inductive :=
  c_lview (c_lpair c_kername c_nat)
    (fun i => (inductive_mind i, inductive_ind i))
    (fun p => Some {| inductive_mind := fst p; inductive_ind := snd p |})
    (fun i => match i with mkInd _ _ => eq_refl end).

Definition c_projection : lcodec projection :=
  c_lview (c_lpair c_inductive (c_lpair c_nat c_nat))
    (fun p => (proj_ind p, (proj_npars p, proj_arg p)))
    (fun p => Some {| proj_ind := fst p; proj_npars := fst (snd p); proj_arg := snd (snd p) |})
    (fun p => match p with mkProjection _ _ _ => eq_refl end).

(** ** Universes *)

Definition enc_level (l : Level.t) (rest : list token) : list token :=
  match l with
  | Level.lzero => TKw KLzero :: rest
  | Level.level s => TKw KLlevel :: TStr s :: rest
  | Level.lvar n => TKw KLvar :: enc c_nat n rest
  end.

Definition dec_level (toks : list token) : option (Level.t * list token) :=
  match toks with
  | TKw KLzero :: toks => Some (Level.lzero, toks)
  | TKw KLlevel :: TStr s :: toks => Some (Level.level s, toks)
  | TKw KLvar :: toks =>
    match dec c_nat toks with
    | Some (n, toks) => Some (Level.lvar n, toks)
    | None => None
    end
  | _ => None
  end.

Lemma enc_dec_level l l' rest : l = l' -> dec_level (enc_level l rest) = Some (l', rest).
Proof.
  intros <-. destruct l; try reflexivity. cbn - [enc dec c_nat]. now rewrite enc_dec_eq.
Qed.

Lemma enc_level_app l l' rest : enc_level l (l' ++ rest) = enc_level l l' ++ rest.
Proof. destruct l; cbn - [enc]; enc_app_tac. Qed.

Definition c_level : lcodec Level.t := mk_codec enc_level dec_level enc_level_app enc_dec_level.

Definition c_lexpr : lcodec LevelExpr.t := c_lpair c_level c_nat.

(** A universe is its (sorted, duplicate-free, nonempty) list of
    elements; [MSetList.MakeWithLeibniz] and the boolean nonemptiness
    proof make the read-back Leibniz equal. *)
Definition universe_of_list (l : list LevelExpr.t) : option Universe.t :=
  match l with
  | [] => None
  | e :: es => Some (Universe.add_list es (Universe.singleton e))
  end.

Lemma universe_of_list_elements u :
  universe_of_list (LevelExprSet.elements (Universe.t_set u)) = Some u.
Proof.
  unfold universe_of_list.
  destruct (LevelExprSet.elements (Universe.t_set u)) as [|e es] eqn:he.
  - exfalso. pose proof (Universe.t_ne u) as hne.
    assert (LevelExprSet.Empty (Universe.t_set u)) as hempty.
    { intros x hx. apply Universe.In_elements in hx. rewrite he in hx. destruct hx. }
    apply LevelExprSet.is_empty_spec in hempty. congruence.
  - f_equal. apply Universe.equal_exprsets. intros x.
    rewrite Universe.add_list_spec, Universe.singleton_spec, Universe.In_elements, he.
    cbn. intuition.
Qed.

Definition c_universe : lcodec Universe.t :=
  c_lview (c_llist c_lexpr) (fun u => LevelExprSet.elements (Universe.t_set u))
    universe_of_list universe_of_list_elements.

Definition enc_sort (s : Sort.t) (rest : list token) : list token :=
  match s with
  | Sort.sSProp => TKw KSProp :: rest
  | Sort.sProp => TKw KProp :: rest
  | Sort.sType u => TKw KType :: enc c_universe u rest
  end.

Definition dec_sort (toks : list token) : option (Sort.t * list token) :=
  match toks with
  | TKw KSProp :: toks => Some (Sort.sSProp, toks)
  | TKw KProp :: toks => Some (Sort.sProp, toks)
  | TKw KType :: toks =>
    match dec c_universe toks with
    | Some (u, toks) => Some (Sort.sType u, toks)
    | None => None
    end
  | _ => None
  end.

Lemma enc_dec_sort s s' rest : s = s' -> dec_sort (enc_sort s rest) = Some (s', rest).
Proof.
  intros <-. destruct s; try reflexivity. cbn - [enc dec c_universe]. now rewrite enc_dec_eq.
Qed.

Lemma enc_sort_app s l rest : enc_sort s (l ++ rest) = enc_sort s l ++ rest.
Proof. destruct s; cbn - [enc]; enc_app_tac. Qed.

Definition c_sort : lcodec Sort.t := mk_codec enc_sort dec_sort enc_sort_app enc_dec_sort.

Definition c_instance : lcodec Instance.t := c_llist c_universe.

Definition ctype_kw (c : ConstraintType.t) : keyword :=
  match c with ConstraintType.Le => KLe | ConstraintType.Eq => KEq end.
Definition ctype_of_kw (k : keyword) : option ConstraintType.t :=
  match k with KLe => Some ConstraintType.Le | KEq => Some ConstraintType.Eq | _ => None end.
Definition c_ctype : lcodec ConstraintType.t :=
  c_enum ctype_kw ctype_of_kw (fun c => match c with ConstraintType.Le | ConstraintType.Eq => eq_refl end).

Definition c_constraint : lcodec UnivConstraint.t := c_lpair (c_lpair c_universe c_ctype) c_universe.

(** ** AVL sets, up to [Equal] *)

Definition canon_cstrs (cs : UnivConstraintSet.t) : UnivConstraintSet.t :=
  UnivConstraintSetProp.of_list (UnivConstraintSet.elements cs).

Definition canon_levels (ls : LevelSet.t) : LevelSet.t :=
  LevelSetProp.of_list (LevelSet.elements ls).

Lemma canon_cstrs_equal cs : UnivConstraintSet.Equal cs (canon_cstrs cs).
Proof. symmetry. apply UnivConstraintSetProp.of_list_3. Qed.

Lemma canon_levels_equal ls : LevelSet.Equal ls (canon_levels ls).
Proof. symmetry. apply LevelSetProp.of_list_3. Qed.

Definition c_cstrs : codec (fun cs cs' => cs' = canon_cstrs cs) :=
  c_canon (c_llist c_constraint) UnivConstraintSet.elements UnivConstraintSetProp.of_list.

Definition c_levels : codec (fun ls ls' => ls' = canon_levels ls) :=
  c_canon (c_llist c_level) LevelSet.elements LevelSetProp.of_list.

Definition canon_univdecl (d : universes_decl) : universes_decl :=
  match d with
  | Monomorphic_ctx => Monomorphic_ctx
  | Polymorphic_ctx (names, cs) => Polymorphic_ctx (names, canon_cstrs cs)
  end.

Definition enc_univdecl (d : universes_decl) (rest : list token) : list token :=
  match d with
  | Monomorphic_ctx => TKw KMonomorphic :: rest
  | Polymorphic_ctx (names, cs) => TKw KPolymorphic :: enc (c_llist c_name) names (enc c_cstrs cs rest)
  end.

Definition dec_univdecl (toks : list token) : option (universes_decl * list token) :=
  match toks with
  | TKw KMonomorphic :: toks => Some (Monomorphic_ctx, toks)
  | TKw KPolymorphic :: toks =>
    match dec (c_llist c_name) toks with
    | Some (names, toks) =>
      match dec c_cstrs toks with
      | Some (cs, toks) => Some (Polymorphic_ctx (names, cs), toks)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

Lemma enc_dec_univdecl d d' rest :
  d' = canon_univdecl d -> dec_univdecl (enc_univdecl d rest) = Some (d', rest).
Proof.
  intros ->. destruct d as [|[names cs]]; [reflexivity|].
  cbn - [enc dec c_llist c_name c_cstrs]. rewrite enc_dec_eq.
  now rewrite (enc_dec c_cstrs _ (canon_cstrs cs)).
Qed.

Lemma enc_univdecl_app d l rest : enc_univdecl d (l ++ rest) = enc_univdecl d l ++ rest.
Proof. destruct d as [|[]]; cbn - [enc]; enc_app_tac. Qed.

Definition c_univdecl : codec (fun d d' => d' = canon_univdecl d) :=
  mk_codec enc_univdecl dec_univdecl enc_univdecl_app enc_dec_univdecl.

Definition canon_contextset (cs : ContextSet.t) : ContextSet.t :=
  (canon_levels (fst cs), canon_cstrs (snd cs)).

Lemma c_contextset_rel cs cs' :
  cs' = canon_contextset cs ->
  prod_rel (fun ls ls' => ls' = canon_levels ls) (fun cs cs' => cs' = canon_cstrs cs) cs cs'.
Proof. intros ->. split; reflexivity. Qed.

Definition c_contextset : codec (fun cs cs' => cs' = canon_contextset cs) :=
  c_weaken (c_pair c_levels c_cstrs) c_contextset_rel.

(** ** Enumerations *)

Definition variance_kw (v : Variance.t) : keyword :=
  match v with
  | Variance.Irrelevant => KVIrrelevant
  | Variance.Covariant => KVCovariant
  | Variance.Invariant => KVInvariant
  end.
Definition variance_of_kw (k : keyword) : option Variance.t :=
  match k with
  | KVIrrelevant => Some Variance.Irrelevant
  | KVCovariant => Some Variance.Covariant
  | KVInvariant => Some Variance.Invariant
  | _ => None
  end.
Definition c_variance : lcodec Variance.t :=
  c_enum variance_kw variance_of_kw (fun v => match v with
    | Variance.Irrelevant | Variance.Covariant | Variance.Invariant => eq_refl end).

Definition c_ovariance : lcodec (option (list Variance.t)) := c_loption (c_llist c_variance).

Definition kelim_kw (k : allowed_eliminations) : keyword :=
  match k with IntoSProp => KIntoSProp | IntoProp => KIntoProp | IntoAny => KIntoAny end.
Definition kelim_of_kw (k : keyword) : option allowed_eliminations :=
  match k with
  | KIntoSProp => Some IntoSProp | KIntoProp => Some IntoProp | KIntoAny => Some IntoAny
  | _ => None
  end.
Definition c_kelim : lcodec allowed_eliminations :=
  c_enum kelim_kw kelim_of_kw (fun k => match k with IntoSProp | IntoProp | IntoAny => eq_refl end).

Definition finite_kw (f : recursivity_kind) : keyword :=
  match f with Finite => KFinite | CoFinite => KCoFinite | BiFinite => KBiFinite end.
Definition finite_of_kw (k : keyword) : option recursivity_kind :=
  match k with
  | KFinite => Some Finite | KCoFinite => Some CoFinite | KBiFinite => Some BiFinite
  | _ => None
  end.
Definition c_finite : lcodec recursivity_kind :=
  c_enum finite_kw finite_of_kw (fun f => match f with Finite | CoFinite | BiFinite => eq_refl end).

Definition cast_kind_kw (c : cast_kind) : keyword :=
  match c with VmCast => KVmCast | NativeCast => KNativeCast | Cast => KCast end.
Definition cast_kind_of_kw (k : keyword) : option cast_kind :=
  match k with
  | KVmCast => Some VmCast | KNativeCast => Some NativeCast | KCast => Some Cast
  | _ => None
  end.
Definition c_cast_kind : lcodec cast_kind :=
  c_enum cast_kind_kw cast_kind_of_kw (fun c => match c with VmCast | NativeCast | Cast => eq_refl end).

(** ** Retroknowledge *)

Definition c_retro : lcodec Retroknowledge.t :=
  c_lview (c_lpair (c_lpair (c_loption c_kername) (c_loption c_kername))
                   (c_lpair (c_loption c_kername) (c_loption c_kername)))
    (fun r => ((Retroknowledge.retro_int63 r, Retroknowledge.retro_float64 r),
               (Retroknowledge.retro_string r, Retroknowledge.retro_array r)))
    (fun p => Some {| Retroknowledge.retro_int63 := fst (fst p);
                      Retroknowledge.retro_float64 := snd (fst p);
                      Retroknowledge.retro_string := fst (snd p);
                      Retroknowledge.retro_array := snd (snd p) |})
    (fun r => match r with Retroknowledge.mk_retroknowledge _ _ _ _ => eq_refl end).

(** ** T0: the atom round trips, as stated in the plan *)

Theorem atoms_roundtrip :
  (forall (x : name) rest, dec c_name (enc c_name x rest) = Some (x, rest)) /\
  (forall (x : aname) rest, dec c_aname (enc c_aname x rest) = Some (x, rest)) /\
  (forall (x : kername) rest, dec c_kername (enc c_kername x rest) = Some (x, rest)) /\
  (forall (x : inductive) rest, dec c_inductive (enc c_inductive x rest) = Some (x, rest)) /\
  (forall (x : projection) rest, dec c_projection (enc c_projection x rest) = Some (x, rest)) /\
  (forall (x : Level.t) rest, dec c_level (enc c_level x rest) = Some (x, rest)) /\
  (forall (x : Universe.t) rest, dec c_universe (enc c_universe x rest) = Some (x, rest)) /\
  (forall (x : Sort.t) rest, dec c_sort (enc c_sort x rest) = Some (x, rest)) /\
  (forall (x : Instance.t) rest, dec c_instance (enc c_instance x rest) = Some (x, rest)) /\
  (forall (x : UnivConstraint.t) rest, dec c_constraint (enc c_constraint x rest) = Some (x, rest)) /\
  (forall (x : option (list Variance.t)) rest, dec c_ovariance (enc c_ovariance x rest) = Some (x, rest)) /\
  (forall (x : Retroknowledge.t) rest, dec c_retro (enc c_retro x rest) = Some (x, rest)) /\
  (forall (x : UnivConstraintSet.t) rest, exists x',
      dec c_cstrs (enc c_cstrs x rest) = Some (x', rest) /\ UnivConstraintSet.Equal x x') /\
  (forall (x : LevelSet.t) rest, exists x',
      dec c_levels (enc c_levels x rest) = Some (x', rest) /\ LevelSet.Equal x x').
Proof.
  repeat split; intros; try apply enc_dec_eq.
  - exists (canon_cstrs x). split; [now apply (enc_dec c_cstrs)|apply canon_cstrs_equal].
  - exists (canon_levels x). split; [now apply (enc_dec c_levels)|apply canon_levels_equal].
Qed.
