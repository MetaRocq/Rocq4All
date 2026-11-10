(* Distributed under the terms of the MIT license. *)
(** * Natural number literals in the direct checker

    The executable shape tests for the inductives the retroknowledge
    registers as [Nat] and [Bool] (v2.2 §2.2), read on checked Template
    declarations, and the type of a [Nat] literal (v2.2 §2.3, proto P13:
    registration and a declared inductive suffice, since the environment
    check has already established the shape).

    Checked Template constructors are open over the mutual block: the
    argument of [succ] is [tRel 0], the block's own arity, where the PCUIC
    declaration names [tInd ind [] []] ([trans_constructor_body]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Reflect.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPrimitiveFree.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From Stdlib Require Import ssreflect ssrbool.

Definition natlit_is_nil {A} (l : list A) : bool :=
  match l with [] => true | _ => false end.

(** The block-level clauses [Nat] and [Bool] share.  Finiteness is not
    part of the shape: [Finite] or [BiFinite], not [CoFinite]. *)
Definition natlit_block_shapeb (ind : inductive)
    (md : E.mutual_inductive_body) : option (E.one_inductive_body) :=
  if [&& eqb ind.(inductive_ind) 0,
         match md.(E.ind_finite) with CoFinite => false | _ => true end,
         eqb md.(E.ind_npars) 0, natlit_is_nil md.(E.ind_params),
         NatLit.nat_univ_free_ctx md.(E.ind_universes) &
         match md.(E.ind_variance) with None => true | _ => false end]
  then match md.(E.ind_bodies) with
    | [b] => if [&& natlit_is_nil b.(E.ind_indices), eqb b.(E.ind_sort) nat_sort &
                    eqb b.(E.ind_relevance) Relevant] then Some b else None
    | _ => None end
  else None.

(** A constructor without arguments or indices. *)
Definition natlit_constant_ctorb (c : E.constructor_body) : bool :=
  natlit_is_nil c.(E.cstr_args) && natlit_is_nil c.(E.cstr_indices).

(** [Nat]: constructors [zero] and [succ (n : Nat)]. *)
Definition natlit_nat_shapeb (ind : inductive) (md : E.mutual_inductive_body) : bool :=
  match natlit_block_shapeb ind md with
  | Some b =>
    match b.(E.ind_ctors) with
    | [zero; succ] =>
      natlit_constant_ctorb zero && natlit_is_nil succ.(E.cstr_indices) &&
      match succ.(E.cstr_args) with
      | [d] => match d.(TemplateBasicAst.decl_body), d.(TemplateBasicAst.decl_type) with
               | None, T.tRel 0 => true
               | _, _ => false end
      | _ => false end
    | _ => false end
  | None => false
  end.

(** [Bool]: two constructors without arguments; not recursive. *)
Definition natlit_bool_shapeb (ind : inductive) (md : E.mutual_inductive_body) : bool :=
  match natlit_block_shapeb ind md with
  | Some b =>
    match b.(E.ind_ctors) with
    | [c1; c2] => natlit_constant_ctorb c1 && natlit_constant_ctorb c2
    | _ => false end
  | None => false
  end.

(** The checked Template declaration is the translation of the PCUIC one. *)
Lemma natlit_nat_shapeb_spec ind md md' :
  trans_minductive_body ind.(inductive_mind) md = Some md' ->
  reflect (natlit_nat_shape ind md) (natlit_nat_shapeb ind md').
Proof.
Admitted. (* PROTO-ADMIT: S2.  Inversion of [trans_minductive_body]: [tRel 0]
   in a checked constructor is the abstracted [tInd ind [] []]. *)

Lemma natlit_bool_shapeb_spec ind md md' :
  trans_minductive_body ind.(inductive_mind) md = Some md' ->
  reflect (natlit_bool_shape ind md) (natlit_bool_shapeb ind md').
Proof.
Admitted. (* PROTO-ADMIT: S2.  As [natlit_nat_shapeb_spec]. *)

(** The type of [tNat ind n]: [ind] is the registered [Nat] and is declared.
    The shape was checked when the declaration entered the environment. *)
Definition direct_nat_literal_with (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (lk : template_reader) (ind : inductive) : option T.term :=
  if retro_nat_registered retro ind then
    match lk ind.(inductive_mind) with
    | Some (E.InductiveDecl _) => Some (natT ind)
    | _ => None
    end
  else None.

(** The same at the declaration list (the checker reads the signature
    backend's reader, [direct_signature_read], an index lookup). *)
Definition direct_nat_literal (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (decls : E.global_declarations) (ind : inductive) : option T.term :=
  direct_nat_literal_with retro (template_lookup decls) ind.

Lemma direct_nat_literal_with_agree retro (lk : template_reader) decls ind :
  (forall kn, lk kn = template_lookup decls kn) ->
  direct_nat_literal_with retro lk ind = direct_nat_literal retro decls ind.
Proof. intros agree. unfold direct_nat_literal. unfold direct_nat_literal_with. now rw agree. Qed.

(** A checked inductive [kn] the retroknowledge registers as [Nat] or [Bool]
    has the corresponding shape (v2.2 §2.3, the environment check). *)
Definition natlit_registered_shapeb (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (kn : kername) (md : E.mutual_inductive_body) : bool :=
  match retro.(MetaRocq.Common.Environment.Retroknowledge.retro_nat) with
  | Some n => negb (eqb n kn) || natlit_nat_shapeb (mkInd kn 0) md
  | None => true end &&
  match retro.(MetaRocq.Common.Environment.Retroknowledge.retro_bool) with
  | Some b => negb (eqb b kn) || natlit_bool_shapeb (mkInd kn 0) md
  | None => true end.

(** A checked inductive passing the registered-shape test satisfies
    [natlit_decl_wellformed]. *)
Lemma natlit_registered_shapeb_sound retro kn md m :
  natlit_registered_shapeb retro kn m = true ->
  trans_minductive_body kn md = Some m ->
  natlit_decl_wellformed retro kn (InductiveDecl md).
Proof.
  intros shape erased. unfold natlit_registered_shapeb in shape.
  apply andb_true_iff in shape as [hn hb]. split.
  - intros e. rewrite e in hn. cbn in hn.
    destruct (ReflectEq.eqb_spec kn kn) as [_|ne]; [|exfalso; exact (ne eq_refl)]. cbn in hn.
    destruct (natlit_nat_shapeb_spec (mkInd kn 0) md m erased) as [ok|_]; [exact ok|discriminate hn].
  - intros e. rewrite e in hb. cbn in hb.
    destruct (ReflectEq.eqb_spec kn kn) as [_|ne]; [|exfalso; exact (ne eq_refl)]. cbn in hb.
    destruct (natlit_bool_shapeb_spec (mkInd kn 0) md m erased) as [ok|_]; [exact ok|discriminate hb].
Qed.

(** A declaration satisfying [natlit_decl_wellformed] passes the
    registered-shape test once checked. *)
Lemma natlit_registered_shapeb_complete retro kn md m :
  natlit_decl_wellformed retro kn (InductiveDecl md) ->
  trans_minductive_body kn md = Some m ->
  natlit_registered_shapeb retro kn m = true.
Proof.
  intros [hn hb] erased. unfold natlit_registered_shapeb.
  apply andb_true_iff; split.
  - destruct (MetaRocq.Common.Environment.Retroknowledge.retro_nat retro) as [n|] eqn:e; [|reflexivity].
    destruct (ReflectEq.eqb_spec n kn) as [eq|_]; cbn; [|reflexivity]. subst n.
    destruct (natlit_nat_shapeb_spec (mkInd kn 0) md m erased) as [_|bad]; [reflexivity|].
    exfalso. apply bad, hn; first [exact e|reflexivity].
  - destruct (MetaRocq.Common.Environment.Retroknowledge.retro_bool retro) as [b|] eqn:e; [|reflexivity].
    destruct (ReflectEq.eqb_spec b kn) as [eq|_]; cbn; [|reflexivity]. subst b.
    destruct (natlit_bool_shapeb_spec (mkInd kn 0) md m erased) as [_|bad]; [reflexivity|].
    exfalso. apply bad, hb; first [exact e|reflexivity].
Qed.

Lemma natlit_registered_shapeb_decl retro kn d raw :
  natlit_decl_wellformed retro kn d ->
  trans_global_decl kn d = Some raw ->
  forall m, raw = Ast.Env.InductiveDecl m -> natlit_registered_shapeb retro kn m = true.
Proof.
  intros wfd erased m ->. destruct d as [cd|md]; cbn in erased; [discriminate|].
  destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
  cbn in erased. injection erased as ->.
  exact (natlit_registered_shapeb_complete retro kn md m wfd body).
Qed.

(** [natlit_wellformed] is read through membership, so it passes to the
    tail of an environment and yields the head's [natlit_decl_wellformed]. *)
Lemma natlit_wellformed_tail univs retro kn d ds :
  natlit_wellformed (mk_global_env univs ((kn, d) :: ds) retro) ->
  natlit_wellformed (mk_global_env univs ds retro).
Proof.
  intros [hn [hb ho]]. split; [|split].
  - intros kn' md e h. exact (hn kn' md e (or_intror h)).
  - intros kn' md e h. exact (hb kn' md e (or_intror h)).
  - intros c cd op h e. exact (ho c cd op (or_intror h) e).
Qed.

Lemma natlit_wellformed_head univs retro kn d ds :
  natlit_wellformed (mk_global_env univs ((kn, d) :: ds) retro) ->
  natlit_decl_wellformed retro kn d.
Proof.
  intros [hn [hb ho]]. destruct d as [cd|md]; cbn.
  - intros op e. exact (ho kn cd op (or_introl eq_refl) e).
  - split; intros e; [exact (hn kn md e (or_introl eq_refl))|exact (hb kn md e (or_introl eq_refl))].
Qed.

(** [t] is [natT ind]. *)
Definition is_natT (ind : inductive) (t : T.term) : bool :=
  match t with T.tInd i [] => eqb i ind | _ => false end.

Lemma is_natT_refl ind : is_natT ind (natT ind) = true.
Proof. apply eqb_refl. Qed.

(** The executable [natlit_op_type] on Template syntax: binder sorts are
    absent, and the clause is vacuous while [Nat] is unregistered. *)
Definition natlit_op_typeb (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (r : NatLit.nat_role) (ty : T.term) : bool :=
  match retro.(MetaRocq.Common.Environment.Retroknowledge.retro_nat) with
  | None => true
  | Some nat =>
    let nI := mkInd nat 0 in
    match r with
    | NatLit.RoleOp op =>
      match ty with
      | T.tProd _ a (T.tProd _ b res) =>
        is_natT nI a && is_natT nI b &&
        (if natlit_op_returns_bool op then
           match retro.(MetaRocq.Common.Environment.Retroknowledge.retro_bool) with
           | Some bk => is_natT (mkInd bk 0) res
           | None => false
           end
         else is_natT nI res)
      | _ => false
      end
    | NatLit.RoleAux NatLit.AuxPred =>
      match ty with
      | T.tProd _ a res => is_natT nI a && is_natT nI res
      | _ => false
      end
    end
  end.

Lemma natlit_op_typeb_complete retro r ty :
  natlit_op_type retro r ty -> natlit_op_typeb retro r (trans ty) = true.
Proof.
  unfold natlit_op_type, natlit_op_typeb.
  destruct (MetaRocq.Common.Environment.Retroknowledge.retro_nat retro) as [nat|]; [|reflexivity].
  intros h. specialize (h nat eq_refl). cbn zeta in h.
  destruct r as [op|[]].
  - destruct h as [res [hres [na1 [s1 [s2 [na2 [s3 [s4 ->]]]]]]]]. cbn.
    rw !eqb_refl /=.
    move: hres. case: (natlit_op_returns_bool op).
    + intros [bk [hb ->]]. rw hb. apply eqb_refl.
    + intros ->. apply eqb_refl.
  - destruct h as [na [s1 [s2 ->]]]. cbn. now rw !eqb_refl.
Qed.

(** The registered inductive [kn]'s first body has the shape [shapeb]. *)
Definition natlit_declared_shapeb (shapeb : inductive -> E.mutual_inductive_body -> bool)
    (decls : E.global_declarations) (kn : kername) : bool :=
  match template_lookup decls kn with
  | Some (E.InductiveDecl md) => shapeb (mkInd kn 0) md
  | _ => false
  end.

(** The declaration checks of a [Nat]-tagged constant (v2.2 §2.8), in trust
    mode: no equation is checked, only the shape the reduction rules rely
    on.  [Nat] (and [Bool] for the comparisons) must be registered, declared
    before the constant, and of their shape; the constant is a universe-free,
    non-quotient definition of type [Nat -> Nat -> Nat] ([Nat -> Nat -> Bool]
    for [beq]/[ble], [Nat -> Nat] for [pred]). *)
Definition direct_nat_op_checks (decls : E.global_declarations)
    (retro : MetaRocq.Common.Environment.Retroknowledge.t) (r : NatLit.nat_role)
    (raw : E.constant_body) : bool :=
  match raw.(E.cst_quot), raw.(E.cst_body),
        retro.(MetaRocq.Common.Environment.Retroknowledge.retro_nat) with
  | None, Some _, Some nat =>
    NatLit.nat_univ_free_ctx raw.(E.cst_universes) &&
    natlit_declared_shapeb natlit_nat_shapeb decls nat &&
    (match r with
     | NatLit.RoleOp op =>
       if natlit_op_returns_bool op then
         match retro.(MetaRocq.Common.Environment.Retroknowledge.retro_bool) with
         | Some bk => natlit_declared_shapeb natlit_bool_shapeb decls bk
         | None => false
         end
       else true
     | NatLit.RoleAux _ => true
     end) &&
    natlit_op_typeb retro r raw.(E.cst_type)
  | _, _, _ => false
  end.
