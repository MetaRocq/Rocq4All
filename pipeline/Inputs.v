(* Distributed under the terms of the MIT license. *)
(** * Test inputs of the extracted pipeline

    [export_tests] prints, with the extracted [print_env], the environments
    the test suites quote, environments quoted here, two ill-typed
    environments, and a synthetic environment whose size is a parameter.
    The test inputs thus come from the verified printer.  Each test states
    the checker flags it runs with ([sprop] or [prop], see [Driver]) and
    its expected verdict; [run_tests.sh] reads them from the manifest that
    [export_tests.exe] writes.

    The fork has no cumulativity between universes ([Set <= u],
    [u <= v]): the accepted inputs avoid it, which excludes most of the
    Stdlib (an equality [@eq nat _ _] already needs [Set <= eq.u]).  The
    extraction command for the executable is here too, so that
    [checker.exe] does not link the test data. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames Universes BasicAst.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck TemplateEtaSPropTests.
From MetaRocq.Export Require ExportEnv ExportTests.
From MetaRocq.Export Require ExportJson ExportJsonCodec ExportJsonAtoms ExportJsonTerm ExportJsonEnv.
From MetaRocq.Pipeline Require Import Driver.
Import ListNotations.
Local Open Scope bs_scope.

Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition nat_ind : inductive := {| inductive_mind := nat_kn; inductive_ind := 0 |}.

(** [nat]'s environment extended by one constant. *)
Definition nat_with (name : ident) (ty : Ast.term) (body : option Ast.term) :
    Ast.Env.global_env :=
  let Σ := ExportTests.quoted_nat.1 in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := ((MPfile ["Driver"], name),
       Ast.Env.ConstantDecl {| Ast.Env.cst_type := ty; Ast.Env.cst_body := body;
         Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant |})
       :: Σ.(Ast.Env.declarations);
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

(** Negative controls: [O] applied to [O], and a type with a free variable. *)
Definition env_ill_typed : Ast.Env.global_env :=
  nat_with "ill_typed" (Ast.tInd nat_ind [])
    (Some (Ast.tApp (Ast.tConstruct nat_ind 0 []) [Ast.tConstruct nat_ind 0 []])).
Definition env_unbound : Ast.Env.global_env := nat_with "unbound" (Ast.tRel 0) None.

(** Proof-relevant propositions, checked with [prop_checker_flags]: [and],
    [or], [eq], and an equality over a [Set] with its symmetry,
    transitivity and a use of conversion.  Lemmas about [@eq nat] itself
    are out of reach without cumulativity. *)
Definition and_comm' (A B : Prop) (h : A /\ B) : B /\ A :=
  match h with conj a b => conj b a end.
Definition or_comm' (A B : Prop) (h : A \/ B) : B \/ A :=
  match h with or_introl a => or_intror a | or_intror b => or_introl b end.
Inductive eq_set {A : Set} (x : A) : A -> Prop := eq_set_refl : eq_set x x.
Definition eq_set_sym {A : Set} (x y : A) (e : eq_set x y) : eq_set y x :=
  match e in eq_set _ z return eq_set z x with eq_set_refl => eq_set_refl x end.
Definition eq_set_trans {A : Set} (x y z : A) (e1 : eq_set x y) (e2 : eq_set y z) :
    eq_set x z :=
  match e2 in eq_set _ w return eq_set x w with eq_set_refl => e1 end.
Definition add_0_l_set (n : nat) : eq_set (0 + n) n := eq_set_refl n.
MetaRocq Quote Recursively Definition quoted_logic :=
  (and_comm', or_comm', @eq, @eq_set_sym, @eq_set_trans, add_0_l_set).

(** Transitivity of [Peano.le] by its induction principle, with
    [prop_checker_flags]; [Nat.le_trans] itself needs cumulativity. *)
Definition le_trans' (n m p : nat) (H1 : n <= m) (H2 : m <= p) : n <= p :=
  le_ind m (fun p => n <= p) H1 (fun p _ IH => le_S n p IH) p H2.
MetaRocq Quote Recursively Definition quoted_le_trans := le_trans'.

(** A match with an inverted case on an [SProp] family indexed over a
    [Set], with [sprop_checker_flags]. *)
Set Definitional UIP.
Inductive seq_set {A : Set} (a : A) : A -> SProp := seq_set_refl : seq_set a a.
Definition inverted_set (n : nat) (e : seq_set 0 n) : nat :=
  match e in seq_set _ m return nat with seq_set_refl => 0 end.
Unset Definitional UIP.
MetaRocq Quote Recursively Definition quoted_inverted_set := inverted_set.

(** A Stdlib chunk: arithmetic lemmas with their closure (126
    declarations).  The first 14 are accepted; [f_equal] is rejected: it
    uses [eq] at its own [A : Type@{u}], which needs the cumulativity
    [u <= eq.u]. *)
MetaRocq Quote Recursively Definition quoted_stdlib_nat :=
  (Peano.le_n_S, Peano.le_S_n, Peano.plus_n_O, PeanoNat.Nat.lt_irrefl,
   PeanoNat.Nat.le_trans).

(** A synthetic environment over [nat] and [Nat.add], for timing: [c n]
    adds its argument to the results of up to [width] earlier constants,
    through a [let]. *)
Definition add_kn : kername :=
  match ExportTests.quoted_add.2 with Ast.tConst kn _ => kn | _ => nat_kn end.
Definition synth_kn (i : nat) : kername := (MPfile ["Synthetic"], "c" ++ string_of_nat i).
Definition rel_name (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition tnat : Ast.term := Ast.tInd nat_ind [].
Definition tadd (a b : Ast.term) : Ast.term := Ast.tApp (Ast.tConst add_kn []) [a; b].

Definition synth_body (width i : nat) : Ast.term :=
  let calls := map (fun j => Ast.tApp (Ast.tConst (synth_kn (i - S j)) []) [Ast.tRel 0])
    (seq 0 (min width i)) in
  Ast.tLambda (rel_name "x") tnat
    (Ast.tLetIn (rel_name "y") (fold_right tadd (Ast.tRel 0) calls) tnat
      (tadd (Ast.tRel 0) (Ast.tApp (Ast.tConstruct nat_ind 1 []) [Ast.tRel 1]))).

Definition synthetic_env (width n : nat) : Ast.Env.global_env :=
  let Σ := ExportTests.quoted_add.1 in
  let decl i := (synth_kn i, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tProd (rel_name "x") tnat tnat;
       Ast.Env.cst_body := Some (synth_body width i);
       Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant |}) in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := List.app (rev_map decl (seq 0 n)) Σ.(Ast.Env.declarations);
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

(** The tests: name, checker flags ([sprop] or [prop], the command-line
    flag of [checker.exe]), expected verdict and environment. *)
Definition sprop : string := "sprop".
Definition prop : string := "prop".
Definition ACCEPT : string := "ACCEPT".
Definition REJECT : string := "REJECT".

Definition test_environments : list (string * string * string * Ast.Env.global_env) :=
  [("identity", sprop, ACCEPT, TemplateQuoteCheck.quoted_identity.1);
   ("nat", sprop, ACCEPT, TemplateQuoteCheck.quoted_nat.1);
   ("nat_prop", prop, ACCEPT, TemplateQuoteCheck.quoted_nat.1);
   ("two", sprop, ACCEPT, TemplateQuoteCheck.quoted_two.1);
   ("function_eta", sprop, ACCEPT, quoted_function_eta.1);
   ("record_eta", sprop, ACCEPT, quoted_record_eta.1);
   ("sprop_transport", sprop, ACCEPT, quoted_sprop_transport.1);
   ("positivity_cache", sprop, ACCEPT, quoted_positivity_cache.1);
   ("nested_positivity_cache", sprop, ACCEPT, quoted_nested_positivity_cache.1);
   ("add", sprop, ACCEPT, ExportTests.quoted_add.1);
   (* Template inductives at their default universes; an indexed family *)
   ("list", sprop, ACCEPT, TemplateQuoteCheck.quoted_list.1);
   ("prod", sprop, ACCEPT, TemplateQuoteCheck.quoted_prod.1);
   ("vector", sprop, ACCEPT, ExportTests.quoted_vector.1);
   ("nbox", sprop, ACCEPT, TemplateQuoteCheck.quoted_nbox.1);
   ("point", sprop, ACCEPT, ExportTests.quoted_point.1);
   (* Polymorphic definitions, a cumulative inductive, constraints *)
   ("universes", sprop, ACCEPT, ExportTests.quoted_universes.1);
   ("cofix", sprop, ACCEPT, ExportTests.quoted_cofix.1);
   ("inverted", sprop, ACCEPT, quoted_inverted_set.1);
   ("logic", prop, ACCEPT, quoted_logic.1);
   ("le_trans", prop, ACCEPT, quoted_le_trans.1);
   ("synthetic_500", sprop, ACCEPT, synthetic_env 8 500);
   ("synthetic_2000", sprop, ACCEPT, synthetic_env 8 2000);
   (* The other flags: no SProp, respectively no Prop *)
   ("inverted_with_prop", prop, REJECT, quoted_inverted_set.1);
   ("logic_with_sprop", sprop, REJECT, quoted_logic.1);
   (* Outside what the checker accepts: a mutual block; cumulativity *)
   ("mutual", prop, REJECT, ExportTests.quoted_mutual.1);
   ("stdlib_nat", prop, REJECT, quoted_stdlib_nat.1);
   ("bad_ill_typed", sprop, REJECT, env_ill_typed);
   ("bad_unbound", sprop, REJECT, env_unbound)].

Definition export_tests : list (string * string * string * string) :=
  map (fun '(name, flags, verdict, Σ) => (name, flags, verdict, ExportEnv.print_env Σ))
    test_environments.

Set Extraction Output Directory "extracted".
(* [Driver.run_checker_sprop] and [Driver.run_checker_prop] are the
   executable's entry points.  The JSON layer (ExportJson, ExportJsonCodec,
   ExportJsonAtoms, ExportJsonTerm, ExportJsonEnv) is not used by the pipeline yet; its
   entry points are extracted and compiled (not linked into an executable,
   not run) with the rest as a smoke test of the shape of the extracted
   code, until the pipeline switches to it (WP6). *)
Separate Extraction run_checker_sprop run_checker_prop export_tests
  ExportJson.parse_lines ExportJson.print_lines
  ExportJsonAtoms.c_name_line ExportJsonAtoms.c_level_line
  ExportJsonAtoms.encode_kn ExportJsonAtoms.decode_kn
  ExportJsonAtoms.ltree_of_sort ExportJsonAtoms.sort_of_ltree
  ExportJsonAtoms.chain_step ExportJsonAtoms.sort_step ExportJsonAtoms.c_univdecl
  ExportJsonAtoms.c_univs_line ExportJsonAtoms.c_retro_line ExportJsonAtoms.f_aname
  ExportJsonTerm.print_term_file ExportJsonTerm.parse_term_file ExportJsonTerm.print_term_file_checked
  ExportJsonTerm.parse_term_line ExportJsonTerm.print_term ExportJsonTerm.c_term_line
  ExportJsonEnv.print_env ExportJsonEnv.parse_env ExportJsonEnv.print_env_checked
  ExportJsonEnv.env_step ExportJsonEnv.env_equiv_dec.
