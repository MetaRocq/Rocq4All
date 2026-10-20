(* Distributed under the terms of the MIT license. *)
(** * Export format: tests

    Round trips by computation, on hand-written terms covering every
    supported constructor and on environments quoted by the plugin.  Terms
    are compared through their printed tokens: by T1 this is Leibniz
    equality on exportable terms, and unlike [reflexivity] after
    [vm_compute] it does not depend on how the nonemptiness proofs inside
    universes were computed. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.Export Require Import ExportEnv.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Definition term_roundtrip (t : term) : bool :=
  exportable t &&
  match parse_term_file (print_term_file t) with
  | Some t' => tokens_eqb (print_term_tokens t') (print_term_tokens t)
  | None => false
  end.

Definition env_roundtrip (Σ : global_env) : bool :=
  exportable_env Σ &&
  match parse_env (print_env Σ) with
  | Some Σ' => env_equiv_dec Σ Σ'
  | None => false
  end.

(** ** Terms *)

Definition kn_nat : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition ind_nat := {| inductive_mind := kn_nat; inductive_ind := 0 |}.
Definition tnat := tInd ind_nat [].
Definition na (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition anon : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.

Definition lvl (s : string) := Universe.of_level (Level.level s).
Definition u_algebraic : Universe.t :=
  Universe.add_list [(Level.lvar 0, 1); (Level.lzero, 0)] (Universe.make (Level.level "a", 2)).

Definition every_constructor : term :=
  tLetIn (na "x") (tCast (tRel 0) VmCast (tSort (Sort.sType u_algebraic)))
    (tSort Sort.sProp)
    (tApp (tConst (MPdot (MPbound ["M"] "X" 3) "N", "c") [lvl "a"; u_algebraic])
       [tProd anon (tSort Sort.sSProp) (tRel 0);
        tConstruct ind_nat 1 [];
        tCast (tRel 2) NativeCast (tRel 3);
        tCast (tRel 2) Cast (tRel 3);
        tProj {| proj_ind := ind_nat; proj_npars := 0; proj_arg := 1 |} (tRel 4);
        tCase {| ci_ind := ind_nat; ci_npar := 0; ci_relevance := Irrelevant |}
          {| puinst := [lvl "b"]; pparams := [tRel 1; tnat]; pcontext := [na "n"; anon];
             preturn := tnat; pinvert := Some [tRel 1; tRel 2] |}
          (tRel 0)
          [{| bcontext := []; bbody := tRel 0 |}; {| bcontext := [na "m"]; bbody := tRel 1 |}];
        tCase {| ci_ind := ind_nat; ci_npar := 0; ci_relevance := Relevant |}
          {| puinst := []; pparams := []; pcontext := [anon]; preturn := tnat; pinvert := None |}
          (tRel 0) [];
        tFix [{| dname := na "f"; dtype := tProd anon tnat tnat;
                 dbody := tLambda (na "n") tnat (tApp (tRel 1) [tRel 0]); rarg := 0 |};
              {| dname := na "g"; dtype := tnat; dbody := tRel 0; rarg := 7 |}] 1;
        tCoFix [{| dname := anon; dtype := tnat; dbody := tRel 0; rarg := 0 |}] 0;
        tLambda (na "") tnat (tRel 0)]).

Example every_constructor_roundtrip : term_roundtrip every_constructor = true.
Proof. vm_compute. reflexivity. Qed.

(** Identifiers are netstrings: spaces, newlines, colons and digits are fine. *)
Example odd_names_roundtrip :
  term_roundtrip (tLambda (na "a b:
3 ") (tConst (MPfile [""; "12"], " ") []) (tRel 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Unsupported constructors are printed by the total printer but not
    parsed, and refused by the checked printer. *)
Example var_not_parsed : parse_term_file (print_term_file (tApp (tVar "x") [tRel 0])) = None.
Proof. vm_compute. reflexivity. Qed.
Example var_not_printed : print_term_file_checked (tApp (tVar "x") [tRel 0]) = None.
Proof. vm_compute. reflexivity. Qed.

(** A bogus netstring length is rejected without allocating it. *)
Example bogus_length_not_parsed :
  parse_term_file "t 0 const MF 1 99999999999999999999:x" = None.
Proof. vm_compute. reflexivity. Qed.

Example truncated_not_parsed :
  parse_term_file (String.substring 0 20 (print_term_file every_constructor)) = None.
Proof. vm_compute. reflexivity. Qed.

(** Hand-written files: every token is followed by a space, lines end in
    a newline. *)
Definition file_of_lines (ls : list string) : string :=
  String.concat "" (map (fun l => l ++ " " ++ String.String Byte.x0a String.EmptyString) ls).

Example hand_written_parsed : parse_term_file (file_of_lines ["t 0 rel 7"]) = Some (tRel 7).
Proof. vm_compute. reflexivity. Qed.

(** The lexer also accepts a newline or the end of the input right after
    a number, netstring or keyword. *)
Definition nl : string := String.String Byte.x0a String.EmptyString.

Example hand_written_no_spaces :
  parse_term_file ("t 0 rel 7" ++ nl ++ "t 1 sort SP" ++ nl ++ "t 2 const MF 1 1:M 0 1:x 0" ++ nl ++
                   "t 3 app 0 2 1 2" ++ nl) =
  Some (tApp (tRel 7) [tSort Sort.sProp; tConst (MPfile ["M"], "x") []]).
Proof. vm_compute. reflexivity. Qed.

Definition hand_written_env : string :=
  "R4A 1" ++ nl ++ "U 0 0" ++ nl ++ "K - - - -" ++ nl ++
  "t 0 sort SP" ++ nl ++ "c MF 1 1:M 0 1:x 0 - M R" ++ nl.

Example hand_written_env_parsed :
  match parse_env hand_written_env with
  | Some Σ => (List.length (declarations Σ) =? 1) && env_roundtrip Σ
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** A forward reference is rejected, and so is a wrong id. *)
Example forward_ref_not_parsed : parse_term_file (file_of_lines ["t 0 app 1 0"; "t 1 rel 0"]) = None.
Proof. vm_compute. reflexivity. Qed.
Example wrong_id_not_parsed : parse_term_file (file_of_lines ["t 0 rel 0"; "t 2 rel 0"]) = None.
Proof. vm_compute. reflexivity. Qed.

(** A DAG: line 2 shares line 0 twice; the verified printer never shares,
    but the parser accepts it. *)
Example dag_parsed :
  parse_term_file (file_of_lines ["t 0 rel 7"; "t 1 sort SP"; "t 2 prod _ R 0 0"; "t 3 app 2 2 0 1"]) = Some (tApp (tProd {| binder_name := nAnon; binder_relevance := Relevant |} (tRel 7) (tRel 7))
                [tRel 7; tSort Sort.sProp]).
Proof. vm_compute. reflexivity. Qed.

(** ** Quoted environments *)

MetaRocq Quote Recursively Definition quoted_nat := nat.
MetaRocq Quote Recursively Definition quoted_add := Nat.add.
MetaRocq Quote Recursively Definition quoted_vector := Vector.t.
MetaRocq Quote Recursively Definition quoted_le_n_S := PeanoNat.Nat.le_trans.

Set Primitive Projections.
Record point := { px : nat ; py : nat }.
Unset Primitive Projections.
MetaRocq Quote Recursively Definition quoted_point := (fun p : point => px p + py p).

Polymorphic Definition universe_identity@{u} (A : Type@{u}) (x : A) := x.
Polymorphic Cumulative Inductive universe_box@{u v} (A : Type@{u}) : Type@{max(u,v)} :=
| make_universe_box : A -> universe_box A.
Polymorphic Definition box_use@{u v w | u < w, v <= w} (A : Type@{u}) (x : A) : universe_box@{u v} A :=
  make_universe_box A x.
MetaRocq Quote Recursively Definition quoted_universes := (box_use, universe_identity).

Inductive even : nat -> Prop :=
| even_O : even 0
| even_S n : odd n -> even (S n)
with odd : nat -> Prop :=
| odd_S n : even n -> odd (S n).
MetaRocq Quote Recursively Definition quoted_mutual := even.

CoInductive stream := Cons { hd : nat; tl : stream }.
CoFixpoint zeros : stream := Cons 0 zeros.
Definition cast_zeros := (zeros : stream) <: stream.
MetaRocq Quote Recursively Definition quoted_cofix := cast_zeros.

Set Definitional UIP.
Inductive seq {A : Type} (a : A) : A -> SProp := srefl : seq a a.
Definition inverted (n : nat) (e : seq 0 n) : nat := match e in seq _ m return nat with srefl => 0 end.
MetaRocq Quote Recursively Definition quoted_inverted := inverted.

Example quoted_nat_roundtrip : env_roundtrip (fst quoted_nat) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_add_roundtrip : env_roundtrip (fst quoted_add) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_vector_roundtrip : env_roundtrip (fst quoted_vector) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_le_n_S_roundtrip : env_roundtrip (fst quoted_le_n_S) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_point_roundtrip : env_roundtrip (fst quoted_point) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_universes_roundtrip : env_roundtrip (fst quoted_universes) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_mutual_roundtrip : env_roundtrip (fst quoted_mutual) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_cofix_roundtrip : env_roundtrip (fst quoted_cofix) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_inverted_roundtrip : env_roundtrip (fst quoted_inverted) = true.
Proof. vm_compute. reflexivity. Qed.

(** The quoted terms themselves. *)
Example quoted_terms_roundtrip :
  forallb term_roundtrip [snd quoted_nat; snd quoted_add; snd quoted_point; snd quoted_universes;
                          snd quoted_cofix; snd quoted_inverted] = true.
Proof. vm_compute. reflexivity. Qed.

(** What a file looks like. *)
Definition example_file := Eval vm_compute in print_env (fst quoted_nat).
Print example_file.
