#!/usr/bin/env python3
"""PROTOTYPE (lazy port, WP-B2): generates BenchRows.v, the quoted rows.

Each row is a conversion problem  left == right  at a type, in the
environment MetaRocq's quoter returns for the row.  Big numerals are not
quoted as literals (a quoted S^20000 is a 20000-deep OCaml literal after
extraction); the row is quoted as a template  fun k1 .. kn => _  and the
numerals are substituted at run time ([BenchProblems.inst], [quote_nat]).

Kinds of right-hand sides:
  ('nat', k)        the numeral k (built by quote_nat at run time)
  ('vm',)           Eval vm_compute of the left side (literal params)
  ('tmpl', expr)    a quoted template over the same params
Usage: gen_rows.py > BenchRows.v
"""
import sys

# name, params, left, right, type (None: [type of] the left side), expected
ROWS = [
    # il2/bench/Bench.v, as conversions against their value
    ("mul30", [], "Nat.mul 30 30", ("nat", 900), "nat", "true"),
    ("mul100", [], "Nat.mul 100 100", ("nat", 10000), "nat", "true"),
    ("fold200", [], "List.fold_left Nat.add (List.seq 0 200) 0", ("nat", 19900), "nat", "true"),
    ("rev1000", [1000], "List.length (List.rev (List.seq 0 k1))", ("nat", 1000), "nat", "true"),
    ("map200", [], "List.map (Nat.add 1) (List.seq 0 200)", ("vm",), None, "true"),
    ("fold10_delta", [], "List.fold_left Nat.add [1;2;3;4;5;6;7;8;9;10] 0", ("nat", 55), "nat", "true"),
    ("open_mul", [], "fun n : nat => Nat.mul 20 (n + 3)", ("vm",), None, "true"),
    ("A1_fin_proofs", [], "VectorDef.map (to_nat_t 30) (allfins 30)", ("vm",), None, "true"),
    ("A2_fin_proj", [], "VectorDef.map (fun f => proj1_sig (to_nat_t 60 f)) (allfins 60)", ("vm",), None, "true"),
    ("A3_fin_free", [], "VectorDef.map (to_nat_p 60) (allfins 60)", ("vm",), None, "true"),
    ("B1_search_proofs", [], "manyB 20 30", ("vm",), None, "true"),
    ("B3_search_free", [], "manyB_p 40 60", ("vm",), None, "true"),
    ("C1_gcd_wf", [], "sum_gcd 30 60", ("vm",), None, "true"),
    ("C2_vrev", [], "revseq 60", ("vm",), None, "true"),
    ("D_pfilter", [], "proj1_sig (pfilter Nat.even (inputD 60))", ("vm",), None, "true"),
    ("E2_tauto", [], "tauto 10 40", ("vm",), None, "true"),
    ("kchain20k", [20000], "List.fold_left (fun a _ : nat => a) (List.seq 0 k1) 0", ("nat", 0), "nat", "true"),
    ("kchain100k", [100000], "List.fold_left (fun a _ : nat => a) (List.seq 0 k1) 0", ("nat", 0), "nat", "true"),
    ("fold_Nadd", [20000], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    # NF-0 (NOFALLBACK-PLAN §3): the size sweep of fold_Nadd (quadratic delta loop on lazy?)
    ("fold_Nadd_250", [250], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    ("fold_Nadd_500", [500], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    ("fold_Nadd_1000", [1000], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    ("fold_Nadd_2000", [2000], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    ("fold_Nadd_2500", [2500], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    ("fold_Nadd_5000", [5000], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    ("fold_Nadd_10000", [10000], "List.fold_left N.add (List.repeat 1%N k1) 0%N", ("vm",), "N", "true"),
    ("church_mul", [], "c2n (cmul (cnum 100) (cnum 100))", ("nat", 10000), "nat", "true"),
    ("church_exp", [], "c2n (cexp (cnum 2) (cnum 14))", ("nat", 16384), "nat", "true"),
    ("dead_arg", [], "K 0 (fact 9)", ("nat", 0), "nat", "true"),
    ("shared_let", [], "let x := Nat.mul 100 100 in x + x", ("nat", 20000), "nat", "true"),
    ("open_add", [5040], "fun y : nat => y + fact 7", ("tmpl", "fun y : nat => y + k1"), "nat -> nat", "true"),
    ("mr_string_of_kername", [], "string_of_kername kn1", ("vm",), None, "true"),
    ("mr_kername_eqb", [], "eqb kn1 kn2", ("vm",), None, "true"),
    ("mr_string_of_nat", [], "string_of_nat 1234", ("vm",), None, "true"),
    ("mr_lift", [], "lift0 3 (tApp nAn Sort.type0 Sort.type0 (tRel 5) (tRel 6) (tLambda nAn Sort.type0 Sort.type0 (tRel 0) (tRel 1) (tRel 1)) (tRel 2))", ("vm",), None, "true"),
    ("mr_subst", [], "subst1 (tRel 7) 0 (tApp nAn Sort.type0 Sort.type0 (tRel 3) (tRel 4) (tRel 0) (tRel 1))", ("vm",), None, "true"),
    # the plan's real terms (section 5, WP-B2) not already above
    ("add200", [], "Nat.add 200 200", ("nat", 400), "nat", "true"),
    ("rev10", [], "List.rev [1;2;3;4;5;6;7;8;9;10]", ("vm",), None, "true"),
    ("fact8", [], "fact 8", ("nat", 40320), "nat", "true"),
    ("zmul", [], "Z.mul 12345 6789", ("vm",), None, "true"),
    ("ack23", [], "ack 2 3", ("nat", 9), "nat", "true"),
    ("share_beta", [], "(fun x : nat => x + x) (fact 6)", ("nat", 1440), "nat", "true"),
    # a non-convertible pair
    ("mul30_neq", [], "Nat.mul 30 30", ("nat", 901), "nat", "false"),
    ("fact8_neq", [], "fact 8", ("nat", 40321), "nat", "false"),
]


# environments too large for extraction (BenchExtract.v): the PCUIC/MetaRocq
# rows' quoted environment has ~2000 declarations and ~1.3M term nodes;
# extracting it as OCaml data exceeded 57 GB.  They run inside Rocq only.
BIG_ENV = ["mr_kername_eqb", "mr_lift", "mr_subst"]


def lam(params, body):
    if not params:
        return f"({body})"
    binders = " ".join(f"k{i+1}" for i in range(len(params)))
    return f"(fun {binders} : nat => {body})"


def literal(params, body):
    # substitute the literal params (for vm_compute and [type of])
    out = body
    for i, k in reversed(list(enumerate(params))):
        out = out.replace(f"k{i+1}", str(k))
    return out


def main():
    print("""(* Generated by gen_rows.py: do not edit. *)
(** PROTOTYPE (lazy port, WP-B2): the quoted rows (il2/bench/Bench.v and
    the plan's real terms), as conversion problems against their value. *)
From Stdlib Require Import List NArith ZArith.
Import ListNotations.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.LazyBench Require Import BenchDefs BenchProblems.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
Open Scope bs_scope.
Definition kn1 : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition kn2 : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "list").
Close Scope bs_scope.
(* Rocq4All's PCUIC is annotated: [tApp]/[tLambda] carry sorts and types
   (il2's rows used MetaRocq's unannotated PCUIC); same shapes otherwise. *)
Definition nAn : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Open Scope nat_scope.
""")
    names = []
    for (name, params, left, right, ty, expected) in ROWS:
        n = len(params)
        ks = "[" + "; ".join(str(k) for k in params) + "]%N"
        lit_left = literal(params, left)
        # the environment of the left side (and of a right template); a
        # value's inductives are those of the left side's type
        if right[0] == "tmpl":
            env_term = lam(params, f"({left}, {right[1]})")
        else:
            env_term = lam(params, left)
        print(f"(** {name} *)")
        print(f"MetaRocq Quote Recursively Definition env_{name} := {env_term}.")
        print(f"MetaRocq Quote Definition l_{name} := {lam(params, left)}.")
        if right[0] == "nat":
            rexpr = f"(quote_nat_N {right[1]}%N)"
        elif right[0] == "vm":
            print(f"MetaRocq Quote Definition r_{name} := Eval vm_compute in ({lit_left}).")
            rexpr = f"r_{name}"
        else:
            print(f"MetaRocq Quote Definition r_{name} := {lam(params, right[1])}.")
            rexpr = f"(inst {n} r_{name} {ks})"
        if ty is None:
            print(f"MetaRocq Quote Definition a_{name} := ltac:(let T := type of ({lit_left}) in exact T).")
        else:
            print(f"MetaRocq Quote Definition a_{name} := ({ty}).")
        print(f"Definition row_{name} : problem :=")
        print(f"  quoted_problem env_{name}.1 (inst {n} l_{name} {ks}) {rexpr} a_{name} (Some {expected}).")
        print()
        names.append(name)
    small = [nm for nm in names if nm not in BIG_ENV]
    print("(** The rows the OCaml harness runs (their data is extracted). *)")
    print("Definition quoted_rows : list (String.t * problem) := [")
    print(";\n".join(f'  ("{nm}"%bs, row_{nm})' for nm in small))
    print("].")
    print("(** Rows whose quoted environment (about 2000 declarations, 1.3M term")
    print("    nodes) does not extract as OCaml data: run inside Rocq only. *)")
    print("Definition quoted_rows_big : list (String.t * problem) := [")
    print(";\n".join(f'  ("{nm}"%bs, row_{nm})' for nm in BIG_ENV))
    print("].")


def main_rocq():
    """BenchRocq.v: Rocq's lazy on each quoted row, and the drivers inside
    Rocq (vm_compute) on the families and the rows too big to extract."""
    print("""(* Generated by gen_rows.py rocq: do not edit. *)
(** PROTOTYPE (lazy port, WP-B2): in-Rocq reference timings (not part of
    any proof; run by run_rocq.sh, which parses the [time] lines).
    - [LAZY row]: Rocq's [lazy] (the tactic-level [eval lazy], as il2's
      [Eval lazy] column), on the row's left side, 7 times;
    - [VM side row]: the drivers of BenchAll run by [vm_compute] (unary
      fuel [2^16]) on the families and on the big-environment rows, 7 times
      each (3 for the big rows), and [reduce_front] alone on the latter. *)
From Stdlib Require Import List NArith ZArith.
Import ListNotations.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Lazy Require Import LazyEngine.
From MetaRocq.LazyBench Require Import BenchDefs BenchProblems BenchFamilies BenchRows BenchAll.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst.
Definition F := Nat.pow 2 16.
Definition front_ok (p : problem) : bool :=
  match reduce_front (pb_env p) (pb_ctx p) (pb_left p) with Some _ => true | None => false end.
Open Scope nat_scope.
""")
    for (name, params, left, right, ty, expected) in ROWS:
        lit = literal(params, left)
        print(f'Goal True. try (timeout 300 (do 7 time "LAZY {name}" (let x := eval lazy in ({lit}) in idtac))). Abort.')
    print()
    fams = [("applications", [8, 16, 32, 64]), ("product_refutation", [16, 32, 64]),
            ("guarded_fix", [8, 16, 32]), ("cofix_observations", [8, 16, 32]), ("beta_chain", [8, 16, 32, 64])]
    for f, ns in fams:
        for n in ns:
            for side, fn in [("old", "run_old"), ("elazy", "run_engine_lazy")]:
                print(f'Goal True. try (timeout 300 (do 7 time "VM {side} {f}_{n}" (let x := eval vm_compute in ({fn} ({f} {n}) F) in idtac "VERDICT {side} {f}_{n}" x))). Abort.')
    for name in BIG_ENV:
        for side, fn in [("old", "run_old"), ("elazy", "run_engine_lazy")]:
            print(f'Goal True. try (timeout 600 (do 3 time "VM {side} {name}" (let x := eval vm_compute in ({fn} row_{name} F) in idtac "VERDICT {side} {name}" x))). Abort.')
        print(f'Goal True. try (timeout 600 (do 3 time "VM front {name}" (let x := eval vm_compute in (front_ok row_{name}) in idtac "VERDICT front {name}" x))). Abort.')


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "rocq":
    main_rocq()
elif __name__ == "__main__":
    main()
