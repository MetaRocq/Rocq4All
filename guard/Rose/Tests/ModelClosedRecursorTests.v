(* Distributed under the terms of the MIT license. *)
(** Closed-body syntax regressions. The ignored annotations are placeholders.
    These tests exercise recognition, independently of PCUIC type checking. *)
From Stdlib Require Import NArith.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require LeanQuotient LeanTranslate.
From MetaRocq.SetModel Require ModelRecursorFamily RecursorListPlan.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory ModelRoseGuard RecursorFamily
  NestedFiniteTarget NestedMutualSyntaxTests NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

Module ClosedTests (Z : IZFU).
Module C := NoChoice Z.
Module W := ModelRoseGuard.ModelRoseGuard Z C.
Import W.
Definition na := mkBindAnn nAnon Relevant.
Definition tree := rose_tree.
Definition li := npo_ind.
Definition kn : kername := (MPfile [], "list_rec").
Definition u := Sort.type0.
Definition A := tInd tree [] [].
Definition T := tInd li [] [A].
Definition pre :=
  [list_motive na u A; list_motive na u T;
   rose_leaf_type tree [] na u; rose_node_type tree li [] [] na na u;
   rose_nil_type tree li [] [] na u; rose_cons_type tree li [] [] na na u].
Definition decl X := vass na u X.
Definition erased := PCUICToTemplate.trans_local (map decl pre).
Definition family :=
  {| RecFamily.params := []; RecFamily.motives := firstn 2 erased;
     RecFamily.minors := skipn 2 erased |}.
Definition abs X := tLambda na u u X (tSort u).
Definition apply_to f args := fold_left (tApp na u u (tSort u) (tSort u)) args f.
Definition invoke_at k xs := apply_to (tRel k) (map tRel xs).
Definition pred (pars : list term) : predicate term :=
  {| pparams := pars; pindices := []; psort := u; puinst := [];
     pcontext := []; preturn := tSort u |}.
Definition arm (fields : list term) body : branch term :=
  {| bcontext := map decl fields; bbody := body |}.
Definition block domains n result body :=
  {| dname := na; dtype := fold_right (tProd na u u) result domains; rarg := n;
     dsort := Sort.type1; dbody := fold_right abs body domains |}.
Definition list_rec tail :=
  let step := apply_to (tRel 3) [tRel 1;tRel 0;invoke_at 7 [6;5;4;3;tail]] in
  block (list_domains li [] na na u u) 4 (invoke_at 3 [0])
    (tCase (mk_case_info li 1 Relevant) (pred [tRel 4]) (tRel 0)
      [arm [] (tRel 2); arm [T;A] step]).
Definition rose self child motive acc :=
  let read := invoke_at self [9;8;7;6;5;4;child] in
  let step := apply_to (tRel 4) [tRel 2;tRel 1;read;tRel acc] in
  let callback := abs A (abs T (abs (invoke_at 7 [0]) step)) in
  let fold := apply_to (tConst kn []) [A;tRel motive;tRel 2;callback;tRel 0] in
  let helper := fold_right abs fold (pre ++ [T]) in
  let body := apply_to (tRel 4) [tRel 0;apply_to helper (map tRel [7;6;5;4;3;2;0])] in
  block (pre ++ [A]) 6 (invoke_at 6 [0])
    (tCase (mk_case_info tree 0 Relevant) (pred []) (tRel 0)
      [arm [] (tRel 4);arm [T] body]).
Definition accepts self child motive acc tail :=
  rose_check tree li [] [] kn [] na na u u family
    (rose self child motive acc) (list_rec tail).

Example nested_read : accepts 18 2 5 0 0 = true.
Proof. vm_compute. reflexivity. Qed.
Example wrong_fix_binder : accepts 17 2 5 0 0 = false.
Proof. vm_compute. reflexivity. Qed.
Example recursive_read_on_tail : accepts 18 1 5 0 0 = false.
Proof. vm_compute. reflexivity. Qed.
Example tree_motive_for_list : accepts 18 2 6 0 0 = false.
Proof. vm_compute. reflexivity. Qed.
Example discarded_accumulator : accepts 18 2 5 1 0 = false.
Proof. vm_compute. reflexivity. Qed.
Example list_rec_on_old_major : accepts 18 2 5 0 2 = false.
Proof. vm_compute. reflexivity. Qed.
(** Check registration separately from type checking the fixture. *)
Definition rec_decl :=
  {| cst_type := (list_rec 0).(dtype); cst_body := Some (tFix [list_rec 0] 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.
Definition fixture :=
  (mk_global_env ContextSet.empty
    [(kn,ConstantDecl rec_decl);
     (nm_target,InductiveDecl (finite_target nm_target rose_families));
     (npo_name,InductiveDecl npo_block)] Retroknowledge.empty,Monomorphic_ctx).
Definition local_guard k := W.checker k (list_rec 0) na na u family.

Example registered_read :
  @fix_guard (local_guard kn) fixture [] [rose 18 2 5 0].
Proof.
  split; [|vm_compute; reflexivity].
  split; [right; left; reflexivity|]. split; [right; right; left; reflexivity|].
  exists rec_decl. split; [left; reflexivity|]. repeat split.
Qed.
Example unregistered_read :
  ~ @fix_guard (local_guard kn) npo_env [] [rose 18 2 5 0].
Proof. intros [[[bad|bad] _] _]; [discriminate|contradiction]. Qed.
Example wrong_reference :
  ~ @fix_guard (local_guard (MPfile [], "other")) fixture [] [rose 18 2 5 0].
Proof. intros [_ h]. vm_compute in h. discriminate. Qed.
Example mutual_block :
  W.accepts kn (list_rec 0) na na u family [rose 18 2 5 0;list_rec 0] = false.
Proof. reflexivity. Qed.

(** Both sides use the same erased prefix. Read the metadata in
    list-first order so that successful selection requires reordering. *)
Module PlanTest.
Import ModelRecursorFamily RecursorListPlan LeanQuotient LeanTranslate ListPlan.
Definition rule n := {| xru_ctor := []; xru_nfields := n; xru_rhs := XBVar 0 |}.
Definition member nm arity :=
  {| xrec_name := [NStr nm]; xrec_univs := []; xrec_type := XBVar 0;
     xrec_rules := [rule 0;rule arity]; xrec_nparams := 0; xrec_nindices := 0;
     xrec_nmotives := 2; xrec_nminors := 4 |}.
Definition h := member "rose" 1.
Definition l := member "lists" 2.
Definition outer := rose 18 2 5 0.
Definition ht := PCUICToTemplate.trans outer.(dtype).
Definition lt := PCUICToTemplate.trans
  (fold_right (tProd na u u) (invoke_at 5 [0]) (pre ++ [T])).
Definition slots4 := {| head_motive := 0; list_motive := 1; nil_minor := 2; cons_minor := 3 |}.
Definition input := [{| Ast.bcontext := []; Ast.bbody := rel 2 |};
  {| Ast.bcontext := [na;na]; Ast.bbody := source_step family slots4 0 [] h l |}].
Definition output := lowered family slots4 0 [] h
  (PCUICToTemplate.trans A) (PCUICToTemplate.trans T).
Definition generate arity := BoundMinors.for_plan [member "lists" arity;h] [lt;ht] outer.(dtype)
  0 (kn_rec (xrec_name l) 0) [] (fst (products lt)) (snd (products lt)) input
  (PCUICToTemplate.trans A) (PCUICToTemplate.trans T) output.
Definition Δ := List.rev (map decl pre).
Example selected_projections :
  generate 2 = Some [BoundMinors.project Δ 1 (decl (rose_nil_type tree li [] [] na u));
                     BoundMinors.project Δ 0 (decl (rose_cons_type tree li [] [] na na u))].
Proof. vm_compute. reflexivity. Qed.
Example wrong_field_count : generate 1 = None.
Proof. vm_compute. reflexivity. Qed.
End PlanTest.
End ClosedTests.
