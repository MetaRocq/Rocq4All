(* Distributed under the terms of the MIT license. *)
(** The fixed quotient payload emitted by native mutual imports passes the
    existing normalized primitive reader. Signature-certificate type readback
    still depends on the general source-term correspondence. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanNorm LeanNormProps LeanQuotient LeanTranslate LeanTranslateRun
 LeanBack LeanReadback TemplateContract LeanMutualTranslate LeanMutualQuotientMetadata LeanMutualSourceQuotients.

Lemma quotient_records_readable ds groups mask q primitive certificate :
 LeanNormProps.quot_ok (XDQuot q) ->
 quotient_records_metadata ds groups mask q primitive certificate ->
 N.shiftr mask (N.of_nat (List.length (xq_univs q))) = 0%N ->
 exists pc, primitive = (kn (xq_name q) mask,Env.ConstantDecl pc) /\
 quot_const_ok (kn (xq_name q) mask) (ExportJsonEnv.canon_cst (map_cst_terms norm_term pc)) = true.
Proof.
 intros named metadata bounded.
 destruct (quotient_records_primitive _ _ _ _ _ _ metadata bounded) as [pc [record shape]].
 exists pc. split;[exact record|]. now apply qconst_ok_shape.
Qed.

Lemma quotient_symbol_source ds name q :
 symbol_of (symbol_table ds) name = IOk (SymQ q) -> In (XDQuot q) ds.
Proof.
 unfold symbol_of. destruct (KernameMap.find (name_key name) (symbol_table ds)) as [symbol|] eqn:found;
 [|discriminate]. intros equal. injection equal as same. subst symbol. exact (proj1 (symbol_table_find _ _ _ found)).
Qed.
