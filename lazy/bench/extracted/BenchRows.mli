open Ast0
open BasicAst
open BenchProblems
open Byte
open Datatypes
open Kernames
open TemplateBasicAst
open UnivConstraintType
open Universes0
open Bytestring

val env_mul30 : Env.program

val l_mul30 : term

val a_mul30 : term

val row_mul30 : problem

val env_mul100 : Env.program

val l_mul100 : term

val a_mul100 : term

val row_mul100 : problem

val env_fold200 : Env.program

val l_fold200 : term

val a_fold200 : term

val row_fold200 : problem

val env_rev1000 : Env.program

val l_rev1000 : term

val a_rev1000 : term

val row_rev1000 : problem

val env_map200 : Env.program

val l_map200 : term

val r_map200 : term

val a_map200 : term

val row_map200 : problem

val env_fold10_delta : Env.program

val l_fold10_delta : term

val a_fold10_delta : term

val row_fold10_delta : problem

val env_open_mul : Env.program

val l_open_mul : term

val r_open_mul : term

val a_open_mul : term

val row_open_mul : problem

val env_A1_fin_proofs : Env.program

val l_A1_fin_proofs : term

val r_A1_fin_proofs : term

val a_A1_fin_proofs : term

val row_A1_fin_proofs : problem

val env_A2_fin_proj : Env.program

val l_A2_fin_proj : term

val r_A2_fin_proj : term

val a_A2_fin_proj : term

val row_A2_fin_proj : problem

val env_A3_fin_free : Env.program

val l_A3_fin_free : term

val r_A3_fin_free : term

val a_A3_fin_free : term

val row_A3_fin_free : problem

val env_B1_search_proofs : Env.program

val l_B1_search_proofs : term

val r_B1_search_proofs : term

val a_B1_search_proofs : term

val row_B1_search_proofs : problem

val env_B3_search_free : Env.program

val l_B3_search_free : term

val r_B3_search_free : term

val a_B3_search_free : term

val row_B3_search_free : problem

val env_C1_gcd_wf : Env.program

val l_C1_gcd_wf : term

val r_C1_gcd_wf : term

val a_C1_gcd_wf : term

val row_C1_gcd_wf : problem

val env_C2_vrev : Env.program

val l_C2_vrev : term

val r_C2_vrev : term

val a_C2_vrev : term

val row_C2_vrev : problem

val env_D_pfilter : Env.program

val l_D_pfilter : term

val r_D_pfilter : term

val a_D_pfilter : term

val row_D_pfilter : problem

val env_E2_tauto : Env.program

val l_E2_tauto : term

val r_E2_tauto : term

val a_E2_tauto : term

val row_E2_tauto : problem

val env_kchain20k : Env.program

val l_kchain20k : term

val a_kchain20k : term

val row_kchain20k : problem

val env_kchain100k : Env.program

val l_kchain100k : term

val a_kchain100k : term

val row_kchain100k : problem

val env_fold_Nadd : Env.program

val l_fold_Nadd : term

val r_fold_Nadd : term

val a_fold_Nadd : term

val row_fold_Nadd : problem

val env_church_mul : Env.program

val l_church_mul : term

val a_church_mul : term

val row_church_mul : problem

val env_church_exp : Env.program

val l_church_exp : term

val a_church_exp : term

val row_church_exp : problem

val env_dead_arg : Env.program

val l_dead_arg : term

val a_dead_arg : term

val row_dead_arg : problem

val env_shared_let : Env.program

val l_shared_let : term

val a_shared_let : term

val row_shared_let : problem

val env_open_add : Env.program

val l_open_add : term

val r_open_add : term

val a_open_add : term

val row_open_add : problem

val env_mr_string_of_kername : Env.program

val l_mr_string_of_kername : term

val r_mr_string_of_kername : term

val a_mr_string_of_kername : term

val row_mr_string_of_kername : problem

val env_mr_string_of_nat : Env.program

val l_mr_string_of_nat : term

val r_mr_string_of_nat : term

val a_mr_string_of_nat : term

val row_mr_string_of_nat : problem

val env_add200 : Env.program

val l_add200 : term

val a_add200 : term

val row_add200 : problem

val env_rev10 : Env.program

val l_rev10 : term

val r_rev10 : term

val a_rev10 : term

val row_rev10 : problem

val env_fact8 : Env.program

val l_fact8 : term

val a_fact8 : term

val row_fact8 : problem

val env_zmul : Env.program

val l_zmul : term

val r_zmul : term

val a_zmul : term

val row_zmul : problem

val env_ack23 : Env.program

val l_ack23 : term

val a_ack23 : term

val row_ack23 : problem

val env_share_beta : Env.program

val l_share_beta : term

val a_share_beta : term

val row_share_beta : problem

val env_mul30_neq : Env.program

val l_mul30_neq : term

val a_mul30_neq : term

val row_mul30_neq : problem

val env_fact8_neq : Env.program

val l_fact8_neq : term

val a_fact8_neq : term

val row_fact8_neq : problem

val quoted_rows : (String.t * problem) list
