(* Distributed under the terms of the MIT license. *)
(** Fixed quotient declarations and source signature certificates, extracted
    from their actual producer. Neither typing nor cache validity is assumed. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanNorm LeanQuotient LeanTranslate LeanTranslateRun
 LeanBack LeanMutualTranslate LeanMutualTranslateRun LeanMutualStateGrowth LeanMutualRecursorMetadata.
Import ListNotations.

Definition quotient_primitive_shape kind mask (c : Env.constant_body) :=
 if N.eqb mask 0 then
   Env.cst_type c = quot_prim_type kind /\ Env.cst_body c = None /\
   Env.cst_quot c = Some (env_quot_kind kind) /\ Env.cst_relevance c = quot_prim_relevance kind
 else exists T B0 B,
   quot_sprop_def kind mask = Some (T,B0) /\
   plainb (Env.cst_type c) = true /\ erase_relevance (Env.cst_type c) = erase_relevance T /\
   Env.cst_body c = Some B /\ plainb B = true /\ erase_relevance B = erase_relevance B0 /\
   Env.cst_quot c = None.

Definition quotient_records_metadata ds groups mask q primitive certificate :=
 fst primitive = kn (xq_name q) mask /\
 fst certificate = quot_cert_of (kn (xq_name q) mask) /\
 exists env uctx pc cc own claimed state,
 universe_context (xq_univs q) mask = IOk (env,uctx) /\
 snd primitive = Env.ConstantDecl pc /\ snd certificate = Env.ConstantDecl cc /\
 Env.cst_universes pc = quot_univs mask uctx /\
 quotient_primitive_shape (xq_kind q) mask pc /\
 instance_of (map snd env) = IOk own /\
 mutual_annotated_source ds groups env (xq_type q) claimed state /\
 Env.cst_type cc = claimed /\ Env.cst_universes cc = quot_univs mask uctx /\
 Env.cst_body cc = Some (tConst (kn (xq_name q) mask) own) /\ Env.cst_quot cc = None.

Lemma quotient_universes_effective name mask uctx :
 quot_univs mask (if name_eqb name eq_name && N.eqb mask 0 then plain_universes uctx else uctx) =
 quot_univs mask uctx.
Proof.
 unfold quot_univs. destruct (N.eqb mask 0);
 destruct (name_eqb name eq_name);destruct uctx as [|[ns cs]];reflexivity.
Qed.

Section Producer.
Variables (ds:list xdecl) (groups:list (list xind)).
Local Abbreviation gwp := (@owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups))).
Lemma quotient_annotated_growth st env e :
 gwp (translate_annotated st env e)
 (okQ (fun p => mutual_annotated_source ds groups env e (fst p) (snd p) /\
   mutual_growth_from st (st_globals (snd p)) (st_decls (snd p)))).
Proof.
 assert (growth : gwp (translate_annotated st env e)
   (okQ (fun p => mutual_growth_from st (st_globals (snd p)) (st_decls (snd p))))).
 { unfold translate_annotated. apply owp_mbind. cbn [translate owp]. split;[exact I|].
   intros [[t state]|err|err] translated;cbn [okQ];try exact I.
   apply mutual_gwp_any_then. intros annotated. apply owp_mret.
   exact (mutual_translate_state_growth _ _ _ _ _ _ _ translated). }
 eapply owp_mono.
 2: { apply mutual_owp_conjunction;[apply mutual_annotated_source_ok|exact growth]. }
 intros [result|err|err] [source progressed];cbn [okQ] in *;auto.
Qed.

Lemma quotient_gwp_annotation {A} g ctx t (k : term -> M A) P :
 (forall annotated, annR g t annotated -> gwp (k annotated) (okQ P)) ->
 gwp (mbind (annotate g ctx t) k) (okQ P).
Proof.
 intros next. apply owp_mbind. cbn [annotate owp]. split;[exact I|].
 intros [annotated|err|err] computed;cbn [okQ];try exact I.
 apply next. exact (mutual_annotation_source _ _ _ _ _ _ computed).
Qed.

Lemma quotient_build_records syms st env uctx mask q :
 universe_context (xq_univs q) mask = IOk (env,uctx) ->
 gwp (build_quotient syms st env
   (if name_eqb (xq_name q) eq_name && N.eqb mask 0 then plain_universes uctx else uctx) mask q)
 (okQ (fun final => exists primitive certificate,
   In primitive (st_decls final) /\ In certificate (st_decls final) /\
   quotient_records_metadata ds groups mask q primitive certificate)).
Proof.
 intros context. unfold build_quotient. apply mutual_gwp_any_then. intros st1.
 destruct (instance_of (map snd env)) as [own|err|err] eqn:instance;
 cbn [mlift mbind orec_bind];try exact I.
 apply owp_mbind.
 eapply owp_mono with (Q := okQ (fun pair =>
   fst pair = quot_univs mask uctx /\
   exists pc, In (kn (xq_name q) mask,Env.ConstantDecl pc) (st_decls (snd pair)) /\
     Env.cst_universes pc = quot_univs mask uctx /\ quotient_primitive_shape (xq_kind q) mask pc)).
 - intros [[effective st2]|err|err] progress;cbn [okQ fst snd] in progress |- *;try exact I.
   destruct progress as [-> [pc [present [header shape]]]].
   apply owp_mbind. eapply owp_mono;[|apply quotient_annotated_growth].
   intros [[claimed st3]|err|err] progress;cbn [okQ fst snd] in progress |- *;try exact I.
   destruct progress as [annotated growth].
   apply mutual_gwp_any_then. intros sort. apply owp_mret.
   match goal with |- context[push st3 ?key ?decl] =>
     exists (kn (xq_name q) mask,Env.ConstantDecl pc),(key,decl)
   end.
   split.
   + right. destruct growth as [keys [prefix declarations]]. rewrite declarations.
     apply in_or_app. now right.
   + split;[now left|]. split;[reflexivity|]. split;[reflexivity|].
     exists env,uctx,pc. do 4 eexists.
     split;[exact context|]. split;[reflexivity|]. split;[reflexivity|].
     split;[exact header|]. split;[exact shape|]. split;[exact instance|].
     split;[exact annotated|]. repeat split;reflexivity.
 - destruct (N.eqb mask 0) eqn:zero.
   + apply owp_mret. split.
     * unfold quot_univs. rewrite zero. destruct (name_eqb (xq_name q) eq_name);destruct uctx as [|[ns cs]];reflexivity.
     * eexists. split;[now left|]. split.
       -- cbn. unfold quot_univs. rewrite zero.
          destruct (name_eqb (xq_name q) eq_name);destruct uctx as [|[ns cs]];reflexivity.
       -- unfold quotient_primitive_shape. rewrite zero. repeat split;reflexivity.
   + destruct (quot_sprop_def (xq_kind q) mask) as [[T B0]|] eqn:definition;
       cbn [mlift mbind orec_bind];try exact I.
     destruct (plain_sprop_def _ _ _ _ definition) as [plainT plainB].
     apply quotient_gwp_annotation. intros ty [type_annotation _].
     destruct (type_annotation (plain_rshb _ plainT)) as [shaped erased].
     destruct (ann_plain _ _ shaped erased plainT) as [plain_ty erase_ty].
     apply quotient_gwp_annotation. intros body [body_annotation _].
     destruct (body_annotation (plain_rshb _ plainB)) as [body_shaped body_erased].
     destruct (ann_plain _ _ body_shaped body_erased plainB) as [plain_body erase_body].
     apply mutual_gwp_any_then. intros sort. apply owp_mret. split.
     * unfold quot_univs. now rewrite zero,andb_false_r.
     * eexists. split;[now left|]. split.
       -- cbn. unfold quot_univs. now rewrite zero,andb_false_r.
       -- unfold quotient_primitive_shape. rewrite zero. exists T,B0,body.
          split;[exact definition|]. split;[exact plain_ty|]. split;[exact erase_ty|].
          split;[reflexivity|]. split;[exact plain_body|]. split;[exact erase_body|reflexivity].
Qed.
End Producer.

Lemma quotient_records_primitive ds groups mask q primitive certificate :
 quotient_records_metadata ds groups mask q primitive certificate ->
 N.shiftr mask (N.of_nat (List.length (xq_univs q))) = 0%N ->
 exists cb, primitive = (kn (xq_name q) mask,Env.ConstantDecl cb) /\
 good_qprim q mask (Env.ConstantDecl cb).
Proof.
 intros metadata bounded.
 destruct metadata as [key [cert [env [uctx [pc [cc [own [claimed [state metadata]]]]]]]]].
 destruct metadata as [context [decl [cert_decl [header [shape rest]]]]].
 exists pc. split;[destruct primitive;cbn in *;congruence|].
 split;[exact bounded|]. exists env,uctx. split;[exact context|].
 unfold quotient_primitive_shape in shape. destruct (N.eqb mask 0) eqn:zero.
 - f_equal. destruct pc as [ty body univs relevance quotient]. cbn in shape,header.
   destruct shape as [-> [-> [-> ->]]]. unfold quot_univs in header. rewrite zero in header.
   subst univs. reflexivity.
 - destruct shape as [T [B0 [B [definition [plain_type [erase_type [body [plain_body [erase_body quotient]]]]]]]]].
   exists T,B0,pc,B. split;[exact definition|]. split;[reflexivity|].
   unfold quot_univs in header. rewrite zero in header. now repeat split.
Qed.
