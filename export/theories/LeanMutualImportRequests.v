(* Distributed under the terms of the MIT license. *)
(** Actual source-request coverage, with each request's position in the state
    history retained. This is visitation, not a claim that a cached return has
    already emitted its requested declaration. *)
From Stdlib Require Import List NArith.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualRecursorEnsure LeanMutualRecursorMetadata LeanMutualStateGrowth.
Import ListNotations.

Definition mutual_declaration_requests (d : xdecl) : list lean_name :=
 match d with
 | XDConst c => [xc_name c]
 | XDInd i => xi_name i :: map xrec_name (xi_recs i)
 | XDQuot q => [xq_name q]
 end.
Definition mutual_source_requests ds := flat_map mutual_declaration_requests ds.

Section Requests.
Variables (syms : symbols) (groups : list (list xind)).
Let f := mutual_step syms groups.
Local Abbreviation gwp := (@owp (fun _ => True) (graph f)).

Definition mutual_request_recorded final name : Prop :=
 exists before after,
 graph f (CEnsure before name 0) (IOk after) /\
 mutual_growth_from after (st_globals final) (st_decls final).

Lemma mutual_request_frame before final name :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 mutual_request_recorded before name -> mutual_request_recorded final name.
Proof.
 intros grown [input [output [called retained]]]. exists input,output.
 split; [exact called|]. eapply mutual_growth_trans; eassumption.
Qed.

Lemma mutual_request_list_frame before final names :
 mutual_growth_from before (st_globals final) (st_decls final) ->
 Forall (mutual_request_recorded before) names -> Forall (mutual_request_recorded final) names.
Proof. intros grown prior. eapply Forall_impl; [exact prior|]. intros name called.
 eapply mutual_request_frame; eassumption. Qed.

Lemma mutual_initial_request st name universes :
 gwp (initial st name universes)
 (okQ (fun after => mutual_growth_from st (st_globals after) (st_decls after) /\
                    mutual_request_recorded after name)).
Proof.
 unfold initial. destruct Nat.ltb; [exact I|]. unfold ensure. cbn [owp].
 split; [exact I|]. intros [after|error|error] called; cbn [okQ]; try exact I.
 split; [now apply mutual_ensure_state_growth in called|].
 exists st,after. split; [exact called|apply mutual_growth_seed].
Qed.

Lemma mutual_request_fold recursors action prior :
 gwp action (okQ (fun st => Forall (mutual_request_recorded st) prior)) ->
 gwp (fold_left (fun m r => mbind m (fun st => initial st (xrec_name r) (xrec_univs r))) recursors action)
 (okQ (fun final => Forall (mutual_request_recorded final) (List.app prior (map xrec_name recursors)))).
Proof.
 induction recursors as [|r rest IH] in action,prior |- *; intro ready; cbn [fold_left map].
 - now rewrite List.app_nil_r.
 - replace (List.app prior (xrec_name r :: map xrec_name rest)) with
    (List.app (List.app prior [xrec_name r]) (map xrec_name rest)) by
    (now rewrite <- List.app_assoc).
   apply IH. apply owp_mbind. eapply owp_mono; [|exact ready].
   intros [st|error|error] previous; cbn [okQ] in *; try exact I.
   eapply owp_mono; [|apply mutual_initial_request].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [grown called]. apply List.Forall_app. split.
   + eapply mutual_request_list_frame; eassumption.
   + constructor; [exact called|constructor].
Qed.

Lemma mutual_request_reconstruct a (operation : orec call cret (cret a)) :
 gwp operation (fun result => orec_graph f operation result).
Proof.
 induction operation as [value|guard next IH|request next IH]; cbn [owp].
 - constructor.
 - intro evidence. eapply owp_mono; [|exact (IH evidence)].
   intros result executed. eapply grd_graph with (h := evidence). exact executed.
 - split; [exact I|]. intros response called. eapply owp_mono; [|exact (IH response)].
   intros result remaining. eapply rec_graph; eassumption.
Qed.

Lemma mutual_import_step_growth st ds :
 gwp (step_import st ds) (okQ (fun final => mutual_growth_from st (st_globals final) (st_decls final))).
Proof.
 eapply owp_mono; [|exact (mutual_request_reconstruct (CImport st ds) (step_import st ds))].
 intros [final|error|error] traced; cbn [okQ]; try exact I.
 change (graph f (CImport st ds) (IOk final)) in traced.
 now apply mutual_import_state_growth in traced.
Qed.

Lemma mutual_requests_append st ds prior :
 gwp (step_import st ds) (okQ (fun final => Forall (mutual_request_recorded final) (mutual_source_requests ds))) ->
 Forall (mutual_request_recorded st) prior ->
 gwp (step_import st ds) (okQ (fun final =>
    Forall (mutual_request_recorded final) (List.app prior (mutual_source_requests ds)))).
Proof.
 intros ready previous. eapply owp_mono.
 2: { apply mutual_owp_conjunction; [exact ready|apply mutual_import_step_growth]. }
 intros [final|error|error] progress; cbn [okQ] in *; try exact I.
 destruct progress as [covered grown]. apply List.Forall_app. split; [|exact covered].
 eapply mutual_request_list_frame; eassumption.
Qed.

Theorem mutual_import_step_requests ds : forall st,
 gwp (step_import st ds) (okQ (fun final => Forall (mutual_request_recorded final) (mutual_source_requests ds))).
Proof.
 induction ds as [|d ds IH]; intro st; [apply owp_mret;constructor|].
 destruct d as [c|i|q]; cbn [step_import mutual_source_requests flat_map mutual_declaration_requests].
 - apply owp_mbind. eapply owp_mono; [|apply mutual_initial_request].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [_ called].
   change (gwp (step_import after ds) (okQ (fun final =>
     Forall (mutual_request_recorded final) (List.app [xc_name c] (mutual_source_requests ds))))).
   apply mutual_requests_append; [apply IH|constructor;auto].
 - apply owp_mbind. eapply owp_mono; [|apply mutual_initial_request].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [_ called]. apply owp_mbind. eapply owp_mono.
   2: { apply (mutual_request_fold (xi_recs i) (mret after) [xi_name i]).
        apply owp_mret. constructor;auto. }
   intros [finished|error|error] earlier; cbn [okQ] in *; try exact I.
   change (gwp (step_import finished ds) (okQ (fun final =>
     Forall (mutual_request_recorded final)
       (List.app (List.app [xi_name i] (map xrec_name (xi_recs i))) (mutual_source_requests ds))))).
   apply mutual_requests_append; [apply IH|exact earlier].
 - apply owp_mbind. eapply owp_mono; [|apply mutual_initial_request].
   intros [after|error|error] progress; cbn [okQ] in *; try exact I.
   destruct progress as [_ called].
   change (gwp (step_import after ds) (okQ (fun final =>
     Forall (mutual_request_recorded final) (List.app [xq_name q] (mutual_source_requests ds))))).
   apply mutual_requests_append; [apply IH|constructor;auto].
Qed.

Theorem mutual_import_requests st ds final :
 graph f (CImport st ds) (IOk final) ->
 Forall (mutual_request_recorded final) (mutual_source_requests ds).
Proof.
 intro executed. eapply (mutual_graph_owp f (CImport st ds) _ _ executed
   (okQ (fun final => Forall (mutual_request_recorded final) (mutual_source_requests ds)))).
 apply mutual_import_step_requests.
Qed.
End Requests.

Corollary mutual_import_execution_requests syms groups st ds final :
 translator_pfix (mutual_step syms groups) (CImport st ds) ↦ IOk final ->
 Forall (mutual_request_recorded syms groups final) (mutual_source_requests ds).
Proof. intro executed. apply (mutual_import_requests syms groups st ds final).
 now apply translator_pfix_graph in executed. Qed.
