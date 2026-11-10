(* Distributed under the terms of the MIT license. *)
(** Reference translation records the actual ensure operation and derives
    its universe mask from the successfully validated source instance. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanNorm LeanQuotient LeanTranslate LeanTranslateRun
 LeanMutualTranslate LeanMutualTranslateRun LeanMutualResolve LeanMutualDone
 LeanMutualExecutionTrace LeanMutualTraceFlow LeanMutualRecursorEnsure
 LeanMutualFamilyMetadata LeanMutualFamilyDone LeanMutualSourceFamilies LeanMutualSourceConstructors
 LeanMutualSpecializations LeanMutualConstantDone LeanMutualRecursorMetadata LeanBackInj LeanMutualSourceQuotients LeanMutualQuotientDone.
Import ListNotations.

Lemma mutual_call_prefix_descendant ds groups parent child A operation :
 mutual_call_prefix ds groups parent A operation ->
 mutual_call_prefix ds groups child (cret parent) (mutual_step (symbol_table ds) groups parent) ->
 mutual_call_prefix ds groups child A operation.
Proof.
 intros reached inside. induction reached.
 - now apply DonePrefixDescend.
 - econstructor;eassumption.
 - eapply DonePrefixNext;eassumption.
 - eapply DonePrefixDescend. exact IHreached.
Qed.

Definition mutual_reference_request ds groups before env name us
 (operation : orec call cret (ires (term*istate))) (result : term*istate) :=
 exists symbol sorts,
 symbol_of (symbol_table ds) name = IOk symbol /\
 imap (level env) us = IOk sorts /\
 List.length sorts = List.length (symbol_univs symbol) /\
 N.shiftr (sort_mask sorts) (N.of_nat (List.length (symbol_univs symbol))) = 0%N /\
 mutual_call_prefix ds groups (CEnsure before name (sort_mask sorts)) _ operation /\
 graph (mutual_step (symbol_table ds) groups) (CEnsure before name (sort_mask sorts)) (IOk (snd result)).

Lemma ordinary_reference_request ds groups before env name us symbol :
 symbol_of (symbol_table ds) name = IOk symbol ->
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (step_translate (symbol_table ds) before env (XConst name us))
 (okQ (mutual_reference_request ds groups before env name us
    (step_translate (symbol_table ds) before env (XConst name us)))).
Proof.
 intros found. unfold mutual_reference_request,step_translate,reference.
 destruct (imap (level env) us) as [sorts|err|err] eqn:levels;
 cbn [mlift mbind orec_bind okQ];try exact I.
 rewrite found. cbn [mlift mbind orec_bind].
 destruct (Nat.ltb 12 (List.length (symbol_univs symbol))) eqn:large;[exact I|].
 destruct (negb (Nat.eqb (List.length sorts) (List.length (symbol_univs symbol)))) eqn:arity;[exact I|].
 apply negb_false_iff,Nat.eqb_eq in arity.
 destruct (instance_of sorts) as [instance|err|err] eqn:inst;
 cbn [mlift mbind orec_bind];try exact I.
 unfold ensure. cbn [owp]. split;[exact I|].
 intros [after|err|err] ensured;cbn [mbind orec_bind okQ];try exact I.
 exists symbol,sorts. split;[reflexivity|]. split;[reflexivity|]. split;[exact arity|].
 split;[rewrite <- arity;apply sort_mask_shiftr|]. split;[constructor|exact ensured].
Qed.

Lemma native_reference_request ds groups before env name us :
 @owp (fun _ => True) (graph (mutual_step (symbol_table ds) groups)) _
 (mutual_reference (symbol_table ds) groups before env name us)
 (okQ (mutual_reference_request ds groups before env name us
    (mutual_reference (symbol_table ds) groups before env name us))).
Proof.
 unfold mutual_reference.
 destruct (symbol_of (symbol_table ds) name) as [symbol|err|err] eqn:found;
 cbn [mlift mbind orec_bind okQ];try exact I.
 destruct symbol;cbn beta iota zeta;try (eapply ordinary_reference_request;exact found);
 match goal with |- context[mutual_group_for groups ?key] =>destruct (mutual_group_for groups key) end;
 try (eapply ordinary_reference_request;exact found).
 all: unfold mutual_reference_request;
   match goal with |- context[nth_i ?members 0] =>destruct (nth_i members 0) as [first|err|err] end;
   cbn [mlift mbind orec_bind okQ];try exact I.
 all: match goal with |- context[mutual_member_index ?key ?members] =>
   destruct (mutual_member_index key members) as [index|] end;
   cbn [mlift mbind orec_bind okQ];try exact I.
 all: destruct (imap (level env) us) as [sorts|err|err] eqn:levels;
   cbn [mlift mbind orec_bind okQ];try exact I.
 all: match goal with |- context[if ?test then _ else _] =>destruct test eqn:valid end;
   [exact I|].
 all: apply orb_false_iff in valid as [arity small];apply negb_false_iff,Nat.eqb_eq in arity.
 all: destruct (instance_of sorts) as [instance|err|err];
   cbn [mlift mbind orec_bind];try exact I.
 all: unfold ensure;cbn [owp];split;[exact I|];
   intros [after|err|err] ensured;cbn [mbind orec_bind okQ];try exact I.
 all: eexists _,sorts;split;[exact found|];split;[reflexivity|];split;[exact arity|];
   split;[rewrite <- arity;apply sort_mask_shiftr|];split;[constructor|exact ensured].
Qed.

Theorem mutual_translated_reference_request ds groups before env name us t after :
 graph (mutual_step (symbol_table ds) groups) (CTranslate before env (XConst name us)) (IOk (t,after)) ->
 mutual_reference_request ds groups before env name us
   (mutual_step (symbol_table ds) groups (CTranslate before env (XConst name us))) (t,after).
Proof.
 intros executed. eapply (mutual_graph_owp _ (CTranslate before env (XConst name us)) _ _ executed
   (okQ (mutual_reference_request ds groups before env name us
     (mutual_step (symbol_table ds) groups (CTranslate before env (XConst name us)))))).
 apply native_reference_request.
Qed.

Lemma family_symbol_source_name ds name source constructor :
 symbol_of (symbol_table ds) name = IOk (family_symbol source constructor) ->
 match constructor with
 | None => name = xi_name source
 | Some index => exists c, nth_error (xi_ctors source) index = Some c /\ name = xk_name c
 end.
Proof.
 intros found. unfold symbol_of in found.
 destruct (KernameMap.find (name_key name) (symbol_table ds)) as [symbol|] eqn:lookup;[|discriminate].
 injection found as ->. pose proof (symbol_table_find ds _ _ lookup) as owned.
 destruct constructor as [index|];cbn [family_symbol] in owned |- *.
 - destruct owned as [member [c [selected same]]]. exists c. split;[exact selected|now apply name_key_inj].
 - destruct owned as [member same]. now apply name_key_inj.
Qed.

Theorem source_translated_family_reference_completed
 source resolved groups family constructor before env name us t after final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 In (XDInd family) (List.rev (rs_decls resolved)) ->
 symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk (family_symbol family constructor) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CTranslate before env (XConst name us)) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CTranslate before env (XConst name us)) (IOk (t,after)) ->
 exists sorts instance record,
   imap (level env) us = IOk sorts /\
   t = family_reference_value (family_reference_target groups family (sort_mask sorts)) constructor instance /\
   N.shiftr (sort_mask sorts) (N.of_nat (List.length (xi_univs family))) = 0%N /\
   In record (st_decls final) /\
   family_record_metadata (sort_mask sorts) family
     (family_reference_target groups family (sort_mask sorts)) record.
Proof.
 intros checked resolution observed found completed reached translated.
 destruct (family_translated_reference_address _ _ _ _ _ _ _ _ _ _ found translated)
   as [sorts [instance [levels [arity [bounded value]]]]].
 destruct (mutual_translated_reference_request _ _ _ _ _ _ _ _ translated)
   as [symbol [requested [request_found [request_levels [request_arity [request_bounded [inside ensured]]]]]]].
 rewrite levels in request_levels. injection request_levels as <-.
 assert (ensure_reached : mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before name (sort_mask sorts)) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved))))).
 { eapply mutual_call_prefix_descendant;[exact reached|exact inside]. }
 assert (recorded : FamilyCache.done_recorded groups family (sort_mask sorts) final).
 { pose proof (family_symbol_source_name _ _ _ _ found) as named.
   destruct constructor as [index|].
   - destruct named as [c [selected ->]].
     eapply source_constructor_reachable_import_completed;
     [exact checked|exact resolution|exact observed|eapply nth_error_In;exact selected|
      exact completed|exact ensure_reached|exact ensured].
   - subst name. eapply source_family_reachable_import_completed;
     [exact checked|exact resolution|exact observed|exact completed|exact ensure_reached|exact ensured]. }
 destruct recorded as [record [present [metadata peers]]].
 exists sorts,instance,record. split;[exact levels|]. split;[exact value|].
 split;[exact bounded|]. now split.
Qed.

Definition mutual_source_specialization_record ds groups symbol mask final :=
 match symbol with
 | SymC c => ConstantCache.done_recorded (xc_name c) mask (List.length (xc_univs c))
     (ConstantCache.body_present (xc_body c)) final
 | SymI i | SymK i _ => FamilyCache.done_recorded groups i mask final
 | SymR _ r => exists record, In record (st_decls final) /\ mutual_recursor_record_metadata mask r record
 | SymQ q => QuotientCache.done_recorded ds groups q mask final
 end.

Theorem source_translated_reference_specialization_completed
 source resolved groups before env name us t after final :
 mutual_source_names_unique source = true ->
 mutual_resolve_lines rs_init [] (lf_lines source) = IOk (resolved,groups) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CImport st_init (List.rev (rs_decls resolved))) (IOk final) ->
 mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CTranslate before env (XConst name us)) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved)))) ->
 graph (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups)
   (CTranslate before env (XConst name us)) (IOk (t,after)) ->
 exists symbol sorts,
   symbol_of (symbol_table (List.rev (rs_decls resolved))) name = IOk symbol /\
   imap (level env) us = IOk sorts /\
   N.shiftr (sort_mask sorts) (N.of_nat (List.length (symbol_univs symbol))) = 0%N /\
   mutual_source_specialization_record (List.rev (rs_decls resolved)) groups symbol (sort_mask sorts) final.
Proof.
 intros checked resolution completed reached translated.
 destruct (mutual_translated_reference_request _ _ _ _ _ _ _ _ translated)
   as [symbol [sorts [found [levels [arity [bounded [inside ensured]]]]]]].
 assert (ensure_reached : mutual_call_prefix (List.rev (rs_decls resolved)) groups
   (CEnsure before name (sort_mask sorts)) _
   (mutual_step (symbol_table (List.rev (rs_decls resolved))) groups
     (CImport st_init (List.rev (rs_decls resolved))))).
 { eapply mutual_call_prefix_descendant;[exact reached|exact inside]. }
 exists symbol,sorts. split;[exact found|]. split;[exact levels|]. split;[exact bounded|].
 pose proof found as lookup. unfold symbol_of in lookup.
 destruct (KernameMap.find (name_key name) (symbol_table (List.rev (rs_decls resolved)))) as [actual|] eqn:table;[|discriminate].
 injection lookup as ->. pose proof (symbol_table_find _ _ _ table) as owned.
 destruct symbol as [c|i|i index|i r|q];cbn [mutual_source_specialization_record] in *.
 - destruct owned as [observed named]. apply name_key_inj in named. subst name.
   eapply source_constant_reachable_import_completed;eassumption.
 - destruct owned as [observed named]. apply name_key_inj in named. subst name.
   eapply source_family_reachable_import_completed;eassumption.
 - destruct owned as [observed [c [selected named]]]. apply name_key_inj in named. subst name.
   eapply source_constructor_reachable_import_completed;
   [exact checked|exact resolution|exact observed|eapply nth_error_In;exact selected|
    exact completed|exact ensure_reached|exact ensured].
 - destruct owned as [observed [member named]]. apply name_key_inj in named. subst name.
   eapply source_recursor_reachable_import_completed;
   [exact checked|exact resolution|now split|exact bounded|exact completed|exact ensure_reached|exact ensured].
 - destruct owned as [observed named]. apply name_key_inj in named. subst name.
   eapply source_quotient_reachable_import_completed;eassumption.
Qed.
