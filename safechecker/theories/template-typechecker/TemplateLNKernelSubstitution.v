(* Distributed under the terms of the MIT license. *)
(** Substitution and head reduction over the full kernel encoding.
    Terms and arguments retain their locally nameless variables. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import MRSquash PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Syntax Require Import PCUICClosed.
From MetaRocq.Common Require Import BasicAst config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICAstUtils.
From MetaRocq.PCUIC.Syntax Require Import PCUICCases.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Template Require AstUtils.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback
  TemplateBetaSpine TemplateConversionDeltaHeights TemplateConversionDeltaHeightSoundness
  TemplateConversionVerdicts TemplateConversionPartial TemplateConversionSplitNeutrals
  TemplateConversionLazyDeltaCorrectness
  TemplateConversionSimulations TemplateConversionSplitTypes
  TemplateConversionFoundations TemplateConversion TemplateConversionPartialProofs
  TemplateConversionEnvironmentModel TemplateConversionDeltaFreeCaseSoundness
  TemplateConversionDeltaFreeApplications TemplateConversionDeltaFreeSoundness
  TemplateConversionDeltaFreeSteps TemplateConversionDeltaFreeQuotSoundness
  TemplateConversionDeltaFreeConstantSoundness
  TemplateNestedPositivitySoundness.
From MetaRocq.UntypedSafeChecker Require Import
  OracleWhnfAtoms OracleWhnfStatement OracleWhnfApp UntypedConversion UntypedRelevance UntypedSpineNormal.
Import ListNotations.

Module TemplateLNKernelSubstitution.
Module K := TemplateLNKernelReadback.

(** The kernel encoding stores a free name as an offset from the cutoff.
    The index adjustment performed by parallel substitution therefore also
    adjusts the cutoff and preserves every free name. *)
Definition instantiate_at depth (values : list K.term) (body : K.term) : K.term :=
  K.encode (shared_subst (map K.syntax values) depth (K.syntax body)).

Definition instantiate := instantiate_at 0.

Local Lemma map_free_mkApps f depth head args :
  K.map_free f depth (Ast.mkApps head args) =
  Ast.mkApps (K.map_free f depth head) (map (K.map_free f depth) args).
Proof.
  destruct args as [|arg args]; [reflexivity|].
  destruct head; cbn [Ast.mkApps K.map_free K.map_free_step map]; try reflexivity.
  now rewrite map_app.
Qed.

Local Lemma map_free_lift f amount raw : forall depth,
  K.map_free f (amount + depth) (Ast.lift amount depth raw) =
  Ast.lift amount depth (K.map_free f depth raw).
Proof.
  revert raw. fix IH 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n];
    cbn [K.map_free K.map_free_step Ast.lift]; try reflexivity.
  - destruct (depth <=? i) eqn:shift; cbn [K.map_free K.map_free_step].
    + apply Nat.leb_le in shift.
      rewrite (proj2 (Nat.ltb_ge i depth) shift).
      rewrite (proj2 (Nat.ltb_ge (amount + i) (amount + depth)) ltac:(lia)).
      rewrite (proj2 (Nat.leb_le depth (depth + f (i - depth))) ltac:(lia)).
      f_equal. replace (amount + i - (amount + depth)) with (i - depth) by lia. lia.
    + apply Nat.leb_gt in shift.
      rewrite (proj2 (Nat.ltb_lt i depth) shift).
      rewrite (proj2 (Nat.ltb_lt i (amount + depth)) ltac:(lia)).
      now rewrite (proj2 (Nat.leb_gt depth i) shift).
  - f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite !IH.
  - replace (S (amount + depth)) with (amount + S depth) by lia. now rewrite !IH.
  - replace (S (amount + depth)) with (amount + S depth) by lia. now rewrite !IH.
  - replace (S (amount + depth)) with (amount + S depth) by lia. now rewrite !IH.
  - rewrite IH. f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - rewrite IH. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate. cbn.
      replace (length context + (amount + depth)) with (amount + (length context + depth)) by lia.
      rewrite IH. f_equal.
      * rewrite !map_map. induction params as [|arg params tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite !map_map. induction indices as [|arg indices tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
    + rewrite !map_map.
      induction branches as [|[context body] branches tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn.
      replace (length context + (amount + depth)) with (amount + (length context + depth)) by lia.
      now rewrite IH.
  - now rewrite IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (amount + depth)) with (amount + (size + depth)) by lia.
    now rewrite !IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (amount + depth)) with (amount + (size + depth)) by lia.
    now rewrite !IH.
  - rewrite !IH. f_equal. rewrite !map_map.
    induction values as [|arg values tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
Qed.

Local Lemma map_free_subst f values raw : forall depth,
  K.map_free f depth (Ast.subst values depth raw) =
  Ast.subst (map (K.map_free f 0) values) depth
    (K.map_free f (length values + depth) raw).
Proof.
  revert raw. fix IH 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n];
    cbn [K.map_free K.map_free_step Ast.subst]; try reflexivity.
  - destruct (i <? length values + depth) eqn:bound.
    + destruct (depth <=? i) eqn:at_cutoff.
      * apply Nat.ltb_lt in bound. apply Nat.leb_le in at_cutoff.
        rewrite nth_error_map.
        destruct (nth_error values (i - depth)) as [arg|] eqn:nth.
        -- pose proof (map_free_lift f depth arg 0) as lifted.
           now rewrite Nat.add_0_r in lifted.
        -- apply nth_error_None in nth. lia.
      * apply Nat.leb_gt in at_cutoff. cbn [K.map_free K.map_free_step].
        now rewrite (proj2 (Nat.ltb_lt _ _) at_cutoff).
    + apply Nat.ltb_ge in bound.
      rewrite (proj2 (Nat.leb_le depth i) ltac:(lia)).
      rewrite (proj2 (Nat.leb_le depth (length values + depth + f (i - (length values + depth))))
        ltac:(lia)).
      rewrite nth_error_map.
      rewrite (proj2 (nth_error_None values (i - depth)) ltac:(lia)).
      rewrite (proj2 (nth_error_None values
        (length values + depth + f (i - (length values + depth)) - depth)) ltac:(lia)).
      cbn [K.map_free K.map_free_step option_map]. rewrite length_map.
      rewrite (proj2 (Nat.ltb_ge (i - length values) depth) ltac:(lia)).
      f_equal. replace (i - length values - depth) with (i - (length values + depth)) by lia. lia.
  - f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite !IH.
  - replace (S (length values + depth)) with (length values + S depth) by lia. now rewrite !IH.
  - replace (S (length values + depth)) with (length values + S depth) by lia. now rewrite !IH.
  - replace (S (length values + depth)) with (length values + S depth) by lia. now rewrite !IH.
  - rewrite map_free_mkApps, IH. f_equal. rewrite !map_map.
    induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - rewrite IH. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate. cbn.
      replace (length context + (length values + depth)) with
        (length values + (length context + depth)) by lia.
      rewrite IH. f_equal.
      * rewrite !map_map. induction params as [|arg params tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite !map_map. induction indices as [|arg indices tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
    + rewrite !map_map.
      induction branches as [|[context body] branches tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn.
      replace (length context + (length values + depth)) with
        (length values + (length context + depth)) by lia.
      now rewrite IH.
  - now rewrite IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (length values + depth)) with (length values + (size + depth)) by lia.
    now rewrite !IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    replace (size + (length values + depth)) with (length values + (size + depth)) by lia.
    now rewrite !IH.
  - rewrite !IH. f_equal. rewrite !map_map.
    induction array as [|arg array tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
Qed.

Theorem instantiate_read_at size depth values body :
  instantiate_at depth (map (K.read size) values)
    (K.read_at size (length values + depth) body)
  = K.read_at size depth (Ast.subst values depth body).
Proof.
  unfold instantiate_at, K.read, K.read_at. cbn [K.syntax].
  rewrite map_map. f_equal. symmetry. apply map_free_subst.
Qed.

Lemma instantiate_read size values body :
  instantiate (map (K.read size) values) (K.read_at size (length values) body) =
  K.read size (Ast.subst0 values body).
Proof.
  unfold instantiate. rewrite <- (Nat.add_0_r (length values)) at 1.
  apply instantiate_read_at.
Qed.

Corollary close_instantiate_read size values body :
  K.close size (instantiate (map (K.read size) values)
    (K.read_at size (length values) body)) = Ast.subst0 values body.
Proof. rewrite instantiate_read. apply K.close_read. Qed.

(** Recursive signatures use the ambient depth. Bodies bind the entire
    block, and unfolding instantiates those binders simultaneously. *)
Definition read_block size (defs : TemplateBasicAst.mfixpoint Ast.term) :=
  map (TemplateBasicAst.map_def (fun t => K.syntax (K.read size t))
    (fun t => K.syntax (K.read_at size (length defs) t))) defs.

Definition unfold_recursive is_cofix
    (encoded : TemplateBasicAst.mfixpoint Ast.term) index : option (nat * K.term) :=
  option_map (fun '(rarg, body) => (rarg, K.encode body))
    (template_unfold is_cofix encoded index).

Local Lemma recursive_subst_read size is_cofix defs :
  template_recursive_subst is_cofix (read_block size defs) =
  map (K.map_free (K.name_index size) 0) (template_recursive_subst is_cofix defs).
Proof.
  unfold template_recursive_subst. assert (size_defs : length (read_block size defs) = length defs)
    by (unfold read_block; apply length_map).
  rewrite size_defs. generalize (length defs) at 1 2. intro count.
  induction count as [|count IH]; [reflexivity|].
  cbn [map]. rewrite <- IH. destruct is_cofix;
    cbn [K.map_free K.map_free_step]; now rewrite Nat.add_0_r.
Qed.

Local Lemma recursive_subst_length is_cofix defs :
  length (template_recursive_subst is_cofix defs) = length defs.
Proof. unfold template_recursive_subst. induction (length defs); cbn; congruence. Qed.

Lemma unfold_recursive_read size is_cofix defs index :
  unfold_recursive is_cofix (read_block size defs) index =
  option_map (fun '(rarg, body) => (rarg, K.read size body))
    (template_unfold is_cofix defs index).
Proof.
  unfold unfold_recursive, template_unfold.
  assert (nth : nth_error (read_block size defs) index =
    option_map (TemplateBasicAst.map_def (fun t => K.syntax (K.read size t))
      (fun t => K.syntax (K.read_at size (length defs) t))) (nth_error defs index)).
  { unfold read_block. apply nth_error_map. }
  rewrite nth.
  destruct (nth_error defs index) as [def|]; [|reflexivity].
  cbn [option_map TemplateBasicAst.map_def TemplateBasicAst.rarg TemplateBasicAst.dbody].
  rewrite recursive_subst_read.
  unfold K.read, K.read_at. cbn [K.syntax].
  pose proof (map_free_subst (K.name_index size)
    (template_recursive_subst is_cofix defs) (TemplateBasicAst.dbody def) 0) as subst_agrees.
  rewrite Nat.add_0_r, recursive_subst_length in subst_agrees.
  change (option_map (fun '(rarg, body) => (rarg, K.encode body))
    (Some (TemplateBasicAst.rarg def, Ast.subst0
      (map (K.map_free (K.name_index size) 0) (template_recursive_subst is_cofix defs))
      (K.map_free (K.name_index size) (length defs) (TemplateBasicAst.dbody def)))) =
    Some (TemplateBasicAst.rarg def, K.encode (K.map_free (K.name_index size) 0
      (Ast.subst0 (template_recursive_subst is_cofix defs) (TemplateBasicAst.dbody def))))).
  now rewrite subst_agrees.
Qed.

(** Field declarations are visited from oldest to newest. Encoding a
    field's body treats earlier fields as binders, so instantiation can
    materialize local definitions using the values already collected. *)
Local Fixpoint read_fields size depth (fields : Ast.Env.context) : Ast.Env.context :=
  match fields with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl (fun t => K.syntax (K.read_at size depth t)) declaration ::
      read_fields size (S depth) tail
  end.

Local Lemma context_values_outer_read size fields values args :
  template_context_values_outer (read_fields size (length values) fields)
    (map (K.map_free (K.name_index size) 0) values)
    (map (K.map_free (K.name_index size) 0) args) =
  option_map (fun '(values, args) =>
    (map (K.map_free (K.name_index size) 0) values,
     map (K.map_free (K.name_index size) 0) args))
    (template_context_values_outer fields values args).
Proof.
  revert values args. induction fields as [|[name value ty] fields IH]; intros values args;
    cbn [read_fields template_context_values_outer TemplateBasicAst.map_decl
      TemplateBasicAst.decl_body option_map K.syntax]; [reflexivity|].
  destruct value as [value|]; cbn [option_map].
  - pose proof (map_free_subst (K.name_index size) values value 0) as subst_agrees.
    rewrite Nat.add_0_r in subst_agrees.
    change (template_context_values_outer (read_fields size (S (length values)) fields)
      (Ast.subst0 (map (K.map_free (K.name_index size) 0) values)
        (K.map_free (K.name_index size) (length values) value) ::
          map (K.map_free (K.name_index size) 0) values)
      (map (K.map_free (K.name_index size) 0) args) =
      option_map (fun '(computed, rest) =>
        (map (K.map_free (K.name_index size) 0) computed,
         map (K.map_free (K.name_index size) 0) rest))
        (template_context_values_outer fields
          (TemplateSyntaxSharing.shared_subst0 values value :: values) args)).
    rewrite <- subst_agrees.
    exact (IH (TemplateSyntaxSharing.shared_subst0 values value :: values) args).
  - destruct args as [|arg args]; [reflexivity|].
    exact (IH (arg :: values) args).
Qed.

(** Constructor fields are already instantiated at the original parameters.
    This eliminates the branch binders using their locally nameless values. *)
Definition instantiate_branch size (fields : Ast.Env.context)
    (args : list K.term) (body : K.term) : option K.term :=
  match template_context_values_outer (read_fields size 0 (rev fields)) [] (map K.syntax args) with
  | Some (values, []) => Some (instantiate (map K.encode values) body)
  | _ => None
  end.

Local Lemma context_values_length fields args values :
  template_context_values fields args = Some values ->
  length values = length fields.
Proof.
  assert (outer_length : forall ctx initial arguments output rest,
    template_context_values_outer ctx initial arguments = Some (output, rest) ->
    length output = length ctx + length initial).
  { induction ctx as [|[na body ty] tail IH]; intros initial arguments output rest computed;
      cbn [template_context_values_outer TemplateBasicAst.decl_body] in computed.
    - now inversion computed.
    - destruct body as [body|].
      + specialize (IH _ _ _ _ computed). cbn in *. lia.
      + destruct arguments; [discriminate|].
        specialize (IH _ _ _ _ computed). cbn in *. lia. }
  unfold template_context_values.
  destruct (template_context_values_outer (rev fields) [] args) as [[computed [|arg rest]]|]
    eqn:selected; try discriminate.
  intros answer. injection answer as <-.
  apply outer_length in selected. now rewrite length_rev, Nat.add_0_r in selected.
Qed.

Lemma instantiate_branch_read size fields args body :
  instantiate_branch size fields (map (K.read size) args)
    (K.read_at size (length fields) body) =
  option_map (fun values => K.read size (Ast.subst0 values body))
    (template_context_values fields args).
Proof.
  unfold instantiate_branch, template_context_values. rewrite map_map.
  change (match template_context_values_outer
    (read_fields size (length (@nil Ast.term)) (rev fields))
    (map (K.map_free (K.name_index size) 0) []) (map (K.map_free (K.name_index size) 0) args) with
    | Some (values, []) => Some (instantiate (map K.encode values) (K.read_at size (length fields) body))
    | _ => None end =
    option_map (fun values => K.read size (Ast.subst0 values body))
      (match template_context_values_outer (rev fields) [] args with
       | Some (values, []) => Some values | _ => None end)).
  rewrite context_values_outer_read.
  destruct (template_context_values_outer (rev fields) [] args) as [[values [|arg rest]]|]
    eqn:computed; try reflexivity.
  assert (size_values : length values = length fields).
  { apply (context_values_length fields args values).
    unfold template_context_values. now rewrite computed. }
  cbn [option_map]. rewrite <- size_values, map_map.
  apply (f_equal Some (instantiate_read size values body)).
Qed.

(** Constructor field annotations may mention parameters. Encode the
    metadata beneath those binders before inserting encoded parameter values. *)
Local Fixpoint read_telescope size outer (fields : Ast.Env.context) : Ast.Env.context :=
  match fields with
  | [] => []
  | declaration :: tail =>
      TemplateBasicAst.map_decl
        (fun raw => K.syntax (K.read_at size (length tail + outer) raw)) declaration ::
      read_telescope size outer tail
  end.

Local Lemma read_fields_append size depth left right :
  read_fields size depth (left ++ right) =
  read_fields size depth left ++ read_fields size (length left + depth) right.
Proof.
  revert depth. induction left as [|head tail IH]; intros depth; [reflexivity|].
  cbn [length read_fields app]. rewrite IH.
  now replace (length tail + S depth) with (S (length tail) + depth) by lia.
Qed.

Local Lemma read_telescope_reverse size depth fields :
  rev (read_telescope size depth fields) = read_fields size depth (rev fields).
Proof.
  induction fields as [|head tail IH]; [reflexivity|].
  cbn [read_telescope rev]. rewrite read_fields_append, IH, length_rev. reflexivity.
Qed.

Local Lemma read_telescope_length size depth fields :
  length (read_telescope size depth fields) = length fields.
Proof. induction fields; cbn [read_telescope length]; congruence. Qed.

Local Lemma read_telescope_subst size values fields :
  template_subst_context (map (K.map_free (K.name_index size) 0) values) 0
    (read_telescope size (length values) fields) =
  read_telescope size 0 (template_subst_context values 0 fields).
Proof.
  induction fields as [|[na body ty] fields IH]; [reflexivity|].
  cbn [template_subst_context read_telescope]. rewrite IH.
  rewrite read_telescope_length.
  assert (length_fields : length (template_subst_context values 0 fields) = length fields).
  { clear IH. induction fields; cbn [template_subst_context length]; congruence. }
  rewrite length_fields. f_equal.
  assert (rename : forall raw,
    shared_subst (map (K.map_free (K.name_index size) 0) values) (length fields + 0)
      (K.syntax (K.read_at size (length fields + length values) raw)) =
    K.syntax (K.read_at size (length fields + 0)
      (shared_subst values (length fields + 0) raw))).
  { intro raw.
    pose proof (map_free_subst (K.name_index size) values raw (length fields + 0)) as same.
    rewrite Nat.add_0_r in same |- *.
    replace (length values + length fields) with (length fields + length values) in same by lia.
    exact (eq_sym same). }
  set (encoded_subst := shared_subst (map (K.map_free (K.name_index size) 0) values)
    (length fields + 0)).
  set (encode_source := fun raw => K.syntax (K.read_at size (length fields + length values) raw)).
  set (encode_target := fun raw => K.syntax (K.read_at size (length fields + 0) raw)).
  set (raw_subst := shared_subst values (length fields + 0)).
  change (TemplateBasicAst.mkdecl na (option_map encoded_subst (option_map encode_source body))
    (encoded_subst (encode_source ty)) =
    TemplateBasicAst.mkdecl na (option_map encode_target (option_map raw_subst body))
      (encode_target (raw_subst ty))).
  unfold encoded_subst, encode_source, encode_target, raw_subst.
  destruct body; cbn [option_map]; now rewrite !rename.
Qed.

Local Lemma context_names_length names fields renamed :
  template_context_names names fields = Some renamed ->
  length renamed = length names /\ length renamed = length fields.
Proof.
  revert names renamed.
  induction fields as [|head tail IH]; intros [|name names] renamed computed;
    cbn [template_context_names] in computed; try discriminate.
  - now injection computed as <-.
  - destruct (template_context_names names tail) as [rest|] eqn:selected; [|discriminate].
    cbn [option_map] in computed. injection computed as <-. destruct (IH _ _ selected) as [named original].
    cbn [length]. split; f_equal; assumption.
Qed.

Local Lemma read_telescope_names size depth names fields :
  template_context_names names (read_telescope size depth fields) =
  option_map (read_telescope size depth) (template_context_names names fields).
Proof.
  revert names. induction fields as [|[na body ty] fields IH]; intros [|name names];
    cbn [read_telescope template_context_names option_map]; try reflexivity.
  rewrite IH. destruct (template_context_names names fields) as [renamed|] eqn:computed;
    [|reflexivity].
  pose proof (proj2 (context_names_length _ _ _ computed)) as same.
  cbn [option_map read_telescope TemplateBasicAst.map_decl TemplateBasicAst.decl_body
    TemplateBasicAst.decl_type]. now rewrite same.
Qed.

Local Lemma context_values_telescope size fields args :
  template_context_values (read_telescope size 0 fields)
    (map (K.map_free (K.name_index size) 0) args) =
  option_map (map (K.map_free (K.name_index size) 0)) (template_context_values fields args).
Proof.
  unfold template_context_values. rewrite read_telescope_reverse.
  pose proof (context_values_outer_read size (rev fields) [] args) as same.
  cbn [length map] in same. rewrite same.
  now destruct (template_context_values_outer (rev fields) [] args) as [[values [|head tail]]|].
Qed.

Definition case_fields size ind inst md cd params names : option Ast.Env.context :=
  match template_context_values
      (read_telescope size 0 (TemplateBasicAst.map_context (subst_instance inst) md.(Ast.Env.ind_params)))
      params with
  | None => None
  | Some values =>
      let fields := TemplateBasicAst.map_context (subst_instance inst) cd.(Ast.Env.cstr_args) in
      let fields := template_subst_context (template_inductive_subst ind inst md)
        (length md.(Ast.Env.ind_params)) fields in
      template_context_names names
        (template_subst_context values 0 (read_telescope size (length values) fields))
  end.

Lemma case_fields_read size ind inst md cd params names :
  case_fields size ind inst md cd (map (fun raw => K.syntax (K.read size raw)) params) names =
  option_map (read_telescope size 0) (template_fields_context ind inst md cd params names).
Proof.
  unfold case_fields, template_fields_context, template_parameter_values.
  change (map (fun raw => K.syntax (K.read size raw)) params) with
    (map (K.map_free (K.name_index size) 0) params).
  rewrite context_values_telescope.
  destruct (template_context_values
    (TemplateBasicAst.map_context (subst_instance inst) (Ast.Env.ind_params md)) params)
    as [values|]; [|reflexivity].
  cbn [option_map]. rewrite length_map, read_telescope_subst, read_telescope_names.
  reflexivity.
Qed.

Definition case_branch size ind inst md cd params args (branch : Ast.branch Ast.term) :=
  match case_fields size ind inst md cd params branch.(Ast.bcontext) with
  | Some fields =>
      option_map (fun values => instantiate (map K.encode values) (K.encode branch.(Ast.bbody)))
        (template_context_values fields args)
  | None => None
  end.

Lemma case_branch_read size ind inst md cd params args (branch : Ast.branch Ast.term) :
  case_branch size ind inst md cd
    (map (K.map_free (K.name_index size) 0) params)
    (map (K.map_free (K.name_index size) 0) args)
    (Ast.map_branch (K.map_free (K.name_index size) (length branch.(Ast.bcontext))) branch) =
  match template_fields_context ind inst md cd params branch.(Ast.bcontext) with
  | Some fields => option_map (fun values => K.read size (Ast.subst0 values branch.(Ast.bbody)))
      (template_context_values fields args)
  | None => None
  end.
Proof.
  unfold case_branch. destruct branch as [names body]. cbn [Ast.map_branch Ast.bcontext Ast.bbody].
  erewrite case_fields_read.
  destruct (template_fields_context ind inst md cd params names) as [fields|]
    eqn:prepared; [|reflexivity].
  cbn [option_map]. rewrite context_values_telescope.
  destruct (template_context_values fields args) as [values|] eqn:computed; [|reflexivity].
  cbn [option_map]. rewrite map_map.
  pose proof (context_values_length _ _ _ computed) as count.
  assert (names_count : length fields = length names).
  { unfold template_fields_context in prepared.
    destruct (template_parameter_values md inst params); [|discriminate].
    exact (proj1 (context_names_length _ _ _ prepared)). }
  rewrite <- names_count, <- count.
  exact (f_equal Some (instantiate_read size values body)).
Qed.

(** Only a relevant case on an exposed constructor is considered here.
    The original constructor and branch metadata select the field telescope. *)
Local Definition with_constructor_branch {A} declarations universes ci inst
    (receiver : Ast.term) (branches : list (Ast.branch Ast.term))
    (reduce : Ast.Env.mutual_inductive_body -> Ast.Env.constructor_body ->
      list Ast.term -> Ast.branch Ast.term -> option A) : option A :=
  match template_inductive declarations ci.(ci_ind), AstUtils.decompose_app receiver with
  | Some (md, idecl), (Ast.tConstruct ind index actual, args) =>
      match idecl.(Ast.Env.ind_relevance) with
      | Irrelevant => None
      | Relevant =>
          if ReflectEq.eqb ind ci.(ci_ind) then
            match template_masked_compare universes ind actual inst with
            | Some true =>
                match nth_error idecl.(Ast.Env.ind_ctors) index, nth_error branches index with
                | Some ctor, Some branch => reduce md ctor (skipn ci.(ci_npar) args) branch
                | _, _ => None
                end
            | _ => None
            end
          else None
      end
  | _, _ => None
  end.

Definition contract_case declarations universes size relevance (subject : K.term) :=
  match relevance with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tCase ci predicate receiver branches =>
          with_constructor_branch declarations universes ci predicate.(Ast.puinst) receiver branches
            (fun md ctor args branch => case_branch size ci.(ci_ind) predicate.(Ast.puinst)
              md ctor predicate.(Ast.pparams) args branch)
      | _ => None
      end
  end.

Local Definition raw_case_contract declarations universes (subject : Ast.term) :=
  match subject with
  | Ast.tCase ci predicate receiver branches =>
      with_constructor_branch declarations universes ci predicate.(Ast.puinst) receiver branches
        (fun md ctor args branch =>
          match template_fields_context ci.(ci_ind) predicate.(Ast.puinst)
            md ctor predicate.(Ast.pparams) branch.(Ast.bcontext) with
          | Some fields => option_map (fun values => Ast.subst0 values branch.(Ast.bbody))
              (template_context_values fields args)
          | None => None
          end)
  | _ => None
  end.

Local Lemma map_free_decompose f depth receiver :
  AstUtils.decompose_app (K.map_free f depth receiver) =
  let '(head, args) := AstUtils.decompose_app receiver in
  (K.map_free f depth head, map (K.map_free f depth) args).
Proof. now destruct receiver. Qed.

Lemma contract_case_read declarations universes size r subject :
  contract_case declarations universes size r (K.read size subject) =
  match r with
  | Relevant => option_map (K.read size) (raw_case_contract declarations universes subject)
  | Irrelevant => None
  end.
Proof.
  destruct r; [|reflexivity].
  destruct subject as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try reflexivity.
  cbn [contract_case raw_case_contract K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step].
  unfold Ast.map_predicate_k. cbn [Ast.puinst Ast.pparams id].
  unfold with_constructor_branch.
  change (id (Ast.puinst predicate)) with (Ast.puinst predicate).
  rewrite map_free_decompose.
  destruct (template_inductive declarations (ci_ind ci)) as [[md idecl]|]; [|reflexivity].
  destruct (AstUtils.decompose_app receiver) as [head arguments].
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn u|ind u|ind n u|info p c brs|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try reflexivity.
  cbn [K.map_free K.map_free_step].
  destruct (Ast.Env.ind_relevance idecl); [|reflexivity].
  destruct (ReflectEq.eqb ind (ci_ind ci)); [|reflexivity].
  destruct (template_masked_compare universes ind u (Ast.puinst predicate))
    as [[|]|]; try reflexivity.
  rewrite nth_error_map.
  destruct (nth_error (Ast.Env.ind_ctors idecl) n) as [ctor|];
    destruct (nth_error branches n) as [branch|]; try reflexivity.
  cbn [option_map]. rewrite skipn_map, Nat.add_0_r.
  rewrite case_branch_read.
  destruct (template_fields_context (ci_ind ci) (Ast.puinst predicate) md ctor
    (Ast.pparams predicate) (Ast.bcontext branch)) as [fields|]; [|reflexivity].
  now destruct (template_context_values fields (skipn (ci_npar ci) arguments)).
Qed.

(** Quotient eliminators inspect the registered declarations and the marked
    argument's relevance before looking for a constructor. *)
Local Definition quotient_eliminator declarations universes name instance :=
  if template_quot_registered universes name then
    match template_lookup declarations name with
    | Some (Ast.Env.ConstantDecl cb) =>
        match Ast.Env.cst_quot cb with
        | Some MetaRocq.Common.Environment.QuotLift =>
            match TemplatePartial.template_quot_relevance cb instance 5 with
            | Some Relevant => Some 5
            | _ => None
            end
        | Some MetaRocq.Common.Environment.QuotInd =>
            match TemplatePartial.template_quot_relevance cb instance 4 with
            | Some Relevant => Some 4
            | _ => None
            end
        | _ => None
        end
    | _ => None
    end
  else None.

Local Definition quotient_contraction declarations matched args :=
  match nth_error args matched with
  | Some receiver =>
      match TemplatePartial.p_quot_mk_spine declarations receiver, nth_error args 3 with
      | Some payload, Some handler =>
          Some (Ast.mkApps handler (payload :: skipn (S matched) args))
      | _, _ => None
      end
  | None => None
  end.

Local Definition raw_quot_contract declarations universes (raw : Ast.term) :=
  match raw with
  | Ast.tApp (Ast.tConst name instance) args =>
      match quotient_eliminator declarations universes name instance with
      | Some matched => quotient_contraction declarations matched args
      | None => None
      end
  | _ => None
  end.

Definition contract_quot declarations universes r (subject : K.term) :=
  match r with
  | Irrelevant => None
  | Relevant => option_map K.encode (raw_quot_contract declarations universes (K.syntax subject))
  end.

Local Lemma quotient_payload_map_free declarations f raw :
  TemplatePartial.p_quot_mk_spine declarations (K.map_free f 0 raw) =
  option_map (K.map_free f 0) (TemplatePartial.p_quot_mk_spine declarations raw).
Proof.
  unfold TemplatePartial.p_quot_mk_spine.
  rewrite map_free_decompose.
  destruct (AstUtils.decompose_app raw) as [head args].
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn inst|ind inst|ind n inst|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try reflexivity.
  destruct args as [|ty [|rel [|payload [|extra args]]]]; try reflexivity.
  cbn [K.map_free K.map_free_step map].
  destruct (template_lookup declarations kn) as [[cb|md]|]; try reflexivity.
  destruct (Ast.Env.cst_quot cb) as [kind|]; try reflexivity.
  now destruct kind.
Qed.

Lemma contract_quot_read declarations universes size r raw :
  contract_quot declarations universes r (K.read size raw) =
  match r with
  | Relevant => option_map (K.read size) (raw_quot_contract declarations universes raw)
  | Irrelevant => None
  end.
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try reflexivity.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|nested xs
    |kn inst|ind inst|ind n inst|ci predicate receiver branches|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try reflexivity.
  cbn [contract_quot raw_quot_contract K.read K.read_at K.syntax K.map_free_shared syntax_equal
    K.map_free K.map_free_step].
  destruct (quotient_eliminator declarations universes kn inst) as [matched|]; [|reflexivity].
  unfold quotient_contraction. rewrite !nth_error_map.
  destruct (nth_error args matched) as [receiver|]; [|reflexivity].
  cbn [option_map]. rewrite quotient_payload_map_free.
  destruct (TemplatePartial.p_quot_mk_spine declarations receiver) as [payload|]; [|reflexivity].
  destruct (nth_error args 3) as [handler|]; [|reflexivity].
  cbn [option_map]. rewrite skipn_map. unfold K.read, K.read_at, K.map_free_shared, syntax_equal.
  rewrite map_free_mkApps. reflexivity.
Qed.

Local Lemma map_free_beta_spine f args : forall newest older body,
  K.map_free f 0 (TemplateBetaSpine.beta_spine newest older body args) =
  TemplateBetaSpine.beta_spine (K.map_free f 0 newest) (map (K.map_free f 0) older)
    (K.map_free f (S (length older)) body) (map (K.map_free f 0) args).
Proof.
  assert (subst_agrees : forall newest older body,
    K.map_free f 0 (shared_subst0 (newest :: older) body) =
    shared_subst0 (K.map_free f 0 newest :: map (K.map_free f 0) older)
      (K.map_free f (S (length older)) body)).
  { intros newest older body.
    pose proof (map_free_subst f (newest :: older) body 0) as same.
    rewrite Nat.add_0_r in same. exact same. }
  induction args as [|a args IH]; intros newest older body.
  - apply subst_agrees.
  - assert (ordinary : forall raw,
      K.map_free f 0
        (match shared_subst0 (newest :: older) raw with
         | Ast.tLambda _ _ inner => TemplateBetaSpine.beta_spine a [] inner args
         | reduct => Ast.mkApps reduct (a :: args)
         end) =
      match shared_subst0 (K.map_free f 0 newest :: map (K.map_free f 0) older)
        (K.map_free f (S (length older)) raw) with
      | Ast.tLambda _ _ inner =>
          TemplateBetaSpine.beta_spine (K.map_free f 0 a) [] inner (map (K.map_free f 0) args)
      | reduct => Ast.mkApps reduct (map (K.map_free f 0) (a :: args))
      end).
    { intros raw. rewrite <- subst_agrees.
      destruct (shared_subst0 (newest :: older) raw);
        try solve [rewrite map_free_mkApps; reflexivity].
      apply (IH a []). }
    destruct body; try apply ordinary.
    cbn [TemplateBetaSpine.beta_spine K.map_free K.map_free_step map].
    rewrite IH.
    pose proof (map_free_subst f [] newest 0) as normalized.
    cbn [map length] in *.
    change (K.map_free f 0 (shared_subst0 [] newest) =
      shared_subst0 [] (K.map_free f 0 newest)) in normalized.
    now rewrite normalized.
Qed.

Local Definition projection_cofix projection receiver : option Ast.term :=
  match AstUtils.decompose_app receiver with
  | (Ast.tCoFix defs index, args) =>
      option_map (fun '(_, body) => Ast.tProj projection (Ast.mkApps (K.syntax body) args))
        (unfold_recursive true defs index)
  | _ => None
  end.

Local Definition raw_projection_cofix projection receiver : option Ast.term :=
  match AstUtils.decompose_app receiver with
  | (Ast.tCoFix defs index, args) =>
      option_map (fun '(_, body) => Ast.tProj projection (Ast.mkApps body args))
        (template_unfold true defs index)
  | _ => None
  end.

Local Lemma projection_cofix_read size projection receiver :
  projection_cofix projection (K.map_free (K.name_index size) 0 receiver) =
  option_map (K.map_free (K.name_index size) 0) (raw_projection_cofix projection receiver).
Proof.
  unfold projection_cofix, raw_projection_cofix. rewrite map_free_decompose.
  destruct (AstUtils.decompose_app receiver) as [head args].
  destruct head; try reflexivity.
  cbn [K.map_free K.map_free_step]. rewrite Nat.add_0_r.
  change (option_map (fun '(_, body) => Ast.tProj projection
    (Ast.mkApps (K.syntax body) (map (K.map_free (K.name_index size) 0) args)))
    (unfold_recursive true (read_block size mfix) idx) =
    option_map (K.map_free (K.name_index size) 0)
      (option_map (fun '(_, body) => Ast.tProj projection (Ast.mkApps body args))
        (template_unfold true mfix idx))).
  rewrite unfold_recursive_read.
  destruct (template_unfold true mfix idx) as [[rarg body]|]; [|reflexivity].
  cbn [option_map K.read K.read_at K.syntax K.map_free_shared syntax_equal].
  change (Some (Ast.tProj projection (Ast.mkApps (K.map_free (K.name_index size) 0 body)
    (map (K.map_free (K.name_index size) 0) args))) =
    Some (Ast.tProj projection (K.map_free (K.name_index size) 0 (Ast.mkApps body args)))).
  now rewrite map_free_mkApps.
Qed.

Local Definition projection_step projection receiver :=
  match TemplateDeltaHeights.projection_field projection receiver with
  | Some field => Some field
  | None => projection_cofix projection receiver
  end.

Local Definition raw_projection_step projection receiver :=
  match TemplateDeltaHeights.projection_field projection receiver with
  | Some field => Some field
  | None => raw_projection_cofix projection receiver
  end.

(** One head contraction. The caller
    supplies the relevance of the carrier before the term is inspected. *)
Definition contract_head (r : relevance) (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tApp (Ast.tLambda _ _ body) (arg :: rest) =>
          Some (K.encode (TemplateBetaSpine.beta_spine arg [] body rest))
      | Ast.tLetIn _ value _ body =>
          Some (instantiate [K.encode value] (K.encode body))
      | Ast.tCast body _ _ => Some (K.encode body)
      | Ast.tProj projection receiver =>
          option_map K.encode (projection_step projection receiver)
      | Ast.tNat ind value => Some (K.encode (Ast.native_nat_constructor ind value))
      | _ => None
      end
  end.

Local Definition constructor_head (raw : Ast.term) : bool :=
  match fst (AstUtils.decompose_app raw) with Ast.tConstruct _ _ _ => true | _ => false end.

Local Definition fix_contraction defs index args :=
  match template_fix_relevance defs index, nth_error defs index with
  | Some Relevant, Some selected =>
      match nth_error args selected.(TemplateBasicAst.rarg) with
      | Some argument =>
          if constructor_head argument then
            option_map (fun '(_, body) => Ast.mkApps (K.syntax body) args)
              (unfold_recursive false defs index)
          else None
      | None => None
      end
  | _, _ => None
  end.

(** A constructor argument enables an encoded fixpoint contraction. The
    selected binder must be relevant before the argument is examined. *)
Definition contract_fix r (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tApp (Ast.tFix defs index) args => option_map K.encode (fix_contraction defs index args)
      | _ => None
      end
  end.

Local Lemma telescope_binder_map_free f raw : forall n depth,
  template_telescope_binder n (K.map_free f depth raw) = template_telescope_binder n raw.
Proof.
  induction raw; intros binder_index depth; try reflexivity.
  - destruct binder_index; cbn [template_telescope_binder K.map_free K.map_free_step]; try reflexivity.
    apply IHraw2.
  - cbn [template_telescope_binder K.map_free K.map_free_step]. apply IHraw3.
Qed.

Local Lemma fix_relevance_read size defs index :
  template_fix_relevance (read_block size defs) index = template_fix_relevance defs index.
Proof.
  unfold template_fix_relevance, read_block.
  rewrite nth_error_map. destruct (nth_error defs index) as [[na ty body arg]|]; try reflexivity.
  change (option_map binder_relevance
    (template_telescope_binder arg (K.map_free (K.name_index size) 0 ty)) =
    option_map binder_relevance (template_telescope_binder arg ty)).
  now rewrite telescope_binder_map_free.
Qed.

Local Lemma constructor_head_map_free f depth raw :
  constructor_head (K.map_free f depth raw) = constructor_head raw.
Proof.
  unfold constructor_head. rewrite map_free_decompose.
  destruct (AstUtils.decompose_app raw) as [head args]. destruct head; reflexivity.
Qed.

Local Lemma fix_contraction_read size defs index args :
  fix_contraction (read_block size defs) index (map (K.map_free (K.name_index size) 0) args) =
  option_map (K.map_free (K.name_index size) 0) (fix_contraction defs index args).
Proof.
  unfold fix_contraction. rewrite fix_relevance_read.
  unfold read_block at 1. rewrite nth_error_map.
  destruct (template_fix_relevance defs index) as [[|]|], (nth_error defs index) as [[na ty body arg]|];
    try reflexivity.
  cbn [option_map TemplateBasicAst.map_def TemplateBasicAst.rarg]. rewrite nth_error_map.
  destruct (nth_error args arg) as [argument|]; [|reflexivity].
  cbn [option_map]. rewrite constructor_head_map_free.
  destruct (constructor_head argument); [|reflexivity].
  rewrite unfold_recursive_read.
  unfold unfold_recursive.
  destruct (template_unfold false defs index) as [[rarg reduced]|]; [|reflexivity].
  cbn [option_map K.syntax]. now rewrite map_free_mkApps.
Qed.

Theorem contract_fix_read size r raw :
  contract_fix r (K.read size raw) =
  option_map (K.read size) (option_map K.syntax (contract_fix r (K.encode raw))).
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n];
    try reflexivity.
  destruct head as [i|name|key xs|s|t kind A|na A B|na A b|na v A b|fn xs
    |kn u|ind u|ind n u|ci p c branches|p c|defs index|defs index|w|x|str|u values default A|ind n];
    try reflexivity.
  assert (encoded_block :
    K.map_free (K.name_index size) 0 (Ast.tFix defs index) =
    Ast.tFix (read_block size defs) index).
  { cbn [K.map_free K.map_free_step]. now rewrite Nat.add_0_r. }
  change (contract_fix Relevant
    (K.encode (Ast.tApp (K.map_free (K.name_index size) 0 (Ast.tFix defs index))
      (map (K.map_free (K.name_index size) 0) args))) =
    option_map (K.read size) (option_map K.syntax (contract_fix Relevant
      (K.encode (Ast.tApp (Ast.tFix defs index) args))))).
  rewrite encoded_block. cbn [contract_fix K.syntax].
  rewrite fix_contraction_read. destruct (fix_contraction defs index args); reflexivity.
Qed.

Local Lemma projection_field_map_free f depth projection receiver :
  TemplateDeltaHeights.projection_field projection (K.map_free f depth receiver) =
  option_map (K.map_free f depth) (TemplateDeltaHeights.projection_field projection receiver).
Proof.
  destruct receiver; try reflexivity.
  - destruct receiver; try reflexivity.
    destruct idx; [|reflexivity].
    unfold TemplateDeltaHeights.projection_field, AstUtils.decompose_app.
    cbn [K.map_free K.map_free_step].
    destruct (ReflectEq.eqb ind (proj_ind projection)); [apply nth_error_map|reflexivity].
  - destruct idx; [|reflexivity].
    unfold TemplateDeltaHeights.projection_field, AstUtils.decompose_app.
    cbn [K.map_free K.map_free_step].
    destruct (ReflectEq.eqb ind (proj_ind projection)); [|reflexivity].
    now destruct (proj_npars projection + proj_arg projection).
Qed.

Local Definition raw_head_contract raw :=
  match raw with
  | Ast.tApp (Ast.tLambda _ _ body) (arg :: rest) =>
      Some (TemplateBetaSpine.beta_spine arg [] body rest)
  | Ast.tLetIn _ value _ body => Some (Ast.subst0 [value] body)
  | Ast.tCast body _ _ => Some body
  | Ast.tProj projection receiver => raw_projection_step projection receiver
  | Ast.tNat ind value => Some (Ast.native_nat_constructor ind value)
  | _ => None
  end.

Lemma contract_head_read size r raw :
  contract_head r (K.read size raw) =
  match r with
  | Relevant => option_map (K.read size) (raw_head_contract raw)
  | Irrelevant => None
  end.
Proof.
  destruct r; [|reflexivity].
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try reflexivity.
  - change (Some (instantiate (map (K.read size) [v]) (K.read_at size 1 b)) =
      Some (K.read size (Ast.subst0 [v] b))).
    now rewrite instantiate_read.
  - destruct head; try reflexivity. destruct args as [|arg rest]; [reflexivity|].
    change (Some (K.encode (TemplateBetaSpine.beta_spine (K.map_free (K.name_index size) 0 arg) []
      (K.map_free (K.name_index size) 1 head2) (map (K.map_free (K.name_index size) 0) rest))) =
      Some (K.encode (K.map_free (K.name_index size) 0 (TemplateBetaSpine.beta_spine arg [] head2 rest)))).
    now rewrite (map_free_beta_spine (K.name_index size) rest arg [] head2).
  - change (option_map K.encode
        (projection_step p (K.map_free (K.name_index size) 0 c)) =
      option_map (K.read size) (raw_projection_step p c)).
    unfold projection_step, raw_projection_step. rewrite projection_field_map_free.
    destruct (TemplateDeltaHeights.projection_field p c); [reflexivity|].
    rewrite projection_cofix_read. now destruct (raw_projection_cofix p c).
  - change (Some (K.encode (Ast.native_nat_constructor ind n)) =
      Some (K.read size (Ast.native_nat_constructor ind n))).
    unfold Ast.native_nat_constructor. destruct (NatLit.pred_view n); reflexivity.
Qed.

(** A local definition is already stored in the names of its tail.
    Its body can therefore be returned directly. *)
Definition contract_local (locals : K.context) (r : relevance) (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tRel name =>
          match K.lookup locals name with
          | Some declaration =>
              match (TemplateBasicAst.decl_name declaration).(binder_relevance) with
              | Relevant => TemplateBasicAst.decl_body declaration
              | Irrelevant => None
              end
          | None => None
          end
      | _ => None
      end
  end.

Lemma contract_local_read (raw : Ast.Env.context) index declaration body :
  nth_error raw index = Some declaration ->
  TemplateBasicAst.decl_body declaration = Some body ->
  (TemplateBasicAst.decl_name declaration).(binder_relevance) = Relevant ->
  Ast.closedn (length raw - S index) body = true ->
  contract_local (K.read_context raw) Relevant (K.read (length raw) (Ast.tRel index)) =
    Some (K.read (length raw) (Ast.lift (S index) 0 body)).
Proof.
  intros selected defined relevant scoped.
  rewrite K.read_rel.
  cbn [contract_local K.syntax]. rewrite K.lookup_read_context, selected.
  cbn [option_map TemplateBasicAst.map_decl TemplateBasicAst.decl_name
    TemplateBasicAst.decl_body].
  rewrite defined, relevant. cbn [option_map].
  assert (size : length raw = S index + (length raw - S index)).
  { assert (index < length raw) by (apply nth_error_Some; congruence). lia. }
  rewrite size at 2. now rewrite K.read_weaken.
Qed.

(** A delta step obtains a global body through the declaration interface.
    Pending arguments already use local names and remain in that encoding. *)
Local Fixpoint unfold_constant_head (body : kername -> Instance.t -> option Ast.term)
    (subject : Ast.term) : option Ast.term :=
  match subject with
  | Ast.tConst kn u => body kn u
  | Ast.tApp head args =>
      option_map (fun head' => Ast.mkApps head' args) (unfold_constant_head body head)
  | _ => None
  end.

Local Definition global_body declarations (unfolds : kername -> bool) kn u :=
  if unfolds kn then
    match template_lookup declarations kn with
    | Some (Ast.Env.ConstantDecl declaration) =>
        match declaration.(Ast.Env.cst_relevance) with
        | Relevant => option_map (Ast.subst_instance_constr u) declaration.(Ast.Env.cst_body)
        | Irrelevant => None
        end
    | _ => None
    end
  else None.

Definition contract_global declarations unfolds size (r : relevance) (subject : K.term) : option K.term :=
  match r with
  | Irrelevant => None
  | Relevant =>
      option_map K.encode
        (unfold_constant_head
          (fun kn u => option_map (fun t => K.syntax (K.read size t))
            (global_body declarations unfolds kn u)) (K.syntax subject))
  end.

Local Lemma unfold_constant_head_read f body raw :
  unfold_constant_head (fun kn u => option_map (K.map_free f 0) (body kn u))
    (K.map_free f 0 raw) =
  option_map (K.map_free f 0) (unfold_constant_head body raw).
Proof.
  induction raw; cbn [K.map_free K.map_free_step unfold_constant_head]; try reflexivity.
  rewrite IHraw. destruct (unfold_constant_head body raw); [|reflexivity].
  cbn [option_map]. now rewrite map_free_mkApps.
Qed.

Local Lemma unfold_constant_head_selected declarations unfolds raw next :
  unfold_constant_head (global_body declarations unfolds) raw = Some next ->
  TemplateDeltaHeights.unfold_head declarations raw = Some next.
Proof.
  revert next. induction raw; intros next stepped;
    cbn [unfold_constant_head TemplateDeltaHeights.unfold_head] in *; try discriminate.
  - destruct (unfold_constant_head (global_body declarations unfolds) raw)
      eqn:head; [|discriminate].
    now rewrite (IHraw _ eq_refl).
  - unfold global_body in stepped.
    destruct (unfolds _); [|discriminate].
    destruct (template_lookup declarations _) as [[decl|]|]; try discriminate.
    destruct decl.(Ast.Env.cst_relevance); [exact stepped|discriminate].
Qed.

Lemma contract_global_read declarations unfolds size raw :
  contract_global declarations unfolds size Relevant (K.read size raw) =
    option_map (K.read size) (unfold_constant_head (global_body declarations unfolds) raw).
Proof.
  unfold contract_global, K.read, K.read_at. cbn [K.syntax].
  change (option_map K.encode
    (unfold_constant_head (fun kn u => option_map (K.map_free (K.name_index size) 0)
      (global_body declarations unfolds kn u)) (K.map_free (K.name_index size) 0 raw)) = option_map (fun t => K.encode (K.map_free (K.name_index size) 0 t)) (unfold_constant_head (global_body declarations unfolds) raw)).
  rewrite unfold_constant_head_read.
  now destruct (unfold_constant_head (global_body declarations unfolds) raw).
Qed.

(** Stop at the first unsupported head, or when the contraction budget is
    exhausted. Either way the result is a reachable residual. *)
Definition contract_root declarations unfolds (locals : K.context) r subject :=
  match contract_head r subject with
  | Some next => Some next
  | None =>
      match contract_local locals r subject with
      | Some next => Some next
      | None => contract_global declarations unfolds (length locals) r subject
      end
  end.

(** After a root misses, expose the atomic head of a canonical spine.
    Its arguments remain encoded and are carried through unchanged. *)
Local Definition step_spine (step : Ast.term -> option K.term) head (args : list Ast.term) :=
  match args with
  | [] => None
  | _ :: _ =>
      if Ast.isApp head then None
      else option_map (fun residual => K.encode (Ast.mkApps (K.syntax residual) args)) (step head)
  end.

Definition contract_spine declarations unfolds locals r subject :=
  match r, K.syntax subject with
  | Relevant, Ast.tApp head args =>
      step_spine (fun head => contract_root declarations unfolds locals r (K.encode head)) head args
  | _, _ => None
  end.

Definition contract_application declarations unfolds locals r subject :=
  match contract_root declarations unfolds locals r subject with
  | Some next => Some next
  | None => contract_spine declarations unfolds locals r subject
  end.

Local Definition contract_redex declarations universes unfolds (locals : K.context) r subject :=
  match contract_application declarations unfolds locals r subject with
  | Some next => Some next
  | None =>
      match contract_fix r subject with
      | Some next => Some next
      | None =>
          match contract_quot declarations universes r subject with
          | Some next => Some next
          | None => contract_case declarations universes (length locals) r subject
          end
      end
  end.

Local Definition relevant_case declarations ci :=
  match template_inductive declarations ci.(ci_ind) with
  | Some (_, idecl) => ReflectEq.eqb idecl.(Ast.Env.ind_relevance) Relevant
  | None => false
  end.

Local Definition fix_argument_index defs index :=
  match template_fix_relevance defs index, nth_error defs index with
  | Some Relevant, Some selected => Some (TemplateBasicAst.rarg selected)
  | _, _ => None
  end.

Local Fixpoint step_argument (step : Ast.term -> option K.term) (args : list Ast.term)
    (index : nat) : option (list Ast.term) :=
  match args, index with
  | argument :: rest, 0 =>
      option_map (fun next => K.syntax next :: rest) (step argument)
  | argument :: rest, S index =>
      option_map (cons argument) (step_argument step rest index)
  | _, _ => None
  end.

Local Definition step_selected_argument step head args selected :=
  match selected with
  | Some index => option_map (fun args => K.encode (Ast.tApp head args))
      (step_argument step args index)
  | None => None
  end.

Local Definition step_fix_argument step defs index args :=
  step_selected_argument step (Ast.tFix defs index) args (fix_argument_index defs index).

Local Definition step_quot_argument declarations universes step name instance args :=
  step_selected_argument step (Ast.tConst name instance) args
    (quotient_eliminator declarations universes name instance).

Local Lemma step_argument_lookup step args index :
  step_argument step args index =
    match nth_error args index with
    | Some argument => option_map (fun next =>
        firstn index args ++ K.syntax next :: skipn (S index) args) (step argument)
    | None => None
    end.
Proof.
  revert index. induction args as [|argument rest IH]; intros [|index]; cbn; try reflexivity.
  rewrite IH. destruct (nth_error rest index); [|reflexivity].
  now destruct (step t).
Qed.

Fixpoint contract_step declarations universes unfolds locals (depth : nat) r subject :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match contract_redex declarations universes unfolds locals Relevant subject with
      | Some next => Some next
      | None =>
          match depth, K.syntax subject with
          | S depth, Ast.tApp (Ast.tFix defs index) args =>
              step_fix_argument (fun argument =>
                contract_step declarations universes unfolds locals depth Relevant (K.encode argument))
                defs index args
          | S depth, Ast.tApp (Ast.tConst name instance) args =>
              step_quot_argument declarations universes (fun argument =>
                contract_step declarations universes unfolds locals depth Relevant (K.encode argument))
                name instance args
          | S depth, Ast.tApp head args =>
              step_spine (fun head =>
                contract_step declarations universes unfolds locals depth Relevant (K.encode head))
                head args
          | S depth, Ast.tProj projection receiver =>
              option_map (fun next => K.encode (Ast.tProj projection (K.syntax next)))
                (contract_step declarations universes unfolds locals depth Relevant (K.encode receiver))
          | S depth, Ast.tCase ci predicate receiver branches =>
              if relevant_case declarations ci then
                option_map (fun next => K.encode (Ast.tCase ci predicate (K.syntax next) branches))
                  (contract_step declarations universes unfolds locals depth Relevant (K.encode receiver))
              else None
          | _, _ => None
          end
      end
  end.

Fixpoint contract_heads declarations universes unfolds locals (fuel : nat) (r : relevance) (subject : K.term) : K.term :=
  match fuel with
  | O => subject
  | S fuel =>
      match contract_step declarations universes unfolds locals fuel r subject with
      | Some next => contract_heads declarations universes unfolds locals fuel r next
      | None => subject
      end
  end.

(** Receiver descent visits syntax structurally. The head-reduction loop
    below uses the partial fixpoint graph for successive reducts. *)
Local Fixpoint step_receivers declarations universes unfolds locals (raw : Ast.term) :=
  match contract_redex declarations universes unfolds locals Relevant (K.encode raw) with
  | Some next => Some next
  | None =>
      match raw with
      | Ast.tApp (Ast.tFix defs index) args =>
          step_fix_argument (step_receivers declarations universes unfolds locals) defs index args
      | Ast.tApp (Ast.tConst name instance) args =>
          step_quot_argument declarations universes
            (step_receivers declarations universes unfolds locals) name instance args
      | Ast.tApp head args =>
          step_spine (step_receivers declarations universes unfolds locals) head args
      | Ast.tProj projection receiver =>
          option_map (fun next => K.encode (Ast.tProj projection (K.syntax next)))
            (step_receivers declarations universes unfolds locals receiver)
      | Ast.tCase ci predicate receiver branches =>
          if relevant_case declarations ci then
            option_map (fun next => K.encode (Ast.tCase ci predicate (K.syntax next) branches))
              (step_receivers declarations universes unfolds locals receiver)
          else None
      | _ => None
      end
  end.

Definition head_step declarations universes unfolds locals r subject :=
  match r with
  | Irrelevant => None
  | Relevant => step_receivers declarations universes unfolds locals (K.syntax subject)
  end.

Local Fixpoint receiver_depth (raw : Ast.term) : nat :=
  match raw with
  | Ast.tApp (Ast.tFix _ _ | Ast.tConst _ _) args =>
      S (fold_right (fun arg depth => Nat.max (receiver_depth arg) depth) 0 args)
  | Ast.tApp head _ | Ast.tProj _ head => S (receiver_depth head)
  | Ast.tCase _ _ receiver _ => S (receiver_depth receiver)
  | _ => O
  end.

Local Lemma step_receivers_agrees declarations universes unfolds locals raw : forall depth,
  receiver_depth raw <= depth ->
  step_receivers declarations universes unfolds locals raw =
  contract_step declarations universes unfolds locals depth Relevant (K.encode raw).
Proof.
  revert raw. fix IH 1. intros raw depth bounded.
  destruct raw as
    [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p raw brs|p raw|defs n|defs n|w|x|str|u values default A|ind n];
    destruct depth as [|depth]; cbn [step_receivers contract_step K.syntax] in *; try reflexivity.
  all: cbn [receiver_depth] in bounded; try lia.
  1: exfalso; destruct head; cbn [receiver_depth] in bounded; lia.
  1: pose proof (IH head depth) as head_agrees;
    destruct head; cbn [receiver_depth] in bounded.
  all: try (
    lazymatch goal with
    | |- context [step_spine _ ?head ?arguments] =>
      destruct (contract_redex declarations universes unfolds locals Relevant
        (K.encode (Ast.tApp head arguments))) eqn:redex;
      [reflexivity|];
      unfold step_spine;
      destruct arguments as [|arg rest]; [reflexivity|];
      cbn [Ast.isApp];
      try rewrite (head_agrees ltac:(cbn [receiver_depth]; lia));
      reflexivity
    end).
  - destruct (contract_redex declarations universes unfolds locals Relevant
        (K.encode (Ast.tApp (Ast.tConst c u) args))); [reflexivity|].
    unfold step_quot_argument, step_selected_argument.
    destruct (quotient_eliminator declarations universes c u) as [selected|]; [|reflexivity].
    apply f_equal. revert selected bounded. induction args as [|argument rest IHargs];
      intros [|selected] bounded; cbn [step_argument]; try reflexivity.
    + rewrite (IH argument depth ltac:(cbn in bounded; lia)). reflexivity.
    + rewrite IHargs; [reflexivity|cbn in bounded; lia].
  - destruct (contract_redex declarations universes unfolds locals Relevant
        (K.encode (Ast.tApp (Ast.tFix mfix idx) args))); [reflexivity|].
    unfold step_fix_argument, step_selected_argument.
    destruct (fix_argument_index mfix idx) as [selected|]; [|reflexivity].
    apply f_equal. revert selected bounded. induction args as [|argument rest IHargs];
      intros [|selected] bounded; cbn [step_argument]; try reflexivity.
    + rewrite (IH argument depth ltac:(cbn in bounded; lia)). reflexivity.
    + rewrite IHargs; [reflexivity|cbn in bounded; lia].
  - destruct (contract_redex declarations universes unfolds locals Relevant (K.encode (Ast.tCase ci p raw brs)));
      [reflexivity|].
    destruct (relevant_case declarations ci); [|reflexivity].
    now rewrite (IH raw depth ltac:(lia)).
  - destruct (contract_redex declarations universes unfolds locals Relevant (K.encode (Ast.tProj p raw)));
      [reflexivity|].
    now rewrite (IH raw depth ltac:(lia)).
Qed.

Section HeadReduction.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : kername -> bool)
  (locals : K.context) (r : relevance).

Local Abbreviation step := (head_step declarations universes unfolds locals r).

Local Definition head_body (subject : K.term) : orec K.term (fun _ => K.term) K.term :=
  match step subject with
  | Some next => o_rec next o_ret
  | None => o_ret subject
  end.

Definition reduce_head := computational_pfix head_body.

Inductive head_execution : K.term -> K.term -> Prop :=
| head_stable subject : step subject = None -> head_execution subject subject
| head_advance subject next residual : step subject = Some next ->
    head_execution next residual -> head_execution subject residual.

Local Lemma head_graph_execution (subject result : K.term) :
  graph head_body subject result -> head_execution subject result.
Proof.
  assert (run : forall a tree answer, @orec_graph _ _ head_body a tree answer ->
    forall current, head_body current = tree -> head_execution current answer).
  { intros a tree answer execution. induction execution; intros current same;
      unfold head_body in same; destruct (step current) eqn:reduced; try discriminate same.
    - injection same as ->. now apply head_stable.
    - injection same as inputs continuation. subst x k.
      apply orec_graph_returns in execution2.
      apply orec_returns_ret_inv in execution2. subst w.
      eapply head_advance; [exact reduced|]. apply IHexecution1. reflexivity. }
  intro execution. exact (run _ _ _ execution subject eq_refl).
Qed.

Local Lemma head_execution_graph (subject result : K.term) :
  head_execution subject result -> graph head_body subject result.
Proof.
  induction 1 as [subject stable|subject next residual advanced execution IH].
  - change (@orec_graph _ _ head_body subject
      (match step subject with Some next => o_rec next o_ret | None => o_ret subject end)
      subject).
    rewrite stable. constructor.
  - change (@orec_graph _ _ head_body subject
      (match step subject with Some next => o_rec next o_ret | None => o_ret subject end)
      residual).
    rewrite advanced. econstructor; [exact IH|constructor].
Qed.

Theorem reduce_head_execution subject result :
  reduce_head subject ↦ result <-> head_execution subject result.
Proof.
  split.
  - intro observed. apply head_graph_execution.
    exact (proj2 (computational_pfix_graph_iff head_body subject result) observed).
  - intro execution. apply (proj1 (computational_pfix_graph_iff head_body subject result)).
    now apply head_execution_graph.
Qed.

Theorem reduce_head_stable subject result :
  reduce_head subject ↦ result -> step result = None.
Proof.
  intro computed. apply reduce_head_execution in computed.
  induction computed; assumption.
Qed.

(** Accessibility of successful steps suffices for a defined result.
    The caller can establish this from the normalization certificate. *)
Theorem reduce_head_defined subject :
  Acc (fun next current => step current = Some next) subject ->
  defined (reduce_head subject).
Proof.
  intro accessible.
  assert (finished : exists residual, head_execution subject residual).
  { induction accessible as [current smaller IH].
    destruct (step current) as [next|] eqn:reduced.
    - destruct (IH next eq_refl) as [residual execution].
      exists residual. eapply head_advance; eassumption.
    - exists current. now apply head_stable. }
  destruct finished as [residual execution].
  exact (proj1 (proj2 (reduce_head_execution subject residual) execution)).
Qed.

End HeadReduction.

(** Evidence of conversion from identical residuals. A false result means
    this comparison produced no certificate. *)
Definition compare_heads declarations universes unfolds locals fuel r (left right : K.term) : bool :=
  match r with
  | Irrelevant => false
  | Relevant =>
      eqb_template_term (K.syntax left) (K.syntax right) ||
      eqb_template_term (K.syntax (contract_heads declarations universes unfolds locals fuel r left))
        (K.syntax (contract_heads declarations universes unfolds locals fuel r right))
  end.

(** Compare stable encoded heads, with a cheap exact comparison before reduction.
    False means that this test did not produce a conversion certificate. *)
Definition compare_head_residuals declarations universes unfolds locals
    (s : sort) (left right : K.term) : partial bool :=
  if Sort.is_sprop s then p_ret true
  else if eqb_template_term (K.syntax left) (K.syntax right) then p_ret true
  else
    p_bind (reduce_head declarations universes unfolds locals Relevant left) (fun lhs =>
    p_bind (reduce_head declarations universes unfolds locals Relevant right) (fun rhs =>
    p_ret (eqb_template_term (K.syntax lhs) (K.syntax rhs)))).

Theorem compare_head_residuals_defined declarations universes unfolds locals s left right :
  let step := head_step declarations universes unfolds locals Relevant in
  Acc (fun next current => step current = Some next) left ->
  Acc (fun next current => step current = Some next) right ->
  defined (compare_head_residuals declarations universes unfolds locals s left right).
Proof.
  cbn zeta. intros left_accessible right_accessible.
  unfold compare_head_residuals. destruct (Sort.is_sprop s); [constructor|].
  destruct (eqb_template_term (K.syntax left) (K.syntax right)); [constructor|].
  cbn [p_bind].
  exists (reduce_head_defined _ _ _ _ _ _ left_accessible).
  exists (reduce_head_defined _ _ _ _ _ _ right_accessible). constructor.
Qed.

(** A sorted SProp carrier is enough for proof irrelevance. No
    comparison or reduction of either proof is needed. *)
Definition compare_at_sort declarations universes unfolds locals fuel (s : sort) (left right : K.term) : bool :=
  if Sort.is_sprop s then true
  else compare_heads declarations universes unfolds locals fuel Relevant left right.

(** Relevance is determined by binder and declaration metadata. Keep
    bound binder marks separately from the immutable free declarations. *)
Local Definition declaration_relevance {T} (declaration : TemplateBasicAst.context_decl T) :=
  (TemplateBasicAst.decl_name declaration).(binder_relevance).

Local Fixpoint relevance_at declarations (locals : K.context) (bound : list relevance)
    (subject : Ast.term) : option relevance :=
  match subject with
  | Ast.tRel index =>
      if index <? length bound then nth_error bound index
      else option_map declaration_relevance (K.lookup locals (index - length bound))
  | Ast.tLambda na _ body | Ast.tLetIn na _ _ body =>
      relevance_at declarations locals (na.(binder_relevance) :: bound) body
  | Ast.tApp head _ | Ast.tCast head _ _ => relevance_at declarations locals bound head
  | Ast.tConst kn _ =>
      match template_lookup declarations kn with
      | Some (Ast.Env.ConstantDecl decl) => Some decl.(Ast.Env.cst_relevance)
      | _ => None
      end
  | Ast.tConstruct ind _ _ =>
      option_map (fun '(_, declared) => declared.(Ast.Env.ind_relevance))
        (template_inductive declarations ind)
  | Ast.tProj projection _ =>
      match template_inductive declarations projection.(proj_ind) with
      | Some (_, declared) =>
          option_map Ast.Env.proj_relevance (nth_error declared.(Ast.Env.ind_projs) projection.(proj_arg))
      | None => None
      end
  | Ast.tCase ci _ _ _ => Some ci.(ci_relevance)
  | Ast.tFix defs index | Ast.tCoFix defs index =>
      option_map (fun def => (TemplateBasicAst.dname def).(binder_relevance)) (nth_error defs index)
  | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tInd _ _
  | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ | Ast.tArray _ _ _ _ | Ast.tNat _ _ => Some Relevant
  | Ast.tVar _ | Ast.tEvar _ _ => None
  end.

Definition term_relevance declarations locals (subject : K.term) :=
  relevance_at declarations locals [] (K.syntax subject).

Local Lemma relevance_at_read declarations locals : forall raw (bound : Ast.Env.context),
  relevance_at declarations (K.read_context locals) (map declaration_relevance bound)
    (K.syntax (K.read_at (length locals) (length bound) raw)) =
  Untyped.template_relevance declarations (bound ++ locals) raw.
Proof.
  fix IH 1. intros raw bound.
  destruct raw as [index|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try reflexivity.
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
      relevance_at Untyped.template_relevance].
    rewrite length_map. destruct (index <? length bound) eqn:in_bound.
    + change ((if index <? length bound then nth_error (map declaration_relevance bound) index
        else option_map declaration_relevance (K.lookup (K.read_context locals)
          (index - length bound))) =
        option_map declaration_relevance (nth_error (bound ++ locals) index)).
      rewrite in_bound, nth_error_map, nth_error_app1; [reflexivity|now apply Nat.ltb_lt].
    + apply Nat.ltb_ge in in_bound.
      change ((if length bound + K.name_index (length locals) (index - length bound) <? length bound
        then nth_error (map declaration_relevance bound)
          (length bound + K.name_index (length locals) (index - length bound))
        else option_map declaration_relevance (K.lookup (K.read_context locals)
          (length bound + K.name_index (length locals) (index - length bound) - length bound))) =
        option_map declaration_relevance (nth_error (bound ++ locals) index)).
      rewrite (proj2 (Nat.ltb_ge
        (length bound + K.name_index (length locals) (index - length bound)) (length bound))
        ltac:(lia)).
      replace (length bound + K.name_index (length locals) (index - length bound) -
        length bound) with (K.name_index (length locals) (index - length bound)) by lia.
      rewrite nth_error_app2, K.lookup_read_context by exact in_bound.
      destruct (nth_error locals (index - length bound)); reflexivity.
  - exact (IH t bound).
  - exact (IH b (Ast.Env.vass na A :: bound)).
  - exact (IH b (Ast.Env.vdef na v A :: bound)).
  - exact (IH head bound).
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
      relevance_at Untyped.template_relevance].
    now destruct (template_inductive declarations ind) as [[md declared]|].
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
        relevance_at Untyped.template_relevance];
      rewrite nth_error_map;
      destruct (nth_error defs n); reflexivity.
  - cbn [K.read_at K.syntax K.map_free_shared syntax_equal K.map_free K.map_free_step
        relevance_at Untyped.template_relevance];
      rewrite nth_error_map;
      destruct (nth_error defs n); reflexivity.
Qed.

Theorem term_relevance_read declarations locals raw :
  term_relevance declarations (K.read_context locals) (K.read (length locals) raw) =
  Untyped.template_relevance declarations locals raw.
Proof. exact (relevance_at_read declarations locals raw []). Qed.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Theorem term_relevance_typed declarations Γ subject A s :
  template_environment_view Σ declarations ->
  typing Σ Γ subject A -> typing Σ Γ A (tSort s) ->
  term_relevance declarations (K.read_context (trans_local Γ))
    (K.read (length Γ) (trans subject)) = Some (relevance_of_sort s).
Proof.
  intros view typed sorted.
  replace (length Γ) with (length (trans_local Γ))
    by (unfold trans_local; now rewrite length_map).
  rewrite term_relevance_read.
  exact (relevance_typed_view wfΣ hInj hNorm view Γ subject A typed s sorted).
Qed.

Local Definition identity_head_call (q : template_request) : template_response q -> Prop :=
  match q as q return template_response q -> Prop with
  | request_whnf _ raw => fun answer => answer = Some raw
  | _ => fun _ => False
  end.

Local Lemma identity_head_typed Γ source A answer :
  typing Σ Γ source A -> is_relevant typing Σ Γ A -> answer <> None ->
  TemplateDeltaFreeSource.under identity_head_call
    (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A answer.
Proof.
  intros typed _ _ execution. cbn [TemplatePartial.call_whnf] in execution.
  depelim execution. depelim execution. cbn [identity_head_call] in H. subst.
  now apply TemplateDeltaFreeSource.result_refl.
Qed.

Local Lemma quotient_contraction_execution declarations Γ name instance cb args matched residual :
  TemplatePartial.template_quot_relevance cb instance matched = Some Relevant ->
  quotient_contraction declarations matched args = Some residual ->
  TemplateDeltaFreeSource.under identity_head_call
    (TemplatePartial.p_quot_step declarations Γ (Ast.tConst name instance) cb instance args matched)
    (Some residual).
Proof.
  intros mark stepped. unfold quotient_contraction in stepped.
  unfold TemplatePartial.p_quot_step.
  destruct (nth_error args matched) as [receiver|]; [|discriminate].
  rewrite mark. cbn [TemplatePartial.action_bind TemplatePartial.lift_option TemplatePartial.call_whnf orec_bind].
  eapply TemplateDeltaFreeSource.under_call with (value := Some receiver); [reflexivity|].
  destruct (TemplatePartial.p_quot_mk_spine declarations receiver) as [payload|]; [|discriminate].
  destruct (nth_error args 3) as [handler|]; [|discriminate].
  injection stepped as <-.
  eapply TemplateDeltaFreeSource.under_call
    with (value := Some (Ast.mkApps handler (payload :: skipn (S matched) args)));
    [reflexivity|constructor].
Qed.

Local Lemma quotient_spine_result declarations universes Γ source A name instance args matched residual :
  template_constants_translated Σ declarations ->
  typing Σ Γ source A -> is_relevant typing Σ Γ A ->
  trans source = Ast.tApp (Ast.tConst name instance) args ->
  quotient_eliminator declarations universes name instance = Some matched ->
  quotient_contraction declarations matched args = Some residual ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A (Some residual).
Proof.
  intros translated checked relevant erased selected stepped.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A checked)
    as [normal [normal_erased [normal_conv normal_plain]]].
  pose proof (snd (conv_typing wfΣ _ _ _ _ normal_conv)) as checked_normal.
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact normal_conv|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj);
    [exact checked_normal|exact relevant|].
  intros B typed related.
  assert (plain : UntypedSpineNormal.spine_plain (strip_lifts normal)).
  { unfold UntypedSpineNormal.spine_plain, strip_lifts.
    now rewrite UntypedSpineNormal.strip_up_strip_lifts. }
  assert (unlifted : strip_up (strip_lifts normal) = strip_lifts normal).
  { pose proof (strip_lifts_unlifted normal). destruct (strip_lifts normal); try reflexivity; contradiction. }
  assert (raw : trans (strip_lifts normal) = Ast.tApp (Ast.tConst name instance) args).
  { now rewrite trans_strip_lifts, normal_erased. }
  destruct (TemplateDeltaFreeQuotSource.constant_spine_unlifted
    wfΣ hNorm hInj Γ _ B name instance args typed unlifted plain raw)
    as [arguments [shape args_eq]].
  rewrite shape in typed |- *.
  destruct (annotated_mkApps_head typed) as [head_type head_typed].
  destruct (PCUICNormalSound.inversion_Const_parts head_typed) as [cb [declared _]].
  pose proof (fst translated name cb declared) as found.
  unfold quotient_eliminator in selected.
  destruct (template_quot_registered universes name); [|discriminate].
  rewrite found in selected. cbn [trans_constant_body Ast.Env.cst_quot] in selected.
  destruct (cst_quot cb) as [kind|] eqn:tag; [|discriminate].
  destruct kind; try discriminate.
  - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 5)
      as [[|]|] eqn:mark; try discriminate.
    injection selected as <-.
    eapply (TemplateDeltaFreeQuotSource.quot_lift_dispatch_generic wfΣ hNorm hInj hHeads
      identity_head_call identity_head_typed translated); try eassumption.
    cbn [trans]. rewrite args_eq. now apply quotient_contraction_execution.
  - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 4)
      as [[|]|] eqn:mark; try discriminate.
    injection selected as <-.
    eapply (TemplateDeltaFreeConstantSource.quot_ind_dispatch_generic wfΣ hNorm hInj
      identity_head_call); try eassumption.
    cbn [trans]. rewrite args_eq. now apply quotient_contraction_execution.
Qed.

Theorem contract_quot_reaches declarations universes Γ source result :
  template_constants_translated Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_quot declarations universes Relevant (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated (carrier & s & typed & sorted & nonproof) stepped.
  rewrite contract_quot_read in stepped.
  destruct (trans source) as
    [i|name|key args|u|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c brs|p c|defs n|defs n|w|x|str|u array default A|ind n]
    eqn:erased; try discriminate.
  destruct head as
    [i|name|key xs|u|t kind A|na A B|na A b|na v A b|nested xs
    |kn instance|ind u|ind n u|ci p c brs|p c|defs n|defs n|w|x|str|u array default A|ind n];
    try discriminate.
  cbn [raw_quot_contract] in stepped.
  destruct (quotient_eliminator declarations universes kn instance) as [matched|] eqn:selected;
    [|discriminate].
  destruct (quotient_contraction declarations matched args) as [residual|] eqn:reduced;
    [|discriminate].
  cbn [option_map] in stepped. injection stepped as <-. rewrite K.close_read. split; [reflexivity|].
  assert (relevant : is_relevant typing Σ Γ carrier).
  { exists s. split; [exact sorted|constructor].
    destruct s; cbn in *; first [reflexivity | discriminate]. }
  destruct (quotient_spine_result declarations universes Γ source carrier kn instance args matched residual
    translated typed relevant erased selected reduced) as [[target [shape [_ converted]]]].
  intros T assigned. apply sq. exists target. injection shape as <-.
  split; [reflexivity|exact (PCUICNormalSound.conversion_retype wfΣ converted assigned)].
Qed.

Theorem contract_case_reaches declarations universes Γ source result :
  template_environment_view Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_case declarations universes (length Γ) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros view relevant computed. rewrite contract_case_read in computed.
  destruct (raw_case_contract declarations universes (trans source)) as [residual|] eqn:step;
    [|discriminate computed].
  injection computed as <-. rewrite K.close_read. split; [reflexivity|].
  eapply (reaches_lifts wfΣ hInj hNorm Γ (trans source)); [|exact relevant|reflexivity].
  intros plain unlifted_plain plain_relevant erasure. rewrite <- erasure in step.
  destruct plain as [index|var|ev es|s|s s' T|na sa sb C D|na sa sb C D body|na sb value C body D
    |na sa sb C D f a|kn u|ind u args|ind k u args|ci predicate receiver branches
    |p u params sort receiver|defs index|defs index|prim|T s' f|ind n]; try contradiction unlifted_plain;
    try solve [cbn [trans raw_case_contract] in step; discriminate step].
  all: try solve [cbn [trans] in step; destruct (trans f); discriminate step].
  all: try solve [cbn [trans] in step; destruct (map trans args); discriminate step].
  all: try solve [destruct prim as [? []]; discriminate step].
  intros A typed.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md [id [declared [returned [scrutinee [side checked_branches]]]]]]].
  destruct (template_view_eliminable _ _ view ci.(ci_ind) md id declared
    (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
    as [rawmd [rawid [[block metadata] lookup]]].
  cbn [trans raw_case_contract] in step.
  unfold with_constructor_branch in step. rewrite lookup in step.
  destruct (AstUtils.decompose_app (trans receiver)) as [head arguments] eqn:decomposed.
  destruct head as [i|name|key xs|s0|t kind T|na0 C D|na0 C b|na0 v C b|f xs
    |kn0 inst0|ind inst|ind k inst|info p' c brs|proj c|ds n|ds n|w|x|str|u0 array default T|ind n];
    try discriminate step.
  rewrite (TemplateConversionCase.template_translated_relevance
    _ _ _ _ _ _ metadata) in step.
  destruct (ind_relevance id) eqn:relevance; [|discriminate step].
  destruct (ReflectEq.eqb ind (ci_ind ci)) eqn:family; [|discriminate step].
  apply ReflectEq.eqb_eq in family. subst ind.
  cbn [Ast.puinst Ast.pparams] in step.
  destruct (template_masked_compare universes (ci_ind ci) inst
    (puinst predicate)) as [[|]|]; try discriminate step.
  destruct (TemplateConversionSimulations.TemplateConversionSimulation.template_trans_constructor_inv
    wfΣ hInj hNorm scrutinee decomposed) as [source_args [shape source_arguments]].
  subst receiver. rewrite <- source_arguments in step.
  rewrite (TemplateConversionEnvironment.template_translated_inductive_constructors
    _ _ _ _ _ _ metadata), !nth_error_map in step.
  destruct (nth_error (ind_ctors id) k) as [ctor|] eqn:selected_ctor; [|discriminate step].
  destruct (nth_error branches k) as [branch|] eqn:selected_branch; [|discriminate step].
  cbn [option_map TemplateConversionCase.template_erased_predicate TemplateConversionCase.template_erased_branch Ast.puinst Ast.pparams Ast.bcontext Ast.bbody] in step.
  lazymatch type of step with
  | context[template_fields_context ?i ?u ?m ?ctor ?params ?names] =>
    destruct (template_fields_context i u m ctor params names) as [fields|] eqn:prepared
  end; [|discriminate step].
  destruct (template_context_values fields (skipn (ci_npar ci) (map trans source_args)))
    as [values|] eqn:selected_values; [|discriminate step].
  cbn [option_map] in step. injection step as <-.
  pose proof (TemplateDeltaFreeCaseSource.iota_raw_substitution wfΣ typed declared
    selected_ctor selected_branch block prepared selected_values) as erased_reduct.
  destruct (TemplateDeltaFreeCaseSource.case_constructor_branch wfΣ typed declared selected_branch)
    as [ctor' [chosen [branch_shape arity]]].
  pose proof (ComputationalSoundness.iota_step_comparison_injective wfΣ hNorm hInj
    declared relevance selected_branch arity typed) as converted.
  constructor. eexists. split; [exact (eq_sym erased_reduct)|exact converted].
Qed.

Local Lemma plain_fix_origin Γ source A defs index args :
  typing Σ Γ source A ->
  (match source with tUp _ _ _ => False | _ => True end) ->
  UntypedSpineNormal.plain source ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  exists mfix arguments,
    source = mkApps (tFix mfix index) arguments /\
    defs = map template_erased_definition mfix /\
    args = map (fun a => trans (aa_arg a)) arguments.
Proof.
  intros typed unlifted plain decomposed.
  destruct (PCUICAstUtils.decompose_app source) as [head arguments] eqn:spine.
  pose proof (decompose_app_notApp _ _ _ spine) as atomic.
  pose proof (decompose_app_inv spine) as shape.
  assert (head_plain : match head with tUp _ _ _ | tUpA _ _ _ => False | _ => True end).
  { unfold UntypedSpineNormal.plain in plain.
    rewrite <- TemplateDeltaFreeSteps.decompose_app_head, spine in plain.
    destruct head; try exact I; [|exact plain].
    destruct arguments as [|a arguments].
    - subst source. exact unlifted.
    - rewrite shape in typed.
      exact (TemplateConversionSimulation.typed_spine_head_not_lift wfΣ hInj hNorm
        typed ltac:(discriminate)). }
  rewrite (TemplateConversionSpine.template_decompose_trans spine) in decomposed.
  injection decomposed as head_eq args_eq.
  destruct head; cbn [TemplateConversionSpine.template_origin_head] in head_eq;
    try discriminate; try discriminate atomic; try contradiction.
  2: { destruct prim as [tag value]. destruct value; discriminate head_eq. }
  injection head_eq as <- <-.
  cbn [TemplateConversionSpine.template_origin_prefix map app] in args_eq.
  exists mfix, arguments. split; [exact shape|]. split; [reflexivity|exact (eq_sym args_eq)].
Qed.

Local Lemma plain_fix_result Γ source A defs index args raw :
  typing Σ Γ source A ->
  (match source with tUp _ _ _ => False | _ => True end) ->
  UntypedSpineNormal.plain source ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  fix_contraction defs index args = Some raw ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A (Some raw).
Proof.
  intros typed unlifted plain decomposed stepped.
  destruct (plain_fix_origin Γ source A defs index args typed unlifted plain decomposed)
    as [mfix [arguments [-> [-> ->]]]].
  unfold fix_contraction in stepped. fold template_erased_definition in stepped.
  destruct (template_fix_relevance (map template_erased_definition mfix) index)
    as [[|]|] eqn:marked; try discriminate.
  rewrite nth_error_map in stepped.
  destruct (nth_error mfix index) as [selected_def|] eqn:definition; cbn [option_map] in stepped; [|discriminate stepped].
  cbn [option_map template_erased_definition TemplateBasicAst.rarg] in stepped.
  rewrite nth_error_map in stepped.
  destruct (nth_error arguments (rarg selected_def)) as [argument|] eqn:selected; [|discriminate].
  unfold constructor_head in stepped. cbn [option_map] in stepped.
  destruct (AstUtils.decompose_app (trans (aa_arg argument))) as [raw_head fields] eqn:exposed.
  destruct raw_head; cbn [fst] in stepped; try discriminate.
  unfold unfold_recursive in stepped.
  rewrite TemplateConversionFoundations.TemplateConversionContexts.trans_unfold_fix in stepped.
  destruct (unfold_fix mfix index) as [[rarg_index body]|] eqn:unfolded;
    cbn [option_map K.syntax] in stepped; [|discriminate].
  injection stepped as <-.
  assert (same_index : rarg selected_def = rarg_index).
  { unfold unfold_fix in unfolded. rewrite definition in unfolded. now injection unfolded. }
  rewrite same_index in selected.
  destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument_typed domain_sorted].
  pose proof (TemplateConversionFoundations.TemplateConversionContexts.template_fix_relevance_typed
    wfΣ hInj hNorm typed unfolded selected argument_typed domain_sorted) as actual.
  rewrite marked in actual. injection actual as actual.
  destruct (TemplateConversionSimulation.template_trans_constructor_inv wfΣ hInj hNorm
    argument_typed exposed) as [fields' [argument_shape field_erasure]].
  assert (constructor : is_constructor rarg_index (map aa_arg arguments) = true).
  { unfold is_constructor. rewrite nth_error_map, selected. cbn [option_map].
    change (PCUICAstUtils.isConstruct_app (aa_arg argument) = true).
    now rewrite argument_shape. }
  pose proof (ComputationalSoundness.fix_step_comparison_sound
    wfΣ typed unfolded constructor selected (eq_sym actual)) as converted.
  apply sq. exists (mkApps body arguments). split.
  - now rewrite trans_mkApps.
  - split; [exact (snd (conv_typing wfΣ _ _ _ _ converted))|exact converted].
Qed.

Local Lemma raw_fix_result Γ source A defs index args raw :
  typing Σ Γ source A ->
  is_relevant typing Σ Γ A ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  fix_contraction defs index args = Some raw ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A (Some raw).
Proof.
  intros typed relevant decomposed stepped.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A typed)
    as [normal [erased [converted plain]]].
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj).
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
  - exact relevant.
  - intros B checked _. eapply plain_fix_result; [exact checked| |exact plain| |exact stepped].
    + pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted normal) as unlifted.
      destruct (strip_lifts normal); try exact I; contradiction.
    + now rewrite TemplateConversionPartialSoundness.trans_strip_lifts, erased.
Qed.

Theorem contract_fix_reaches Γ source result :
  typed_relevant (Σ := Σ) Γ source ->
  contract_fix Relevant (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros [A [s [typed [sorted relevant]]]] stepped.
  rewrite contract_fix_read in stepped.
  assert (raw_result : exists defs index args residual,
    AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) /\
    fix_contraction defs index args = Some residual /\ result = K.read (length Γ) residual).
  { destruct (trans source) as [i|name|key args|u|t kind T|na T U|na T b|na v T b|head args
      |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default T|ind n]
      eqn:source_erasure; try discriminate stepped.
    destruct head as [i|name|key xs|u|t kind T|na T U|na T b|na v T b|fn xs
      |kn u|ind u|ind n u|ci p c branches|p c|defs index|defs index|w|x|str|u values default T|ind n];
      try discriminate stepped.
    cbn [contract_fix K.syntax option_map] in stepped.
    destruct (fix_contraction defs index args) as [residual|] eqn:reduced;
      cbn [option_map K.syntax] in stepped; [|discriminate].
    exists defs, index, args, residual. split; [reflexivity|]. split; [exact reduced|].
    now injection stepped as <-. }
  destruct raw_result as [defs [index [args [residual [decomposed [step ->]]]]]].
  rewrite K.close_read. split; [reflexivity|]. intros T assigned.
  assert (relevance_A : is_relevant typing Σ Γ A).
  { exists s. split; [exact sorted|constructor].
    destruct s; cbn in relevant |- *; try discriminate; reflexivity. }
  destruct (raw_fix_result Γ source A defs index args residual
    typed relevance_A decomposed step) as [[target [erased [checked converted]]]].
  apply sq. exists target. split.
  - now injection erased.
  - exact (PCUICNormalSound.conversion_retype wfΣ converted assigned).
Qed.

Local Lemma raw_projection_cofix_reaches Γ source projection receiver result :
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tProj projection receiver ->
  raw_projection_cofix projection receiver = Some result ->
  reaches (Σ := Σ) Γ source result.
Proof.
  intros relevant erased stepped.
  eapply (reaches_lifts wfΣ hInj hNorm Γ _); [|exact relevant|exact erased].
  intros t unlifted_t typed same.
  destruct t; try contradiction unlifted_t; try solve [cbn in same; discriminate same].
  all: try solve [cbn in same; destruct (trans t3); discriminate same].
  all: try solve [cbn in same; destruct (map trans args); discriminate same].
  all: try solve [match goal with p : prim_val |- _ =>
    destruct p as [? []]; cbn in same; discriminate same end].
  injection same as projection_eq receiver_eq. subst projection receiver.
  unfold raw_projection_cofix in stepped.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:decomposed.
  destruct head; try discriminate stepped.
  destruct (template_unfold true mfix idx) as [[rarg body]|] eqn:unfolded; [|discriminate stepped].
  injection stepped as <-. intros A assigned.
  destruct (TemplateDeltaFreeApplications.projection_cofix_source
    wfΣ hNorm hInj hHeads _ _ _ _ _ _ _ _ _ _ _ _ assigned decomposed unfolded)
    as [[target [erasure [_ converted]]]].
  injection erasure as target_erased. constructor. exists target. split; [exact (eq_sym target_erased)|exact converted].
Qed.

Local Lemma nat_constructor_reaches Γ source ind value :
  typed_relevant (Σ := Σ) Γ source -> trans source = Ast.tNat ind value ->
  reaches (Σ := Σ) Γ source (Ast.native_nat_constructor ind value).
Proof.
  intros typed erased. rewrite <- trans_nat_literal_view.
  eapply (reaches_lifts wfΣ hInj hNorm Γ _); [|exact typed|exact erased].
  intros t unlifted_t tr same.
  destruct t; try contradiction unlifted_t; try solve [cbn in same; discriminate same].
  all: try solve [cbn in same; destruct (trans t3); discriminate same].
  all: try solve [cbn in same; destruct (map trans args); discriminate same].
  all: try solve [match goal with p : prim_val |- _ =>
    destruct p as [? []]; cbn in same; discriminate same end].
  injection same as -> ->.
  destruct tr as (A & s & assigned & sorted & rel).
  eapply (OracleWhnfStatement.reaches_step wfΣ hInj hHeads hNorm).
  - exact assigned.
  - apply PCUICDeepNormal.dn_nat_literal.
  - apply reaches_refl.
Qed.

Theorem contract_head_reaches Γ source result :
  typed_relevant (Σ := Σ) Γ source ->
  contract_head Relevant (K.read (length Γ) (trans source)) = Some result ->
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros relevant stepped. rewrite contract_head_read in stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n]
    eqn:erased; cbn [raw_head_contract] in stepped; try discriminate stepped.
  all: unfold raw_projection_step in stepped.
  all: try solve [
    lazymatch type of stepped with
    | context [TemplateDeltaHeights.projection_field ?projection ?receiver] =>
        destruct (TemplateDeltaHeights.projection_field projection receiver) eqn:field;
        [|discriminate stepped]
    | _ => idtac
    end;
    injection stepped as <-; rewrite K.close_read;
    intros T typed;
    destruct (prepare_zeta_sound wfΣ hNorm hInj hHeads source Γ T typed)
      as [target [target_erased [_ converted]]];
    rewrite erased in target_erased;
    cbn [TemplateDeltaHeights.prepare_zeta] in target_erased;
    try rewrite field in target_erased;
    constructor; exists target; split; assumption].
  - destruct head; try discriminate stepped. destruct args as [|arg args]; try discriminate stepped.
    injection stepped as <-. rewrite K.close_read.
    eapply reaches_trans.
    + exact wfΣ.
    + exact relevant.
    + eapply OracleWhnfApp.beta_spine;
        [exact wfΣ|exact hInj|exact hNorm|exact relevant|exact erased].
    + intros target typed reduced.
      eapply reaches_beta_spine; [exact wfΣ|exact hInj|exact hNorm|reflexivity|exact typed|exact reduced].
  - destruct (TemplateDeltaHeights.projection_field p c) eqn:field.
    + injection stepped as <-. rewrite K.close_read. intros T typed.
      destruct (prepare_zeta_sound wfΣ hNorm hInj hHeads source Γ T typed)
        as [target [target_erased [_ converted]]].
      rewrite erased in target_erased. cbn [TemplateDeltaHeights.prepare_zeta] in target_erased.
      rewrite field in target_erased. constructor. exists target. now split.
    + destruct (raw_projection_cofix p c) as [target|] eqn:cofix_step; [|discriminate stepped].
      injection stepped as <-. rewrite K.close_read.
      eapply raw_projection_cofix_reaches; eassumption.
  - injection stepped as <-. rewrite K.close_read. now apply nat_constructor_reaches.
Qed.

Theorem contract_local_reaches Γ source index declaration body :
  nth_error Γ index = Some declaration ->
  decl_body declaration = Some body ->
  (decl_name declaration).(binder_relevance) = Relevant ->
  Ast.closedn (length Γ - S index) (trans body) = true ->
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tRel index ->
  let result := K.read (length Γ) (trans (lift0 (S index) body)) in
  contract_local (K.read_context (trans_local Γ)) Relevant (K.read (length Γ) (trans source)) =
    Some result /\ reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros selected defined binder scoped relevant erased result.
  assert (length_local : length (trans_local Γ) = length Γ) by (unfold trans_local; apply length_map).
  split.
  - unfold result. rewrite erased, TemplateConversionTranslation.trans_lift.
    rewrite <- length_local at 1 2.
    apply (contract_local_read _ index (trans_decl declaration)).
    + unfold trans_local. now rewrite nth_error_map, selected.
    + unfold trans_decl. cbn. now rewrite defined.
    + exact binder.
    + now rewrite length_local.
  - unfold result. rewrite K.close_read.
    eapply (reaches_lifts wfΣ hInj hNorm Γ (Ast.tRel index)); [|exact relevant|exact erased].
    intros t plain typed shape. destruct t; try contradiction plain;
      try solve [cbn in shape; discriminate shape].
    all: try solve [cbn in shape; destruct (trans t3); discriminate shape].
    all: try solve [cbn in shape; destruct (map trans args); discriminate shape].
    all: try solve [match goal with p : prim_val |- _ =>
        destruct p as [? []]; cbn in shape; discriminate shape end].
    injection shape as ->. destruct typed as [A [s [typed _]]].
    eapply (OracleWhnfStatement.reaches_step wfΣ hInj hHeads hNorm);
      [exact typed| |apply reaches_refl].
    apply PCUICDeepNormal.dn_rel. rewrite selected. cbn. now rewrite defined.
Qed.

Theorem contract_global_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_global declarations unfolds (length Γ) Relevant (K.read (length Γ) (trans source)) =
    Some result ->
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated [A [s [typed _]]] stepped.
  rewrite contract_global_read in stepped.
  destruct (unfold_constant_head (global_body declarations unfolds) (trans source)) as [raw|]
    eqn:reduced; [|discriminate].
  injection stepped as <-. rewrite K.close_read.
  intro B. intro source_typed.
  destruct (unfold_head_sound wfΣ translated source Γ B source_typed raw
    (unfold_constant_head_selected _ _ _ _ reduced)) as [target [erased [_ converted]]].
  constructor. exists target. now split.
Qed.

Definition scoped_local_bodies (Γ : context) : Prop :=
  forall index declaration body, nth_error Γ index = Some declaration ->
    decl_body declaration = Some body ->
    Ast.closedn (length Γ - S index) (trans body) = true.

Local Lemma scoped_bodies_from_context Γ :
  closed_ctx Γ = true -> scoped_local_bodies Γ.
Proof.
  induction Γ as [|declaration Γ IH]; intros scoped [|index] d body selected defined;
    try discriminate selected.
  all: rewrite closedn_ctx_cons in scoped.
  all: apply Bool.andb_true_iff in scoped as [tail head].
  - injection selected as <-.
    apply nested_trans_closed.
    unfold test_decl in head. rewrite defined in head.
    cbn [length Nat.add Nat.sub MROption.option_default] in *.
    replace (S (length Γ) - 1) with (length Γ) by lia.
    exact (proj1 (proj1 (Bool.andb_true_iff _ _) head)).
  - now apply (IH tail index d body selected defined).
Qed.

Local Lemma contract_root_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated scoped relevant stepped.
  unfold contract_root in stepped.
  destruct (contract_head Relevant (K.read (length Γ) (trans source))) as [head|] eqn:made.
  - injection stepped as <-. split; [|now apply contract_head_reaches].
    rewrite contract_head_read in made.
    destruct (raw_head_contract (trans source)); [|discriminate].
    injection made as <-. now rewrite K.close_read.
  - destruct (contract_local _ Relevant _) as [local|] eqn:local_step.
    + injection stepped as <-.
      assert (size : length (trans_local Γ) = length Γ)
        by (unfold trans_local; apply length_map).
      assert (selected : exists index declaration body,
        trans source = Ast.tRel index /\ nth_error Γ index = Some declaration /\
        decl_body declaration = Some body /\ (decl_name declaration).(binder_relevance) = Relevant).
      { destruct (trans source) eqn:erased;
          try solve [cbn [contract_local K.read K.read_at K.map_free_shared
            K.map_free K.map_free_step K.syntax] in local_step; discriminate].
        rewrite K.read_rel, <- size in local_step.
        cbn [contract_local K.syntax] in local_step. rewrite K.lookup_read_context in local_step.
        unfold trans_local in local_step. rewrite nth_error_map in local_step.
        destruct (nth_error Γ n) as [declaration|] eqn:found; [|discriminate].
        cbn [option_map trans_decl TemplateBasicAst.map_decl TemplateBasicAst.decl_name
          TemplateBasicAst.decl_body] in local_step.
        destruct (decl_name declaration).(binder_relevance) eqn:binder; [|discriminate].
        destruct (decl_body declaration) as [body|] eqn:defined; [|discriminate].
        now exists n, declaration, body. }
      destruct selected as (index & declaration & body & erased & found & defined & binder).
      destruct (contract_local_reaches Γ source index declaration body found defined binder
        (scoped _ _ _ found defined) relevant erased) as [computed reached].
      rewrite local_step in computed. injection computed as ->.
      split; [now rewrite K.close_read|exact reached].
    + rewrite K.read_context_length in stepped.
      unfold trans_local in stepped. rewrite length_map in stepped.
      split; [|exact (contract_global_reaches declarations unfolds Γ source result translated relevant stepped)].
      rewrite contract_global_read in stepped.
      destruct (unfold_constant_head (global_body declarations unfolds) (trans source));
        [|discriminate].
      injection stepped as <-. now rewrite K.close_read.
Qed.

Local Lemma encoded_spine_reaches Γ source head arg args next result :
  typed_relevant (Σ := Σ) Γ source ->
  trans source = Ast.tApp head (arg :: args) ->
  Ast.isApp head = false ->
  (match head with Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end) ->
  (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = head ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ t (K.close (length Γ) next)) ->
  result = K.encode (Ast.mkApps (K.syntax next)
    (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros relevant erased atomic reducible head_certificate rebuilt.
  assert (source_spine : trans source = Ast.mkApps head (arg :: args)).
  { now rewrite atom_mkApps by (assumption || discriminate). }
  assert (stable : match head with
    | Ast.tInd _ _ | Ast.tConstruct _ _ _ => K.close (length Γ) next = head
    | _ => True end).
  { destruct head; try exact I; contradiction. }
  destruct (spine_source wfΣ hInj hNorm Γ head atomic source (arg :: args) relevant source_spine)
    as [rigid | [[h [typed erasure]]]].
  { destruct head; contradiction. }
  pose proof (proj1 (head_certificate h typed erasure)) as encoded.
  assert (encoded_spine :
    K.encode (Ast.mkApps (K.syntax next)
      (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) =
    K.read (length Γ) (Ast.mkApps (K.close (length Γ) next) (arg :: args))).
  { rewrite encoded at 1.
    change (K.encode (Ast.mkApps
      (K.map_free (K.name_index (length Γ)) 0 (K.close (length Γ) next))
      (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))) =
      K.encode (K.map_free (K.name_index (length Γ)) 0
        (Ast.mkApps (K.close (length Γ) next) (arg :: args)))).
    now rewrite map_free_mkApps. }
  subst result. rewrite encoded_spine.
  rewrite K.close_read. split; [reflexivity|].
  assert (answer : OracleWhnfApp.head_answer (Σ := Σ) Γ head (K.close (length Γ) next)).
  { split; [|exact stable]. intros target target_typed target_erasure.
    exact (proj2 (head_certificate target target_typed target_erasure)). }
  exact (spine_head wfΣ hInj hNorm Γ head (K.close (length Γ) next)
    atomic answer source (arg :: args) relevant source_spine).
Qed.

Local Lemma contract_spine_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_spine declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated scoped relevant stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n]
    eqn:erased; try discriminate stepped.
  destruct args as [|arg args]; [discriminate stepped|].
  change ((if Ast.isApp (K.map_free (K.name_index (length Γ)) 0 head) then None
    else option_map (fun residual => K.encode (Ast.mkApps (K.syntax residual)
      (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args))))
      (contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
        (K.read (length Γ) head))) = Some result) in stepped.
  assert (preserves_app : Ast.isApp (K.map_free (K.name_index (length Γ)) 0 head) = Ast.isApp head).
  { now destruct head. }
  rewrite preserves_app in stepped.
  destruct (Ast.isApp head) eqn:atomic; [discriminate stepped|].
  destruct (contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) head)) as [next|] eqn:computed; [|discriminate stepped].
  assert (head_certificate : forall t, typed_relevant (Σ := Σ) Γ t -> trans t = head ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ t (K.close (length Γ) next)).
  { intros t typed erasure. rewrite <- erasure in computed.
    exact (contract_root_reaches declarations unfolds Γ t next translated scoped typed computed). }
  assert (reducible : match head with
    | Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end).
  { destruct head; try exact I; discriminate computed. }
  injection stepped as <-. eapply encoded_spine_reaches; try eassumption; reflexivity.
Qed.

Local Lemma contract_application_reaches declarations unfolds Γ source result :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_application declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated scoped relevant stepped.
  unfold contract_application in stepped.
  destruct (contract_root declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source))) as [next|] eqn:root.
  - injection stepped as <-. eapply contract_root_reaches; eassumption.
  - eapply contract_spine_reaches; eassumption.
Qed.

Local Lemma contract_redex_reaches declarations universes unfolds Γ source result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_redex declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated view scoped relevant stepped. unfold contract_redex in stepped.
  destruct (contract_application declarations unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source))) as [next|] eqn:root.
  - injection stepped as <-. eapply contract_application_reaches; eassumption.
  - destruct (contract_fix Relevant (K.read (length Γ) (trans source))) as [next|] eqn:fixed.
    + injection stepped as <-. eapply contract_fix_reaches; eassumption.
    + destruct (contract_quot declarations universes Relevant
        (K.read (length Γ) (trans source))) as [next|] eqn:quotient.
      * injection stepped as <-. eapply contract_quot_reaches; eassumption.
      * rewrite K.read_context_length in stepped.
        unfold trans_local in stepped. rewrite length_map in stepped.
        eapply contract_case_reaches; eassumption.
Qed.

Local Lemma reaches_encoded_receiver Γ raw residual next
  (plain : forall t, unlifted t -> typed_relevant (Σ := Σ) Γ t -> trans t = raw ->
    next = K.read (length Γ) (K.close (length Γ) next) /\
    reaches (Σ := Σ) Γ t residual)
  target (typed : typed_relevant (Σ := Σ) Γ target) (shape : trans target = raw) :
  next = K.read (length Γ) (K.close (length Γ) next) /\
  reaches (Σ := Σ) Γ target residual.
Proof.
  split.
  - revert typed shape. induction target; intros typed shape;
      try solve [lazymatch type of typed with
      | typed_relevant _ ?t => exact (proj1 (plain t I typed shape))
      end].
    + destruct typed as (A & r & assigned & _).
      let lifted := constr:(typed_relevant_up wfΣ _ _ _ _ _ assigned) in
      match goal with H : _ |- _ => exact (H lifted shape) end.
    + destruct typed as (A & r & assigned & _).
      let lifted := constr:(typed_relevant_upA wfΣ hInj hNorm _ _ _ _ _ assigned) in
      match goal with H : _ |- _ => exact (H lifted shape) end.
  - eapply (reaches_lifts wfΣ hInj hNorm Γ raw); [|exact typed|exact shape].
    intros t unlifted_t relevant same. exact (proj2 (plain t unlifted_t relevant same)).
Qed.

Local Lemma fix_argument_read size defs index :
  fix_argument_index (read_block size defs) index = fix_argument_index defs index.
Proof.
  unfold fix_argument_index. rewrite fix_relevance_read.
  unfold read_block. rewrite nth_error_map.
  now destruct (nth_error defs index).
Qed.

Local Lemma fix_argument_typed Γ mfix index arguments A selected argument :
  typing Σ Γ (mkApps (tFix mfix index) arguments) A ->
  fix_argument_index (map template_erased_definition mfix) index = Some selected ->
  nth_error arguments selected = Some argument ->
  typed_relevant (Σ := Σ) Γ (aa_arg argument).
Proof.
  intros checked chosen lookup.
  unfold fix_argument_index in chosen.
  destruct (template_fix_relevance (map template_erased_definition mfix) index) as [[|]|] eqn:marked;
    try discriminate.
  rewrite nth_error_map in chosen.
  destruct (nth_error mfix index) as [def|] eqn:definition; [|discriminate].
  injection chosen as <-.
  assert (unfolded : { body | unfold_fix mfix index = Some (rarg def, body) }).
  { unfold unfold_fix. rewrite definition. eexists. reflexivity. }
  destruct unfolded as [body unfolded].
  destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned sorted].
  pose proof (TemplateConversionFoundations.TemplateConversionContexts.template_fix_relevance_typed
    wfΣ hInj hNorm checked unfolded lookup assigned sorted) as mark.
  rewrite marked in mark. injection mark as mark.
  eexists _, _. split; [exact assigned|]. split; [exact sorted|].
  destruct (aa_sdom argument); cbn in *; first [reflexivity | discriminate].
Qed.

Local Lemma fix_argument_result Γ source A defs index args selected argument residual :
  typing Σ Γ source A ->
  is_relevant typing Σ Γ A ->
  AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args) ->
  fix_argument_index defs index = Some selected ->
  nth_error args selected = Some argument ->
  (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = argument ->
    reaches (Σ := Σ) Γ t residual) ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A
    (Some (Ast.tApp (Ast.tFix defs index)
      (firstn selected args ++ residual :: skipn (S selected) args))).
Proof.
  intros typed relevant decomposed chosen selected_arg reached.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A typed)
    as [normal [erased [converted plain]]].
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj).
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
  - exact relevant.
  - intros B checked _.
    assert (unlifted : match strip_lifts normal with tUp _ _ _ => False | _ => True end).
    { pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted normal) as unlifted.
      destruct (strip_lifts normal); try exact I; contradiction. }
    rewrite <- erased, <- TemplateConversionPartialSoundness.trans_strip_lifts in decomposed.
    destruct (plain_fix_origin Γ _ B defs index args checked unlifted plain decomposed)
      as [mfix [arguments [shape [-> ->]]]].
    rewrite shape in checked |- *.
    rewrite nth_error_map in selected_arg.
    destruct (nth_error arguments selected) as [app_arg|] eqn:lookup; [|discriminate].
    injection selected_arg as <-.
    pose proof (fix_argument_typed Γ mfix index arguments B selected app_arg checked chosen lookup) as rel_arg.
    destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned _].
    destruct (reached _ rel_arg eq_refl _ assigned) as [[target [target_erased target_conv]]].
    pose proof (template_spine_selected_split arguments selected app_arg lookup) as split_args.
    pose (replacement := mk_app_annot app_arg.(aa_name) app_arg.(aa_sdom) app_arg.(aa_scod)
      app_arg.(aa_dom) app_arg.(aa_cod) target).
    pose proof (ComputationalSoundness.mkApps_argument_comparison_sound wfΣ
      ltac:(rewrite <- split_args; exact checked)
      (fun T assigned => PCUICNormalSound.conversion_retype wfΣ target_conv assigned)) as whole.
    rewrite <- split_args in whole.
    apply sq. eexists. split; [|split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole]].
    rewrite trans_mkApps, map_app, <- firstn_map, skipn_map.
    cbn [replacement map aa_arg]. rewrite target_erased.
    destruct (firstn selected (map (fun a => trans (aa_arg a)) arguments)); reflexivity.
Qed.

Local Lemma quotient_argument_typed declarations universes Γ name instance arguments A selected argument :
  template_constants_translated Σ declarations ->
  typing Σ Γ (mkApps (tConst name instance) arguments) A ->
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error arguments selected = Some argument ->
  typed_relevant (Σ := Σ) Γ (aa_arg argument).
Proof.
  intros translated checked chosen lookup.
  destruct (annotated_mkApps_head checked) as [head_type head_typed].
  destruct (PCUICNormalSound.inversion_Const_parts head_typed) as [cb [declared _]].
  pose proof (fst translated name cb declared) as found.
  destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned sorted].
  assert (relevant_sort : Sort.is_sprop (aa_sdom argument) = false).
  { unfold quotient_eliminator in chosen.
    destruct (template_quot_registered universes name); [|discriminate].
    rewrite found in chosen. cbn [trans_constant_body Ast.Env.cst_quot] in chosen.
    destruct (cst_quot cb) as [kind|] eqn:tag; [|discriminate].
    destruct kind; try discriminate.
    - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 5)
        as [[|]|] eqn:mark; try discriminate.
      injection chosen as <-.
      pose proof (TemplateConversionPartialEndpoint.template_quot_relevance_typed
        wfΣ hInj hNorm QuotLift declared tag eq_refl checked lookup assigned sorted) as reflected.
      rewrite mark in reflected. destruct (aa_sdom argument);
        cbn in *; first [reflexivity|discriminate].
    - destruct (TemplatePartial.template_quot_relevance (trans_constant_body cb) instance 4)
        as [[|]|] eqn:mark; try discriminate.
      injection chosen as <-.
      pose proof (TemplateConversionPartialEndpoint.template_quot_relevance_typed
        wfΣ hInj hNorm QuotInd declared tag eq_refl checked lookup assigned sorted) as reflected.
      rewrite mark in reflected. destruct (aa_sdom argument);
        cbn in *; first [reflexivity|discriminate]. }
  eexists _, _. split; [exact assigned|]. now split.
Qed.

Local Lemma quotient_argument_origin declarations universes Γ source A name instance args selected argument :
  template_constants_translated Σ declarations ->
  typing Σ Γ source A ->
  UntypedSpineNormal.spine_plain source ->
  strip_up source = source ->
  trans source = Ast.tApp (Ast.tConst name instance) args ->
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error args selected = Some argument ->
  { arguments & { a &
    (source = mkApps (tConst name instance) arguments) *
    ((map (fun arg => trans arg.(aa_arg)) arguments = args) *
    ((nth_error arguments selected = Some a) *
    ((trans (aa_arg a) = argument) * typed_relevant (Σ := Σ) Γ (aa_arg a)))) }}%type.
Proof.
  intros translated typed plain unlifted erased chosen selected_arg.
  destruct (TemplateDeltaFreeQuotSource.constant_spine_unlifted wfΣ hNorm hInj
    Γ _ A name instance args typed unlifted plain erased) as [arguments [shape <-]].
  rewrite nth_error_map in selected_arg.
  destruct (nth_error arguments selected) as [app_arg|] eqn:lookup; [|discriminate].
  injection selected_arg as <-.
  exists arguments, app_arg.
  split; [exact shape|]. split; [reflexivity|]. split; [exact lookup|].
  split; [reflexivity|].
  eapply quotient_argument_typed; [exact translated|now rewrite <- shape|exact chosen|exact lookup].
Qed.

Local Lemma quotient_argument_result declarations universes Γ source A name instance args selected argument residual :
  template_constants_translated Σ declarations ->
  typing Σ Γ source A ->
  is_relevant typing Σ Γ A ->
  trans source = Ast.tApp (Ast.tConst name instance) args ->
  quotient_eliminator declarations universes name instance = Some selected ->
  nth_error args selected = Some argument ->
  (forall t, typed_relevant (Σ := Σ) Γ t -> trans t = argument ->
    reaches (Σ := Σ) Γ t residual) ->
  TemplateDeltaFreeSource.result (Σ := Σ) Γ source A
    (Some (Ast.tApp (Ast.tConst name instance)
      (firstn selected args ++ residual :: skipn (S selected) args))).
Proof.
  intros translated typed relevant erased chosen selected_arg reached.
  destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ A typed)
    as [normal [normal_erased [converted plain]]].
  eapply (TemplateDeltaFreeSource.result_conversion wfΣ); [exact converted|].
  eapply (TemplateDeltaFreeSteps.result_strip_lifts wfΣ hNorm hInj).
  - exact (snd (conv_typing wfΣ _ _ _ _ converted)).
  - exact relevant.
  - intros B checked _.
    assert (core_plain : UntypedSpineNormal.spine_plain (strip_lifts normal)).
    { unfold UntypedSpineNormal.spine_plain, strip_lifts.
      now rewrite UntypedSpineNormal.strip_up_strip_lifts. }
    assert (unlifted : strip_up (strip_lifts normal) = strip_lifts normal).
    { pose proof (strip_lifts_unlifted normal). destruct (strip_lifts normal); try reflexivity; contradiction. }
    rewrite <- normal_erased, <- trans_strip_lifts in erased.
    destruct (quotient_argument_origin declarations universes Γ _ B name instance args selected argument
      translated checked core_plain unlifted erased chosen selected_arg)
      as [arguments [app_arg [shape [<- [lookup [same rel_arg]]]]]].
    rewrite shape in checked |- *.
    destruct (ComputationalSoundness.annotated_mkApps_argument checked lookup) as [assigned _].
    destruct (reached _ rel_arg same _ assigned) as [[target [target_erased target_conv]]].
    pose proof (template_spine_selected_split arguments selected app_arg lookup) as split_args.
    pose (replacement := mk_app_annot app_arg.(aa_name) app_arg.(aa_sdom) app_arg.(aa_scod)
      app_arg.(aa_dom) app_arg.(aa_cod) target).
    pose proof (ComputationalSoundness.mkApps_argument_comparison_sound wfΣ
      ltac:(rewrite <- split_args; exact checked)
      (fun T assigned => PCUICNormalSound.conversion_retype wfΣ target_conv assigned)) as whole.
    rewrite <- split_args in whole.
    apply sq. eexists. split; [|split; [exact (snd (conv_typing wfΣ _ _ _ _ whole))|exact whole]].
    rewrite trans_mkApps, map_app, <- firstn_map, skipn_map.
    cbn [replacement map aa_arg]. rewrite target_erased.
    destruct (firstn selected (map (fun a => trans (aa_arg a)) arguments)); reflexivity.
Qed.

Local Lemma contract_step_reaches declarations universes unfolds Γ depth source result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated view scoped. revert source result.
  induction depth as [|depth IH]; intros source result relevant stepped;
    cbn [contract_step] in stepped;
    destruct (contract_redex declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
      (K.read (length Γ) (trans source))) as [next|] eqn:base.
  1,3: injection stepped as <-; eapply contract_redex_reaches; eassumption.
  1: discriminate stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p receiver|defs n|defs n|w|x|str|u array default A|ind n]
    eqn:erased; try discriminate stepped.
  - destruct head as
      [i|name|key xs|s|t kind A|na A B|na A b|na v A b|fn xs
      |kn u|ind u|ind n u|ci p c branches|p c|defs index|defs index|w|x|str|u array default A|ind n];
      try discriminate stepped.
    all: try solve [
      lazymatch type of erased with
      | _ = Ast.tApp ?head ?arguments =>
        change (step_spine (fun t =>
          contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.encode t))
          (K.map_free (K.name_index (length Γ)) 0 head)
          (map (K.map_free (K.name_index (length Γ)) 0) arguments) = Some result) in stepped;
        destruct arguments as [|arg rest]; [discriminate stepped|];
        cbn [step_spine map K.map_free K.map_free_step Ast.isApp] in stepped;
        try discriminate stepped;
        change (option_map (fun next => K.encode (Ast.mkApps (K.syntax next)
          (map (K.map_free (K.name_index (length Γ)) 0) (arg :: rest))))
          (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.read (length Γ) head)) = Some result) in stepped;
        assert (atomic : Ast.isApp head = false) by reflexivity;
        assert (reducible : match head with
          | Ast.tInd _ _ | Ast.tConstruct _ _ _ => False | _ => True end)
          by (exact I || (destruct depth; discriminate stepped));
        destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
          depth Relevant (K.read (length Γ) head)) as [next|] eqn:computed; [|discriminate];
        injection stepped as <-;
        eapply (encoded_spine_reaches Γ source head arg rest next);
        [exact relevant | exact erased | exact atomic | exact reducible | | reflexivity];
        intros subject typed same;
        exact (IH subject next typed ltac:(now rewrite same))
      end].
    all: try (change (None = Some result) in stepped; discriminate stepped).
    all: try solve [
      lazymatch type of erased with
      | _ = Ast.tApp (Ast.tApp _ _) ?args =>
        destruct args; discriminate stepped
      end].
    + assert (encoded_application : forall xs,
        K.syntax (K.read (length Γ) (Ast.tApp (Ast.tConst kn u) xs)) =
        Ast.tApp (Ast.tConst kn u)
          (map (K.map_free (K.name_index (length Γ)) 0) xs)).
      { reflexivity. }
      rewrite encoded_application in stepped.
      unfold step_quot_argument, step_selected_argument in stepped.
      destruct (quotient_eliminator declarations universes kn u) as [selected|] eqn:chosen; [|discriminate].
      rewrite step_argument_lookup, nth_error_map in stepped.
      destruct (nth_error args selected) as [argument|] eqn:selected_arg; [|discriminate].
      set (encode_arg := K.map_free (K.name_index (length Γ)) 0) in *.
      change (option_map (fun xs => K.encode (Ast.tApp (Ast.tConst kn u) xs))
        (option_map (fun next => firstn selected (map encode_arg args) ++ K.syntax next ::
          skipn (S selected) (map encode_arg args))
          (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.read (length Γ) argument))) = Some result) in stepped.
      destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
        depth Relevant (K.read (length Γ) argument)) as [next|] eqn:reduced; [|discriminate].
      injection stepped as <-.
      assert (read_next : next = K.read (length Γ) (K.close (length Γ) next)).
      { destruct relevant as (carrier & carrier_sort & typed & sorted & relevant_sort).
        destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ carrier typed)
          as [normal [normal_erased [converted plain]]].
        pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as normal_typed.
        destruct (UntypedSpineNormal.strip_lifts_typing normal_typed)
          as [T stripped].
        assert (core_plain : UntypedSpineNormal.spine_plain (strip_lifts normal)).
        { unfold UntypedSpineNormal.spine_plain, strip_lifts.
          now rewrite UntypedSpineNormal.strip_up_strip_lifts. }
        assert (unlifted : strip_up (strip_lifts normal) = strip_lifts normal).
        { pose proof (strip_lifts_unlifted normal).
          destruct (strip_lifts normal); try reflexivity; contradiction. }
        assert (core_erased : trans (strip_lifts normal) = Ast.tApp (Ast.tConst kn u) args).
        { now rewrite trans_strip_lifts, normal_erased, erased. }
        destruct (quotient_argument_origin declarations universes Γ _ T kn u args selected argument
          translated stripped core_plain unlifted core_erased chosen selected_arg)
          as [arguments [a [_ [_ [_ [same rel_arg]]]]]].
        rewrite <- same in reduced.
        exact (proj1 (IH _ _ rel_arg reduced)). }
      assert (read_spine :
        K.encode (Ast.tApp (Ast.tConst kn u)
          (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
            K.syntax next :: skipn (S selected) (map (K.map_free (K.name_index (length Γ)) 0) args))) =
        K.read (length Γ) (Ast.tApp (Ast.tConst kn u)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))).
      { pose proof (f_equal K.encode
          (encoded_application (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))) as encoded.
        change (K.read (length Γ) (Ast.tApp (Ast.tConst kn u)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args)) =
          K.encode (Ast.tApp (Ast.tConst kn u)
            (map encode_arg (firstn selected args ++
              K.close (length Γ) next :: skipn (S selected) args)))) in encoded.
        rewrite encoded.
        rewrite firstn_map, skipn_map, map_app. cbn [map].
        now rewrite read_next at 1. }
      fold encode_arg in read_spine. rewrite read_spine, K.close_read. split; [reflexivity|].
      destruct relevant as (carrier & carrier_sort & typed & sorted & nonproof).
      assert (carrier_relevant : is_relevant typing Σ Γ carrier).
      { exists carrier_sort. split; [exact sorted|constructor].
        destruct carrier_sort; cbn in *; first [reflexivity | discriminate]. }
      destruct (quotient_argument_result declarations universes Γ source carrier kn u args selected argument
        (K.close (length Γ) next) translated typed carrier_relevant erased chosen selected_arg)
        as [[target [target_erased [checked converted]]]].
      { intros arg rel same. rewrite <- same in reduced. exact (proj2 (IH _ _ rel reduced)). }
      intros T assigned. apply sq. exists target. split.
      * now injection target_erased.
      * exact (PCUICNormalSound.conversion_retype wfΣ converted assigned).
    + assert (encoded_block :
        K.map_free (K.name_index (length Γ)) 0 (Ast.tFix defs index) =
        Ast.tFix (read_block (length Γ) defs) index).
      { cbn [K.map_free K.map_free_step]. now rewrite Nat.add_0_r. }
      assert (encoded_fix : forall xs,
        K.syntax (K.read (length Γ) (Ast.tApp (Ast.tFix defs index) xs)) =
        Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
          (map (K.map_free (K.name_index (length Γ)) 0) xs)).
      { intro xs. change (Ast.tApp (K.map_free (K.name_index (length Γ)) 0 (Ast.tFix defs index))
          (map (K.map_free (K.name_index (length Γ)) 0) xs) =
          Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
            (map (K.map_free (K.name_index (length Γ)) 0) xs)).
        now rewrite encoded_block. }
      rewrite encoded_fix in stepped.
      unfold step_fix_argument, step_selected_argument in stepped.
      rewrite fix_argument_read in stepped.
      destruct (fix_argument_index defs index) as [selected|] eqn:chosen; [|discriminate].
      rewrite step_argument_lookup, nth_error_map in stepped.
      destruct (nth_error args selected) as [argument|] eqn:selected_arg; [|discriminate].
      set (encode_arg := K.map_free (K.name_index (length Γ)) 0) in *.
      change (option_map (fun xs => K.encode (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index) xs))
        (option_map (fun next => firstn selected (map encode_arg args) ++ K.syntax next ::
          skipn (S selected) (map encode_arg args))
          (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
            depth Relevant (K.read (length Γ) argument))) = Some result) in stepped.
      destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
        depth Relevant (K.read (length Γ) argument)) as [next|] eqn:reduced; [|discriminate].
      injection stepped as <-.
      assert (read_next : next = K.read (length Γ) (K.close (length Γ) next)).
      { destruct relevant as (carrier & carrier_sort & typed & sorted & relevant_sort).
        destruct (UntypedSpineNormal.spine_normal wfΣ hNorm hInj source Γ carrier typed)
          as [normal [normal_erased [converted plain]]].
        pose proof (snd (conv_typing wfΣ _ _ _ _ converted)) as normal_typed.
        destruct (UntypedSpineNormal.strip_lifts_typing normal_typed)
          as [T stripped].
        assert (unlifted : match strip_lifts normal with tUp _ _ _ => False | _ => True end).
        { pose proof (TemplateConversionPartialSoundness.strip_lifts_unlifted normal).
          destruct (strip_lifts normal); try exact I; contradiction. }
        assert (decomposed :
          AstUtils.decompose_app (trans (strip_lifts normal)) = (Ast.tFix defs index, args)).
        { now rewrite TemplateConversionPartialSoundness.trans_strip_lifts, normal_erased, erased. }
        destruct (plain_fix_origin Γ _ T defs index args stripped unlifted plain decomposed)
          as [mfix [arguments [shape [defs_eq args_eq]]]].
        rewrite shape in stripped.
        rewrite defs_eq in chosen.
        rewrite args_eq, nth_error_map in selected_arg.
        destruct (nth_error arguments selected) as [a|] eqn:lookup; [|discriminate].
        injection selected_arg as <-.
        exact (proj1 (IH _ _ (fix_argument_typed Γ _ _ _ _ _ _ stripped chosen lookup) reduced)). }
      assert (read_spine :
        K.encode (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
          (firstn selected (map (K.map_free (K.name_index (length Γ)) 0) args) ++
            K.syntax next :: skipn (S selected) (map (K.map_free (K.name_index (length Γ)) 0) args))) =
        K.read (length Γ) (Ast.tApp (Ast.tFix defs index)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))).
      { pose proof (f_equal K.encode
          (encoded_fix (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args))) as encoded.
        change (K.read (length Γ) (Ast.tApp (Ast.tFix defs index)
          (firstn selected args ++ K.close (length Γ) next :: skipn (S selected) args)) =
          K.encode (Ast.tApp (Ast.tFix (read_block (length Γ) defs) index)
            (map encode_arg (firstn selected args ++
              K.close (length Γ) next :: skipn (S selected) args)))) in encoded.
        rewrite encoded.
        rewrite firstn_map, skipn_map, map_app. cbn [map].
        now rewrite read_next at 1. }
      fold encode_arg in read_spine. rewrite read_spine, K.close_read. split; [reflexivity|].
      destruct relevant as (carrier & carrier_sort & typed & sorted & nonproof).
      assert (carrier_relevant : is_relevant typing Σ Γ carrier).
      { exists carrier_sort. split; [exact sorted|constructor].
        destruct carrier_sort; cbn in *; first [reflexivity | discriminate]. }
      assert (raw_shape : AstUtils.decompose_app (trans source) = (Ast.tFix defs index, args)).
      { now rewrite erased. }
      destruct (fix_argument_result Γ source carrier defs index args selected argument
        (K.close (length Γ) next) typed carrier_relevant raw_shape chosen selected_arg)
        as [[target [target_erased [checked converted]]]].
      { intros arg rel same. rewrite <- same in reduced. exact (proj2 (IH _ _ rel reduced)). }
      intros T assigned. apply sq. exists target. split.
      * now injection target_erased.
      * exact (PCUICNormalSound.conversion_retype wfΣ converted assigned).
  - change ((if relevant_case declarations ci then
      option_map (fun next => K.encode (Ast.tCase ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
        (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 branches)))
        (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
          (K.read (length Γ) c))
      else None) = Some result) in stepped.
    destruct (relevant_case declarations ci) eqn:allowed; [|discriminate stepped].
    destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
      (K.read (length Γ) c)) as [next|] eqn:reduced; [|discriminate stepped].
    injection stepped as <-.
    assert (plain : forall t, unlifted t -> typed_relevant (Σ := Σ) Γ t ->
      trans t = Ast.tCase ci p c branches ->
      next = K.read (length Γ) (K.close (length Γ) next) /\
      reaches (Σ := Σ) Γ t (Ast.tCase ci p (K.close (length Γ) next) branches)).
    { intros t unlifted_t tr same.
      destruct t as [index|var|ev es|s|s s' T|na sa sb C D|na sa sb C D body|na sb value C body D
        |na sa sb C D f a|kn u|ind u args|ind k u args|info pred receiver brs
        |proj u params sort receiver|defs index|defs index|prim|T s' f|ind n];
        try contradiction unlifted_t; try solve [cbn in same; discriminate same].
      all: try solve [cbn in same; destruct (trans f); discriminate same].
      all: try solve [cbn in same; destruct (map trans args); discriminate same].
      all: try solve [destruct prim as [? []]; discriminate same].
      injection same as info_eq pred_eq receiver_eq branches_eq. subst info.
      destruct tr as (carrier & carrier_sort & typed & sorted & relevant_sort).
      destruct (ComputationalSoundness.annotated_case_parts typed)
        as [ps [md [idecl [declared [returned [scrutinee [side checked_branches]]]]]]].
      destruct (template_view_eliminable _ _ view ci.(ci_ind) md idecl declared
        (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
        as [rawmd [rawid [[block metadata] lookup]]].
      unfold relevant_case in allowed. rewrite lookup in allowed.
      rewrite (TemplateConversionCase.template_translated_relevance _ _ _ _ _ _ metadata) in allowed.
      apply ReflectEq.eqb_eq in allowed.
      destruct (TemplateConversionPartialEndpoint.template_case_scrutinee_relevant
        wfΣ hInj hNorm declared allowed typed scrutinee) as [r [receiver_sorted [receiver_relevance]]].
      assert (receiver_relevant : typed_relevant (Σ := Σ) Γ receiver).
      { eexists _, r. split; [exact scrutinee|]. split; [exact receiver_sorted|].
        destruct r; cbn in *; first [reflexivity | discriminate]. }
      rewrite <- receiver_eq in reduced.
      destruct (IH receiver next receiver_relevant reduced) as [encoded reached].
      split; [exact encoded|].
      intros A assigned.
      destruct (reached _ scrutinee) as [[target [erasure converted]]].
      constructor. exists (tCase ci pred target brs). split.
      - cbn [trans]. now rewrite pred_eq, erasure, branches_eq.
      - eapply (ComputationalSoundness.case_scrutinee_comparison_sound wfΣ assigned).
        intros T checked. exact (PCUICNormalSound.conversion_retype wfΣ converted checked). }
    destruct (reaches_encoded_receiver Γ _ _ next plain source relevant erased) as [encoded reached].
    assert (read_case :
      K.encode (Ast.tCase ci
        (Ast.map_predicate_k id (K.map_free (K.name_index (length Γ))) 0 p)
        (K.syntax next) (Ast.map_branches_k (K.map_free (K.name_index (length Γ))) 0 branches)) =
      K.read (length Γ) (Ast.tCase ci p (K.close (length Γ) next) branches)).
    { rewrite encoded at 1. reflexivity. }
    rewrite read_case, K.close_read. split; [reflexivity|exact reached].
  - change (option_map (fun next => K.encode (Ast.tProj p (K.syntax next)))
      (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
        (K.read (length Γ) receiver)) = Some result) in stepped.
    destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ)) depth Relevant
      (K.read (length Γ) receiver)) as [next|] eqn:reduced; [|discriminate stepped].
    injection stepped as <-.
    assert (projected : forall target, typed_relevant (Σ := Σ) Γ target ->
      trans target = Ast.tProj p receiver ->
      next = K.read (length Γ) (K.close (length Γ) next) /\
      reaches (Σ := Σ) Γ target (Ast.tProj p (K.close (length Γ) next))).
    { intros target target_relevant shape.
      assert (plain : forall t, unlifted t -> typed_relevant (Σ := Σ) Γ t ->
        trans t = Ast.tProj p receiver ->
        next = K.read (length Γ) (K.close (length Γ) next) /\
        reaches (Σ := Σ) Γ t (Ast.tProj p (K.close (length Γ) next))).
      { intros t unlifted_t typed same. destruct t; try contradiction unlifted_t;
          try solve [cbn in same; discriminate same].
        all: try solve [cbn in same; destruct (trans t3); discriminate same].
        all: try solve [cbn in same; destruct (map trans args); discriminate same].
        all: try solve [match goal with p : prim_val |- _ =>
            destruct p as [? []]; cbn in same; discriminate same end].
        injection same as projection_eq receiver_eq. subst p.
        destruct typed as (carrier & carrier_sort & typed & sorted & relevant_sort).
        destruct (annotated_projection_inversion typed)
          as [md [id [cd [pd [decl [instance_ok [receiver_typed _]]]]]]].
        assert (carrier_relevant : is_relevant typing Σ Γ carrier).
        { exists carrier_sort. split; [exact sorted|].
          constructor. destruct carrier_sort; try discriminate relevant_sort; reflexivity. }
        destruct (TemplateConversionPartialEndpoint.template_projection_scrutinee_relevant
          wfΣ hInj hNorm typed carrier_relevant receiver_typed)
          as [r [receiver_sorted [receiver_relevance]]].
        assert (receiver_relevant : typed_relevant (Σ := Σ) Γ t).
        { eexists _, r. split; [exact receiver_typed|]. split; [exact receiver_sorted|].
          destruct r; cbn in *; first [reflexivity | discriminate]. }
        rewrite <- receiver_eq in reduced.
        destruct (IH t next receiver_relevant reduced) as [encoded reached].
        split; [exact encoded|now apply (reaches_proj wfΣ)]. }
        exact (reaches_encoded_receiver Γ _ _ next plain target target_relevant shape). }
    destruct (projected source relevant erased) as [encoded reached].
    assert (read_projection :
      K.encode (Ast.tProj p (K.syntax next)) =
      K.read (length Γ) (Ast.tProj p (K.close (length Γ) next))).
    { rewrite encoded at 1. reflexivity. }
    rewrite read_projection, K.close_read. split; [reflexivity|exact reached].
Qed.

Theorem contract_heads_reaches declarations universes unfolds Γ fuel source :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  reaches (Σ := Σ) Γ source
    (K.close (length Γ) (contract_heads declarations universes unfolds
      (K.read_context (trans_local Γ)) fuel Relevant (K.read (length Γ) (trans source)))).
Proof.
  intros translated view scoped. revert source.
  induction fuel as [|fuel IH]; intros source relevant; cbn [contract_heads].
  - rewrite K.close_read. apply reaches_refl.
  - destruct (contract_step declarations universes unfolds (K.read_context (trans_local Γ))
      fuel Relevant (K.read (length Γ) (trans source))) as [next|] eqn:step.
    2:{ rewrite K.close_read. apply reaches_refl. }
    destruct (contract_step_reaches declarations universes unfolds Γ fuel source next translated view scoped relevant step)
      as [encoded reached].
    eapply reaches_trans; [exact wfΣ|exact relevant|exact reached|].
    intros target typed erased. specialize (IH target typed).
    now rewrite erased, <- encoded in IH.
Qed.

Theorem reduce_head_reaches declarations universes unfolds Γ source result :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  reduce_head declarations universes unfolds (K.read_context (trans_local Γ)) Relevant
    (K.read (length Γ) (trans source)) ↦ result ->
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated view scoped relevant reduced.
  apply reduce_head_execution in reduced.
  remember (K.read (length Γ) (trans source)) as initial eqn:encoded in reduced.
  revert source relevant encoded.
  induction reduced as [subject stable|subject next residual advanced executed IH];
    intros source relevant encoded.
  - rewrite encoded, K.close_read. apply reaches_refl.
  - subst subject. unfold head_step in advanced.
    rewrite (step_receivers_agrees _ _ _ _ _
      (receiver_depth (K.syntax (K.read (length Γ) (trans source)))) (Nat.le_refl _)) in advanced.
    destruct (contract_step_reaches declarations universes unfolds Γ
      (receiver_depth (K.syntax (K.read (length Γ) (trans source)))) source next
      translated view scoped relevant advanced) as [read_next reached].
    eapply reaches_trans; [exact wfΣ|exact relevant|exact reached|].
    intros target typed erased. apply (IH target typed). now rewrite erased.
Qed.

Local Lemma join_same_erasure Γ t u : trans t = trans u ->
  TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Proof.
  intros same.
  apply (TemplateConversionPartialSoundness.template_partial_shortcut_sound wfΣ hInj hNorm).
  rewrite same. apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
Qed.

Local Lemma equal_encoding_erasure size (t u : K.term) :
  eqb_template_term (K.syntax t) (K.syntax u) = true ->
  K.close size t = K.close size u.
Proof.
  destruct t as [t], u as [u]. cbn [K.syntax]. intros same.
  apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same. now subst.
Qed.

Local Lemma join_reachable_residuals Γ left right lhs rhs :
  reaches (Σ := Σ) Γ left lhs -> reaches (Σ := Σ) Γ right rhs -> lhs = rhs ->
  TemplateConversionJoin.template_erased_join Σ Γ Γ left right.
Proof.
  intros left_run right_run same A B typed_left typed_right.
  destruct (left_run A typed_left) as [[t [et ct]]].
  destruct (right_run B typed_right) as [[u [eu cu]]].
  destruct (conv_typing wfΣ _ _ _ _ ct) as [_ typed_t].
  destruct (conv_typing wfΣ _ _ _ _ cu) as [_ typed_u].
  destruct (join_same_erasure Γ t u (eq_trans et (eq_trans same (eq_sym eu)))
    A B typed_t typed_u) as [[t' [u' [ct' [cu' equal]]]]].
  constructor. exists t', u'. split; [|split; [|exact equal]].
  - eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed_left)|exact ct|exact ct'].
  - eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed_right)|exact cu|exact cu'].
Qed.

(** The same residual test applies to values at a common carrier and
    to types at different sorts. An erased join retains both typings. *)
Local Lemma compare_heads_join declarations universes unfolds Γ fuel left right :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ left -> typed_relevant (Σ := Σ) Γ right ->
  compare_heads declarations universes unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  TemplateConversionJoin.template_erased_join Σ Γ Γ left right.
Proof.
  intros translated view scoped left_relevant right_relevant accepted.
  cbn [compare_heads] in accepted. apply Bool.orb_true_iff in accepted as [same|same].
  - apply (equal_encoding_erasure (length Γ)) in same. rewrite !K.close_read in same.
    now apply join_same_erasure.
  - eapply join_reachable_residuals.
    + eapply contract_heads_reaches; eassumption.
    + eapply contract_heads_reaches; eassumption.
    + now apply equal_encoding_erasure.
Qed.

Theorem compare_heads_sound declarations universes unfolds Γ fuel left right A s :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  scoped_local_bodies Γ ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  Sort.is_sprop s = false ->
  DeclarativeComparisonInjectivity Σ ->
  compare_heads declarations universes unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated view scoped typed_left typed_right sorted relevant comparison accepted.
  assert (left_relevant : typed_relevant (Σ := Σ) Γ left).
  { exists A, s. exact (typed_left, (sorted, relevant)). }
  assert (right_relevant : typed_relevant (Σ := Σ) Γ right).
  { exists A, s. exact (typed_right, (sorted, relevant)). }
  exact (TemplateConversionErasureCoherence.template_erased_join_conversion
    wfΣ hInj hHeads hNorm comparison
    (compare_heads_join declarations universes unfolds Γ fuel left right translated view scoped
      left_relevant right_relevant accepted) typed_left typed_right (chain_nil Σ Γ A)).
Qed.

Theorem compare_sorted_types_sound declarations universes unfolds Γ fuel left right sLeft sRight :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  typing Σ Γ left (tSort sLeft) -> typing Σ Γ right (tSort sRight) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_heads declarations universes unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ Chain Σ Γ left right ∥.
Proof.
  intros translated view typed_left typed_right comparison accepted.
  pose proof (scoped_bodies_from_context Γ
    (closed_wf_local wfΣ (typing_wf_local typed_left))) as scoped.
  assert (sort_relevant : forall t s, typing Σ Γ t (tSort s) ->
    typed_relevant (Σ := Σ) Γ t).
  { intros t s typed. exists (tSort s), (Sort.super s).
    split; [exact typed|]. split.
    - exact (type_Sort Σ Γ s (typing_wf_local typed) (PCUICWfUniverses.typing_wf_sort wfΣ typed)).
    - now destruct s. }
  exact (TemplateConversionTwoContextsShortcuts.erased_join_type_chain
    wfΣ hInj hHeads hNorm comparison
    (compare_heads_join declarations universes unfolds Γ fuel left right translated view scoped
      (sort_relevant _ _ typed_left) (sort_relevant _ _ typed_right) accepted)
    typed_left typed_right).
Qed.

Theorem compare_at_sort_sound declarations universes unfolds Γ fuel left right A s :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_at_sort declarations universes unfolds (K.read_context (trans_local Γ)) fuel s
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated view typed_left typed_right sorted comparison accepted.
  pose proof (scoped_bodies_from_context Γ
    (closed_wf_local wfΣ (typing_wf_local typed_left))) as scoped.
  unfold compare_at_sort in accepted.
  destruct (Sort.is_sprop s) eqn:proof_sort.
  - constructor. apply conv_PI; [exact typed_left|exact typed_right|].
    exists s. split; [exact sorted|].
    constructor. destruct s; try discriminate proof_sort; reflexivity.
  - eapply compare_heads_sound; eassumption.
Qed.

Theorem compare_head_residuals_sound declarations universes unfolds Γ left right A s :
  template_constants_translated Σ declarations ->
  template_environment_view Σ declarations ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_head_residuals declarations universes unfolds (K.read_context (trans_local Γ)) s
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) ↦ true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated view typed_left typed_right sorted comparison computed.
  unfold compare_head_residuals in computed.
  destruct (Sort.is_sprop s) eqn:proof_sort.
  - constructor. apply conv_PI; [exact typed_left|exact typed_right|].
    exists s. split; [exact sorted|].
    constructor. destruct s; try discriminate proof_sort; reflexivity.
  - pose proof (scoped_bodies_from_context Γ
      (closed_wf_local wfΣ (typing_wf_local typed_left))) as scoped.
    destruct (eqb_template_term
      (K.syntax (K.read (length Γ) (trans left)))
      (K.syntax (K.read (length Γ) (trans right)))) eqn:same.
    { eapply (compare_heads_sound declarations universes unfolds Γ 0).
      1-8: eassumption. cbn [compare_heads]. now rewrite same. }
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in computed as [lhs [left_run tail]].
    apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in tail as [rhs [right_run returned]].
    destruct returned as [witness returned]. specialize (returned witness).
    change (eqb_template_term (K.syntax lhs) (K.syntax rhs) = true) in returned.
    assert (left_relevant : typed_relevant (Σ := Σ) Γ left).
    { exists A, s. exact (typed_left, (sorted, proof_sort)). }
    assert (right_relevant : typed_relevant (Σ := Σ) Γ right).
    { exists A, s. exact (typed_right, (sorted, proof_sort)). }
    pose proof (join_reachable_residuals Γ left right _ _
      (reduce_head_reaches declarations universes unfolds Γ left lhs translated view scoped
        left_relevant left_run)
      (reduce_head_reaches declarations universes unfolds Γ right rhs translated view scoped
        right_relevant right_run)
      (equal_encoding_erasure (length Γ) lhs rhs returned)) as joined.
    exact (TemplateConversionErasureCoherence.template_erased_join_conversion
      wfΣ hInj hHeads hNorm comparison joined typed_left typed_right (chain_nil Σ Γ A)).
Qed.

End Soundness.

End TemplateLNKernelSubstitution.
