(* Distributed under the terms of the MIT license. *)
(** Substitution and head reduction over the full kernel encoding.
    Terms and arguments retain their locally nameless variables. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import MRSquash.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Syntax Require Import PCUICClosed.
From MetaRocq.Common Require Import BasicAst config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICConversionBoundary PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Template Require AstUtils.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback
  TemplateBetaSpine TemplateConversionDeltaHeights TemplateConversionDeltaHeightSoundness
  TemplateConversionVerdicts TemplateConversionPartial TemplateConversionSplitNeutrals
  TemplateConversionSimulations TemplateConversionSplitTypes
  TemplateConversionFoundations TemplateConversion TemplateConversionPartialProofs
  TemplateNestedPositivitySoundness.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms OracleWhnfStatement OracleWhnfApp.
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
  { assert (values_length : forall ctx initial arguments output rest,
        template_context_values_outer ctx initial arguments = Some (output, rest) ->
        length output = length ctx + length initial).
    { induction ctx as [|[na value ty] tail IH]; intros initial arguments output rest result;
        cbn [template_context_values_outer TemplateBasicAst.decl_body] in result.
      - inversion result. reflexivity.
      - destruct value as [value|].
        + specialize (IH _ _ _ _ result). cbn in *. lia.
        + destruct arguments; [discriminate|].
          specialize (IH _ _ _ _ result). cbn in *. lia. }
    apply values_length in computed. now rewrite length_rev, Nat.add_0_r in computed. }
  cbn [option_map]. rewrite <- size_values, map_map.
  apply (f_equal Some (instantiate_read size values body)).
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
          option_map K.encode (TemplateDeltaHeights.projection_field projection receiver)
      | _ => None
      end
  end.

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
  | Ast.tProj projection receiver => TemplateDeltaHeights.projection_field projection receiver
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
        (TemplateDeltaHeights.projection_field p (K.map_free (K.name_index size) 0 c)) =
      option_map (K.read size) (TemplateDeltaHeights.projection_field p c)).
    rewrite projection_field_map_free. now destruct (TemplateDeltaHeights.projection_field p c).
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
Definition contract_spine declarations unfolds locals r subject :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match K.syntax subject with
      | Ast.tApp head (arg :: args) =>
          if Ast.isApp head then None
          else option_map
            (fun residual => K.encode (Ast.mkApps (K.syntax residual) (arg :: args)))
            (contract_root declarations unfolds locals r (K.encode head))
      | _ => None
      end
  end.

Definition contract_application declarations unfolds locals r subject :=
  match contract_root declarations unfolds locals r subject with
  | Some next => Some next
  | None => contract_spine declarations unfolds locals r subject
  end.

Fixpoint contract_step declarations unfolds locals (depth : nat) r subject :=
  match r with
  | Irrelevant => None
  | Relevant =>
      match contract_application declarations unfolds locals Relevant subject with
      | Some next => Some next
      | None =>
          match depth, K.syntax subject with
          | S depth, Ast.tProj projection receiver =>
              option_map (fun next => K.encode (Ast.tProj projection (K.syntax next)))
                (contract_step declarations unfolds locals depth Relevant (K.encode receiver))
          | _, _ => None
          end
      end
  end.

Fixpoint contract_heads declarations unfolds locals (fuel : nat) (r : relevance) (subject : K.term) : K.term :=
  match fuel with
  | O => subject
  | S fuel =>
      match contract_step declarations unfolds locals fuel r subject with
      | Some next => contract_heads declarations unfolds locals fuel r next
      | None => subject
      end
  end.

(** Evidence of conversion from identical residuals. A false result means
    this comparison produced no certificate. *)
Definition compare_heads declarations unfolds locals fuel r (left right : K.term) : bool :=
  match r with
  | Irrelevant => false
  | Relevant =>
      eqb_template_term (K.syntax left) (K.syntax right) ||
      eqb_template_term (K.syntax (contract_heads declarations unfolds locals fuel r left))
        (K.syntax (contract_heads declarations unfolds locals fuel r right))
  end.

(** A sorted SProp carrier is enough for proof irrelevance. No
    comparison or reduction of either proof is needed. *)
Definition compare_at_sort declarations unfolds locals fuel (s : sort) (left right : K.term) : bool :=
  if Sort.is_sprop s then true
  else compare_heads declarations unfolds locals fuel Relevant left right.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Theorem contract_head_reaches Γ source result :
  typed_relevant (Σ := Σ) Γ source ->
  contract_head Relevant (K.read (length Γ) (trans source)) = Some result ->
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros relevant stepped. rewrite contract_head_read in stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u array default A|ind n]
    eqn:erased; cbn [raw_head_contract] in stepped; try discriminate stepped.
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
  assert (source_spine : trans source = Ast.mkApps head (arg :: args)).
  { now rewrite atom_mkApps by (assumption || discriminate). }
  assert (stable : match head with
    | Ast.tInd _ _ | Ast.tConstruct _ _ _ => K.close (length Γ) next = head
    | _ => True end).
  { destruct head; try exact I; discriminate computed. }
  destruct (spine_source wfΣ hInj hNorm Γ head atomic source (arg :: args) relevant source_spine)
    as [rigid | [[h [typed erasure]]]].
  { destruct head; try contradiction; discriminate computed. }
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
  change (Some (K.encode (Ast.mkApps (K.syntax next)
    (map (K.map_free (K.name_index (length Γ)) 0) (arg :: args)))) = Some result) in stepped.
  rewrite encoded_spine in stepped. injection stepped as <-.
  rewrite K.close_read. split; [reflexivity|].
  assert (answer : OracleWhnfApp.head_answer (Σ := Σ) Γ head (K.close (length Γ) next)).
  { split; [|exact stable]. intros target target_typed target_erasure.
    exact (proj2 (head_certificate target target_typed target_erasure)). }
  exact (spine_head wfΣ hInj hNorm Γ head (K.close (length Γ) next)
    atomic answer source (arg :: args) relevant source_spine).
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

Local Lemma contract_step_reaches declarations unfolds Γ depth source result :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  contract_step declarations unfolds (K.read_context (trans_local Γ)) depth Relevant
    (K.read (length Γ) (trans source)) = Some result ->
  result = K.read (length Γ) (K.close (length Γ) result) /\
  reaches (Σ := Σ) Γ source (K.close (length Γ) result).
Proof.
  intros translated scoped. revert source result.
  induction depth as [|depth IH]; intros source result relevant stepped;
    cbn [contract_step] in stepped;
    destruct (contract_application declarations unfolds (K.read_context (trans_local Γ)) Relevant
      (K.read (length Γ) (trans source))) as [next|] eqn:base.
  1,3: injection stepped as <-; eapply contract_application_reaches; eassumption.
  1: discriminate stepped.
  destruct (trans source) as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p receiver|defs n|defs n|w|x|str|u array default A|ind n]
    eqn:erased; try discriminate stepped.
  change (option_map (fun next => K.encode (Ast.tProj p (K.syntax next)))
    (contract_step declarations unfolds (K.read_context (trans_local Γ)) depth Relevant
      (K.read (length Γ) receiver)) = Some result) in stepped.
  destruct (contract_step declarations unfolds (K.read_context (trans_local Γ)) depth Relevant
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
    assert (encoded : next = K.read (length Γ) (K.close (length Γ) next)).
    { assert (strip : forall t, typed_relevant (Σ := Σ) Γ t ->
        trans t = Ast.tProj p receiver ->
        next = K.read (length Γ) (K.close (length Γ) next)).
      { induction t; intros t_relevant same;
          try solve [lazymatch type of t_relevant with
          | typed_relevant _ ?raw => exact (proj1 (plain raw I t_relevant same))
          end].
        - destruct t_relevant as (A & r & assigned & _).
          let lifted := constr:(typed_relevant_up wfΣ _ _ _ _ _ assigned) in
          match goal with H : _ |- _ => exact (H lifted same) end.
        - destruct t_relevant as (A & r & assigned & _).
          let lifted := constr:(typed_relevant_upA wfΣ hInj hNorm _ _ _ _ _ assigned) in
          match goal with H : _ |- _ => exact (H lifted same) end. }
      exact (strip target target_relevant shape). }
    split; [exact encoded|].
    eapply (reaches_lifts wfΣ hInj hNorm Γ (Ast.tProj p receiver));
      [|exact target_relevant|exact shape].
    intros t unlifted_t typed same. exact (proj2 (plain t unlifted_t typed same)). }
  destruct (projected source relevant erased) as [encoded reached].
  assert (read_projection :
    K.encode (Ast.tProj p (K.syntax next)) =
    K.read (length Γ) (Ast.tProj p (K.close (length Γ) next))).
  { rewrite encoded at 1. reflexivity. }
  rewrite read_projection, K.close_read. split; [reflexivity|exact reached].
Qed.

Theorem contract_heads_reaches declarations unfolds Γ fuel source :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ source ->
  reaches (Σ := Σ) Γ source
    (K.close (length Γ) (contract_heads declarations unfolds
      (K.read_context (trans_local Γ)) fuel Relevant (K.read (length Γ) (trans source)))).
Proof.
  intros translated scoped. revert source.
  induction fuel as [|fuel IH]; intros source relevant; cbn [contract_heads].
  - rewrite K.close_read. apply reaches_refl.
  - destruct (contract_step declarations unfolds (K.read_context (trans_local Γ))
      fuel Relevant (K.read (length Γ) (trans source))) as [next|] eqn:step.
    2:{ rewrite K.close_read. apply reaches_refl. }
    destruct (contract_step_reaches declarations unfolds Γ fuel source next translated scoped relevant step)
      as [encoded reached].
    eapply reaches_trans; [exact wfΣ|exact relevant|exact reached|].
    intros target typed erased. specialize (IH target typed).
    now rewrite erased, <- encoded in IH.
Qed.

(** The same residual test applies to values at a common carrier and
    to types at different sorts. An erased join retains both typings. *)
Local Lemma compare_heads_join declarations unfolds Γ fuel left right :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typed_relevant (Σ := Σ) Γ left -> typed_relevant (Σ := Σ) Γ right ->
  compare_heads declarations unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  TemplateConversionJoin.template_erased_join Σ Γ Γ left right.
Proof.
  intros translated scoped left_relevant right_relevant accepted.
  assert (join_same_erasure : forall t u, trans t = trans u ->
    TemplateConversionJoin.template_erased_join Σ Γ Γ t u).
  { intros t u same.
    apply (TemplateConversionPartialSoundness.template_partial_shortcut_sound wfΣ hInj hNorm).
    rewrite same. apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive. }
  assert (equal_erasure : forall t u,
    eqb_template_term (K.syntax t) (K.syntax u) = true ->
    K.close (length Γ) t = K.close (length Γ) u).
  { intros [t] [u] equal. cbn [K.syntax] in equal.
    apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in equal. now subst. }
  cbn [compare_heads] in accepted. apply Bool.orb_true_iff in accepted as [same|same].
  - apply equal_erasure in same. rewrite !K.close_read in same.
    now apply join_same_erasure.
  - apply equal_erasure in same.
    intros A B typed_left typed_right.
    destruct (contract_heads_reaches declarations unfolds Γ fuel left translated scoped left_relevant A typed_left)
      as [[t [et ct]]].
    destruct (contract_heads_reaches declarations unfolds Γ fuel right translated scoped right_relevant B typed_right)
      as [[u [eu cu]]].
    destruct (conv_typing wfΣ _ _ _ _ ct) as [_ typed_t].
    destruct (conv_typing wfΣ _ _ _ _ cu) as [_ typed_u].
    destruct (join_same_erasure t u (eq_trans et (eq_trans same (eq_sym eu)))
      A B typed_t typed_u) as [[t' [u' [ct' [cu' equal]]]]].
    constructor. exists t', u'. split; [|split; [|exact equal]].
    + eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed_left)|exact ct|exact ct'].
    + eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed_right)|exact cu|exact cu'].
Qed.

Theorem compare_heads_sound declarations unfolds Γ fuel left right A s :
  template_constants_translated Σ declarations ->
  scoped_local_bodies Γ ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  Sort.is_sprop s = false ->
  DeclarativeComparisonInjectivity Σ ->
  compare_heads declarations unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated scoped typed_left typed_right sorted relevant comparison accepted.
  assert (left_relevant : typed_relevant (Σ := Σ) Γ left).
  { exists A, s. exact (typed_left, (sorted, relevant)). }
  assert (right_relevant : typed_relevant (Σ := Σ) Γ right).
  { exists A, s. exact (typed_right, (sorted, relevant)). }
  exact (TemplateConversionErasureCoherence.template_erased_join_conversion
    wfΣ hInj hHeads hNorm comparison
    (compare_heads_join declarations unfolds Γ fuel left right translated scoped
      left_relevant right_relevant accepted) typed_left typed_right (chain_nil Σ Γ A)).
Qed.

Theorem compare_sorted_types_sound declarations unfolds Γ fuel left right sLeft sRight :
  template_constants_translated Σ declarations ->
  typing Σ Γ left (tSort sLeft) -> typing Σ Γ right (tSort sRight) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_heads declarations unfolds (K.read_context (trans_local Γ)) fuel Relevant
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ Chain Σ Γ left right ∥.
Proof.
  intros translated typed_left typed_right comparison accepted.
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
    (compare_heads_join declarations unfolds Γ fuel left right translated scoped
      (sort_relevant _ _ typed_left) (sort_relevant _ _ typed_right) accepted)
    typed_left typed_right).
Qed.

Theorem compare_at_sort_sound declarations unfolds Γ fuel left right A s :
  template_constants_translated Σ declarations ->
  typing Σ Γ left A -> typing Σ Γ right A -> typing Σ Γ A (tSort s) ->
  DeclarativeComparisonInjectivity Σ ->
  compare_at_sort declarations unfolds (K.read_context (trans_local Γ)) fuel s
    (K.read (length Γ) (trans left)) (K.read (length Γ) (trans right)) = true ->
  ∥ convSpec0 typing Σ Γ left right A ∥.
Proof.
  intros translated typed_left typed_right sorted comparison accepted.
  pose proof (scoped_bodies_from_context Γ
    (closed_wf_local wfΣ (typing_wf_local typed_left))) as scoped.
  unfold compare_at_sort in accepted.
  destruct (Sort.is_sprop s) eqn:proof_sort.
  - constructor. apply conv_PI; [exact typed_left|exact typed_right|].
    exists s. split; [exact sorted|].
    constructor. destruct s; try discriminate proof_sort; reflexivity.
  - eapply compare_heads_sound; eassumption.
Qed.

End Soundness.

End TemplateLNKernelSubstitution.
