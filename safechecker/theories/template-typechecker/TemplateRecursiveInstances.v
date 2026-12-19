(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICTyping
  PCUICGuardSpecification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance PCUICToTemplateRecArgs.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateBlockReadback
  TemplateIndCheck.
From Stdlib Require Import ssreflect ssrbool.

Import PCUICEnvironment.

Fixpoint template_check_recursive_instances (kn : kername) (u : Instance.t) (t : Ast.term) : bool :=
  let check := template_check_recursive_instances kn u in
  match t with
  | Ast.tInd ind ui => negb (eqb kn ind.(inductive_mind)) || eqb ui u
  | Ast.tCast value _ ty => check value && check ty
  | Ast.tStr _ _ expansion => check expansion
  | Ast.tEvar _ args => forallb check args
  | Ast.tProd _ A B | Ast.tLambda _ A B => check A && check B
  | Ast.tLetIn _ value A body => check value && check A && check body
  | Ast.tApp f args => check f && forallb check args
  | Ast.tCase _ p discr branches =>
    forallb check p.(Ast.pparams) &&
    (match p.(Ast.pinvert) with Some indices => forallb check indices | None => true end) &&
    check p.(Ast.preturn) && check discr && forallb (fun b => check b.(Ast.bbody)) branches
  | Ast.tProj _ value => check value
  | Ast.tFix defs _ | Ast.tCoFix defs _ => forallb (TemplateBasicAst.test_def check check) defs
  | Ast.tArray _ values default ty => forallb check values && check default && check ty
  | _ => true
  end.

Lemma template_check_recursive_instances_mkApps kn u t args :
  template_check_recursive_instances kn u (Ast.mkApps t args) =
  template_check_recursive_instances kn u t && forallb (template_check_recursive_instances kn u) args.
Proof.
  destruct args as [|a args].
  - cbn [Ast.mkApps]. now rw andb_true_r.
  - destruct t; cbn [Ast.mkApps template_check_recursive_instances]; try reflexivity.
    rw forallb_app. now rw andb_assoc.
Qed.

(** Erasure preserves the universe check on the retained syntax. *)
Lemma template_check_recursive_instances_trans kn u t :
  template_check_recursive_instances kn u (trans t) = check_recursive_instances kn u t.
Proof.
  induction t using term_forall_list_ind;
    cbn [trans check_recursive_instances template_check_recursive_instances];
    rw ?template_check_recursive_instances_mkApps;
    cbn [template_check_recursive_instances]; autorewrite with map.
  all: try match goal with p : prim_val |- _ => destruct p as [tag []] end.
  all: cbn in *; autorewrite with map;
    unfold test_def, TemplateBasicAst.test_def in *; cbn in *;
    repeat match goal with h : tCasePredProp _ _ _ |- _ => destruct h as [? [? ?]] end;
    unfold tCaseBrsProp, tFixProp in *.
  all: repeat first [reflexivity | assumption |
    match goal with
    | |- andb _ _ = andb _ _ => apply f_equal2
    | |- forallb _ ?xs = forallb _ ?xs =>
      eapply All_forallb_eq_forallb; [eassumption|]; intros ? h; cbn in h; intuition
    end | rw andb_true_r].
  - exact p0.2.
  - eapply All_forallb_eq_forallb; [exact X.2.2|]. intros x h. exact h.
  - exact X.2.1.
  - exact X.1.
Qed.

(** Open the mutual references before checking the entire constructor type. *)
Definition template_recursive_instances_are_abstract kn (raw : Ast.Env.mutual_inductive_body) :=
  let ninds := #|raw.(Ast.Env.ind_bodies)| in
  let u := Instance.of_level_instance (abstract_instance raw.(Ast.Env.ind_universes)) in
  forallb (fun body => forallb (fun ctor =>
    template_check_recursive_instances kn u
      (name_inductive_block kn ninds 0 u ctor.(Ast.Env.cstr_type))) body.(Ast.Env.ind_ctors))
    raw.(Ast.Env.ind_bodies).

Lemma template_block_recursive_instances_trans kn md raw
    (erased : trans_minductive_body kn md = Some raw) :
  (template_recursive_instances_are_abstract kn raw = true ->
    recursive_instances_are_abstract kn md) *
  (recursive_instances_are_abstract kn md ->
    template_recursive_instances_are_abstract kn raw = true).
Proof.
  unfold template_recursive_instances_are_abstract, recursive_instances_are_abstract.
  assert (universes : raw.(Ast.Env.ind_universes) = md.(ind_universes)).
  { unfold trans_minductive_body in erased.
    destruct (map_option_out _); [now inversion erased|discriminate]. }
  rw (TemplateConversionBlock.template_translated_block_length _ _ _ erased) universes.
  cbn beta. fold (abstract_ind_instance md).
  assert (related : All2 (fun body rawbody => Box (trans_one_ind_body kn #|md.(ind_bodies)|
        #|md.(ind_params)| (abstract_ind_instance md) body = Some rawbody))
        md.(ind_bodies) raw.(Ast.Env.ind_bodies)).
  { unfold trans_minductive_body in erased.
    destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
    injection erased as <-. cbn.
    exact (All2_map_left' _ _ _ _ (map_option_Some _ _ _ translated)). }
  set (ninds := #|md.(ind_bodies)|) in *. clearbody ninds.
  induction related as [|body rawbody bodies rawbodies [translated] related ih].
  - split; constructor.
  - cbn [forallb].
    rw (template_translated_inductive_constructors _ _ _ _ _ _ translated) forallb_map.
    assert (check : forallb (fun ctor =>
        template_check_recursive_instances kn (abstract_ind_instance md)
          (name_inductive_block kn ninds 0 (abstract_ind_instance md)
            (trans_constructor_body kn ninds #|md.(ind_params)| (abstract_ind_instance md)
              ctor).(Ast.Env.cstr_type))) body.(ind_ctors) =
      forallb (fun ctor => check_recursive_instances kn (abstract_ind_instance md) ctor.(cstr_type))
        body.(ind_ctors)).
    { apply forallb_ext. intro ctor. cbn [trans_constructor_body].
      now rw name_abstract_trans template_check_recursive_instances_trans. }
    rewrite check.
    destruct ih as [sound_tail complete_tail].
    split.
    + move/andP => [checked_head checked_tail]. constructor.
      * exact (forallb_All _ _ checked_head).
      * exact (sound_tail checked_tail).
    + intro checked. inversion checked as [|? ? checked_head checked_tail]; subst.
      apply/andP. split; [|exact (complete_tail checked_tail)].
      clear check checked.
      induction checked_head as [|ctor ctors valid rest ih]; cbn.
      * reflexivity.
      * now rewrite valid ih.
Qed.

(** Final formation checks shared by the direct and nested checkers. *)
Definition template_inductive_formation_okb kn raw :=
  (template_variance_okb raw && template_rec_args_independentb kn raw) &&
    template_recursive_instances_are_abstract kn raw.

Lemma template_inductive_formation_complete {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {Σ : global_env_ext} kn md raw
    (valid : on_inductive (lift_typing typing) Σ kn md)
    (erased : trans_minductive_body kn md = Some raw) :
  template_inductive_formation_okb kn raw = true.
Proof.
  unfold template_inductive_formation_okb.
  rw (template_variance_okb_trans _ _ _ erased)
    (onVariance valid : pcuic_inductive_variance_ok kn md = true)
    (template_rec_args_independentb_trans _ _ _ erased)
    (onRecArgsIndependent valid : ind_rec_args_independent kn md = true).
  exact (snd (template_block_recursive_instances_trans kn md raw erased)
    (on_inductive_recursive_instances valid)).
Qed.
