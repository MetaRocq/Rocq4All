(* Distributed under the terms of the MIT license. *)
(** * StagedAgree.v — urp-u8staged: the engines' environment agreement (WP-U7h route A)

    The value engines' proofs assumed the completed translation
    [trans_global_decls Σ.1.(declarations) = Some declarations].  During
    constructor checking the environment is staged: the block under check is
    on top of the environment as [InductiveDecl (arities_decl md)] (urp's
    [arities_env]; Rocq's kernel likewise pushes the block's arities before
    checking the constructors), whose bodies have [ind_kelim = None] and so no
    Template translation.  [env_agree Σd declarations] is the agreement the
    engines' proofs now assume: either the completed translation, or a
    pending block on top of an environment whose completed translation is
    [declarations] (the engine sees the completed prefix, the pending
    inductives are unknown names to it: rigid heads with no declaration).

    Deviation from U7h §2 (1) (the [∃ ds, staged_declarations_translation …
    ∧ declarations = staged_completed_view ds] form): the head-only shape is
    the only one urp's checker builds ([stage_arities]), it is
    kernel-faithful, and its facts about [declarations] alone come from the
    completed prefix.  The staged comparator ([ValueEngines]) recognises the
    shape ([staged_engine_view]) and declines on any other.

    The leaves: forward lookups ([agree_lookup_fwd]: a completed declaration
    or the pending block), reverse lookups ([agree_lookup_back]), and the
    environment lemmas of urp's [TemplateConversionEnvironment] restated
    ([agree_declared_constant], [agree_declared_constructor],
    [agree_declared_inductive] under [ind_kelim <> None], and the dichotomy
    [agree_declared_inductive_sum]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateStagedEnvironment
  TemplateConversionEnvironmentModel.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The agreement *)

Definition env_agree (Σd : global_declarations) (declarations : Ast.Env.global_declarations) : Type :=
  (trans_global_decls Σd = Some declarations) +
  { kn : kername & { md : mutual_inductive_body & { rest : global_declarations &
     (Σd = (kn, InductiveDecl (arities_decl md)) :: rest) × (trans_global_decls rest = Some declarations) } } }.

Definition agree_trans {Σd declarations} (translated : trans_global_decls Σd = Some declarations) :
  env_agree Σd declarations := inl translated.

(** The completed prefix: the environment the engine sees, with what was
    dropped ([pre]: nothing or the pending block). *)
Lemma agree_prefix {Σd declarations} (agree : env_agree Σd declarations) :
  { pre : global_declarations & { rest : global_declarations &
    (Σd = pre ++ rest) × (trans_global_decls rest = Some declarations) ×
    ((pre = []) + { kn & { md & pre = [(kn, InductiveDecl (arities_decl md))] } }) } }.
Proof.
  destruct agree as [translated|(kn & md & rest & -> & translated)].
  - exists [], Σd. split; [reflexivity|split; [exact translated|left; reflexivity]].
  - exists [(kn, InductiveDecl (arities_decl md))], rest.
    split; [reflexivity|split; [exact translated|right; exists kn, md; reflexivity]].
Qed.

(** ** The staged translation of urp's checker *)

(** The completed declarations of a staged list, if all are completed. *)
Fixpoint staged_unstage (ds : template_staged_declarations) : option Ast.Env.global_declarations :=
  match ds with
  | [] => Some []
  | (kn, template_completed d) :: ds => option_map (cons (kn, d)) (staged_unstage ds)
  | (_, template_pending _) :: _ => None
  end.

(** What the staged engines compare in: the completed declarations below a
    pending block on top, or of a completed list; [None] otherwise. *)
Definition staged_engine_view (ds : template_staged_declarations) : option Ast.Env.global_declarations :=
  match ds with
  | (_, template_pending _) :: rest => staged_unstage rest
  | _ => staged_unstage ds
  end.

Lemma staged_unstage_translation Σd ds raw :
  staged_declarations_translation Σd ds -> staged_unstage ds = Some raw -> trans_global_decls Σd = Some raw.
Proof.
  intros translated. induction translated as [|[name d] [rname r] Σd ds [same head] tail ih] in raw |- *.
  - cbn. intros e. injection e as <-. reflexivity.
  - cbn in same. subst rname. cbn [staged_unstage].
    destruct r as [rd|s]; [|discriminate].
    destruct (staged_unstage ds) as [rest|] eqn:er; cbn [option_map]; [|discriminate].
    intros e. injection e as <-. inversion head as [d' raw' erased|]; subst.
    unfold trans_global_decls. cbn [map map_option_out fst snd]. rw erased.
    unfold trans_global_decls in ih. rw (ih rest eq_refl). reflexivity.
Qed.

Lemma arities_decl_idem md : arities_decl (arities_decl md) = arities_decl md.
Proof.
  unfold arities_decl at 1. cbn [ind_finite ind_npars ind_params ind_bodies ind_universes ind_variance arities_decl].
  rw map_map. reflexivity.
Qed.

Lemma staged_engine_view_agree Σd ds raw :
  staged_declarations_translation Σd ds -> staged_engine_view ds = Some raw -> env_agree Σd raw.
Proof.
  intros translated. pose proof (full := translated).
  destruct translated as [|[name d] [rname r] Σd ds [same head] tail].
  - cbn. intros e. injection e as <-. left. reflexivity.
  - cbn in same. subst rname. destruct r as [rd|s].
    + intros view. left. exact (staged_unstage_translation _ _ _ full view).
    + cbn [staged_engine_view]. intros view.
      destruct d as [cb|m].
      * exfalso. inversion head.
      * right. exists name, m, Σd. split; [|exact (staged_unstage_translation _ _ _ tail view)].
        inversion head as [|md e]; subst. now rw arities_decl_idem.
Qed.

(** urp's staged environment of a block's constructor checking has the view. *)
Lemma staged_unstage_completed raw : staged_unstage (stage_completed raw) = Some raw.
Proof. induction raw as [|[kn d] raw ih]; [reflexivity|]. cbn. now rw ih. Qed.

Lemma staged_engine_view_arities raw kn s : staged_engine_view (stage_arities raw kn s) = Some raw.
Proof. exact (staged_unstage_completed raw). Qed.

(** The inductive of a typed match has an eliminator. *)
Definition case_kelim {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {Γ ci p c brs T md id} (typed : typing Σ Γ (tCase ci p c brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id) : id.(ind_kelim) <> None :=
  template_typed_case_eliminable wfΣ Γ ci p c brs T md id typed declared.

(** ** Lookups *)

Section Lookups.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (agree : env_agree Σ.1.(PCUICEnvironment.declarations) declarations).

Lemma agree_pending_fresh kn md rest :
  Σ.1.(PCUICEnvironment.declarations) = (kn, InductiveDecl (arities_decl md)) :: rest ->
  lookup_global rest kn = None.
Proof.
  intros e. destruct wfΣ as [_ decls]. rw e in decls.
  inversion decls as [|rest' kn' d' _ data]; subst.
  apply lookup_global_None. apply fresh_global_iff_not_In. exact (kn_fresh _ _ _ _ _ _ data).
Qed.

Lemma agree_lookup_fwd kn d : lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d ->
  {rd : Ast.Env.global_decl & (trans_global_decl kn d = Some rd) * (template_lookup declarations kn = Some rd)} +
  {md : mutual_inductive_body & (d = InductiveDecl (arities_decl md)) * (template_lookup declarations kn = None)}.
Proof.
  intros found. destruct agree as [translated|(kp & md & rest & e & translated)].
  - left. exact (template_lookup_translated_some _ _ _ _ translated found).
  - pose proof (fresh := agree_pending_fresh _ _ _ e).
    rw e in found. cbn [lookup_global fst snd] in found.
    destruct (eqb_specT kn kp) as [->|different].
    + right. injection found as <-. exists md. split; [reflexivity|].
      rw (template_lookup_translated _ _ kp translated) fresh. reflexivity.
    + left. exact (template_lookup_translated_some _ _ _ _ translated found).
Qed.

Lemma agree_lookup_back kn rd : template_lookup declarations kn = Some rd ->
  {d : global_decl & (lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d) * (trans_global_decl kn d = Some rd)}.
Proof.
  intros found. destruct agree as [translated|(kp & md & rest & e & translated)].
  - rw (template_lookup_translated _ _ kn translated) in found.
    destruct (lookup_global _ kn) as [d|]; [|discriminate]. exists d. split; [reflexivity|exact found].
  - pose proof (fresh := agree_pending_fresh _ _ _ e).
    rw (template_lookup_translated _ _ kn translated) in found.
    destruct (lookup_global rest kn) as [d|] eqn:old; [|discriminate].
    exists d. split; [|exact found]. rw e. cbn [lookup_global fst snd].
    destruct (eqb_specT kn kp) as [->|different]; [congruence|exact old].
Qed.

(** The lookup equation of the completed translation, for the names the
    engine knows. *)
Lemma agree_lookup_known kn rd : template_lookup declarations kn = Some rd ->
  template_lookup declarations kn =
    match lookup_global Σ.1.(PCUICEnvironment.declarations) kn with Some d => trans_global_decl kn d | None => None end.
Proof.
  intros found. destruct (agree_lookup_back _ _ found) as [d [source erased]]. now rw found source erased.
Qed.

Lemma agree_declared_constant kn cb :
  declared_constant Σ kn cb ->
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb)).
Proof.
  intro declared.
  pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  change (lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some (ConstantDecl cb)) in found.
  destruct (agree_lookup_fwd _ _ found) as [[rd [erased lookup]]|[md [same _]]]; [|discriminate].
  cbn [trans_global_decl] in erased. injection erased as <-. exact lookup.
Qed.

(** The pending block's bodies. *)
Lemma agree_arities_body md0 i id :
  nth_error (arities_decl md0).(ind_bodies) i = Some id ->
  { id0 & (nth_error md0.(ind_bodies) i = Some id0) * (id = arities_body id0) }.
Proof.
  cbn [arities_decl ind_bodies]. rw nth_error_map.
  destruct (nth_error (ind_bodies md0) i) as [id0|]; [|discriminate].
  intros e. injection e as <-. exists id0. split; reflexivity.
Qed.

Definition agree_pending_inductive ind md id :=
  (id.(ind_kelim) = None) * (id.(ind_ctors) = []) * (id.(ind_projs) = []) *
  (template_lookup declarations ind.(inductive_mind) = None) *
  (template_inductive declarations ind = None) *
  { md0 & md = arities_decl md0 }.

Lemma pending_inductive_none {ind md id} : agree_pending_inductive ind md id -> template_inductive declarations ind = None.
Proof. intros pending. exact pending.1.2. Qed.
Lemma pending_lookup_none {ind md id} :
  agree_pending_inductive ind md id -> template_lookup declarations ind.(inductive_mind) = None.
Proof. intros pending. exact pending.1.1.2. Qed.
Lemma pending_no_kelim {ind md id} : agree_pending_inductive ind md id -> id.(ind_kelim) = None.
Proof. intros pending. exact pending.1.1.1.1.1. Qed.
Lemma pending_no_ctors {ind md id} : agree_pending_inductive ind md id -> id.(ind_ctors) = [].
Proof. intros pending. exact pending.1.1.1.1.2. Qed.
Lemma pending_no_projs {ind md id} : agree_pending_inductive ind md id -> id.(ind_projs) = [].
Proof. intros pending. exact pending.1.1.1.2. Qed.

Lemma agree_declared_inductive_sum {ind md id} (declared : declared_inductive Σ ind md id) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}} +
  agree_pending_inductive ind md id.
Proof.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as found.
  destruct found as [block selected].
  destruct (agree_lookup_fwd _ _ block) as [[rd [erased lookup]]|[md0 [same lookup]]].
  - left. cbn [trans_global_decl] in erased.
    destruct (trans_minductive_body _ md) as [rmd|] eqn:eblock; [|discriminate].
    injection erased as <-.
    pose proof (bodies := eblock). unfold trans_minductive_body in bodies.
    destruct (map_option_out _) as [bs|] eqn:components; [|discriminate].
    inversion bodies; subst rmd.
    destruct (template_translated_nth _ _ _ _ _ components selected) as [rid [nth one]].
    eexists; exists rid. split; [split; [first [exact eblock|reflexivity]|exact one]|].
    unfold template_inductive. rw lookup. cbn. rw nth. reflexivity.
  - right. injection same as ->.
    destruct (agree_arities_body _ _ _ selected) as [id0 [_ ->]].
    split; [|exists md0; reflexivity].
    split; [|unfold template_inductive; now rw lookup].
    split; [|exact lookup]. cbn. repeat split.
Qed.

(** A declared inductive the engine finds is completed. *)
Lemma agree_declared_inductive_found {ind md id} (declared : declared_inductive Σ ind md id)
  (found : template_inductive declarations ind <> None) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}}.
Proof.
  destruct (agree_declared_inductive_sum declared) as [result|pending]; [exact result|].
  exfalso. exact (found pending.1.2).
Qed.

Lemma agree_declared_inductive {ind md id} (declared : declared_inductive Σ ind md id)
  (eliminable : id.(ind_kelim) <> None) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}}.
Proof.
  destruct (agree_declared_inductive_sum declared) as [found|pending]; [exact found|].
  exfalso. apply eliminable. exact pending.1.1.1.1.1.
Qed.

Lemma agree_declared_constructor {ind k md id cd}
  (declared : declared_constructor Σ (ind, k) md id cd) :
  {rmd : Ast.Env.mutual_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (template_constructor declarations ind k = Some (rmd,
      trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd))}.
Proof.
  destruct declared as [inductive constructor].
  destruct (agree_declared_inductive_sum inductive) as [[rmd [rid [[block body] lookup]]]|pending].
  - exists rmd. split; [exact block|]. unfold template_constructor. rw lookup.
    rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor.
    reflexivity.
  - exfalso. rw pending.1.1.1.1.2 in constructor. destruct k; discriminate.
Qed.

(** The inductive of a typed match is completed (its [ind_kelim] is
    present, [template_typed_case_eliminable]). *)
Lemma agree_case_inductive {Γ ci p c brs T md id} (typed : typing Σ Γ (tCase ci p c brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ci.(ci_ind) = Some (rmd, rid))}}.
Proof. exact (agree_declared_inductive declared (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared)). Qed.

(** The inductive of a declared constructor (or projection) is completed. *)
Lemma agree_constructor_inductive {ind k md id cd} (declared : declared_constructor Σ (ind, k) md id cd) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}}.
Proof.
  destruct (agree_declared_inductive_sum (proj1 declared)) as [result|pending]; [exact result|].
  exfalso. pose proof (proj2 declared) as selected. cbn in selected. rw pending.1.1.1.1.2 in selected.
  destruct k; discriminate.
Qed.

(** The inductive of a declared inductive with a constructor is completed. *)
Lemma agree_inductive_ctors {ind md id} (declared : declared_inductive Σ ind md id)
  (nonempty : id.(ind_ctors) <> []) :
  {rmd : Ast.Env.mutual_inductive_body & {rid : Ast.Env.one_inductive_body &
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) *
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) *
    (template_inductive declarations ind = Some (rmd, rid))}}.
Proof.
  destruct (agree_declared_inductive_sum declared) as [result|pending]; [exact result|].
  exfalso. exact (nonempty (pending_no_ctors pending)).
Qed.

(** The kernel's [declared_inductive] of a name the engine found. *)
Lemma agree_inductive_back ind rmd rid :
  template_inductive declarations ind = Some (rmd, rid) ->
  {md : mutual_inductive_body & {id : one_inductive_body &
    declared_inductive Σ ind md id ×
    (trans_minductive_body ind.(inductive_mind) md = Some rmd) ×
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid)}}.
Proof.
  unfold template_inductive.
  destruct (template_lookup declarations ind.(inductive_mind)) as [rd|] eqn:found; [|discriminate].
  destruct (agree_lookup_back _ _ found) as [d [source erased]].
  destruct rd as [c|rmd']; [discriminate|].
  destruct (nth_error _ _) as [rid'|] eqn:nth; [|discriminate].
  intros e. injection e as <- <-.
  destruct d as [cb|md]; cbn [trans_global_decl] in erased; [discriminate|].
  destruct (trans_minductive_body _ md) as [rmd|] eqn:eblock; [|discriminate].
  injection erased as <-.
  pose proof (bodies := eblock). unfold trans_minductive_body in bodies.
  destruct (map_option_out _) as [bs|] eqn:components; [|discriminate].
  inversion bodies; subst. cbn [Ast.Env.ind_bodies] in nth.
  destruct (staged_translated_nth_inv _ _ _ _ _ components nth) as [id [selected one]].
  exists md, id. split; [|split; [exact eblock|exact one]].
  apply declared_inductive_from_gen. split; [exact source|exact selected].
Qed.
End Lookups.

(** ** The completed prefix as an environment

    The environment the engine sees: well formed (a suffix of a well-formed
    environment), with the completed translation, and it declares every
    eliminable (or inhabited) inductive of [Σ] as [Σ] does. *)
Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (agree : env_agree Σ.1.(PCUICEnvironment.declarations) declarations).

Definition agree_rest : global_declarations :=
  match agree with
  | inl _ => Σ.1.(PCUICEnvironment.declarations)
  | inr (existT _ (existT _ (existT rest _))) => rest
  end.

Definition agree_prefix_global : global_env :=
  {| PCUICEnvironment.universes := Σ.1.(PCUICEnvironment.universes);
     PCUICEnvironment.declarations := agree_rest;
     PCUICEnvironment.retroknowledge := Σ.1.(PCUICEnvironment.retroknowledge) |}.

Lemma agree_rest_shape :
  (Σ.1.(PCUICEnvironment.declarations) = agree_rest) +
  { kn & { md & Σ.1.(PCUICEnvironment.declarations) = (kn, InductiveDecl (arities_decl md)) :: agree_rest } }.
Proof.
  unfold agree_rest. destruct agree as [t|(kn & md & rest & e & t)]; [left; reflexivity|].
  right. exists kn, md. exact e.
Qed.

Lemma agree_prefix_translated :
  trans_global_decls agree_prefix_global.(PCUICEnvironment.declarations) = Some declarations.
Proof. unfold agree_prefix_global, agree_rest. cbn. destruct agree as [t|(kn & md & rest & e & t)]; exact t. Qed.

Lemma agree_prefix_in x : In x agree_prefix_global.(PCUICEnvironment.declarations) -> In x Σ.1.(PCUICEnvironment.declarations).
Proof.
  cbn. destruct agree_rest_shape as [e|[kn [md e]]]; rw e; [auto|]. intros inside. right. exact inside.
Qed.

Lemma agree_prefix_wf : wf agree_prefix_global.
Proof.
  destruct wfΣ as [univs decls]. split; [exact univs|]. cbn.
  destruct agree_rest_shape as [e|[kn [md e]]]; rw e in decls; [exact decls|].
  inversion decls. assumption.
Qed.

Lemma agree_prefix_inductive ind md id :
  declared_inductive Σ.1 ind md id -> (id.(ind_kelim) <> None) + (id.(ind_ctors) <> []) ->
  declared_inductive agree_prefix_global ind md id.
Proof.
  intros [inside selected] completed. split; [|exact selected].
  unfold declared_minductive in *. cbn.
  destruct agree_rest_shape as [e|[kn [md0 e]]]; rw e in inside; [exact inside|].
  destruct inside as [same|inrest]; [|exact inrest].
  exfalso. injection same as _ e2. subst md.
  destruct (agree_arities_body _ _ _ selected) as [id0 [_ ->]].
  destruct completed as [k|c]; [apply k|apply c]; reflexivity.
Qed.
End Prefix.

(** A hypothesis computed through a lookup of the pending block is
    contradictory: the engine declines there ([None]). *)
Ltac agree_pending_contra_in H n l :=
  first [ rw n in H | rw l in H | (cbn in H; first [rw n in H | rw l in H]) ];
  cbn in H; first [discriminate H | congruence].
Ltac agree_pending_contra pending :=
  let n := fresh "none" in let l := fresh "none" in
  pose proof (pending_inductive_none pending) as n; pose proof (pending_lookup_none pending) as l;
  match goal with H : _ |- _ => agree_pending_contra_in H n l end.
