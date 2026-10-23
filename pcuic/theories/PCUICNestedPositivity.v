(* Distributed under the terms of the MIT license. *)
(** * Strict positivity with nested inductive containers

    This is a declarative extension, not a replacement for [positive_cstr]
    in the typing rules. A nesting step inspects a previously declared,
    single-body, non-indexed container. It abstracts its recursive head BEFORE
    substituting the actual parameters, just as [kernel/indtypes.ml] does. This distinction
    is essential for [list (list I)]: the list introduced by a parameter must
    not be confused with a recursive reference in list's own constructors.

    A fresh named head represents Rocq's temporary local inductive variable.
    Uniform recursive parameters are checked and removed by abstraction;
    every remaining argument (a non-uniform parameter) must be
    free of the block being defined. Indexed families, including equality,
    are deliberately excluded even where Rocq accepts them.
    No variance oracle or axiom is used.
    As with the existing judgment, uses are intended in a well-formed prefix
    environment, with separately checked constructor typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** Abstraction checks a candidate uniform prefix in the ORIGINAL constructor,
    before actual parameters can hide a non-uniform recursive call. The list
    [parameters] is expressed in [Γ], and lifted under each product. *)
Inductive abstract_nested_constructor (Σ : global_env_ext)
    (owner marker : inductive) (u : Instance.t) (nrec : nat) :
    list term -> context -> term -> term -> Type :=
| anc_closed parameters Γ t :
    no_ind_occ owner.(inductive_mind) t ->
    abstract_nested_constructor Σ owner marker u nrec parameters Γ t t
| anc_recursive parameters Γ args :
    All2 (positivity_red Σ Γ) (firstn nrec args) parameters ->
    All (no_ind_occ owner.(inductive_mind)) args ->
    abstract_nested_constructor Σ owner marker u nrec parameters Γ
      (tInd owner u args) (tInd marker u (skipn nrec args))
| anc_inductive parameters Γ ind v args args' :
    ind.(inductive_mind) <> owner.(inductive_mind) ->
    All2 (abstract_nested_constructor Σ owner marker u nrec parameters Γ) args args' ->
    abstract_nested_constructor Σ owner marker u nrec parameters Γ
      (tInd ind v args) (tInd ind v args')
| anc_product parameters Γ na sA sB A B A' B' :
    abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
    abstract_nested_constructor Σ owner marker u nrec
      (map (lift 1 0) parameters) (vass na sA A :: Γ) B B' ->
    abstract_nested_constructor Σ owner marker u nrec parameters Γ
      (tProd na sA sB A B) (tProd na sA sB A' B')
| anc_reduction parameters Γ t reduct abstracted :
    positivity_red Σ Γ t reduct ->
    abstract_nested_constructor Σ owner marker u nrec parameters Γ reduct abstracted ->
    abstract_nested_constructor Σ owner marker u nrec parameters Γ t abstracted.

(** Eliminate parameter lets once, retaining only parameter assumptions. *)
Definition nested_constructor_source kn md body cd :=
  expand_lets md.(ind_params)
    (it_mkProd_or_LetIn cd.(cstr_args) body.(ind_sort)
      (cstr_concl kn md 0 cd)).

Definition nested_constructor_instance u (parameters : list term) abstracted :=
  subst (List.rev parameters) 0 (subst_instance u abstracted).

(** Markers are not declarations: their heads stand for recursive positions
    of containers currently being inspected. They carry no actual parameters,
    since those were removed by [anc_recursive]. *)
Definition nesting_head := (inductive * Instance.t)%type.

Inductive nested_positive_argument (Σ : global_env_ext) (kn : kername)
    (md : mutual_inductive_body) : list nesting_head -> context -> term -> Type :=
| npa_closed heads Γ t :
    no_block_occ kn Γ t -> nested_positive_argument Σ kn md heads Γ t
| npa_recursive heads Γ args ind body :
    #|args| = ind_realargs body -> All (no_block_occ kn Γ) args ->
    mdecl_at_i kn md body ind ->
    nested_positive_argument Σ kn md heads Γ
      (tInd ind (abstract_ind_instance md) args)
| npa_product heads Γ na sA sB A B :
    no_block_occ kn Γ A ->
    nested_positive_argument Σ kn md heads (vass na sA A :: Γ) B ->
    nested_positive_argument Σ kn md heads Γ (tProd na sA sB A B)
| npa_let heads Γ na s b A B T :
    nested_positive_argument Σ kn md heads Γ (subst [b] 0 B) ->
    nested_positive_argument Σ kn md heads Γ (tLetIn na s b A B T)
| npa_reduction heads Γ t reduct :
    positivity_red Σ Γ t reduct ->
    nested_positive_argument Σ kn md heads Γ reduct ->
    nested_positive_argument Σ kn md heads Γ t
| npa_head heads Γ ind u args :
    In (ind, u) heads -> All (no_block_occ kn Γ) args ->
    nested_positive_argument Σ kn md heads Γ (tInd ind u args)
| npa_nested heads Γ ind u args container body nrec marker :
    declared_inductive Σ ind container body ->
    container.(ind_bodies) = [body] ->
    body.(ind_indices) = [] ->
    ind.(inductive_ind) = 0 ->
    ind.(inductive_mind) <> kn ->
    container.(ind_npars) = context_assumptions container.(ind_params) ->
    nrec <= container.(ind_npars) ->
    #|args| = ind_realargs body ->
    All (no_block_occ kn Γ) (skipn nrec args) ->
    closedn #|Γ| (tInd ind u args) ->
    lookup_env Σ marker.(inductive_mind) = None ->
    marker.(inductive_mind) <> kn -> marker.(inductive_ind) = 0 ->
    All (fun head => marker.(inductive_mind) <> (fst head).(inductive_mind)) heads ->
    All (no_ind_occ marker.(inductive_mind)) args ->
    All (fun cd =>
      no_ind_occ marker.(inductive_mind)
        (nested_constructor_source ind.(inductive_mind) container body cd) *
      (∑ abstracted,
        abstract_nested_constructor Σ ind marker (abstract_ind_instance container) nrec
          (firstn nrec (to_extended_list (smash_context [] container.(ind_params))))
          (smash_context [] container.(ind_params))
          (nested_constructor_source ind.(inductive_mind) container body cd) abstracted *
        nested_positive_container Σ kn md ((marker, u) :: heads) Γ marker u
          (nested_constructor_instance u (firstn container.(ind_npars) args) abstracted)))
      body.(ind_ctors) ->
    nested_positive_argument Σ kn md heads Γ (tInd ind u args)
with nested_positive_container (Σ : global_env_ext) (kn : kername)
    (md : mutual_inductive_body) :
    list nesting_head -> context -> inductive -> Instance.t -> term -> Type :=
| npc_conclusion heads Γ marker u args :
    All (no_block_occ kn Γ) args ->
    nested_positive_container Σ kn md heads Γ marker u (tInd marker u args)
| npc_product heads Γ marker u na sA sB A B :
    nested_positive_argument Σ kn md heads Γ A ->
    nested_positive_container Σ kn md heads (vass na sA A :: Γ) marker u B ->
    nested_positive_container Σ kn md heads Γ marker u (tProd na sA sB A B)
| npc_let heads Γ marker u na s b A B T :
    nested_positive_container Σ kn md heads Γ marker u (subst [b] 0 B) ->
    nested_positive_container Σ kn md heads Γ marker u (tLetIn na s b A B T)
| npc_reduction heads Γ marker u t reduct :
    positivity_red Σ Γ t reduct ->
    nested_positive_container Σ kn md heads Γ marker u reduct ->
    nested_positive_container Σ kn md heads Γ marker u t.

(** Public argument condition: temporary heads are introduced only by
    the nesting rule, never supplied by a caller. *)
Definition nested_positive_cstr_arg Σ kn md Γ t :=
  nested_positive_argument Σ kn md [] Γ t.

(** The public constructor condition starts with no temporary heads. *)
Inductive nested_positive_constructor Σ kn md i Γ : term -> Type :=
| npc_outer_conclusion args :
    All (no_block_occ kn Γ) args ->
    nested_positive_constructor Σ kn md i Γ
      (tInd (mkInd kn i) (abstract_ind_instance md) args)
| npc_outer_product na sA sB A B :
    nested_positive_argument Σ kn md [] Γ A ->
    nested_positive_constructor Σ kn md i (vass na sA A :: Γ) B ->
    nested_positive_constructor Σ kn md i Γ (tProd na sA sB A B)
| npc_outer_let na s b A B T :
    nested_positive_constructor Σ kn md i Γ (subst [b] 0 B) ->
    nested_positive_constructor Σ kn md i Γ (tLetIn na s b A B T).

Theorem positive_argument_is_nested Σ kn md Γ t :
  positive_cstr_arg Σ kn md Γ t ->
  forall heads, nested_positive_argument Σ kn md heads Γ t.
Proof.
  induction 1; intro heads.
  - now apply npa_closed.
  - eapply npa_recursive; eassumption.
  - now apply npa_let.
  - eapply npa_product; [eassumption|apply IHX].
  - eapply npa_reduction; [eassumption|apply IHX].
Qed.

Theorem positive_constructor_is_nested Σ kn md i Γ t :
  positive_cstr Σ kn md i Γ t -> nested_positive_constructor Σ kn md i Γ t.
Proof.
  induction 1.
  - now apply npc_outer_conclusion.
  - now apply npc_outer_let.
  - eapply npc_outer_product; [now apply positive_argument_is_nested|assumption].
Qed.
