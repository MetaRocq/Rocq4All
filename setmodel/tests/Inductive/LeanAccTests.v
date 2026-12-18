(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICIndexedSingleton PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import ConsistencySpec SupportedSpec SupportedDec AccNExample.
From MetaRocq.SetModel Require Assumptions.

(** * A Lean-shaped accessibility predicate in [SProp]

    Checks the spec predicates (not [wf_ext]), in the style of
    [AccNExample].  Lean's [Prop] is imported as [SProp], and Lean's [Acc]
    has its point [x] both as an index of the type and as a data field of
    the constructor:

    [AccS : nat -> SProp :=
       AccS_intro : forall (x : nat) (h : forall y, ltS y x -> AccS y), AccS x]

    with large elimination ([IntoAny]).  The field [x] is relevant, so
    [constructor_fields_are_proofs] fails, but it is determined by the
    result index ([constructor_indices_cover]): the gate [plain_decl] now
    accepts the block, where the former conjunct [sprop_elim_proofs]
    rejected it.  The recursor into [nat] is a fixpoint whose head match
    has the index variable [x] as its [pindices], as the guard asks. *)

Definition i_name : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.

Definition les_kn : kername := (MPfile ["LeanAccTests"], "leS").
Definition accs_kn : kername := (MPfile ["LeanAccTests"], "AccS").
Definition steps_kn : kername := (MPfile ["LeanAccTests"], "stepS").
Definition recs_kn : kername := (MPfile ["LeanAccTests"], "AccS_rec_nat").

Definition lesT n m := tInd (mkInd les_kn 0) g_inst [n; m].
Definition ltsT y x := lesT (succ y) x.
Definition accsT x := tInd (mkInd accs_kn 0) g_inst [x].

(** [leS (n : nat) : nat -> SProp], eliminating into [SProp] only. *)
Definition les_block :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1; ind_params := [vass g_name s0 natT];
     ind_bodies :=
       [{| ind_name := "leS"; ind_indices := [vass g_name s0 natT]; ind_sort := sSProp;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoSProp;
           ind_ctors :=
             [{| cstr_name := "leS_n"; cstr_args := []; cstr_indices := [tRel 0];
                 cstr_type := g_dummy; cstr_arity := 0 |};
              {| cstr_name := "leS_S";
                 cstr_args := [vass i_name sSProp (lesT (tRel 1) (tRel 0)); vass g_name s0 natT];
                 cstr_indices := [succ (tRel 1)]; cstr_type := g_dummy; cstr_arity := 2 |}];
           ind_projs := []; ind_relevance := Irrelevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** The type [forall y, ltS y x -> AccS y] of the field [h], [x] being
    [tRel 0]. *)
Definition accs_argT :=
  tProd g_name s0 sSProp natT (tProd i_name sSProp sSProp (ltsT (tRel 0) (tRel 1)) (accsT (tRel 1))).

Definition accs_ctor :=
  {| cstr_name := "AccS_intro";
     cstr_args := [vass i_name sSProp accs_argT; vass g_name s0 natT];
     cstr_indices := [tRel 1]; cstr_type := g_dummy; cstr_arity := 2 |}.

Definition accs_block :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies :=
       [{| ind_name := "AccS"; ind_indices := [vass g_name s0 natT]; ind_sort := sSProp;
           ind_type := g_dummy; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
           ind_ctors := [accs_ctor];
           ind_projs := []; ind_relevance := Irrelevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** The shape of the block: a relevant field, recovered from the index. *)
Example accs_fields_not_proofs : constructor_fields_are_proofs accs_ctor = false.
Proof. reflexivity. Qed.

Example accs_fields_recoverable : constructor_arguments_recoverable accs_ctor = true.
Proof. vm_compute. reflexivity. Qed.

Example accs_indices_cover : constructor_indices_cover accs_ctor.
Proof. apply constructor_arguments_recoverable_spec. vm_compute. reflexivity. Qed.

Example accs_sprop_elimination : check_sprop_elimination (Some IntoAny) [accs_ctor].
Proof. exact accs_indices_cover. Qed.

(** The former gate conjunct rejects the block; the gate accepts it. *)
Example accs_not_sprop_elim_proofs : sprop_elim_proofsb accs_block = false.
Proof. vm_compute. reflexivity. Qed.

Example accs_plain_declb : plain_declb accs_kn accs_block = true.
Proof. vm_compute. reflexivity. Qed.

Example accs_supported_declb : supported_declb accs_kn accs_block = true.
Proof. vm_compute. reflexivity. Qed.

Example accs_plain_decl : plain_decl accs_kn accs_block.
Proof. apply plain_declb_spec. vm_compute. reflexivity. Qed.

Example accs_prop_block : prop_block accs_kn accs_block.
Proof. apply prop_blockb_spec. vm_compute. reflexivity. Qed.

(** [stepS x rec := match x with O => O | S k => S (rec k (leS_n (S k))) end]. *)
Definition steps_type :=
  tProd g_name s0 s0 natT
    (tProd g_name s0 s0 (tProd g_name s0 s0 natT (tProd i_name sSProp s0 (ltsT (tRel 0) (tRel 1)) natT))
       natT).
Definition steps_decl :=
  {| cst_type := steps_type;
     cst_body := Some (lam_s s0 natT (lam_s s0 g_dummy
       (tCase (mk_case_info (mkInd nat_kn 0) 0 Relevant)
          {| pparams := []; pindices := []; psort := s0; puinst := g_inst;
             pcontext := [vass g_name g_sort g_dummy]; preturn := g_dummy |} (tRel 1)
          [mk_branch [] (tConstruct (mkInd nat_kn 0) 0 g_inst []);
           mk_branch [vass g_name g_sort natT]
             (succ (app_s s0 (app_s s0 (tRel 1) (tRel 0))
                      (tConstruct (mkInd les_kn 0) 0 g_inst [succ (tRel 0)])))])));
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

(** The body of the branch for [AccS_intro x0 h]: [h] is [tRel 0], [x0] is
    [tRel 1], [a] is [tRel 2], [x] is [tRel 3] and the fixpoint is
    [tRel 4]; under [fun y r], [r] is [tRel 0] and [y] is [tRel 1]. *)
Definition accs_branch :=
  app_s s0 (app_s s0 (tConst steps_kn []) (tRel 1))
    (lam_s s0 natT (lam_s sSProp (ltsT (tRel 0) (tRel 2))
       (app_s s0 (app_s s0 (tRel 6) (tRel 1)) (app_s sSProp (app_s sSProp (tRel 2) (tRel 1)) (tRel 0))))).

Definition recs_type := tProd g_name s0 s0 natT (tProd i_name sSProp s0 (accsT (tRel 0)) natT).

(** The match into [Type] on a proof of [AccS x]: its [pindices] are the
    index variable [x] of the type of the recursive argument. *)
Definition accs_match (idx : term) :=
  tCase (mk_case_info (mkInd accs_kn 0) 0 Relevant)
    {| pparams := []; pindices := [idx]; psort := s0; puinst := g_inst;
       pcontext := [vass i_name sSProp g_dummy; vass g_name s0 natT]; preturn := natT |} (tRel 0)
    [mk_branch [vass i_name sSProp g_dummy; vass g_name s0 natT] accs_branch].

Definition accs_rec_fix (idx : term) :=
  [{| dname := g_name; dsort := s0; rarg := 1; dtype := recs_type;
      dbody := lam_s s0 natT (lam_s sSProp (accsT (tRel 0)) (accs_match idx)) |}].

Definition accs_rec_nat := accs_rec_fix (tRel 1).

Definition recs_decl :=
  {| cst_type := recs_type; cst_body := Some (tFix accs_rec_nat 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

Definition accs_env : global_env :=
  add_global_decl (add_global_decl (add_global_decl (add_global_decl (add_global_decl empty_global_env
    (nat_kn, InductiveDecl nat_block)) (les_kn, InductiveDecl les_block)) (accs_kn, InductiveDecl accs_block))
    (steps_kn, ConstantDecl steps_decl)) (recs_kn, ConstantDecl recs_decl).

(** The environment satisfies the environment predicates of
    [ConsistencySpec]. *)
Example accs_env_supportedb : only_supportedb accs_env = true.
Proof. vm_compute. reflexivity. Qed.

Example accs_env_supported : only_supported accs_env.
Proof. apply only_supportedb_spec. vm_compute. reflexivity. Qed.

(** Both the index-determined field of [accs_block] and the different
    sorts of the two mutual members in [widen_env] pass the direct check.
    Exercise the implementation and the general inclusion separately. *)
Example accs_env_direct : Assumptions.K.direct_okb accs_env = true.
Proof. vm_compute. reflexivity. Qed.

Example widen_env_direct : Assumptions.K.direct_okb widen_env = true.
Proof. vm_compute. reflexivity. Qed.

Example widen_env_direct_of_supported : Assumptions.K.direct_okb widen_env = true.
Proof. exact (Assumptions.K.A.C.M.only_supported_direct_okb _ widen_env_supported). Qed.

Example accs_env_axiom_free : axiom_free accs_env.
Proof. repeat constructor; cbn; intros _; discriminate. Qed.

Example accs_env_safe_axioms : safe_axioms accs_env.
Proof. repeat split; intros h; discriminate h. Qed.

(** The recursor passes the recursor-shaped guard: its obligations exist. *)
Example accs_rec_nat_guard : FixShape.fix_obligations accs_env accs_rec_nat <> None.
Proof. vm_compute. discriminate. Qed.

(** The guard rejects the same fixpoint when the head match is taken at
    another index than the one of the recursive argument's type. *)
Example accs_rec_wrong_index_guard :
  FixShape.fix_obligations accs_env (accs_rec_fix (succ (tRel 1))) = None.
Proof. vm_compute. reflexivity. Qed.

(** Hence the consistency statement of [ConsistencySpec] applies to this
    environment: its premises on the inductives and on the axioms hold, and
    only well-formedness of the environment remains as a premise. *)
Theorem accs_env_consistent na t :
  @wf_ext (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker)
    sprop_checker_flags structural_guard_checker (accs_env, Monomorphic_ctx) ->
  @typing sprop_checker_flags structural_guard_checker (accs_env, Monomorphic_ctx) []
    t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
  False.
Proof.
  intros hwf ht.
  exact (Assumptions.C.sprop_consistency (accs_env, Monomorphic_ctx) na t eq_refl hwf
           (SupportedTyped.only_supported_plain _ accs_env_supported) accs_env_axiom_free ht).
Qed.

(** The global theorem needs only [wf], even for this indexed singleton. *)
Example accs_env_no_false_constant :
  @wf (@pcuic_positivity_criterion sprop_checker_flags structural_guard_checker)
    sprop_checker_flags structural_guard_checker accs_env ->
  forall kn cb na sA sB, In (kn, ConstantDecl cb) accs_env.(declarations) ->
  cb.(cst_type) = tProd na sA sB (tSort sSProp) (tRel 0) -> False.
Proof.
  intros hwf kn cb na sA sB hin ht.
  exact (@Assumptions.K.direct_wf_env_no_forall_P_P sprop_checker_flags accs_env
    eq_refl hwf accs_env_direct accs_env_axiom_free kn cb na sA sB sSProp hin eq_refl ht).
Qed.
