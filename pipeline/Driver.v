(* Distributed under the terms of the MIT license. *)
(** Extraction of the partial import, nested-check, print pipeline.

    [streamed_main] is equal to [run_unified_main]. Acceptance soundness and
    the admissible round trip are proved under a kernel certificate; no
    certificate or global termination assumption is a runtime argument.
    A completed refusal is CheckRejected. Nontermination has no verdict.

    The executable checks recursive-block shape, but not
    termination or productivity. Soundness still assumes guard correctness,
    coincidence and obligations, and the normalization/injectivity kernel
    contract. No closed certificate for the unguarded executable is claimed.
    The set-model consistency theorems apply to [structural_guard_checker],
    not to these unguarded executable verdicts.
    Rocq extraction, OCaml primitive realizations and the shell are trusted.
    Diagnostics do not change the verdict. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateExportPipeline TemplateNestedExportPipeline TemplateNestedKernel TemplateKernelViewErase
  TemplateRocqRoundtrip TemplateKernelEtaView.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateDirectUnguardedGuard.
From MetaRocq.Export Require ExportJsonEnv LeanFormat LeanTranslate ImportUnified DialectSpec LeanStream LeanAdmissible.
Import LeanTranslate(import_result(..)).
Import ImportUnified(dialect(..), detect_dialect, import_env, reprint).
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63
  ExtrOCamlFloats ExtrOCamlPString.

(** Compact trusted representation, preserving the two string constructors
    and their eliminator. The parser itself remains extracted Rocq code. *)
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".

(** Natural number literals as Zarith integers ([natlit_glue.ml]).  Each
    directive claims agreement with the Rocq definition through [N]
    ([NatLit.v]) on every input: [div x 0 = 0], [modulo x 0 = x], truncated
    [sub], [bits] is [N.size] ([Z.numbits]).  [natlit_tests.ml] compares
    them with the plain extraction of [NatLit]. [N], [positive] and [nat]
    extract as before. *)
Extract Inductive NatLit.natlit => "Z.t" [ "Natlit_glue.of_n" ] "Natlit_glue.case".
Extract Constant NatLit.to_N => "Natlit_glue.to_n".
Extract Constant NatLit.of_N => "Natlit_glue.of_n".
Extract Constant NatLit.succ => "Z.succ".
Extract Constant NatLit.add => "Z.add".
Extract Constant NatLit.sub => "Natlit_glue.sub".
Extract Constant NatLit.mul => "Z.mul".
Extract Constant NatLit.div => "Natlit_glue.div".
Extract Constant NatLit.modulo => "Natlit_glue.modulo".
Extract Constant NatLit.gcd => "Z.gcd".
Extract Constant NatLit.land => "Z.logand".
Extract Constant NatLit.lor => "Z.logor".
Extract Constant NatLit.lxor => "Z.logxor".
Extract Constant NatLit.shiftl => "Natlit_glue.shiftl".
Extract Constant NatLit.shiftr => "Natlit_glue.shiftr".
Extract Constant NatLit.pow => "Natlit_glue.pow".
Extract Constant NatLit.eqb => "Z.equal".
Extract Constant NatLit.leb => "Z.leq".
Extract Constant NatLit.pred_view => "Natlit_glue.pred_view".
Extract Constant NatLit.bits => "Natlit_glue.bits".
(** The counting markers: identities in Rocq, counters in the executable
    (diagnostics only, no effect on a verdict). *)
Extract Constant NatLit.nat_cap_declined => "Natlit_glue.cap_declined".
Extract Constant NatLit.nat_op_fired => "Natlit_glue.op_fired".

(** ** The executable *)

(** The same Template guard as the arena extraction. Recursive-block shape is
    checked; termination and productivity remain unchecked. *)
Definition executable_template_guard : TemplateGuardChecker :=
  direct_unguarded_template_guard.

(** The fused reader and original reader give the same partial pipeline. *)
Definition streamed_main {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  p_bind (LeanStream.import_env_stream s) (run_outcome_of_import sprop s).

Theorem streamed_main_equiv {tgc : TemplateGuardChecker} sprop s :
  streamed_main sprop s = run_unified_main sprop s.
Proof.
  unfold streamed_main, run_unified_main. now rewrite LeanStream.import_env_stream_spec.
Qed.

Import DialectSpec(F, spec_of, parse_d, back_d, norm_d, back_equiv_d, equiv_d).
Import ExportJsonEnv(print_env, parse_env, canon_env).
Import TemplateKernelView(kernel_env_view, kernel_env_rel).
Import TemplateKernelEtaView(env_body_rel, eta_rel).
Corollary streamed_roundtrip {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop (certificate : direct_kernel_environment_certificate sprop) s out :
  streamed_main sprop s ↦ CheckAccepted out ->
  exists d (f : F (spec_of d)) raw Σt,
    detect_dialect s = Some d /\ parse_d (spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment sprop raw ↦ Some Σt /\
    kernel_checked Σt /\
    kernel_env_rel raw Σt /\ env_body_rel eta_rel (kernel_env_view raw) Σt /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    (admitted d f = true ->
      back_d (spec_of d) f (kernel_env_view raw) = Some (norm_d (spec_of d) f) /\
      (forall Σ', back_d (spec_of d) f Σ' = Some (norm_d (spec_of d) f) ->
        back_equiv_d (spec_of d) (kernel_env_view raw) Σ') /\
      equiv_d (spec_of d) f (norm_d (spec_of d) f) /\
      decls_in_d d f (kernel_env_view raw) /\
      decls_cover_d d f (kernel_env_view raw)).
Proof.
  rewrite streamed_main_equiv. apply (run_unified_roundtrip sprop certificate).
Qed.

(** ** Bisection (diagnostics only)

    The declarations of [Σ] are newest first; [prefix Σ k] keeps the [k]
    oldest.  The binary search keeps a [lo] whose prefix is accepted (the
    empty one, at first) and a [hi] whose prefix is rejected (the whole
    environment), and returns the first rejected prefix length [k] with
    the name of its newest declaration. *)
Definition prefix (Σ : Ast.Env.global_env) (k : nat) : Ast.Env.global_env :=
  let ds := Σ.(Ast.Env.declarations) in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := skipn (#|ds| - k) ds;
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

Section Diagnostics.
Context {tgc : TemplateGuardChecker} (sprop : bool).

Definition accepts (Σ : Ast.Env.global_env) : partial bool :=
  p_bind (run_template_nested_kernel_environment sprop Σ)
    (fun result => p_ret (match result with Some _ => true | None => false end)).

Fixpoint bisect_search (Σ : Ast.Env.global_env) (steps lo hi : nat) : partial nat :=
  match steps with
  | 0 => p_ret hi
  | S steps =>
    if hi - lo <=? 1 then p_ret hi else
    let mid := Nat.div (lo + hi) 2 in
    p_bind (accepts (prefix Σ mid)) (fun accepted =>
      if accepted then bisect_search Σ steps mid hi else bisect_search Σ steps lo mid)
  end.

Definition bisect (s : string) : partial (option (nat * string)) :=
  p_bind (import_env s) (fun imported => match imported with
  | ImportOk Σ =>
    let ds := Σ.(Ast.Env.declarations) in
    p_bind (accepts Σ) (fun accepted => if accepted then p_ret None else
      p_bind (bisect_search Σ #|ds| 0 #|ds|) (fun k => p_ret (
        match nth_error ds (#|ds| - k) with
        | Some (kn, _) => Some (k, string_of_kername kn) | None => None end)))
  | _ => p_ret None
  end).

Definition explain (s : string) : partial (option (string * string * string)) :=
  p_bind (import_env s) (fun imported => match imported with
  | ImportOk Σ => p_bind (run_template_nested_kernel_environment sprop Σ) (fun checked => p_ret (
    match checked with
    | Some Σt => match ExportJsonEnv.parse_env s, LeanFormat.parse_lean s with
      | Some f, _ => DialectSpec.first_mismatch_rocq f Σt
      | None, Some f => DialectSpec.first_mismatch_lean f Σt
      | _, _ => None end
    | None => None end))
  | _ => p_ret None
  end).
End Diagnostics.

(** ** The back-translation of an accepted file (diagnostics only)

    [back_of s out]: the read-back ([DialectSpec.back_d]) of the output
    [out] of an accepted input [s], printed in the dialect of [s] (for a
    Lean input, a lean4export 3.1 file).  [out] parses to the canonical
    form of the environment [Σt] the checker returned, and the read-back
    does not see the canonical form ([DialectSpec.back_d_canon]): this is
    the read-back of [Σt]. *)
Definition back_of (s out : string) : option string :=
  match ImportUnified.detect_dialect s, ExportJsonEnv.parse_env out with
  | Some d, Some Σ =>
    let D := DialectSpec.spec_of d in
    match DialectSpec.parse_d D s with
    | Some f => option_map (DialectSpec.print_d D) (DialectSpec.back_d D f Σ)
    | None => None
    end
  | _, _ => None
  end.

(** ** What an accepted [rocq4all] file is (reported, not a verdict)

    [plain_report s]: for a [rocq4all] file [s] that parses to [f],
    [Some (types_plain f, rocq_admissible f)]: whether the checked
    environment has the declarations of [f] with their types
    ([TemplateRocqRoundtrip.rocq_decls_verbatim]), and whether it is [f]
    up to the erasure and eta at the bodies of fallback constants
    ([rocq_decls_in], [rocq_roundtrip_proved]); both are
    computed from [f] alone. *)
Definition plain_report (s : string) : option (bool * bool) :=
  match ImportUnified.detect_dialect s, ExportJsonEnv.parse_env s with
  | Some ImportUnified.DRocq, Some f => Some (types_plain f, rocq_admissible f)
  | _, _ => None
  end.

(** ** What an accepted Lean export is (reported, not a verdict)

    [lean_report s]: for a Lean export [s] that parses to [f],
    [Some (lean_admissible f)]: whether its round trip is proved
    ([TemplateLeanRoundtrip.lean_roundtrip_proved]); computed from [f]
    alone. *)
Definition lean_report (s : string) : option bool :=
  match ImportUnified.detect_dialect s, LeanFormat.parse_lean s with
  | Some ImportUnified.DLean, Some f => Some (LeanAdmissible.lean_admissible f)
  | _, _ => None
  end.

(** ** Registered [Nat] operations (diagnostics only, natlit-proto)

    The number of constants of the imported environment that carry a
    [Nat] role ([cst_nat_op]).  On literals the checker computes such a
    constant natively and never looks at its body: the shell prints a
    trust line when this is not [0] (P7).  [None] when the input does not
    import. *)
Definition nat_ops_registered (s : string) (h : defined (import_env s)) : option nat :=
  match value (import_env s) h with
  | ImportOk Σ =>
    Some #|filter (fun '(_, d) =>
      match d with
      | Ast.Env.ConstantDecl c => match c.(Ast.Env.cst_nat_op) with Some _ => true | None => false end
      | _ => false
      end) Σ.(Ast.Env.declarations)|
  | _ => None
  end.

(** ** Per-declaration survey (diagnostics only, natlit-proto)

    The verdict of [streamed_main] is about the whole environment.  To
    measure how far the checker gets on a large export, the shell's
    [--survey] imports a Lean export one top-level declaration at a time
    ([survey_import_one]), keeping the import state of the declarations
    that import and skipping the others, and then checks the imported
    environment one declaration at a time ([survey_check_one]), skipping
    the rejected ones.  The loop, the bookkeeping and the classification
    are in [main.ml].  The survey assumes the definedness of every partial
    computation it runs ([survey_defined], a proposition, erased by
    extraction), as the shell does for [streamed_main]: a run that does not
    terminate gives no line.  This is not a verdict and has no theorem. *)
From MetaRocq.Export Require LeanQuotient LeanAst LeanTranslateRun.
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheck TemplateDirectInductive.
From MetaRocq.SafeChecker Require TemplateEnvUniverses TemplateEnvWalk.
From MetaRocq.SafeChecker Require TemplateDirectNatOps.
From MetaRocq.SafeChecker Require TemplateDirectNatProbes.
From MetaRocq.SafeChecker Require TemplateNestedPositivityLinks TemplateNestedUniformPositivity.
From MetaRocq.Common Require Import Universes.
Module SurveyRetro := MetaRocq.Common.Environment.Retroknowledge.
Section Survey.
Context {tgc : TemplateGuardChecker} (sprop : bool)
  (survey_defined : forall A (p : partial A), defined p).
Import LeanTranslate LeanAst LeanQuotient.
From Stdlib Require Import FMapPositive.

Definition survey_prepare (s : string) : option (ires (list xdecl)) :=
  LeanStream.parse_resolve_lean s.

Definition survey_symbols (ds : list xdecl) : symbols := symbol_table ds.

(** The survey one record at a time: [survey_start] reads the meta line,
    [survey_record] one record and [survey_resolve] resolves it
    ([LeanStream.parse_resolve_start_spec], [LeanStream.parse_record_spec]:
    from [survey_init_ws] and [survey_init_pending], with [survey_resolve]
    as [resolve_next] ([survey_resolve_keep]), the iteration computes
    [survey_prepare] before [finish_resolve]).  By default the shell
    resolves the whole export, then imports with the symbol table of all
    declarations ([survey_symbol_add] from [survey_no_symbols];
    [LeanStream.symbol_table_fold]: as [survey_symbols]).  With
    SURVEY_STREAM=1 (N1) it imports the declarations [survey_resolved]
    gained after each record, with the symbol table of the declarations so
    far, which differs from [survey_symbols] only by later declarations, to
    which an export ordered by dependencies never refers.

    One deviation, for the survey only: a declaration record whose
    resolution fails (a mutual inductive, an unsafe declaration) is
    reported and left out ([SurveySkip]: its names, kind, whether it is a
    rejection, the message; the state before the record is kept, so its
    names stay unreserved), where [parse_resolve_lean] stops the whole
    export.  Without such a record the survey resolves as
    [parse_resolve_lean] does. *)
Definition survey_start (s : string) : option (string * string) := LeanStream.parse_resolve_start s.
Definition survey_init_ws : wf_state := wf_init.
Definition survey_init_pending : ires rstate := IOk rs_init.
Definition survey_record (ticks s : string) (ws : wf_state) : LeanStream.pr_record :=
  LeanStream.parse_record ticks s ws.

Variant survey_skip := SurveyKeep
  | SurveySkip (names : list string) (kind : string) (reject : bool) (msg : string).

Definition ldecl_name_ids (d : ldecl) : list N :=
  match d with
  | LAxiom a => [ax_name a]
  | LDef d => [def_name d]
  | LThm t => [thm_name t]
  | LOpaque o => [op_name o]
  | LQuot q => [q_name q]
  | LInductive types ctors recs => map iv_name types ++ map cv_name ctors ++ map rv_name recs
  end.
Definition ldecl_kind (d : ldecl) : string :=
  match d with
  | LAxiom _ => "axiom" | LDef _ | LOpaque _ => "def" | LThm _ => "thm"
  | LQuot _ => "quot" | LInductive _ _ _ => "ind"
  end.
Definition survey_name (st : rstate) (i : N) : string :=
  match r_name st i with IOk n => show_name n | IReject _ | IDecline _ => "?" end.

Definition survey_resolve (pending : ires rstate) (l : lline) : ires rstate * survey_skip :=
  match pending, l with
  | IOk st, LDecl d =>
    match r_line_s st l with
    | IOk st' => (IOk st', SurveyKeep)
    | IReject m => (pending, SurveySkip (map (survey_name st) (ldecl_name_ids d)) (ldecl_kind d) true m)
    | IDecline m => (pending, SurveySkip (map (survey_name st) (ldecl_name_ids d)) (ldecl_kind d) false m)
    end
  | _, _ => (LeanStream.resolve_next pending l, SurveyKeep)
  end.

Lemma survey_resolve_keep pending l p :
  survey_resolve pending l = (p, SurveyKeep) -> p = LeanStream.resolve_next pending l.
Proof.
  unfold survey_resolve. intros h.
  destruct pending as [st|m|m]; [destruct l as [i r|i r|i r|d]|..]; try (now inversion h).
  cbn [LeanStream.resolve_next]. destruct (r_line_s st (LDecl d)); now inversion h.
Qed.

Definition survey_resolved (pending : ires rstate) : list xdecl :=
  match pending with IOk st => rs_decls st | IReject _ | IDecline _ => [] end.
Definition survey_no_symbols : symbols := KernameMap.empty _.
Definition survey_symbol_add (m : symbols) (d : xdecl) : symbols := LeanStream.symbol_add m d.

Definition survey_init : istate := st_init.

(** [step_nested] rather than [step]: it delegates to [step] on ordinary
    recursors, and builds the nested recursors ([import_step]'s other path). *)
Definition survey_import_one (syms : symbols) (st : istate) (d : xdecl) : ires istate :=
  value (translator_pfix (step_nested syms) (CImport st [d])) (survey_defined _ _).

Definition survey_env (st : istate) : Ast.Env.global_env :=
  match import_of_ires (IOk st) with
  | ImportOk Σ => Σ
  | _ => {| Ast.Env.universes := ContextSet.empty; Ast.Env.declarations := [];
            Ast.Env.retroknowledge := SurveyRetro.empty |}
  end.

Definition xdecl_names (d : xdecl) : list string :=
  map show_name match d with
  | XDConst c => [xc_name c]
  | XDQuot q => [xq_name q]
  | XDInd i => xi_name i :: map xk_name (xi_ctors i) ++ map xrec_name (xi_recs i)
  end.

(** The constants an expression mentions, with repetitions, by an
    accumulator (the expressions are trees: shared subterms are visited
    once per occurrence). *)
(** The constant names an expression mentions, in the order of their
    first occurrence (left to right).  The walk follows the export DAG:
    a shared node ([XShared]) already visited contributes nothing more,
    which drops only repeated names (the first occurrences keep their
    order, so [first_failed] answers as on the unshared tree). *)
Fixpoint xexpr_refs_dag (e : xexpr) (s : PositiveMap.t unit * list lean_name) : PositiveMap.t unit * list lean_name :=
  match e with
  | XConst n _ => (fst s, n :: snd s)
  | XApp f a => xexpr_refs_dag a (xexpr_refs_dag f s)
  | XLam _ a b | XPi _ a b => xexpr_refs_dag b (xexpr_refs_dag a s)
  | XLet _ a v b => xexpr_refs_dag b (xexpr_refs_dag v (xexpr_refs_dag a s))
  | XProj tn _ x => xexpr_refs_dag x (fst s, tn :: snd s)
  | XShared u x =>
    let p := N.succ_pos u in
    match PositiveMap.find p (fst s) with
    | Some _ => s
    | None => xexpr_refs_dag x (PositiveMap.add p tt (fst s), snd s)
    end
  | _ => s
  end.

(** Whether an expression contains a natural number literal and whether
    it contains a string literal (over the DAG, as [xexpr_refs_dag]). *)
Fixpoint xexpr_lits_dag (e : xexpr) (s : PositiveMap.t unit * (bool * bool)) : PositiveMap.t unit * (bool * bool) :=
  match e with
  | XNat _ => (fst s, (true, snd (snd s)))
  | XStr _ => (fst s, (fst (snd s), true))
  | XApp f a => xexpr_lits_dag f (xexpr_lits_dag a s)
  | XLam _ a b | XPi _ a b => xexpr_lits_dag a (xexpr_lits_dag b s)
  | XLet _ a v b => xexpr_lits_dag a (xexpr_lits_dag v (xexpr_lits_dag b s))
  | XProj _ _ x => xexpr_lits_dag x s
  | XShared u x =>
    let p := N.succ_pos u in
    match PositiveMap.find p (fst s) with
    | Some _ => s
    | None => xexpr_lits_dag x (PositiveMap.add p tt (fst s), snd s)
    end
  | _ => s
  end.

Definition xdecl_exprs (d : xdecl) : list xexpr :=
  match d with
  | XDConst c => xc_type c :: match xc_body c with Some b => [b] | None => [] end
  | XDQuot q => [xq_type q]
  | XDInd i => xi_type i :: map xk_type (xi_ctors i) ++
      flat_map (fun r => xrec_type r :: map xru_rhs (xrec_rules r)) (xi_recs i)
  end.

Definition xdecl_refs (d : xdecl) : list string :=
  map show_name (List.rev (snd (fold_left (fun s e => xexpr_refs_dag e s) (xdecl_exprs d)
    (PositiveMap.empty unit, [])))).

(** Which literal kinds the declaration mentions directly: "nat", "str",
    "nat,str" or "". *)
Definition xdecl_lits (d : xdecl) : string :=
  match snd (fold_left (fun s e => xexpr_lits_dag e s) (xdecl_exprs d) (PositiveMap.empty unit, (false, false))) with
  | (true, true) => "nat,str"
  | (true, false) => "nat"
  | (false, true) => "str"
  | (false, false) => ""
  end.

Definition survey_ires_msg {A} (r : ires A) : option (bool * string) :=
  match r with IOk _ => None | IReject m => Some (true, m) | IDecline m => Some (false, m) end.

(** The step of the environment check for one declaration, over the
    checked declarations' [fenv] (the environment check's input); the survey
    keeps it next to its list. *)
Definition survey_check_one (univs : ContextSet.t) (retro : SurveyRetro.t)
    (fe : TemplateFenv.fenv) (kn : kername) (raw : Ast.Env.global_decl) :
    option Ast.Env.global_decl :=
  value (direct_global_declaration sprop (direct_completed_guard template_recursive_guard)
    (TemplateNestedPositivityLinks.nested_inductive sprop template_recursive_guard TemplateNestedUniformPositivity.template_uniform_positivity_check)
    univs retro fe kn raw)
    (survey_defined _ _).

(** The references of [LeanTranslateRun.term_refs], with an accumulator:
    [term_refs] appends, which is quadratic on the long [Nat.succ] chains
    the importer makes of natural number literals (a literal 100000 took
    longer than the survey's timeout). *)
Fixpoint survey_term_refs (t : Ast.term) (acc : list kername) : list kername :=
  match t with
  | Ast.tConst k _ => k :: acc
  | Ast.tInd i _ => inductive_mind i :: acc
  | Ast.tConstruct i _ _ => inductive_mind i :: acc
  | Ast.tApp f xs => survey_term_refs f (fold_right survey_term_refs acc xs)
  | Ast.tProd _ a b | Ast.tLambda _ a b | Ast.tCast a _ b => survey_term_refs a (survey_term_refs b acc)
  | Ast.tLetIn _ v a b => survey_term_refs v (survey_term_refs a (survey_term_refs b acc))
  | Ast.tCase _ _ c brs => survey_term_refs c (fold_right (fun b acc => survey_term_refs (Ast.bbody b) acc) acc brs)
  | Ast.tProj _ c => survey_term_refs c acc
  | Ast.tFix mfix _ | Ast.tCoFix mfix _ =>
    fold_right (fun d acc => survey_term_refs (TemplateBasicAst.dtype d) (survey_term_refs (TemplateBasicAst.dbody d) acc)) acc mfix
  | _ => acc
  end.

Definition context_refs (ctx : Ast.Env.context) (acc : list kername) : list kername :=
  fold_right (fun d acc => survey_term_refs (TemplateBasicAst.decl_type d)
    match TemplateBasicAst.decl_body d with Some b => survey_term_refs b acc | None => acc end) acc ctx.

(** The constants and inductive types a kernel declaration mentions, with
    repetitions. *)
Definition global_decl_refs (d : Ast.Env.global_decl) : list kername :=
  match d with
  | Ast.Env.ConstantDecl c => survey_term_refs (Ast.Env.cst_type c)
      match Ast.Env.cst_body c with Some b => survey_term_refs b [] | None => [] end
  | Ast.Env.InductiveDecl m => context_refs (Ast.Env.ind_params m)
      (fold_right (fun b acc => survey_term_refs (Ast.Env.ind_type b)
        (fold_right (fun c acc => survey_term_refs (Ast.Env.cstr_type c) acc) acc (Ast.Env.ind_ctors b)))
        [] (Ast.Env.ind_bodies m))
  end.

(** The kind of a top-level Lean declaration, for the survey's table. *)
Definition xdecl_kind (d : xdecl) : string :=
  match d with
  | XDConst c => if xc_theorem c then "thm" else
      match xc_body c with Some _ => "def" | None => "axiom" end
  | XDInd _ => "ind"
  | XDQuot _ => "quot"
  end.

(** The kernel declarations of an import state (newest first) and the
    universes and retroknowledge of its environment. *)
Definition survey_decls (st : istate) : Ast.Env.global_declarations := st_decls st.
Definition survey_univs (st : istate) : ContextSet.t := Ast.Env.universes (survey_env st).
Definition survey_retro (st : istate) : SurveyRetro.t := Ast.Env.retroknowledge (survey_env st).

Definition global_decl_kind (d : Ast.Env.global_decl) : string :=
  match d with
  | Ast.Env.ConstantDecl c => match Ast.Env.cst_body c with Some _ => "const" | None => "const-ax" end
  | Ast.Env.InductiveDecl _ => "ind"
  end.

(** The checker gives no message when it refuses a declaration.  The
    survey's reason is the first of the tests of [direct_global_declaration]
    that fails, recomputed (freshness, the universe declaration), and
    otherwise which kind of declaration the checker refused: coarse, but
    a function of the input alone. *)
Definition survey_check_reason (univs : ContextSet.t) (retro : SurveyRetro.t)
    (decls : Ast.Env.global_declarations) (kn : kername) (raw : Ast.Env.global_decl) : string :=
  if negb (direct_freshb kn decls) then "check: name not fresh"
  else if TemplateEnvUniverses.on_udecl_dec univs (TemplateEnvWalk.raw_universes_decl raw) then
    match raw with
    | Ast.Env.ConstantDecl c =>
      match direct_registered_tags retro kn with
      | [] =>
        match Ast.Env.cst_quot c, Ast.Env.cst_body c with
        | Some _, _ => "check: quotient declaration"
        | None, Some _ => "check: constant with body"
        | None, None => "check: constant without body"
        end
      | _ => "check: primitive shape"
      end
    | Ast.Env.InductiveDecl _ => "check: inductive declaration"
    end
  else "check: universe declaration".

(** The diagnostic verification of a [Nat]-tagged constant's body against
    its equation set ([TemplateDirectNatOps], natlit S8): reported by
    [--verify-ops] and in the survey summary, never part of a verdict. *)
Definition survey_verify_op (univs : ContextSet.t) (retro : SurveyRetro.t)
    (decls : Ast.Env.global_declarations) (kn : kername) (r : NatLit.nat_role) :
    TemplateDirectNatOps.nat_op_verdict :=
  value (TemplateDirectNatOps.direct_nat_op_verify univs retro decls kn r) (survey_defined _ _).

(** The same for an E-role of an equation set (natlit S8b, prototype: the
    E-roles are found by Lean name). *)
Definition survey_verify_erole (univs : ContextSet.t) (retro : SurveyRetro.t)
    (decls : Ast.Env.global_declarations) (e : TemplateDirectNatOps.nat_erole) :
    TemplateDirectNatOps.nat_op_verdict :=
  value (TemplateDirectNatOps.direct_nat_erole_verify univs retro decls e) (survey_defined _ _).

(** The [i]-th line of the S8b conversion probes
    ([TemplateDirectNatProbes]): [--probe-conv], diagnostic only. *)
Definition survey_probe_line (univs : ContextSet.t) (retro : SurveyRetro.t)
    (decls : Ast.Env.global_declarations) (i : nat) : option string :=
  value (TemplateDirectNatProbes.probe_line univs retro decls i) (survey_defined _ _).

End Survey.
