(* Distributed under the terms of the MIT license. *)
(** * Extraction of the import, check, print pipeline

    The executable runs [streamed_main], proved equal to
    [TemplateExportPipeline.unified_main], whose
    checker is the direct kernel checker
    ([TemplateDirectKernelEnvironment.check_template_kernel_environment]).
    Like that checker, [unified_main] takes the guard checkers as
    parameters, [gc : GuardChecker] (the PCUIC guard condition and fixpoint
    obligations) and [tgc : TemplateGuardChecker] (the Template guard the
    checker runs), the flag [sprop] (the shell's [--sprop], the default:
    [true], SProp and no Prop; [--prop]: [false], Prop and no SProp), the
    certificate [direct_kernel_environment_certificate sprop], and the
    definedness of [import_env s] (partial because the translation of a
    Lean export may not terminate).  The certificate and the definedness
    are propositions, erased by extraction: the extracted [unified_main]
    takes the guard checkers, [sprop] and the input, and evaluates
    [(import_env s).value __]; a run that does not terminate gives no
    verdict.  Both dialects are read ([ImportUnified.import_env]: a
    [rocq4all] file or a Lean export, detected by its meta line).

    [unified_main_sound] is its specification.  What it trusts beyond the
    Rocq theorem:

    - the certificate [direct_kernel_environment_certificate sprop], which
      the theorem assumes and the executable never builds: checker flags
      [cf] with [use_sprop = sprop], the correctness of the PCUIC guard
      ([PCUICGuardSpecification.GuardCheckerCorrect]), the coincidence of the
      Template guard with it ([TemplateGuardCoincide], for fixpoints and
      cofixpoints; the kernel's syntactic restrictions on recursive blocks
      are not part of it: [template_recursive_guard] decides them with a
      proof, [TemplateRecursiveWellformed]), its fixpoint obligation
      soundness ([TemplateGuardObligations]), and
      [direct_kernel_assumptions]: [Property1], [DeepNormalizationIn] and
      [DeclarativeComparisonInjectivity] of every well-formed environment;
    - the guard: the shell passes [accept_all_guard] and
      [direct_unguarded_template_guard], as the arena extraction does.
      The syntactic [wf_fixpoint]/[wf_cofixpoint] restrictions are checked
      ([template_recursive_guard]); termination and productivity are not.
      At this pair the coincidence is [direct_unguarded_guard_coincide] and
      the obligations [direct_unguarded_guard_obligations]; the rest of the
      certificate above is still assumed: no closed normalization
      certificate for this unguarded kernel is claimed. The set-model consistency theorems apply to
      [structural_guard_checker], not to these executable verdicts;
    - Rocq's extraction, the OCaml realizations of [bool], [list], [option],
      [byte] (as [char]) and of the primitive integers, floats and strings,
      and the shell [main.ml], which converts OCaml strings to bytestrings.

    The other entry points have no theorem and cannot accept: [reprint]
    prints a file back in its dialect ([ImportUnified.reprint]),
    [detect_dialect] serves the shell's [--rocq]/[--lean], [bisect] locates
    the first declaration whose prefix the checker rejects, [explain] the
    first declaration whose normal forms differ, for the shell's
    [--explain] ([DialectSpec.first_mismatch_rocq], [first_mismatch_lean]),
    [back_of] prints the back-translation of an accepted file,
    [plain_report] computes, for a [rocq4all] file, the two properties of
    the input on which the conclusions of [unified_roundtrip_rocq]
    depend ([types_plain], [rocq_admissible]), and [lean_report], for a
    Lean export, the property on which those of [unified_roundtrip_lean]
    depend ([lean_admissible]); the shell reports them on acceptance, as
    a remark, not as a verdict.

    [Inputs.v] holds the test inputs and the extraction command. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateExportPipeline TemplateKernelViewErase TemplateRocqRoundtrip.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICUncheckedGuard TemplateDirectUnguardedGuard.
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

(** The same guard pair as the arena extraction. Recursive-block shape is
    checked; termination and productivity remain unchecked. *)
Definition executable_guard : GuardChecker := accept_all_guard.
Definition executable_template_guard : TemplateGuardChecker :=
  direct_unguarded_template_guard.

(** The optimized reader has exactly the original entry point's result;
    the kernel checker and read-back validation are unchanged. *)
Definition streamed_main {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool)
    (certificate : direct_kernel_environment_certificate sprop) (s : string)
    (h : defined (LeanStream.import_env_stream s)) : checker_outcome :=
  outcome_of_import sprop certificate s (value (LeanStream.import_env_stream s) h).

Theorem streamed_main_equiv {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop certificate s h h' : streamed_main sprop certificate s h = unified_main sprop certificate s h'.
Proof.
  unfold streamed_main, unified_main. f_equal.
  apply value_cong. apply LeanStream.import_env_stream_spec.
Qed.

(** [unified_roundtrip] for the entry point the executable runs. *)
Corollary streamed_roundtrip {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  streamed_main sprop certificate s h = CheckAccepted out ->
  exists d (f : DialectSpec.F (DialectSpec.spec_of d)) raw Σt,
    detect_dialect s = Some d /\ DialectSpec.parse_d (DialectSpec.spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    check_template_kernel_environment sprop raw certificate = Some Σt /\
    kernel_checked Σt /\
    Σt = TemplateKernelView.kernel_env_view raw /\
    out = ExportJsonEnv.print_env Σt /\ ExportJsonEnv.parse_env out = Some (ExportJsonEnv.canon_env Σt) /\
    reprint out = Some out /\
    (admitted d f = true ->
      DialectSpec.back_d (DialectSpec.spec_of d) f Σt = Some (DialectSpec.norm_d (DialectSpec.spec_of d) f) /\
      (forall Σ', DialectSpec.back_d (DialectSpec.spec_of d) f Σ' = Some (DialectSpec.norm_d (DialectSpec.spec_of d) f) ->
        DialectSpec.back_equiv_d (DialectSpec.spec_of d) Σt Σ') /\
      DialectSpec.equiv_d (DialectSpec.spec_of d) f (DialectSpec.norm_d (DialectSpec.spec_of d) f) /\
      decls_in_d d f Σt /\
      decls_cover_d d f Σt).
Proof.
  assert (h' : defined (import_env s)) by (rewrite <- LeanStream.import_env_stream_spec; exact h).
  rewrite (streamed_main_equiv sprop certificate s h h'). apply unified_roundtrip.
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
Context {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool)
  (certificate : direct_kernel_environment_certificate sprop).

Definition accepts (Σ : Ast.Env.global_env) : bool :=
  match check_template_kernel_environment sprop Σ certificate with
  | Some _ => true
  | None => false
  end.

Fixpoint bisect_search (Σ : Ast.Env.global_env) (steps lo hi : nat) : nat :=
  match steps with
  | 0 => hi
  | S steps =>
    if hi - lo <=? 1 then hi
    else
      let mid := Nat.div (lo + hi) 2 in
      if accepts (prefix Σ mid) then bisect_search Σ steps mid hi
      else bisect_search Σ steps lo mid
  end.

Definition bisect (s : string) (h : defined (import_env s)) : option (nat * string) :=
  match value (import_env s) h with
  | ImportOk Σ =>
    let ds := Σ.(Ast.Env.declarations) in
    if accepts Σ then None
    else
      let k := bisect_search Σ #|ds| 0 #|ds| in
      match nth_error ds (#|ds| - k) with
      | Some (kn, _) => Some (k, string_of_kername kn)
      | None => None
      end
  | _ => None
  end.

(** ** Comparing normal forms (diagnostics only)

    The checker is run again as in [bisect], and the normal forms of the
    input and of the environment the checker returned are compared
    declaration by declaration ([DialectSpec.first_mismatch_rocq],
    [DialectSpec.first_mismatch_lean]): [(name, input, checked)] for the
    first that differs, or for Lean input the declaration that does not
    read back, [None] when they agree (or the input is not accepted). *)
Definition explain (s : string) (h : defined (import_env s)) :
    option (string * string * string) :=
  match value (import_env s) h with
  | ImportOk Σ =>
    match check_template_kernel_environment sprop Σ certificate with
    | Some Σt =>
      match ExportJsonEnv.parse_env s, LeanFormat.parse_lean s with
      | Some f, _ => DialectSpec.first_mismatch_rocq f Σt
      | None, Some f => DialectSpec.first_mismatch_lean f Σt
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.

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
    up to the erasure ([rocq_decls_in], [rocq_roundtrip_proved]); both are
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
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheck TemplateDirectInductiveCheck.
From MetaRocq.SafeChecker Require TemplateEnvUniverses TemplateEnvWalk.
From MetaRocq.SafeChecker Require TemplateDirectNatOps.
From MetaRocq.SafeChecker Require TemplateDirectNatProbes.
From MetaRocq.Common Require Import Universes.
Module SurveyRetro := MetaRocq.Common.Environment.Retroknowledge.
Section Survey.
Context {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool)
  (survey_defined : forall A (p : partial A), defined p).
Import LeanTranslate LeanAst LeanQuotient.

Definition survey_prepare (s : string) : option (ires (list xdecl)) :=
  LeanStream.parse_resolve_lean s.

Definition survey_symbols (ds : list xdecl) : symbols := symbol_table ds.

Definition survey_init : istate := st_init.

Definition survey_import_one (syms : symbols) (st : istate) (d : xdecl) : ires istate :=
  value (translator_pfix (step syms) (CImport st [d])) (survey_defined _ _).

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
Fixpoint xexpr_refs (e : xexpr) (acc : list lean_name) : list lean_name :=
  match e with
  | XConst n _ => n :: acc
  | XApp f a => xexpr_refs f (xexpr_refs a acc)
  | XLam _ a b | XPi _ a b => xexpr_refs a (xexpr_refs b acc)
  | XLet _ a v b => xexpr_refs a (xexpr_refs v (xexpr_refs b acc))
  | XProj tn _ s => tn :: xexpr_refs s acc
  | _ => acc
  end.

(** Whether an expression contains a natural number literal and whether
    it contains a string literal. *)
Fixpoint xexpr_lits (e : xexpr) (acc : bool * bool) : bool * bool :=
  match e with
  | XNat _ => (true, snd acc)
  | XStr _ => (fst acc, true)
  | XApp f a => xexpr_lits f (xexpr_lits a acc)
  | XLam _ a b | XPi _ a b => xexpr_lits a (xexpr_lits b acc)
  | XLet _ a v b => xexpr_lits a (xexpr_lits v (xexpr_lits b acc))
  | XProj _ _ s => xexpr_lits s acc
  | _ => acc
  end.

Definition xdecl_exprs (d : xdecl) : list xexpr :=
  match d with
  | XDConst c => xc_type c :: match xc_body c with Some b => [b] | None => [] end
  | XDQuot q => [xq_type q]
  | XDInd i => xi_type i :: map xk_type (xi_ctors i) ++
      flat_map (fun r => xrec_type r :: map xru_rhs (xrec_rules r)) (xi_recs i)
  end.

Definition xdecl_refs (d : xdecl) : list string :=
  map show_name (fold_right xexpr_refs [] (xdecl_exprs d)).

(** Which literal kinds the declaration mentions directly: "nat", "str",
    "nat,str" or "". *)
Definition xdecl_lits (d : xdecl) : string :=
  match fold_right xexpr_lits (false, false) (xdecl_exprs d) with
  | (true, true) => "nat,str"
  | (true, false) => "nat"
  | (false, true) => "str"
  | (false, false) => ""
  end.

Definition survey_ires_msg {A} (r : ires A) : option (bool * string) :=
  match r with IOk _ => None | IReject m => Some (true, m) | IDecline m => Some (false, m) end.

Definition survey_check_one (univs : ContextSet.t) (retro : SurveyRetro.t)
    (decls : Ast.Env.global_declarations) (kn : kername) (raw : Ast.Env.global_decl) :
    option Ast.Env.global_decl :=
  value (direct_global_declaration sprop (direct_completed_guard template_recursive_guard)
    (direct_inductive sprop template_recursive_guard) univs retro decls kn raw) (survey_defined _ _).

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
