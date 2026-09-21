(* Distributed under the terms of the MIT license. *)
(** Endpoint typing with the two dischargeable obligations applied.

    [Typing/PCUICCumulTypingProof.cumul_typing] reduces
    [CumulTypingStatement] to seven named obligations. Two of them are
    theorems already, but their proofs live here in Conversion/, downstream
    of the file that states them, so that file has to assume them. This
    assembly applies them and leaves five.

    The projection-type congruence comes from [deep_ind_params_subslet],
    which [cumul_typing] applies itself, and the cofixpoint-under-a-
    projection reduct from [deep_cofix_proj_rhs] of
    PCUICNormalCumulTyping.v. Neither uses the endpoint-typing hypothesis
    that file carries for its other wrappers, so nothing here is circular:
    they rest on unary normalization, and the cofixpoint one additionally on
    the two declaration-telescope restrictions. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICOpenStatementsCore PCUICCumulTypingCore PCUICTypeJoin PCUICIotaTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICCumulTypingProof.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal
  PCUICAlgoConvCompleteness PCUICNormalSpine PCUICNormalCumulTyping
  PCUICIotaIrrelSubslet.

Set Default Goal Selector "!".

Section Assembly.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

(** The declaration-telescope restrictions are the ones the cofixpoint
    projection wrapper needs; they are the same two that the conversion
    development already carries. *)
Context (hIndLF : ind_telescope_let_free Σ)
        (hCtorLF : ctor_args_let_free Σ).

(** What is left open: the RELEVANT iota reduct, the projection reduct, the
    cofixpoint-under-a-match reduct, and the match congruence's right
    endpoint.  The irrelevant iota reduct is no longer among them: it comes
    from [PCUICIotaIrrelSubslet.iota_irrel_rhs], which rests on the same two
    telescope restrictions this section already carries. *)
Context (hCase : CaseRightStatement Σ)
        (hIota : IotaRhsStatement Σ)
        (hCoFixCase : CoFixCaseRhsStatement Σ)
        (hProjRed : ProjRhsStatement Σ).

Theorem cumul_typing_deep : CumulTypingStatement Σ.
Proof using wfΣ norm hIndLF hCtorLF hCase hIota hCoFixCase hProjRed.
  exact (cumul_typing
           (deep_ind_params_subslet (Σ := Σ))
           hCase hIota
           (iota_irrel_rhs_typing (iota_irrel_rhs hIndLF hCtorLF))
           hCoFixCase
           (deep_cofix_proj_rhs (Σ := Σ) hIndLF hCtorLF)
           hProjRed).
Qed.

End Assembly.
