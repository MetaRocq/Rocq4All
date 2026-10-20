(* Distributed under the terms of the MIT license. *)
(** * LazyFrontWf.v — [env_front] of a translated well-formed environment (WP-D2 run 2, R2)

    [env_front decls (trans_local Γ)] from [wf Σ], [wf_local Σ Γ] and
    [trans_global_decls Σ.1.(declarations) = Some decls], through
    [LazyFrontRaw.env_raw_front].  The fragment of the translated bodies
    is WP-D4's typing-side lemma (R1); it enters here as the hypothesis
    [HR1] (its statement, for every universe context: the bodies of
    declarations are typed at the declaration's own universes).

    Done: the context half ([ctx_raw_trans]).  Remaining (see the packet):
    [env_raw decls], i.e. the constant and inductive halves. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic LazyFront LazyReflect LazyFrontEnv LazyFrontOk LazyFrontRaw.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Wf.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {decls : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(declarations) = Some decls).

(** R1, WP-D4's: the translation of a typed term is in the fragment. *)
Hypothesis HR1 : forall φ Γ t A, typing (Σ.1, φ) Γ t A -> pfrag decls (trans t) = true.

(** ** Hypotheses *)

Theorem ctx_raw_trans Γ : wf_local Σ Γ -> ctx_raw decls (trans_local Γ).
Proof.
  intros wfΓ j d' b' Ej Eb. unfold trans_local in Ej. rewrite nth_error_map in Ej.
  destruct (nth_error Γ j) as [d|] eqn:Ed; cbn in Ej; [|discriminate]. injection Ej as <-.
  cbn in Eb. destruct (decl_body d) as [b|] eqn:Ebd; cbn in Eb; [|discriminate]. injection Eb as <-.
  pose proof (All_local_env_nth_error wfΓ Ed) as H. destruct H as [Hb _]. rewrite Ebd in Hb. cbn in Hb.
  destruct Σ as [Σ1 φ]. exact (HR1 φ _ _ _ Hb).
Qed.

End Wf.
