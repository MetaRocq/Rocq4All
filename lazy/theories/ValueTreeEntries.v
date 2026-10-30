(* Distributed under the terms of the MIT license. *)
(** * ValueTreeEntries.v — the fuel-free engines' type-agreement and weak-head entries (WP-LIM-9 entry, WP-LIM-10)

    [LAZY_URP_NOFUEL.md] §2.15 item 10, §3 WP-LIM-9/WP-LIM-10.  Gate [lazy/gates/WP-urp-lim910.md].
    This file holds the computational part (extracted); the proofs are in
    [ValueTreeEntriesTypes.v] / [ValueTreeEntriesHead.v].

    - [value_types_pw delta oracle]: the agreement of two types [A], [B] at
      the context [Γ]: the structural syntactic test, else the load of
      [A :: B :: hyps] and the driver's [Dtypes hyps vA vB] at mode [true]
      (the entry block), as [ValueTreeEngine.value_compare_pw] runs
      [Dcompare].
    - [value_head_pw delta oracle]: a weak-head form of a type [A]: [A]
      itself when it is already a sort, a product or an inductive type
      ([head_shape]: the three shapes the checker's [reduce_to_sort/prod/ind]
      look for); else the load of [A :: hyps], the δ-on reduction
      [Dreduce hyps true vA] (whnf, then δ-unfolding of a flexible head), and
      the weak-head readback of its answer ([pdecode]: [LazyReadback.trbw],
      then [il_to_tterm] at the tables of depth [#|Γ|], [VGInstance.vdec]'s
      text on a [pprog]) when the readback has one of the three shapes.
      Otherwise [None] (the split step answers; [ValueDirectEntries.head_or]):
      a neutral, a stuck irrelevant match (the δ-on reduction has no
      singleton step, §2.15.2 SINGTY), a λ or anything else.
    - [value_entries delta]: the three entries at [kernel_oracle];
      [lazy_entries]/[eager_entries]. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversion.
From IL2 Require ILLazyMachine.
From MetaRocq.Lazy Require LazyFront LazyReadback ValueDepth TemplateSyntacticShortcut ValueDirectModel ValueDirectEntries.
From MetaRocq.Lazy Require Import PartialLazy ValueCall ValueDriverTree ValueTreeEngine.
From Partial Require Import Util Partial.
Import ListNotations.

Set Default Goal Selector "!".

(** The hypotheses' types, as the tail of [ValueDriverTree.value_goals]. *)
Definition hyp_goals (Γ : Ast.Env.context) : list Ast.term :=
  mapi (fun j d => Ast.lift (S j) 0 d.(TemplateBasicAst.decl_type)) Γ.

Lemma value_goals_hyp_goals Γ A t u : value_goals Γ A t u = A :: t :: u :: hyp_goals Γ.
Proof. reflexivity. Qed.

(** ** The weak-head readback on a [pprog] ([VGInstance.vtbd]/[vdec]) *)

Definition ptbd (P : pprog) (d : nat) : LazyFront.tables :=
  ValueDepth.tb_at (LazyFront.lp_tb (pp_P P)) (LazyFront.lp_ngi (pp_P P)) (d - #|pp_ctx P|).

Definition pdecode (P : pprog) (d : nat) (v : ILLazyMachine.tvalue) : option Ast.term :=
  match LazyReadback.trbw v with
  | Some x => Some (LazyReadback.il_to_tterm (ptbd P d) 0 x)
  | None => None
  end.

(** A sort, a product, an inductive type (applied or not). *)
Definition head_shape (t : Ast.term) : bool :=
  match t with
  | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tInd _ _ => true
  | Ast.tApp (Ast.tInd _ _) _ => true
  | _ => false
  end.

Local Abbreviation run := (computational_pfix_fast ebody ev_sel ev_fast).

(** ** The type agreement *)

Definition value_types_pw (delta : bool) (oracle : kername + nat -> kername + nat -> bool)
  (decls : Ast.Env.global_declarations) (U : TemplateConversion.template_universe_comparison)
  (Γ : Ast.Env.context) (A B : Ast.term) : partial (option bool) :=
  if TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s A B then p_ret (Some true) else
  p_bind (run (Cload delta decls Γ (A :: B :: hyp_goals Γ))) (fun r =>
    match r with
    | Some (P, vA :: vB :: hyps) => run (Cdr U oracle true P (Dtypes hyps vA vB))
    | _ => p_ret None
    end).

(** ** The weak-head request *)

Definition head_answer (P : pprog) (d : nat) (o : option (ILLazyMachine.tvalue * vview)) : option Ast.term :=
  match o with
  | Some (w, _) => match pdecode P d w with
              | Some T => if head_shape T then Some T else None
              | None => None
              end
  | None => None
  end.

Definition value_head_pw (delta : bool) (oracle : kername + nat -> kername + nat -> bool)
  (decls : Ast.Env.global_declarations) (U : TemplateConversion.template_universe_comparison)
  (Γ : Ast.Env.context) (A : Ast.term) : partial (option Ast.term) :=
  if head_shape A then p_ret (Some A) else
  p_bind (run (Cload delta decls Γ (A :: hyp_goals Γ))) (fun r =>
    match r with
    | Some (P, vA :: hyps) =>
        p_bind (run (Cdr U oracle true P (Dreduce hyps true vA))) (fun o => p_ret (head_answer P #|Γ| o))
    | _ => p_ret None
    end).

(** ** The engines' entries *)

Definition value_entries (delta : bool) : ValueDirectEntries.partial_entries := {|
  ValueDirectEntries.en_compare := value_compare_pw delta ValueDirectModel.kernel_oracle;
  ValueDirectEntries.en_types := value_types_pw delta ValueDirectModel.kernel_oracle;
  ValueDirectEntries.en_head := value_head_pw delta ValueDirectModel.kernel_oracle
|}.

Definition lazy_entries : ValueDirectEntries.partial_entries := value_entries false.
Definition eager_entries : ValueDirectEntries.partial_entries := value_entries true.
