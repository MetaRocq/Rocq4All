(* Distributed under the terms of the MIT license. *)
(** Quote the actual PCUIC typing declaration with opaque proofs included.
    Keep the default positivity witnesses on their smaller quotation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Template Require Import Loader TemplateMonad.Common TemplateMonad.Core.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingData.
Import MRMonadNotation.

MetaRocq Run (p <- tmQuoteRecTransp (@PCUICTyping.typing) true ;;
              tmDefinition "transparent_program" p).

Module Input.
  Definition decls := transparent_program.1.(NT.Env.declarations).
End Input.
(** Arity lookup needs only the inductive declarations. All declarations,
    including proof bodies, still go through annotation below. *)
Module Arities.
  Definition decls := filter (fun d => match d.2 with
    | NT.Env.InductiveDecl _ => true | _ => false end) Input.decls.
End Arities.
Module Annotation := AnnotateWith Arities.

Definition missing (ds : NT.Env.global_declarations) : list kername :=
  map fst (filter (fun d =>
    match d.2 with
    | NT.Env.ConstantDecl cb =>
      match cb.(NT.Env.cst_body), cb.(NT.Env.cst_quot) with
      | None, None => true
      | _, _ => false
      end
    | _ => false
    end) ds).

Definition recovered (kn : kername) : bool :=
  match native_lookup Input.decls kn with
  | Some (NT.Env.ConstantDecl cb) =>
    match cb.(NT.Env.cst_body) with Some _ => true | None => false end
  | _ => false
  end.

Definition primitive_names : list kername :=
  [(MPfile ["PrimString"; "Strings"; "Corelib"], "string");
   (MPfile ["PrimFloat"; "Floats"; "Corelib"], "float");
   (MPfile ["PrimInt63"; "Int63"; "Cyclic"; "Numbers"; "Corelib"], "int")].

(** Check the old entries by full kernel name. A missing declaration
    cannot count as a recovered body. Check new dependencies as well. *)
Example transparent_recovery :
  let old := missing native_env.(NT.Env.declarations) in
  (#|filter recovered old|, filter (fun kn => negb (recovered kn)) old,
   missing Input.decls) = (26, primitive_names, primitive_names).
Proof. vm_compute. reflexivity. Qed.

(** Keep the quoted declaration at the head, as in [TypingEnvModel].
    Annotate every dependency against the larger quotation, including
    inductives reachable only through proofs. *)
Definition owner := native_owner.(inductive_mind).
Definition raw := map Annotation.annotate_global_uncached Input.decls.

Example typing_first :
  match Input.decls with
  | (kn, NT.Env.InductiveDecl _) :: _ => kn = owner
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
