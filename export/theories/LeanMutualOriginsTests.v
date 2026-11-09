(* Distributed under the terms of the MIT license. *)
(** Source-provenance controls, not typing claims about the payload records. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanTranslate LeanMutualTranslateRunTests LeanMutualOrigins.
Import ListNotations.

Example source_constant_cannot_originate_inductive (c : xconst) key mb :
 ~ mutual_source_origin [XDConst c] key (Env.InductiveDecl mb).
Proof.
 intro origin. destruct (mutual_inductive_origin _ _ _ origin) as [i [mask [[same|[]] _]]].
 discriminate same.
Qed.

Example source_quotient_cannot_originate_inductive (q : xquot) key mb :
 ~ mutual_source_origin [XDQuot q] key (Env.InductiveDecl mb).
Proof.
 intro origin. destruct (mutual_inductive_origin _ _ _ origin) as [i [mask [[same|[]] _]]].
 discriminate same.
Qed.

Example source_inductive_has_inductive_kind mask mb :
 mutual_source_origin [XDInd ms_second]
   (LeanQuotient.kn (xi_name ms_second) mask) (Env.InductiveDecl mb).
Proof. apply (MutualOriginDeclaration _ (XDInd ms_second)); [now left|exact I]. Qed.

Example source_constructor_certificate_has_constant_kind mask cb :
 mutual_source_origin [XDInd ms_second]
   (ctor_params_name (xk_name ms_constructor) mask) (Env.ConstantDecl cb).
Proof. apply (MutualOriginParameters _ ms_second ms_constructor); now left. Qed.

Example no_source_cannot_originate_inductive key mb :
 ~ mutual_source_origin [] key (Env.InductiveDecl mb).
Proof.
 intro origin. destruct (mutual_inductive_origin _ _ _ origin) as [i [mask [absent _]]].
 exact absent.
Qed.
