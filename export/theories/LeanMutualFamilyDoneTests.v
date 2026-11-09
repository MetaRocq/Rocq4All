(* Distributed under the terms of the MIT license. *)
(** Completed-family controls: a temporary arity is not a constructor
    inventory, and erased universe parameters still count at the source. *)
From Stdlib Require Import List NArith Bool.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanTranslate LeanNorm
 LeanMutualTranslate LeanMutualFamilyMetadata LeanMutualFamilyDone LeanMutualSourceFamilies LeanMutualBusy LeanMutualPending LeanMutualConstructorDone LeanMutualSourceConstructors.
Import ListNotations.
Local Open Scope bs_scope.
Definition fd_ctor : xctor :=
 {| xk_name := [NStr "FamilyProbe";NStr "mk"]; xk_type := XSort LvZero; xk_nfields := 0 |}.
Definition fd_source : xind :=
 {| xi_name := [NStr "FamilyProbe"]; xi_univs := [[NStr "u"]];
    xi_type := XSort LvZero; xi_nparams := 0; xi_nindices := 0;
    xi_recursive := false; xi_ctors := [fd_ctor]; xi_recs := [] |}.
Definition fd_constructor : Env.constructor_body :=
 {| Env.cstr_name := show_name (xk_name fd_ctor); Env.cstr_args := [];
    Env.cstr_indices := []; Env.cstr_type := tSort Sort.sSProp; Env.cstr_arity := 0 |}.
Definition fd_body ctors : Env.one_inductive_body :=
 {| Env.ind_name := show_name (xi_name fd_source); Env.ind_indices := [];
    Env.ind_sort := Sort.sSProp; Env.ind_type := tSort Sort.sSProp;
    Env.ind_kelim := IntoAny; Env.ind_ctors := ctors; Env.ind_projs := [];
    Env.ind_relevance := Irrelevant |}.
Definition fd_record mask ctors names :=
 (kn (xi_name fd_source) mask, Env.InductiveDecl
 {| Env.ind_finite := Finite; Env.ind_npars := 0; Env.ind_npars_rec := 0;
    Env.ind_params := []; Env.ind_bodies := [fd_body ctors];
    Env.ind_universes := Polymorphic_ctx (names,UnivConstraintSet.empty); Env.ind_variance := None |}).
Example family_full_inventory_is_recorded :
 family_record_metadata 0 fd_source (mkInd (kn (xi_name fd_source) 0) 0)
   (fd_record 0 [fd_constructor] [nNamed "u"]).
Proof.
 split;[reflexivity|]. do 2 eexists. split;[reflexivity|]. split;[reflexivity|].
 split;[reflexivity|]. split;[reflexivity|]. constructor;[reflexivity|constructor].
Qed.
Example family_nonzero_mask_keeps_source_universe_count :
 family_record_metadata 1 fd_source (mkInd (kn (xi_name fd_source) 1) 0)
   (fd_record 1 [fd_constructor] []).
Proof.
 split;[reflexivity|]. do 2 eexists. split;[reflexivity|]. split;[reflexivity|].
 split;[reflexivity|]. split;[reflexivity|]. constructor;[reflexivity|constructor].
Qed.
Example family_temporary_arity_has_no_full_inventory mask :
 ~ FamilyCache.done_record [] fd_source mask (fd_record mask [] []).
Proof.
 intros [[key [mb [body [decl [selected [arity [named inventory]]]]]]] _].
 inversion decl;subst mb. cbn [fd_record family_reference_target mutual_group_for fd_body Env.ind_bodies] in selected.
 inversion selected;subst body. inversion inventory.
Qed.
Example family_wrong_member_index_has_no_inventory :
 ~ family_record_metadata 1 fd_source (mkInd (kn (xi_name fd_source) 1) 1)
   (fd_record 1 [fd_constructor] []).
Proof.
 intros [_ [mb [body [decl [selected rest]]]]]. inversion decl;subst mb. discriminate selected.
Qed.
Example family_stale_universe_header_has_no_inventory :
 ~ family_record_metadata 0 fd_source (mkInd (kn (xi_name fd_source) 0) 0)
   (fd_record 0 [fd_constructor] []).
Proof.
 intros [_ [mb [body [decl [selected [arity rest]]]]]]. inversion decl;subst mb. discriminate arity.
Qed.
Example family_cache_valid_initially : FamilyCache.mutual_done [] fd_source 1 st_init.
Proof. apply FamilyCache.mutual_done_seed. Qed.
Example family_source_authority_is_derived :
 FamilyCache.mutual_done_symbols fd_source 1 (symbol_table [XDInd fd_source]).
Proof.
 apply family_source_symbols;[|now left]. cbn.
 repeat constructor;cbn;intuition discriminate.
Qed.

Definition fd_unrelated_key := kn [NStr "OtherFamilyProbe"] 1.
Definition fd_unrelated_busy := set_busy st_init
 (KernameSet.add fd_unrelated_key KernameSet.empty).
Example family_unrelated_busy_allows_inactive_request :
 KernameSet.mem (kn (xi_name (family_request_owner [] fd_source)) 1)
   (st_busy fd_unrelated_busy) = false /\
 ~ mutual_idle fd_unrelated_busy.
Proof.
 split;[vm_compute;reflexivity|]. intro idle.
 specialize (idle fd_unrelated_key). vm_compute in idle. discriminate.
Qed.

Definition fd_peer : xind :=
 {| xi_name := [NStr "FamilyPeer"]; xi_univs := xi_univs fd_source;
    xi_type := xi_type fd_source; xi_nparams := 0; xi_nindices := 0;
    xi_recursive := false; xi_ctors := []; xi_recs := [] |}.
Definition fd_peer_body : Env.one_inductive_body :=
 {| Env.ind_name := show_name (xi_name fd_peer); Env.ind_indices := [];
    Env.ind_sort := Sort.sSProp; Env.ind_type := tSort Sort.sSProp;
    Env.ind_kelim := IntoAny; Env.ind_ctors := []; Env.ind_projs := [];
    Env.ind_relevance := Irrelevant |}.
Example family_second_member_has_owner_address :
 family_reference_target [[fd_peer;fd_source]] fd_source 1 =
 mkInd (kn (xi_name fd_peer) 1) 1.
Proof. vm_compute. reflexivity. Qed.
Example family_cache_rejects_source_key_for_second_member :
 ~ FamilyCache.done_record [[fd_peer;fd_source]] fd_source 1
   (fd_record 1 [fd_constructor] []).
Proof. intros [[owner _] _]. vm_compute in owner. discriminate. Qed.
Example family_cache_records_second_member :
 FamilyCache.done_record [[fd_peer;fd_source]] fd_source 1
 (kn (xi_name fd_peer) 1, Env.InductiveDecl
 {| Env.ind_finite := Finite; Env.ind_npars := 0; Env.ind_npars_rec := 0;
    Env.ind_params := []; Env.ind_bodies := [fd_peer_body;fd_body [fd_constructor]];
    Env.ind_universes := Polymorphic_ctx ([],UnivConstraintSet.empty); Env.ind_variance := None |}).
Proof.
 assert (inventory : family_record_metadata 1 fd_source
   (family_reference_target [[fd_peer;fd_source]] fd_source 1)
   (kn (xi_name fd_peer) 1, Env.InductiveDecl
 {| Env.ind_finite := Finite; Env.ind_npars := 0; Env.ind_npars_rec := 0;
    Env.ind_params := []; Env.ind_bodies := [fd_peer_body;fd_body [fd_constructor]];
    Env.ind_universes := Polymorphic_ctx ([],UnivConstraintSet.empty); Env.ind_variance := None |})).
 { split;[reflexivity|]. do 2 eexists. split;[reflexivity|]. split;[reflexivity|].
   split;[reflexivity|]. split;[reflexivity|]. constructor;[reflexivity|constructor]. }
 split;[exact inventory|]. intros members selected peer included.
 vm_compute in selected. injection selected as <-.
 destruct included as [<-|[<-|[]]];[|exact inventory].
 split;[reflexivity|]. do 2 eexists. split;[reflexivity|]. split;[reflexivity|].
 split;[reflexivity|]. split;[reflexivity|]. constructor.
Qed.

Example pending_busy_key_cannot_be_silently_cleared :
 ~ mutual_pending (mutual_pending_keys fd_unrelated_busy)
   (set_busy fd_unrelated_busy KernameSet.empty).
Proof.
 intro preserved.
 assert (present : KernameSet.mem fd_unrelated_key (mutual_pending_keys fd_unrelated_busy) = true)
   by (vm_compute;reflexivity).
 destruct (preserved fd_unrelated_key present) as [active|done];
 vm_compute in active || vm_compute in done;discriminate.
Qed.
Example pending_busy_clear_is_discharged_by_done :
 mutual_pending (mutual_pending_keys fd_unrelated_busy)
 (set_done (set_busy fd_unrelated_busy
   (KernameSet.remove fd_unrelated_key (st_busy fd_unrelated_busy)))
   (KernameSet.add fd_unrelated_key (st_done fd_unrelated_busy))).
Proof.
 exact (mutual_pending_finish _ _ [fd_unrelated_key] [fd_unrelated_key]
   (fun key found => found) (mutual_pending_refl fd_unrelated_busy)).
Qed.

Definition fd_constructor_cached_without_record :=
 set_done st_init (KernameSet.singleton (kn (xk_name fd_ctor) 1)).
Example constructor_alias_without_emission_is_invalid :
 ~ ConstructorCache.mutual_done [] fd_source 1 fd_ctor fd_constructor_cached_without_record.
Proof.
 intros cache. destruct (cache eq_refl) as [record [present _]]. exact present.
Qed.
Definition fd_constructor_cached :=
 set_done (push st_init (fst (fd_record 1 [fd_constructor] []))
                       (snd (fd_record 1 [fd_constructor] [])))
          (KernameSet.singleton (kn (xk_name fd_ctor) 1)).
Example constructor_alias_keeps_completed_nonzero_inventory :
 ConstructorCache.mutual_done [] fd_source 1 fd_ctor fd_constructor_cached.
Proof.
 intros marked. exists (fd_record 1 [fd_constructor] []). split;[now left|].
 split;[exact family_nonzero_mask_keeps_source_universe_count|].
 intros members impossible. discriminate.
Qed.
Example constructor_alias_source_authority_is_derived :
 ConstructorCache.mutual_done_symbols fd_source 1 fd_ctor (symbol_table [XDInd fd_source]).
Proof.
 apply constructor_source_symbols;[|now left|now left].
 cbn. repeat constructor;cbn;intuition discriminate.
Qed.
