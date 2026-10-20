(* Distributed under the terms of the MIT license. *)
(** * Export format: environments

    An environment file is

<<
    file   ::= R4A 1 NL  U ctxset NL  K retro NL  (tline | cline | iline)*
    cline  ::= c kername ref (option ref) univdecl rel NL
                                  cst_type cst_body cst_universes cst_relevance
    iline  ::= i kername finite nat ctx (list ibody) univdecl (option (list variance)) NL
                                  ind_finite ind_npars ind_params ind_bodies ind_universes ind_variance
    ibody  ::= ident ctx sort ref kelim (list cbody) (list pbody) rel
                                  ind_name ind_indices ind_sort ind_type ind_kelim ind_ctors ind_projs ind_relevance
    cbody  ::= ident ctx (list ref) ref nat
                                  cstr_name cstr_args cstr_indices cstr_type cstr_arity
    pbody  ::= ident rel ref      proj_name proj_relevance proj_type
    ctx    ::= list (aname (option ref) ref)   decl_name decl_body decl_type, stored order
>>

    with term lines ([tline], see [ExportTerm]) interleaved; a reference
    points to an earlier term line.  Declarations are printed oldest first
    and the parser conses them, so the parsed list is in [Ast.Env] order
    (newest first).  The printer prints every term of a declaration (tree
    printer, post-order) right before the declaration's line.

    The round trip is exact up to the universe sets, which are AVL trees
    and come back only up to [Equal] ([env_equiv]); concretely, the parser
    returns [canon_env Σ].  Conversely, every parsed environment is
    exportable ([parse_env_exportable]), so printing it again is again
    read back ([parse_print_parse]). *)
From Stdlib Require Import List NArith Lia MSetProperties SetoidList.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Export ExportTerm.
Import ListNotations.

(** ** Declarations as tuples

    Each record is printed as the tuple of its fields; on the printer side
    terms are replaced by node ids, so the printer side is a tuple type in
    [N] and the parser side the record itself. *)

Section DeclCodecs.
  Context {B : Type} {R : B -> term -> Prop} (cT : codec R).

  Definition cdecl_tuple (d : context_decl) := (decl_name d, (decl_body d, decl_type d)).
  Definition cdecl_rel (b : aname * (option B * B)) (a : context_decl) : Prop :=
    prod_rel eq (prod_rel (option_rel R) R) b (cdecl_tuple a).
  Definition c_cdecl : codec cdecl_rel :=
    c_iso (c_pair c_aname (c_pair (c_option cT) cT)) (fun b => b) cdecl_tuple
      (fun x => {| decl_name := fst x; decl_body := fst (snd x); decl_type := snd (snd x) |})
      (fun d => match d with mkdecl _ _ _ => eq_refl end).

  Definition c_ctx := c_list c_cdecl.

  Definition cbody_tuple (c : constructor_body) :=
    (cstr_name c, (cstr_args c, (cstr_indices c, (cstr_type c, cstr_arity c)))).
  Definition cbody_rel (b : ident * (list (aname * (option B * B)) * (list B * (B * nat))))
    (a : constructor_body) : Prop :=
    prod_rel eq (prod_rel (Forall2 cdecl_rel) (prod_rel (Forall2 R) (prod_rel R eq))) b (cbody_tuple a).
  Definition c_cbody : codec cbody_rel :=
    c_iso (c_pair c_ident (c_pair c_ctx (c_pair (c_list cT) (c_pair cT c_nat)))) (fun b => b) cbody_tuple
      (fun x => {| cstr_name := fst x; cstr_args := fst (snd x); cstr_indices := fst (snd (snd x));
                   cstr_type := fst (snd (snd (snd x))); cstr_arity := snd (snd (snd (snd x))) |})
      (fun c => match c with Build_constructor_body _ _ _ _ _ => eq_refl end).

  Definition pbody_tuple (p : projection_body) := (proj_name p, (proj_relevance p, proj_type p)).
  Definition pbody_rel (b : ident * (relevance * B)) (a : projection_body) : Prop :=
    prod_rel eq (prod_rel eq R) b (pbody_tuple a).
  Definition c_pbody : codec pbody_rel :=
    c_iso (c_pair c_ident (c_pair c_relevance cT)) (fun b => b) pbody_tuple
      (fun x => {| proj_name := fst x; proj_relevance := fst (snd x); proj_type := snd (snd x) |})
      (fun p => match p with Build_projection_body _ _ _ => eq_refl end).

  Definition ibody_tuple (b : one_inductive_body) :=
    (ind_name b, (ind_indices b, (ind_sort b, (ind_type b, (ind_kelim b,
      (ind_ctors b, (ind_projs b, ind_relevance b))))))).
  Definition ibody_rel
    (b : ident * (list (aname * (option B * B)) * (Sort.t * (B * (allowed_eliminations *
           (list (ident * (list (aname * (option B * B)) * (list B * (B * nat)))) *
            (list (ident * (relevance * B)) * relevance)))))))
    (a : one_inductive_body) : Prop :=
    prod_rel eq (prod_rel (Forall2 cdecl_rel) (prod_rel eq (prod_rel R (prod_rel eq
      (prod_rel (Forall2 cbody_rel) (prod_rel (Forall2 pbody_rel) eq)))))) b (ibody_tuple a).
  Definition c_ibody : codec ibody_rel :=
    c_iso (c_pair c_ident (c_pair c_ctx (c_pair c_sort (c_pair cT (c_pair c_kelim
             (c_pair (c_list c_cbody) (c_pair (c_list c_pbody) c_relevance)))))))
      (fun b => b) ibody_tuple
      (fun x => {| ind_name := fst x; ind_indices := fst (snd x); ind_sort := fst (snd (snd x));
                   ind_type := fst (snd (snd (snd x))); ind_kelim := fst (snd (snd (snd (snd x))));
                   ind_ctors := fst (snd (snd (snd (snd (snd x)))));
                   ind_projs := fst (snd (snd (snd (snd (snd (snd x))))));
                   ind_relevance := snd (snd (snd (snd (snd (snd (snd x)))))) |})
      (fun b => match b with Build_one_inductive_body _ _ _ _ _ _ _ _ => eq_refl end).

  Definition mib_tuple (m : mutual_inductive_body) :=
    (ind_finite m, (ind_npars m, (ind_params m, (ind_bodies m, (ind_universes m, ind_variance m))))).
  Definition c_mib :=
    c_iso (c_pair c_finite (c_pair c_nat (c_pair c_ctx (c_pair (c_list c_ibody)
             (c_pair c_univdecl c_ovariance)))))
      (fun b => b) mib_tuple
      (fun x => {| ind_finite := fst x; ind_npars := fst (snd x); ind_params := fst (snd (snd x));
                   ind_bodies := fst (snd (snd (snd x)));
                   ind_universes := fst (snd (snd (snd (snd x))));
                   ind_variance := snd (snd (snd (snd (snd x)))) |})
      (fun m => match m with Build_mutual_inductive_body _ _ _ _ _ _ => eq_refl end).

  Definition cst_tuple (c : constant_body) :=
    (cst_type c, (cst_body c, (cst_universes c, cst_relevance c))).
  Definition c_cst :=
    c_iso (c_pair cT (c_pair (c_option cT) (c_pair c_univdecl c_relevance)))
      (fun b => b) cst_tuple
      (fun x => {| cst_type := fst x; cst_body := fst (snd x); cst_universes := fst (snd (snd x));
                   cst_relevance := snd (snd (snd x)) |})
      (fun c => match c with Build_constant_body _ _ _ _ => eq_refl end).
End DeclCodecs.

Arguments cdecl_rel {B} R b a.
Arguments cbody_rel {B} R b a.
Arguments pbody_rel {B} R b a.
Arguments ibody_rel {B} R b a.

(** ** Canonical forms: what the parser returns *)

Definition canon_cst (c : constant_body) : constant_body :=
  {| cst_type := cst_type c; cst_body := cst_body c;
     cst_universes := canon_univdecl (cst_universes c); cst_relevance := cst_relevance c |}.

Definition canon_mib (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := ind_finite m; ind_npars := ind_npars m; ind_params := ind_params m;
     ind_bodies := ind_bodies m; ind_universes := canon_univdecl (ind_universes m);
     ind_variance := ind_variance m |}.

Definition canon_decl (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl c => ConstantDecl (canon_cst c)
  | InductiveDecl m => InductiveDecl (canon_mib m)
  end.

Definition canon_env (Σ : global_env) : global_env :=
  {| universes := canon_contextset (universes Σ);
     declarations := map (fun kd => (fst kd, canon_decl (snd kd))) (declarations Σ);
     retroknowledge := retroknowledge Σ |}.

(** ** Exportable declarations *)

Definition exportable_oterm (o : option term) : bool :=
  match o with None => true | Some t => exportable t end.

Definition exportable_cdecl (d : context_decl) : bool :=
  exportable_oterm (decl_body d) && exportable (decl_type d).

Definition exportable_ctx (Γ : context) : bool := forallb exportable_cdecl Γ.

Definition exportable_cbody (c : constructor_body) : bool :=
  exportable_ctx (cstr_args c) && forallb exportable (cstr_indices c) && exportable (cstr_type c).

Definition exportable_pbody (p : projection_body) : bool := exportable (proj_type p).

Definition exportable_ibody (b : one_inductive_body) : bool :=
  exportable_ctx (ind_indices b) && exportable (ind_type b) &&
  forallb exportable_cbody (ind_ctors b) && forallb exportable_pbody (ind_projs b).

Definition exportable_decl (d : global_decl) : bool :=
  match d with
  | ConstantDecl c => exportable (cst_type c) && exportable_oterm (cst_body c)
  | InductiveDecl m => exportable_ctx (ind_params m) && forallb exportable_ibody (ind_bodies m)
  end.

Definition exportable_env (Σ : global_env) : bool :=
  forallb (fun kd => exportable_decl (snd kd)) (declarations Σ).

(** ** The printer *)

Definition cdeclW (d : context_decl) :=
  pairW (retW (decl_name d)) (pairW (optW print_term (decl_body d)) (print_term (decl_type d))).

Definition ctxW (Γ : context) := listW cdeclW Γ.

Definition cbodyW (c : constructor_body) :=
  pairW (retW (cstr_name c)) (pairW (ctxW (cstr_args c))
    (pairW (listW print_term (cstr_indices c)) (pairW (print_term (cstr_type c)) (retW (cstr_arity c))))).

Definition pbodyW (p : projection_body) :=
  pairW (retW (proj_name p)) (pairW (retW (proj_relevance p)) (print_term (proj_type p))).

Definition ibodyW (b : one_inductive_body) :=
  pairW (retW (ind_name b)) (pairW (ctxW (ind_indices b)) (pairW (retW (ind_sort b))
    (pairW (print_term (ind_type b)) (pairW (retW (ind_kelim b))
      (pairW (listW cbodyW (ind_ctors b)) (pairW (listW pbodyW (ind_projs b)) (retW (ind_relevance b)))))))).

Definition mibW (m : mutual_inductive_body) :=
  pairW (retW (ind_finite m)) (pairW (retW (ind_npars m)) (pairW (ctxW (ind_params m))
    (pairW (listW ibodyW (ind_bodies m)) (retW (ind_universes m, ind_variance m))))).

Definition cstW (c : constant_body) :=
  pairW (print_term (cst_type c)) (pairW (optW print_term (cst_body c)) (retW (cst_universes c, cst_relevance c))).

Definition c_cst_line (tb : table) := c_pair c_kername (c_cst (c_ref tb)).
Definition c_mib_line (tb : table) := c_pair c_kername (c_mib (c_ref tb)).

(** The printer prints references as numbers: the encoders of declaration
    lines do not depend on the table. *)
Definition enc_cst_line := enc (c_cst_line empty_table).
Definition enc_mib_line := enc (c_mib_line empty_table).

Lemma enc_cst_line_table tb x rest : enc (c_cst_line tb) x rest = enc_cst_line x rest.
Proof. reflexivity. Qed.

Lemma enc_mib_line_table tb x rest : enc (c_mib_line tb) x rest = enc_mib_line x rest.
Proof. reflexivity. Qed.

Definition emit_line (L : list token) (ws : wstate) : wstate :=
  mk_wstate (w_next ws) (List.rev_append L (w_out ws)).

(** A declaration: the lines of its terms, then its own line. *)
Definition print_decl (kd : kername * global_decl) (ws : wstate) : wstate :=
  match snd kd with
  | ConstantDecl c =>
    let '(ws, b) := cstW c ws in
    emit_line (TKw KConstant :: enc_cst_line (fst kd, b) [TNl]) ws
  | InductiveDecl m =>
    let '(ws, b) := mibW m ws in
    emit_line (TKw KInductive :: enc_mib_line (fst kd, b) [TNl]) ws
  end.

Definition print_header (Σ : global_env) : list token :=
  TKw KHeader :: TNum 1 :: TNl ::
  TKw KUnivs :: enc c_contextset (universes Σ)
    (TNl :: TKw KRetro :: enc c_retro (retroknowledge Σ) [TNl]).

Definition print_decls (decls : global_declarations) (ws : wstate) : wstate :=
  fold_left (fun ws kd => print_decl kd ws) (List.rev' decls) ws.

Definition print_env_tokens (Σ : global_env) : list token :=
  List.rev' (w_out (print_decls (declarations Σ) (mk_wstate 0 (List.rev' (print_header Σ))))).

Definition print_env (Σ : global_env) : string := serialize (print_env_tokens Σ).

(** Printing refuses environments outside the format. *)
Definition print_env_checked (Σ : global_env) : option string :=
  if exportable_env Σ then Some (print_env Σ) else None.

(** ** The parser *)

Record rstate := mk_rstate { rs_table : table; rs_decls : global_declarations }.

Definition env_step (st : rstate) (toks : list token) : option (rstate * list token) :=
  match toks with
  | TKw KTerm :: toks =>
    match parse_term_line (rs_table st) toks with
    | Some (tb, toks) => Some (mk_rstate tb (rs_decls st), toks)
    | None => None
    end
  | TKw KConstant :: toks =>
    match dec (c_cst_line (rs_table st)) toks with
    | Some ((kn, c), TNl :: toks) => Some (mk_rstate (rs_table st) ((kn, ConstantDecl c) :: rs_decls st), toks)
    | _ => None
    end
  | TKw KInductive :: toks =>
    match dec (c_mib_line (rs_table st)) toks with
    | Some ((kn, m), TNl :: toks) => Some (mk_rstate (rs_table st) ((kn, InductiveDecl m) :: rs_decls st), toks)
    | _ => None
    end
  | _ => None
  end.

Lemma rstate_eta st : mk_rstate (rs_table st) (rs_decls st) = st.
Proof. now destruct st. Qed.

#[export] Instance env_line_state : LineState rstate :=
  {| ls_table := rs_table; ls_update st tb := mk_rstate tb (rs_decls st); ls_step := env_step;
     ls_table_update _ _ := eq_refl; ls_update_update _ _ _ := eq_refl;
     ls_update_table := rstate_eta; ls_step_term _ _ := eq_refl |}.

Definition parse_env_tokens (toks : list token) : option global_env :=
  match toks with
  | TKw KHeader :: TNum (Npos xH) :: TNl :: TKw KUnivs :: toks =>
    match dec c_contextset toks with
    | Some (univs, TNl :: TKw KRetro :: toks) =>
      match dec c_retro toks with
      | Some (retro, TNl :: toks) =>
        match run env_step toks (mk_rstate empty_table []) toks with
        | Some st => Some {| universes := univs; declarations := rs_decls st; retroknowledge := retro |}
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
  | _ => None
  end.

Definition parse_env (s : string) : option global_env :=
  match lex s with
  | Some toks => parse_env_tokens toks
  | None => None
  end.

(** ** Printing declarations: the table invariant *)

Lemma prints_weaken {S} {LS : LineState S} {B A A'} (R : table -> B -> A -> Prop)
  (R' : table -> B -> A' -> Prop) f a a' :
  prints R f a -> (forall tb b, R tb b a -> R' tb b a') -> prints R' f a'.
Proof.
  intros hf hr ws st hn hwf.
  destruct (hf ws st hn hwf) as (L & ws' & b & tb' & e & o & r & n & wf & x & hb).
  exists L, ws', b, tb'. repeat (split; [eassumption|]). intros tb'' hext. now apply hr, hb.
Qed.

Section EnvPrints.
  Local Abbreviation rprints := (@prints rstate env_line_state).

  Lemma prints_term t : exportable t = true -> rprints lookup_rel (print_term t) t.
  Proof. apply print_term_prints. Qed.

  Lemma prints_oterm o :
    exportable_oterm o = true ->
    rprints (fun tb => option_rel (lookup_rel tb)) (optW print_term o) o.
  Proof.
    intros h. apply prints_option. destruct o; [now apply prints_term|exact I].
  Qed.

  Lemma prints_terms l :
    forallb exportable l = true -> rprints (fun tb => Forall2 (lookup_rel tb)) (listW print_term l) l.
  Proof.
    intros h. apply prints_list. induction l as [|t l ih]; [constructor|].
    cbn in h. apply andb_prop in h as [h1 h2]. constructor; auto. now apply prints_term.
  Qed.

  Lemma prints_list_forallb {X B} (g : X -> bool) (R : table -> B -> X -> Prop) f l :
    (forall x, g x = true -> rprints R (f x) x) -> forallb g l = true ->
    rprints (fun tb => Forall2 (R tb)) (listW f l) l.
  Proof.
    intros hx h. apply prints_list. induction l as [|x l ih]; [constructor|].
    cbn in h. apply andb_prop in h as [h1 h2]. constructor; auto.
  Qed.

  Lemma prints_cdecl d :
    exportable_cdecl d = true -> rprints (fun tb => cdecl_rel (lookup_rel tb)) (cdeclW d) d.
  Proof.
    intros h. apply andb_prop in h as [h1 h2].
    apply (prints_weaken (fun tb => prod_rel eq (prod_rel (option_rel (lookup_rel tb)) (lookup_rel tb)))
             _ _ (cdecl_tuple d)); [|now intros].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [now apply prints_oterm|now apply prints_term].
  Qed.

  Lemma prints_ctx Γ :
    exportable_ctx Γ = true -> rprints (fun tb => Forall2 (cdecl_rel (lookup_rel tb))) (ctxW Γ) Γ.
  Proof. intros h. apply (prints_list_forallb exportable_cdecl); [apply prints_cdecl|exact h]. Qed.

  Lemma prints_cbody c :
    exportable_cbody c = true -> rprints (fun tb => cbody_rel (lookup_rel tb)) (cbodyW c) c.
  Proof.
    intros h. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2].
    apply (prints_weaken (fun tb => prod_rel eq (prod_rel (Forall2 (cdecl_rel (lookup_rel tb)))
             (prod_rel (Forall2 (lookup_rel tb)) (prod_rel (lookup_rel tb) eq)))) _ _ (cbody_tuple c));
      [|now intros].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [now apply prints_ctx|].
    apply prints_pair; [now apply prints_terms|].
    apply prints_pair; [now apply prints_term|now apply prints_ret].
  Qed.

  Lemma prints_pbody p :
    exportable_pbody p = true -> rprints (fun tb => pbody_rel (lookup_rel tb)) (pbodyW p) p.
  Proof.
    intros h.
    apply (prints_weaken (fun tb => prod_rel eq (prod_rel eq (lookup_rel tb))) _ _ (pbody_tuple p));
      [|now intros].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [now apply prints_ret|now apply prints_term].
  Qed.

  Lemma prints_ibody b :
    exportable_ibody b = true -> rprints (fun tb => ibody_rel (lookup_rel tb)) (ibodyW b) b.
  Proof.
    intros h. apply andb_prop in h as [h h4]. apply andb_prop in h as [h h3].
    apply andb_prop in h as [h1 h2].
    apply (prints_weaken (fun tb => prod_rel eq (prod_rel (Forall2 (cdecl_rel (lookup_rel tb)))
             (prod_rel eq (prod_rel (lookup_rel tb) (prod_rel eq
               (prod_rel (Forall2 (cbody_rel (lookup_rel tb)))
                 (prod_rel (Forall2 (pbody_rel (lookup_rel tb))) eq)))))))
             _ _ (ibody_tuple b)); [|now intros].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [now apply prints_ctx|].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [now apply prints_term|].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [apply (prints_list_forallb exportable_cbody); [apply prints_cbody|exact h3]|].
    apply prints_pair; [apply (prints_list_forallb exportable_pbody); [apply prints_pbody|exact h4]|].
    now apply prints_ret.
  Qed.

  Lemma prints_mib m :
    exportable_ctx (ind_params m) && forallb exportable_ibody (ind_bodies m) = true ->
    rprints (fun tb => codec_rel (c_mib (c_ref tb))) (mibW m) (canon_mib m).
  Proof.
    intros h. apply andb_prop in h as [h1 h2].
    apply (prints_weaken (fun tb => prod_rel eq (prod_rel eq (prod_rel (Forall2 (cdecl_rel (lookup_rel tb)))
             (prod_rel (Forall2 (ibody_rel (lookup_rel tb)))
               (prod_rel (fun d d' => d' = canon_univdecl d) eq)))))
             _ _ (mib_tuple (canon_mib m))); [|now intros].
    cbn [mib_tuple canon_mib ind_finite ind_npars ind_params ind_bodies ind_universes ind_variance].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [now apply prints_ret|].
    apply prints_pair; [now apply prints_ctx|].
    apply prints_pair; [apply (prints_list_forallb exportable_ibody); [apply prints_ibody|exact h2]|].
    apply prints_ret. intros tb. split; reflexivity.
  Qed.

  Lemma prints_cst c :
    exportable (cst_type c) && exportable_oterm (cst_body c) = true ->
    rprints (fun tb => codec_rel (c_cst (c_ref tb))) (cstW c) (canon_cst c).
  Proof.
    intros h. apply andb_prop in h as [h1 h2].
    apply (prints_weaken (fun tb => prod_rel (lookup_rel tb) (prod_rel (option_rel (lookup_rel tb))
             (prod_rel (fun d d' => d' = canon_univdecl d) eq)))
             _ _ (cst_tuple (canon_cst c))); [|now intros].
    cbn [cst_tuple canon_cst cst_type cst_body cst_universes cst_relevance].
    apply prints_pair; [now apply prints_term|].
    apply prints_pair; [now apply prints_oterm|].
    apply prints_ret. intros tb. split; reflexivity.
  Qed.
End EnvPrints.

(** ** Printing declarations runs the parser through them *)

Lemma print_decl_spec kn d ws st :
  tb_next (rs_table st) = w_next ws -> table_wf (rs_table st) -> exportable_decl d = true ->
  exists L tb',
    w_out (print_decl (kn, d) ws) = List.rev_append L (w_out ws) /\
    tb_next tb' = w_next (print_decl (kn, d) ws) /\ table_wf tb' /\
    Runs env_step st L (mk_rstate tb' ((kn, canon_decl d) :: rs_decls st)).
Proof.
  intros hn hwf hex. destruct d as [c|m]; cbn [print_decl snd fst canon_decl].
  - destruct (prints_cst c hex ws st hn hwf) as (L & ws1 & b & tb1 & e & o & r & n & wf & x & hb).
    rewrite e. exists (L ++ TKw KConstant :: enc_cst_line (kn, b) [TNl]), tb1.
    split; [cbn; now rewrite o, rev_append_app|]. split; [exact n|]. split; [exact wf|].
    apply Runs_app with (mk_rstate tb1 (rs_decls st)); [exact r|].
    apply Runs_step; [discriminate|]. intros rest. cbn [List.app env_step rs_table rs_decls].
    rewrite <- (enc_cst_line_table tb1), <- enc_app. cbn [List.app].
    rewrite (enc_dec (c_cst_line tb1) (kn, b) (kn, canon_cst c)); [reflexivity|].
    split; [reflexivity|]. apply hb, table_ext_refl.
  - destruct (prints_mib m hex ws st hn hwf) as (L & ws1 & b & tb1 & e & o & r & n & wf & x & hb).
    rewrite e. exists (L ++ TKw KInductive :: enc_mib_line (kn, b) [TNl]), tb1.
    split; [cbn; now rewrite o, rev_append_app|]. split; [exact n|]. split; [exact wf|].
    apply Runs_app with (mk_rstate tb1 (rs_decls st)); [exact r|].
    apply Runs_step; [discriminate|]. intros rest. cbn [List.app env_step rs_table rs_decls].
    rewrite <- (enc_mib_line_table tb1), <- enc_app. cbn [List.app].
    rewrite (enc_dec (c_mib_line tb1) (kn, b) (kn, canon_mib m)); [reflexivity|].
    split; [reflexivity|]. apply hb, table_ext_refl.
Qed.

Definition canon_kd (kd : kername * global_decl) := (fst kd, canon_decl (snd kd)).

Lemma print_decls_fold_spec l ws st :
  tb_next (rs_table st) = w_next ws -> table_wf (rs_table st) ->
  forallb (fun kd => exportable_decl (snd kd)) l = true ->
  exists L tb',
    w_out (fold_left (fun ws kd => print_decl kd ws) l ws) = List.rev_append L (w_out ws) /\
    Runs env_step st L (mk_rstate tb' (List.rev (map canon_kd l) ++ rs_decls st)).
Proof.
  induction l as [|[kn d] l ih] in ws, st |- *; intros hn hwf hex.
  - exists [], (rs_table st). split; [reflexivity|]. cbn. rewrite rstate_eta. apply Runs_nil.
  - cbn in hex. apply andb_prop in hex as [h1 h2].
    destruct (print_decl_spec kn d ws st hn hwf h1) as (L1 & tb1 & o1 & n1 & wf1 & r1).
    destruct (ih (print_decl (kn, d) ws) (mk_rstate tb1 ((kn, canon_decl d) :: rs_decls st)))
      as (L2 & tb2 & o2 & r2); [now cbn|now cbn|exact h2|].
    exists (L1 ++ L2), tb2. cbn [fold_left]. split.
    + now rewrite o2, o1, rev_append_app.
    + eapply Runs_app; [exact r1|]. cbn [map List.rev rs_decls] in *.
      now rewrite <- List.app_assoc.
Qed.

(** ** T1': the environment round trip *)

Lemma print_header_app Σ L :
  print_header Σ ++ L =
  TKw KHeader :: TNum 1 :: TNl :: TKw KUnivs ::
  enc c_contextset (universes Σ) (TNl :: TKw KRetro :: enc c_retro (retroknowledge Σ) (TNl :: L)).
Proof.
  unfold print_header. cbn [List.app]. rewrite <- enc_app. cbn [List.app].
  rewrite <- enc_app. reflexivity.
Qed.

Theorem parse_print_env_tokens Σ :
  exportable_env Σ = true -> parse_env_tokens (print_env_tokens Σ) = Some (canon_env Σ).
Proof.
  intros hex. unfold print_env_tokens, print_decls.
  assert (forallb (fun kd => exportable_decl (snd kd)) (List.rev' (declarations Σ)) = true) as hex'.
  { unfold List.rev'. rewrite <- List.rev_alt, MRList.forallb_rev. exact hex. }
  destruct (print_decls_fold_spec (List.rev' (declarations Σ)) (mk_wstate 0 (List.rev' (print_header Σ)))
              (mk_rstate empty_table []) eq_refl empty_table_wf hex') as (L & tb' & o & r).
  rewrite o. cbn [w_out]. unfold List.rev'.
  rewrite <- !List.rev_alt, List.rev_append_rev, List.rev_app_distr, !List.rev_involutive.
  rewrite print_header_app. cbn [parse_env_tokens].
  rewrite (enc_dec c_contextset _ (canon_contextset (universes Σ))) by reflexivity.
  rewrite (enc_dec c_retro _ (retroknowledge Σ)) by reflexivity.
  rewrite (Runs_run _ _ _ _ r). cbn [rs_decls].
  rewrite List.app_nil_r. unfold List.rev'. rewrite <- List.rev_alt, List.map_rev, List.rev_involutive. reflexivity.
Qed.

Theorem parse_print_env_canon Σ :
  exportable_env Σ = true -> parse_env (print_env Σ) = Some (canon_env Σ).
Proof.
  intros hex. unfold parse_env, print_env. rewrite lex_serialize.
  now apply parse_print_env_tokens.
Qed.

(** ** Equivalence of environments

    Leibniz equality everywhere except for the universe sets, which are
    compared with [Equal]. *)

Definition univdecl_equiv (u v : universes_decl) : Prop :=
  match u, v with
  | Monomorphic_ctx, Monomorphic_ctx => True
  | Polymorphic_ctx (ns, cs), Polymorphic_ctx (ns', cs') => ns = ns' /\ UnivConstraintSet.Equal cs cs'
  | _, _ => False
  end.

Definition constant_equiv (c c' : constant_body) : Prop :=
  cst_type c = cst_type c' /\ cst_body c = cst_body c' /\
  univdecl_equiv (cst_universes c) (cst_universes c') /\ cst_relevance c = cst_relevance c'.

Definition mib_equiv (m m' : mutual_inductive_body) : Prop :=
  ind_finite m = ind_finite m' /\ ind_npars m = ind_npars m' /\
  ind_params m = ind_params m' /\ ind_bodies m = ind_bodies m' /\
  univdecl_equiv (ind_universes m) (ind_universes m') /\ ind_variance m = ind_variance m'.

Definition decl_equiv (d d' : global_decl) : Prop :=
  match d, d' with
  | ConstantDecl c, ConstantDecl c' => constant_equiv c c'
  | InductiveDecl m, InductiveDecl m' => mib_equiv m m'
  | _, _ => False
  end.

Definition kdecl_equiv (kd kd' : kername * global_decl) : Prop :=
  fst kd = fst kd' /\ decl_equiv (snd kd) (snd kd').

Definition env_equiv (Σ Σ' : global_env) : Prop :=
  LevelSet.Equal (fst (universes Σ)) (fst (universes Σ')) /\
  UnivConstraintSet.Equal (snd (universes Σ)) (snd (universes Σ')) /\
  Forall2 kdecl_equiv (declarations Σ) (declarations Σ') /\
  retroknowledge Σ = retroknowledge Σ'.

Lemma univdecl_equiv_refl u : univdecl_equiv u u.
Proof. destruct u as [|[]]; cbn; split; reflexivity. Qed.
Lemma univdecl_equiv_sym u v : univdecl_equiv u v -> univdecl_equiv v u.
Proof. destruct u as [|[]], v as [|[]]; cbn; intuition (subst; auto; now symmetry). Qed.
Lemma univdecl_equiv_trans u v w : univdecl_equiv u v -> univdecl_equiv v w -> univdecl_equiv u w.
Proof.
  destruct u as [|[]], v as [|[]], w as [|[]]; cbn; intuition (subst; auto; etransitivity; eassumption).
Qed.

Lemma decl_equiv_refl d : decl_equiv d d.
Proof. destruct d; repeat split; auto using univdecl_equiv_refl. Qed.
Lemma decl_equiv_sym d d' : decl_equiv d d' -> decl_equiv d' d.
Proof.
  destruct d, d'; cbn; try contradiction; unfold constant_equiv, mib_equiv;
    intuition auto using univdecl_equiv_sym.
Qed.
Lemma decl_equiv_trans d1 d2 d3 : decl_equiv d1 d2 -> decl_equiv d2 d3 -> decl_equiv d1 d3.
Proof.
  destruct d1, d2, d3; cbn; try contradiction; unfold constant_equiv, mib_equiv;
    intuition (try congruence; eauto using univdecl_equiv_trans).
Qed.

#[export] Instance env_equiv_equivalence : Equivalence env_equiv.
Proof.
  split.
  - intros Σ. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
    apply Forall2_same. intros kd. split; [reflexivity|apply decl_equiv_refl].
  - intros Σ Σ' (h1 & h2 & h3 & h4). split; [now symmetry|]. split; [now symmetry|]. split; [|now symmetry].
    eapply Forall2_symP; [|exact h3]. intros kd kd' [e d]. split; [now symmetry|now apply decl_equiv_sym].
  - intros Σ1 Σ2 Σ3 (h1 & h2 & h3 & h4) (h1' & h2' & h3' & h4').
    split; [etransitivity; eassumption|]. split; [etransitivity; eassumption|]. split; [|congruence].
    eapply Forall2_trans; [|exact h3|exact h3'].
    intros kd1 kd2 kd3 [e d] [e' d']. split; [congruence|eapply decl_equiv_trans; eassumption].
Qed.

Lemma canon_univdecl_equiv u : univdecl_equiv u (canon_univdecl u).
Proof. destruct u as [|[]]; cbn; auto using canon_cstrs_equal. Qed.

Lemma env_equiv_canon Σ : env_equiv Σ (canon_env Σ).
Proof.
  destruct Σ as [[ls cs] decls retro]. cbn.
  split; [apply canon_levels_equal|]. split; [apply canon_cstrs_equal|]. split; [|reflexivity].
  induction decls as [|[kn d] decls ih]; constructor; [|exact ih].
  split; [reflexivity|]. destruct d as [c|m]; cbn.
  - repeat split. apply canon_univdecl_equiv.
  - repeat split. apply canon_univdecl_equiv.
Qed.

(** T1': printing and parsing an exportable environment gives back an
    equivalent one. *)
Theorem parse_print_env Σ :
  exportable_env Σ = true -> exists Σ', parse_env (print_env Σ) = Some Σ' /\ env_equiv Σ Σ'.
Proof.
  intros hex. exists (canon_env Σ). split; [now apply parse_print_env_canon|apply env_equiv_canon].
Qed.

(** T2: the printed file determines the environment up to [env_equiv]. *)
Corollary print_env_injective Σ1 Σ2 :
  exportable_env Σ1 = true -> exportable_env Σ2 = true ->
  print_env Σ1 = print_env Σ2 -> env_equiv Σ1 Σ2.
Proof.
  intros h1 h2 e.
  pose proof (parse_print_env_canon Σ1 h1) as p1. pose proof (parse_print_env_canon Σ2 h2) as p2.
  rewrite e, p2 in p1. assert (canon_env Σ1 = canon_env Σ2) as e' by congruence.
  transitivity (canon_env Σ2); [rewrite <- e'; apply env_equiv_canon|symmetry; apply env_equiv_canon].
Qed.

(** ** Deciding [env_equiv] by printing

    Conversely to T2, equivalent environments print to the same tokens:
    the printer reads the universe sets only through their (sorted)
    [elements].  So comparing printed token lists decides [env_equiv] on
    exportable environments. *)

Lemma eqlistA_eq {A} (l l' : list A) : eqlistA eq l l' -> l = l'.
Proof. induction 1; congruence. Qed.

Lemma levels_elements_equal ls ls' : LevelSet.Equal ls ls' -> LevelSet.elements ls = LevelSet.elements ls'.
Proof.
  intros h. apply eqlistA_eq, LevelSetOrdProp.sort_equivlistA_eqlistA; try apply LevelSet.elements_spec2.
  intros x. rewrite !LevelSet.elements_spec1. apply h.
Qed.

Lemma cstrs_elements_equal cs cs' :
  UnivConstraintSet.Equal cs cs' -> UnivConstraintSet.elements cs = UnivConstraintSet.elements cs'.
Proof.
  intros h. apply eqlistA_eq, UnivConstraintSetOrdProp.sort_equivlistA_eqlistA;
    try apply UnivConstraintSet.elements_spec2.
  intros x. rewrite !UnivConstraintSet.elements_spec1. apply h.
Qed.

Lemma enc_univdecl_ext u u' rest : univdecl_equiv u u' -> enc_univdecl u rest = enc_univdecl u' rest.
Proof.
  destruct u as [|[ns cs]], u' as [|[ns' cs']]; cbn; try contradiction; [reflexivity|].
  intros [<- h]. change (enc c_cstrs cs rest) with (enc (c_llist c_constraint) (UnivConstraintSet.elements cs) rest).
  change (enc c_cstrs cs' rest) with (enc (c_llist c_constraint) (UnivConstraintSet.elements cs') rest).
  now rewrite (cstrs_elements_equal cs cs' h).
Qed.

Lemma enc_cst_line_ext tb kn i ob u u' r rest :
  univdecl_equiv u u' ->
  enc (c_cst_line tb) (kn, (i, (ob, (u, r)))) rest = enc (c_cst_line tb) (kn, (i, (ob, (u', r)))) rest.
Proof.
  intros h.
  change (enc (c_cst_line tb) (kn, (i, (ob, (u, r)))) rest) with
    (enc c_kername kn (enc (c_ref tb) i (enc (c_option (c_ref tb)) ob (enc_univdecl u (enc c_relevance r rest))))).
  change (enc (c_cst_line tb) (kn, (i, (ob, (u', r)))) rest) with
    (enc c_kername kn (enc (c_ref tb) i (enc (c_option (c_ref tb)) ob (enc_univdecl u' (enc c_relevance r rest))))).
  now rewrite (enc_univdecl_ext u u' _ h).
Qed.

Lemma enc_mib_line_ext tb kn fin np ctx bodies u u' var rest :
  univdecl_equiv u u' ->
  enc (c_mib_line tb) (kn, (fin, (np, (ctx, (bodies, (u, var)))))) rest =
  enc (c_mib_line tb) (kn, (fin, (np, (ctx, (bodies, (u', var)))))) rest.
Proof.
  intros h.
  change (enc (c_mib_line tb) (kn, (fin, (np, (ctx, (bodies, (u, var)))))) rest) with
    (enc c_kername kn (enc c_finite fin (enc c_nat np (enc (c_ctx (c_ref tb)) ctx
       (enc (c_list (c_ibody (c_ref tb))) bodies (enc_univdecl u (enc c_ovariance var rest))))))).
  change (enc (c_mib_line tb) (kn, (fin, (np, (ctx, (bodies, (u', var)))))) rest) with
    (enc c_kername kn (enc c_finite fin (enc c_nat np (enc (c_ctx (c_ref tb)) ctx
       (enc (c_list (c_ibody (c_ref tb))) bodies (enc_univdecl u' (enc c_ovariance var rest))))))).
  now rewrite (enc_univdecl_ext u u' _ h).
Qed.

Lemma print_decl_ext kd kd' ws : kdecl_equiv kd kd' -> print_decl kd ws = print_decl kd' ws.
Proof.
  destruct kd as [kn d], kd' as [kn' d']. intros [e h]; cbn in e, h; subst kn'.
  destruct d as [c|m], d' as [c'|m']; cbn in h; try contradiction; cbn [print_decl snd fst].
  - destruct c as [ty b u r], c' as [ty' b' u' r'].
    destruct h as (e1 & e2 & h & e4); cbn in e1, e2, h, e4; subst.
    unfold cstW, pairW, retW; cbn [cst_type cst_body cst_universes cst_relevance].
    match goal with |- context [print_term ?t ws] => destruct (print_term t ws) as [ws1 i] end.
    match goal with |- context [optW print_term ?o ws1] => destruct (optW print_term o ws1) as [ws2 ob] end.
    unfold emit_line, enc_cst_line. now rewrite (enc_cst_line_ext empty_table kn i ob u u' _ [TNl] h).
  - destruct m as [fin np ps bs u var], m' as [fin' np' ps' bs' u' var'].
    destruct h as (e1 & e2 & e3 & e4 & h & e6); cbn in e1, e2, e3, e4, h, e6; subst.
    unfold mibW, pairW, retW; cbn [ind_finite ind_npars ind_params ind_bodies ind_universes ind_variance].
    match goal with |- context [ctxW ?g ws] => destruct (ctxW g ws) as [ws1 ctx] end.
    match goal with |- context [listW ibodyW ?l ws1] => destruct (listW ibodyW l ws1) as [ws2 bods] end.
    unfold emit_line, enc_mib_line. now rewrite (enc_mib_line_ext empty_table kn _ _ ctx bods u u' _ [TNl] h).
Qed.

Lemma print_decls_ext decls decls' ws :
  Forall2 kdecl_equiv decls decls' -> print_decls decls ws = print_decls decls' ws.
Proof.
  intros h. unfold print_decls, List.rev'. rewrite <- !List.rev_alt.
  apply Forall2_rev in h. induction h in ws |- *; cbn; [reflexivity|].
  rewrite (print_decl_ext x y ws H). apply IHh.
Qed.

Lemma print_env_tokens_ext Σ Σ' : env_equiv Σ Σ' -> print_env_tokens Σ = print_env_tokens Σ'.
Proof.
  intros (h1 & h2 & h3 & h4). unfold print_env_tokens.
  rewrite (print_decls_ext _ _ _ h3). do 3 f_equal. unfold print_header. rewrite h4.
  destruct Σ as [[ls cs] decls retro], Σ' as [[ls' cs'] decls' retro']; cbn in *.
  change (enc c_contextset (ls, cs)) with (enc (c_llist c_level) (LevelSet.elements ls) ∘
    enc (c_llist c_constraint) (UnivConstraintSet.elements cs)).
  change (enc c_contextset (ls', cs')) with (enc (c_llist c_level) (LevelSet.elements ls') ∘
    enc (c_llist c_constraint) (UnivConstraintSet.elements cs')).
  now rewrite (levels_elements_equal _ _ h1), (cstrs_elements_equal _ _ h2).
Qed.

Definition token_eqb (t u : token) : bool :=
  match t, u with
  | TNum n, TNum m => N.eqb n m
  | TStr s, TStr s' => ReflectEq.eqb s s'
  | TKw k, TKw k' => keyword_eqb k k'
  | TNl, TNl => true
  | _, _ => false
  end.

Lemma token_eqb_spec t u : reflect (t = u) (token_eqb t u).
Proof.
  destruct t, u; cbn; try (constructor; discriminate).
  - destruct (N.eqb_spec n n0); constructor; congruence.
  - destruct (ReflectEq.eqb_specT s s0); constructor; congruence.
  - destruct (keyword_eqb_spec k k0); constructor; congruence.
  - now constructor.
Qed.

Fixpoint tokens_eqb (l l' : list token) : bool :=
  match l, l' with
  | [], [] => true
  | t :: l, t' :: l' => token_eqb t t' && tokens_eqb l l'
  | _, _ => false
  end.

Lemma tokens_eqb_spec l l' : reflect (l = l') (tokens_eqb l l').
Proof.
  induction l as [|t l ih] in l' |- *; destruct l' as [|t' l']; cbn; try (constructor; discriminate).
  - now constructor.
  - destruct (token_eqb_spec t t'); cbn; [|constructor; congruence].
    destruct (ih l'); constructor; congruence.
Qed.

Definition env_equiv_dec (Σ Σ' : global_env) : bool :=
  tokens_eqb (print_env_tokens Σ) (print_env_tokens Σ').

Lemma print_env_tokens_injective Σ1 Σ2 :
  exportable_env Σ1 = true -> exportable_env Σ2 = true ->
  print_env_tokens Σ1 = print_env_tokens Σ2 -> env_equiv Σ1 Σ2.
Proof.
  intros h1 h2 e.
  pose proof (parse_print_env_tokens Σ1 h1) as p1. pose proof (parse_print_env_tokens Σ2 h2) as p2.
  rewrite e, p2 in p1. assert (canon_env Σ1 = canon_env Σ2) as e' by congruence.
  transitivity (canon_env Σ2); [rewrite <- e'; apply env_equiv_canon|symmetry; apply env_equiv_canon].
Qed.

Theorem env_equiv_dec_spec Σ Σ' :
  exportable_env Σ = true -> exportable_env Σ' = true ->
  env_equiv_dec Σ Σ' = true <-> env_equiv Σ Σ'.
Proof.
  intros h h'. unfold env_equiv_dec.
  destruct (tokens_eqb_spec (print_env_tokens Σ) (print_env_tokens Σ')) as [e|ne]; split; try easy.
  - intros _. now apply print_env_tokens_injective.
  - intros he. exfalso. now apply ne, print_env_tokens_ext.
Qed.

Theorem parse_print_env_checked Σ s :
  print_env_checked Σ = Some s -> parse_env s = Some (canon_env Σ).
Proof.
  unfold print_env_checked. destruct (exportable_env Σ) eqn:hex; [|discriminate].
  intros [= <-]. now apply parse_print_env_canon.
Qed.

(** ** The converse: every parsed environment is exportable *)

Lemma exportable_oterm_inv o :
  match o with None => True | Some t => exportable t = true end -> exportable_oterm o = true.
Proof. now destruct o. Qed.

Ltac exportable_finish :=
  repeat (apply andb_true_intro; split);
  first [ assumption | now apply forallb_Forall | now apply exportable_oterm_inv ].

Section DeclInv.
  Context {B : Type} {R : B -> term -> Prop} (cT : codec R)
    (hT : dec_inv (fun t => exportable t = true) (dec cT)).

  Lemma dec_inv_cdecl : dec_inv (fun d => exportable_cdecl d = true) (dec (c_cdecl cT)).
  Proof.
    eapply dec_inv_impl; [dec_inv_auto|]. intros d hd. dec_inv_clean.
    unfold exportable_cdecl. exportable_finish.
  Qed.

  Lemma dec_inv_ctx : dec_inv (fun Γ => exportable_ctx Γ = true) (dec (c_ctx cT)).
  Proof.
    pose proof dec_inv_cdecl.
    eapply dec_inv_impl; [dec_inv_auto|]. intros Γ h. now apply forallb_Forall.
  Qed.

  Lemma dec_inv_cbody : dec_inv (fun c => exportable_cbody c = true) (dec (c_cbody cT)).
  Proof.
    pose proof dec_inv_ctx.
    eapply dec_inv_impl; [dec_inv_auto|]. intros c hc. dec_inv_clean.
    unfold exportable_cbody. exportable_finish.
  Qed.

  Lemma dec_inv_pbody : dec_inv (fun p => exportable_pbody p = true) (dec (c_pbody cT)).
  Proof.
    eapply dec_inv_impl; [dec_inv_auto|]. intros p hp. dec_inv_clean.
    unfold exportable_pbody. exportable_finish.
  Qed.

  Lemma dec_inv_ibody : dec_inv (fun b => exportable_ibody b = true) (dec (c_ibody cT)).
  Proof.
    pose proof dec_inv_ctx. pose proof dec_inv_cbody. pose proof dec_inv_pbody.
    eapply dec_inv_impl; [dec_inv_auto|]. intros b hb. dec_inv_clean.
    unfold exportable_ibody. exportable_finish.
  Qed.

  Lemma dec_inv_mib : dec_inv (fun m => exportable_decl (InductiveDecl m) = true) (dec (c_mib cT)).
  Proof.
    pose proof dec_inv_ctx. pose proof dec_inv_ibody.
    eapply dec_inv_impl; [dec_inv_auto|]. intros m hm. dec_inv_clean.
    cbn [exportable_decl]. exportable_finish.
  Qed.

  Lemma dec_inv_cst : dec_inv (fun c => exportable_decl (ConstantDecl c) = true) (dec (c_cst cT)).
  Proof.
    eapply dec_inv_impl; [dec_inv_auto|]. intros c hc. dec_inv_clean.
    cbn [exportable_decl]. exportable_finish.
  Qed.
End DeclInv.

Definition rstate_exportable (st : rstate) : Prop :=
  table_exportable (rs_table st) /\ forallb (fun kd => exportable_decl (snd kd)) (rs_decls st) = true.

Lemma env_step_exportable st toks st' toks' :
  rstate_exportable st -> env_step st toks = Some (st', toks') -> rstate_exportable st'.
Proof.
  intros [htb hds] e. unfold env_step in e.
  destruct toks as [|[| |[]|] toks]; try discriminate.
  - destruct (parse_term_line (rs_table st) toks) as [[tb toks1]|] eqn:el; [|discriminate].
    injection e as <- <-. split; [|exact hds]. eapply parse_term_line_exportable; eassumption.
  - destruct (dec (c_cst_line (rs_table st)) toks) as [[[kn c] [|[] toks1]]|] eqn:ed; try discriminate.
    injection e as <- <-. split; [exact htb|]. cbn [rs_decls forallb snd]. rewrite hds, andb_true_r.
    refine (dec_inv_use _ _ _ _ _ _ _ ed _); [apply dec_inv_pair; [apply dec_inv_top|]|].
    + apply dec_inv_cst. now apply dec_inv_ref.
    + now intros [_ h].
  - destruct (dec (c_mib_line (rs_table st)) toks) as [[[kn m] [|[] toks1]]|] eqn:ed; try discriminate.
    injection e as <- <-. split; [exact htb|]. cbn [rs_decls forallb snd]. rewrite hds, andb_true_r.
    refine (dec_inv_use _ _ _ _ _ _ _ ed _); [apply dec_inv_pair; [apply dec_inv_top|]|].
    + apply dec_inv_mib. now apply dec_inv_ref.
    + now intros [_ h].
Qed.

Theorem parse_env_exportable s Σ : parse_env s = Some Σ -> exportable_env Σ = true.
Proof.
  unfold parse_env, parse_env_tokens. destruct (lex s) as [toks|]; [|discriminate].
  intros e. repeat match type of e with
  | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate
  end.
  injection e as <-. unfold exportable_env. cbn [declarations].
  match goal with h : run env_step _ _ _ = Some _ |- _ =>
    refine (proj2 (run_inv env_step rstate_exportable env_step_exportable _ _ _ _ _ h)) end.
  split; [apply empty_table_exportable|reflexivity].
Qed.

(** Every parsed environment prints and parses back to itself, up to the
    canonical form of its universe sets. *)
Corollary parse_print_parse s Σ : parse_env s = Some Σ -> parse_env (print_env Σ) = Some (canon_env Σ).
Proof. intros e. apply parse_print_env_canon, (parse_env_exportable s), e. Qed.
