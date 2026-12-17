# WP-D1 packet — reflection `cred` ↔ `red1t`

Branch `lp-D1` (from `lazy-port` @ 2b60f09c3, merged with `lazy-port` @ 54f3e6303).
Files: `lazy/theories/LazyAstLemmas.v` (new, 567 lines: lift/subst/closedness
theory of `Ast.term`), `lazy/theories/LazyReflect.v` (new, ~2700 lines),
`lazy/_RocqProject.in` (both added after `OriginSyntactic.v`).
Deviations and the hypotheses for D2: LAZY_PORT_PLAN.md, "WP-D1 notes".

## Statements (Section `Reflect`)

```coq
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (tb : tables) (rd : readings)
  (glob : nat -> il) (F : flags) (L : leaf -> Prop).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).
Hypothesis FH : front_hyps.        (* below; WP-D2 discharges it *)

Definition red1t_sq (u v : T.term) : Prop := ∥ red1t Σ Γ u v ∥.
Definition redt : T.term -> T.term -> Prop := clos_refl_trans T.term red1t_sq.

Theorem red1_trans π t Y : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  cred rd glob F (strip (trans_at Σ tb lvl π 0 t)) Y ->
  exists u, ∥ red1t Σ Γ t u ∥ /\ Y = strip (trans_at Σ tb lvl π 0 u) /\
    rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).

Theorem ired_trans π t v : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  ired rd glob F (strip (trans_at Σ tb lvl π 0 t)) v ->
  exists u, redt t u /\ v = strip (trans_at Σ tb lvl π 0 u) /\ rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).

Theorem sn_cred π t : Acc (fun u v => red1t_sq v u) t -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  Acc (fun w v => cred rd glob F v w) (strip (trans_at Σ tb lvl π 0 t)).
Corollary sn_cred_code π t : (same premises) ->
  Acc (fun w v => cred rd glob F v w) (ILDecode.dsubst [] 0 (trans_at Σ tb lvl π 0 t)).
  (* the form ILLazyTerm.eval_halts takes: dsubst [] 0 code = T *)

Theorem head_normal_transfer t :
  f_beta F = true -> f_zeta F = true -> f_iota F = true -> f_fix F = true -> (forall q, f_proj F q = true) ->
  rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) -> head_step Σ Γ t -> iwhnf_head rd F (ts 0 t) = false.
Corollary head_normal_no_head_step t : (flags, rfrag, leaves) ->
  iwhnf_head rd F (ts 0 t) = true -> ~ head_step Σ Γ t.

(* the general one-step statement, at any depth under binders *)
Definition reflects (t : T.term) : Prop :=
  forall d Δ Y, #|Δ| = d -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ d t) ->
    cred rd glob F (ts d t) Y -> exists u, ∥ red1t Σ (Δ ++ Γ) t u ∥ /\ Y = ts d u /\ Inv d u.
Theorem red1_trans_gen : forall t, reflects t.
```

`iwhnf_head rd F t := negb (redex_head rd F t) && (spine head is not a λ under an argument)`.
`head_step Σ Γ` has one constructor per head rule of `red1t` (β, ζ, δ-rel,
δ, ι, fix, proj) with `red1t`'s premises; `rt_cofix_proj` is not a head step
of the engine (the driver wrapper's, `whnf_s`'s `ws_proj_cofix`).
`rfrag Σ` = hereditary `rnode Σ`: no `tVar/tEvar/tCast/primitives/tArray`,
application nodes `mkApps`-normal (`isApp f = false`, `args <> []`), every case
`case_ready` (inductive declared, `tred_predicate_context` and every branch's
`tred_branch_context` defined).

## The hypotheses (`front_hyps`, for WP-D2)

```coq
Record front_hyps : Prop := {
  fh_nobad : ~ L Lbad;
  fh_delta : forall a, L (Latom a) -> f_delta F (tb_atom tb a) = is_some (atom_body Σ Γ a);
  fh_ind_inj : forall i b j c, L (Lind i b) -> L (Lind j c) -> tb_ind tb i b = tb_ind tb j c -> i = j /\ b = c;
  fh_ctor : forall i k u, L (Lctor i k u) ->
    cr_ind rd (tb_ctor tb i k u) = tb_ind tb i false /\ cr_c rd (tb_ctor tb i k u) = k;
  fh_proj : forall p, L (Lproj p) ->
    pr_ind rd (tb_proj tb p) = tb_ind tb (proj_ind p) false /\ pr_npars rd (tb_proj tb p) = proj_npars p /\
    pr_arg rd (tb_proj tb p) = proj_arg p;
  fh_glob : forall a v, L (Latom a) -> atom_body Σ Γ a = Some v -> glob (tb_atom tb a) = ts 0 v;
  fh_const_closed : forall c u v, L (Latom (AConst c u)) -> atom_body Σ Γ (AConst c u) = Some v -> closedn 0 v = true;
  fh_delta_inv : forall a v, L (Latom a) -> atom_body Σ Γ a = Some v ->
    rfrag Σ v = true /\ Forall L (leaves_at lvl Σ 0 v);
  fh_decl : forall ind md id, L (Lind ind false) -> tred_inductive Σ ind = Some (md, id) ->
    bclosed 0 (bodies md.(E.ind_params)) = true /\ brfrag Σ (bodies md.(E.ind_params)) = true /\
    forall cd, In cd id.(E.ind_ctors) ->
      bclosed (#|md.(E.ind_params)| + #|md.(E.ind_bodies)|) (bodies cd.(E.cstr_args)) = true /\
      brfrag Σ (bodies cd.(E.cstr_args)) = true
}.
```

For `reduce`'s program `P = mk_lazy_prog Σ Γ lazy_policy t`: `tb = lp_tb P`,
`rd = lp_rd P`, `F = lp_F P`, `glob = lp_glob P`, `lvl = front_level Σ`, and
`L` the leaf set the tables were built from (the closure's leaves).  `fh_glob`
is stated on the strict translation; `lp_glob g = strip (lp_gcode g)` and
`strip_tr` turns one into the other.  No atom-injectivity is needed (the
reflection always knows the source atom).  The flag facts of
`head_normal_transfer` hold for `lazy_flags` by computation.

## Acceptance criteria

| criterion | evidence |
|---|---|
| `red1_trans`: a `cred F` step of `trans_il tb t` is the image of a `red1t` step of `t` | `red1_trans` (code at depth 0, any policy, via `strip`), `red1_trans_gen` (any depth) |
| `ired_trans` (many steps) | `ired_trans` |
| `sn_cred` (`Acc (cred F)` of the goal's code under SN) | `sn_cred`, `sn_cred_code` (premise: C3's `acc_red1t`, squashed as `red1t_sq`) |
| head-normality transfer | `head_normal_transfer`, `head_normal_no_head_step` (see deviation 3) |
| reviewer: frozen cases neutral | `reflect_case_head`: `cr_ind (tb_ctor i k u) = tb_ind i false` (`fh_ctor`) and `= tb_ind ci_ind (is_frozen cv)` give `is_frozen cv = false` by `fh_ind_inj`; a frozen case has no ι |
| reviewer: inert cofix neutral | `reflect_cofix`: the head atom `ACofix` has no δ body (`cred_noatom`), `ihead_spine` excludes β/fix on an atom head; only congruences (`rt_cofix_ty/body`) remain |
| reviewer: FixRel matched by `red1t`'s fix rule | `fix_rel_ok_ts` (`fix_rel_ok` ⇒ `tred_fix_relevance = Some Relevant` via `itele_binder_ts`), used in `reflect_app`; converse `fix_rel_ok_ts_conv` for the head transfer |
| §7: no Admitted/admit/Axiom | `grep -n "Admitted\|admit\." lazy/theories/*.v lazy/il2/*.v` empty; no `Axiom`/`Parameter` outside `EngineSpec.v` |
| §7: Print Assumptions | all seven theorems: `PrimString.string`, `PrimInt63.int`, `PrimFloat.float` only (the primitive types of `Ast.term`) — closed otherwise |
| §7: build | `make -C lazy clean; make -j8 lazy` green; `EngineSpec.v` unchanged |

## Print Assumptions (verbatim, each of red1_trans, red1_trans_gen, ired_trans, sn_cred, sn_cred_code, head_normal_transfer, head_normal_no_head_step)

```
Axioms:
PrimString.string : Set
PrimInt63.int : Set
PrimFloat.float : Set
```
