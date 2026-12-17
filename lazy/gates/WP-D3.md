# WP-D3 packet — the weak-head readback's facts

Branch `lp-D3` (from `lazy-port` @ 54f3e6303, `lp-C3` @ f84d296fa merged,
fast-forward; C3 was later merged into `lazy-port` with the same content).
New files: `lazy/theories/LazyReadbackFacts.v` (soundness, monotonicity, IL
head normality), `lazy/theories/LazyReadbackTrans.v` (round trip),
`lazy/theories/LazyReadbackWhnf.v` (the `whnf_t` transfer), registered at
the end of `lazy/_RocqProject.in`.  Core change (the fixpoint-telescope
invariant): `lazy/il2/IL.v`, plus proof fix-ups in `ILLazyInv.v`,
`ILLazySound.v`, `ILLazyTerm.v`, `ILStepLemmas.v` (2–3 lines each), and two
edge tests (`LazyEngineEdgeTests.v`).  `EngineSpec.v`: unchanged.
Notes and deviations: LAZY_PORT_PLAN.md, "WP-D3 notes".

## Statements

```coq
(* LazyReadbackFacts.v *)
Theorem trbw_mono : forall v v' u, trbw v = Some u -> tle v v' -> trbw v' = Some u.
Theorem trbws_mono : forall vs vs' us, trbws vs = Some us -> tles vs vs' -> trbws vs' = Some us.

(* Section Sound: Variables (F : flags) (mr : mreadings) (glob : nat -> il). *)
Theorem trbw_sound : forall v T u, twf F mr glob v -> tdec v T -> trbw v = Some u ->
  ired (mr_rd mr) glob F T u /\ iclosed 0 u = true.

(* Section Hnf: Variables (rd : readings) (F : flags). *)
Inductive ihnf : il -> Prop :=          (* the neutral-spine shapes *)
| ihn_lam na A b : ihnf (Ilam na A b)
| ihn_prod na A B args : ihnf (mkIApps (Iprod na A B) args)
| ihn_ctor r args : ihnf (mkIApps (Ictor r) args)
| ihn_atom g args : f_delta F g = false -> ihnf (mkIApps (Iatom g) args)
| ihn_fix_short mfix i d args : nth_error mfix i = Some d -> length args <= fd_rarg d -> ihnf (mkIApps (Ifix mfix i) args)
| ihn_fix_irrel mfix i d args : nth_error mfix i = Some d -> fd_rel_ok d = false -> fd_rarg d < length args -> ihnf (...)
| ihn_fix_stuck mfix i d args a : nth_error mfix i = Some d -> nth_error args (fd_rarg d) = Some a ->
    ihnf a -> iis_ctor_app a = false -> ihnf (mkIApps (Ifix mfix i) args)
| ihn_proj p c args : ihnf c -> redex_head rd F (Iproj p c) = false -> ihnf (mkIApps (Iproj p c) args)
| ihn_case ci pars pr c brs args : ihnf c -> redex_head rd F (Icase ci pars pr c brs) = false -> ihnf (...).
Theorem ihnf_redex_head : forall u, ihnf u -> redex_head rd F u = false.

(* Section HnfRb: Variables (F : flags) (mr : mreadings) (glob : nat -> il).
   Hypotheses (Hbeta : f_beta F = true) (Hzeta : f_zeta F = true) (Hfix : f_fix F = true). *)
Theorem trbw_hnf : forall v u, twf F mr glob v -> is_thunk v = false -> trbw v = Some u -> ihnf (mr_rd mr) F u.
Corollary trbw_head_normal : forall v u, twf F mr glob v -> is_thunk v = false -> trbw v = Some u ->
  redex_head (mr_rd mr) F u = false.
Corollary trbw_not_ctor : forall r ur, twf F mr glob r -> tis_ctor r = false -> is_thunk r = false ->
  trbw r = Some ur -> iis_ctor_app ur = false.

(* LazyReadbackTrans.v *)
Theorem il_to_tterm_trans : forall t d, tfront_clean t = true -> LIs tb (leaves_at lvl Σ d t) ->
  il_to_tterm tb d (trans_at Σ tb lvl π d t) = t.                  (* Section Main: Σ tb lvl π *)
Theorem strip_trans : forall Σ tb lvl π t d,
  strip (trans_at Σ tb lvl π d t) = trans_at Σ tb lvl strict_policy d t.
Corollary il_to_tterm_strip_trans : forall Σ tb lvl π t d, tfront_clean t = true ->
  LIs tb (leaves_at lvl Σ d t) -> il_to_tterm tb d (strip (trans_at Σ tb lvl π d t)) = t.

(* LazyReadbackWhnf.v, Section Transfer: Variables decls Γ tb rd F u, Hypotheses Hatoms Hprod Hcase Hneu
   (below). *)
Theorem ihnf_whnf_t : ihnf rd F u -> ∥ whnf_t decls Γ (il_to_tterm tb 0 u) ∥.
Corollary trbw_whnf_t : forall decls Γ tb F mr glob v u,
  f_beta F = true -> f_zeta F = true -> f_fix F = true ->
  twf F mr glob v -> is_thunk v = false -> trbw v = Some u ->
  Hatoms -> Hprod -> Hcase -> Hneu ->   (* the four hypotheses, spelled out in the file *)
  ∥ whnf_t decls Γ (il_to_tterm tb 0 u) ∥.
```

`LIs tb ls := forall l, In l ls -> leaf_inv tb l` (the tables invert each
leaf: `tb_atom_of tb (tb_atom tb a) = a`, likewise for constructors,
inductives with the frozen bit, instance entries, projections; `Lbad` is
`False`).  `tfront_clean t`: no `tCast`/`tVar`/`tEvar`/primitive/array,
every `tApp f args` with `f` not an application and `args <> []`, every
`tCoFix` with at least one component (the shapes `trans` produces).

The `whnf_t` hypotheses (over `inpos u c`: `c` is `u`, or, transitively,
the scrutinee of a match, the argument of a projection, the recursive
argument of a fixpoint whose binder is relevant (`ip_fix` carries
`fd_rel_ok d = true`; an irrelevant one is unevaluated code), on the spine
of a visited position):

```coq
Hatoms : forall c g args, inpos u c -> c = mkIApps (Iatom g) args -> f_delta F g = false ->
  atom_ok decls Γ tb (tb_atom_of tb g) args.
  (* AHyp j: Γ's j-th declaration has no body; AConst c _: declared, no body;
     ASort _: args = []; AInd: True; ACofix meta _: args <> [] and the encoding decodes
     (cofix_comps succeeds); AHole: False *)
Hprod : forall c na A B args, inpos u c -> c = mkIApps (Iprod na A B) args -> args = [].
Hcase : forall c ci pars pr x brs args, inpos u c -> c = mkIApps (Icase ci pars pr x brs) args ->
  exists md id, tred_inductive decls (fst (tb_ind_of tb (ci_ind_i ci))) = Some (md, id) /\
    id.(ind_relevance) = (if snd (tb_ind_of tb (ci_ind_i ci)) then Irrelevant else Relevant).
Hneu : forall c k x, inpos u c -> nchild tb rd F k c x -> whnf_t decls Γ (il_to_tterm tb 0 x) ->
  whne_t decls Γ (il_to_tterm tb 0 x) +
  (k = NKproj × ∑ mfix idx args, il_to_tterm tb 0 x = mkApps (tCoFix mfix idx) args).
  (* nchild tb rd F: the scrutinee of a NON-FROZEN match whose rule did not fire
     (redex_head rd F (Icase ..) = false), the argument of a projection that did
     not fire (redex_head rd F (Iproj p x) = false), the recursive argument, not a
     constructor application (iis_ctor_app x = false), of a fixpoint whose decoded
     binder is relevant (fd_rel_ok d = true) *)
```

## Print Assumptions

`trbw_mono`, `trbw_sound`, `trbw_hnf`, `trbw_head_normal`, `trbw_not_ctor`,
`ihnf_redex_head`: **Closed under the global context.**
`il_to_tterm_trans`, `il_to_tterm_strip_trans`, `strip_trans`,
`ihnf_whnf_t`, `trbw_whnf_t`: `PrimString.string`, `PrimInt63.int`,
`PrimFloat.float` (the primitive types of `Ast.term`; a subset of the driver set).

## The fixpoint-telescope invariant (WP-A2 review item)

`IL.v`: `ifix_ok`'s `Ifix` clause is now `fix_hdr_ok mfix i && forallb (...)`
with `fix_hdr_ok mfix i := Nat.ltb i #|mfix| && forallb fd_tele_ok mfix`,
`fd_tele_ok d := itele_ok (fd_rarg d) (fd_type d)`, and `itele_ok` the
boolean form of `itele_binder <> None` (`LazyReadbackFacts.itele_ok_binder`).
So every fixpoint value's code has it (`tw_fix` carries `ifix_ok`), and a
component blocked on its code is blocked on its decoding
(`fix_dec_nth`, by `fd_rel_ok_dsubst_eq`).  The evaluator's preservation of
`ifix_ok` is unchanged (code is only decomposed); 7 proof lines in the core
read the clause and were adjusted.  The front end's `lazy_checks` already
runs `iscoped` (hence `ifix_ok`) on the goal's and every δ body's code, so a
non-telescope fixpoint is now **declined** (`lazy_front = None`) instead of
blocked: `rv_fix_rarg_far` (rarg beyond the telescope) and
`rv_fix_const_type` (type a constant) in `LazyEngineEdgeTests.v` now expect
`None`.  Both are untyped (`wf_fixpoint`).

## What D2 must discharge

1. **`lp_ok` on typed input** now also needs the telescope check (part of
   `iscoped` via `ifix_ok`).  Exactly: for every `tFix mfix` subterm, at any
   position and under any binders, of
   - the goal,
   - each translated δ body: constant bodies (`subst_instance u cst_body`)
     and let-bound hypothesis bodies (`lift (S j) 0 decl_body`),
   - the branch-context let bodies read from Σ (`tred_branch_context`'s
     let bodies, translated at `strict_policy`), and
   - the components (types and bodies) of every `tCoFix` among these,
   `forall d ∈ mfix, itele_ok (rarg d) (trans_at Σ tb lvl π d0 (dtype d)) = true`
   at the depth `d0` of that occurrence.  From `wf_fixpoint`/`check_one_fix`
   (`decompose_prod_assum` + `smash_context`: `rarg < context_assumptions`);
   `trans_at` keeps the product/let telescope, so the IL telescope has the
   binder.
2. `LIs (lp_tb P) (leaves_at lvl Σ d t)` for the terms D4 reads back
   (`tbl_ok`), and the table halves of `Hatoms` (AHyp/AConst) and `Hcase`
   (frozen ⇔ declared and irrelevant) for the atoms/entries met.

## What D4 must know

- Chain: `whnf_sound` gives `tdec v T` and `ired (dsubst [] 0 code) T`;
  `reduce_readback` checks `is_bot`; `trbw_sound` gives `ired T u` and
  `iclosed 0 u`; so `ired (strip code) u` (code closed: `dsubst [] 0 = strip`).
  D1 then gives `u = strip (trans_at … t')` for a `red1t`-reduct `t'`, and
  `il_to_tterm_strip_trans` gives `il_to_tterm tb 0 u = t'` (needs
  `tfront_clean t'` and `LIs` on `t'`'s leaves).
- `trbw_whnf_t` gives `∥ whnf_t decls (trans_local Γ) t' ∥` under the four
  hypotheses: `Hatoms`/`Hcase` are table facts (D2), `Hprod`, `ASort`
  unapplied, `ACofix` applied, and `Hneu` are typing facts (canonical
  forms on the typed origin `u'` of `t'`; `Hneu` must also exclude, for a
  relevant match, a constructor of another inductive or wrong arity; the
  IL's "rule did not fire" fact is in `nchild`: `redex_head = false` at the
  match/projection, `iis_ctor_app x = false` at the recursive argument).
- D4 needs a syntactic lemma: `inpos (strip (trans_at … 0 t')) c` yields
  `c = strip (trans_at … 0 s)` for `s` a scrutinee, projection argument or
  (relevant) recursive-argument subterm of `t'` along its head spine, at
  depth 0 (no binder crossed), so the typing of `s` and the `atom_ok` facts
  (in particular "never `AHole`", which is only a cofix-encoding binder
  domain) transfer to `c`.
- `trbw_mono` for `reduce_mono` (with `whnf_mono`, `tle_is_bot`).
- `F` must have β, ζ, fix on (`lazy_flags` does).
