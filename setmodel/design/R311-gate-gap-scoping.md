# Run 311: what still separates the old gate from the direct gate

This was a scoping run, so no theory file changed.  The witnesses are in
`tests/Nested/GateGapWitnesses.v`.  For each witness, `vm_compute` proves
`T.E.mvp_env_okb Σ.(declarations) = true` and `D.direct_okb Σ = false`, and
the module `Native` there shows that the Rocq kernel accepts it.  The
probes were run with φ empty unless stated otherwise.

**Kernel rejects an old-gate-accepted environment:** none found.

## Verdicts

| Q | Verdict | Witness / lemma | Failing conjunct |
|---|---------|-----------------|------------------|
| Q1(a) several product layers | no gap: the old gate rejects (`forall n m, W A`) | none (probe `env_a`) | none |
| Q1(b) domain mentions the parameter / an earlier field | no gap: the old gate rejects both | none (probes `env_b`, `env_b2`) | none |
| Q1(c) dependent codomain | **gap** | `pftree_Σ`: `pfbox (P : nat -> Type0) := mk (forall n, P n)`, `Tree := node (pfbox (fun _ => Tree))` | `nested_env_okcb` → `nested_okcb` (`vblock_okb`): `pfbox` is not registered by `cs_ofA (valtC φ)` |
| Q1(c) indexed W with an index that depends on the codomain | reverse gap only (the old gate rejects, the direct gate accepts) | probe `env_c` | none |
| Q1(d) container of container / two containers | no gap: `list (list T)`, `W (list T)` and `list (W T)` are rejected by closed mode (`list (list T)` is accepted in capture mode and by the direct gate); two containers in two fields pass both gates | none | none |
| Q1(e) indexed containers | no gap found: vec, vlist, pall and all kidx_* pairs pass both gates | none | none |
| Q1(f) mutual through a container | no gap: A/B mutual through `list` and through `W` pass both gates | none | none |
| Q2 capture mode | **gap** | `mrtree_Σ`: `mrbox (P : Type0) := mrx (n m : nat) (p : (fun _ _ => P) n m)`, `Tree := node (mrbox Tree)`; closed mode rejects it, capture mode accepts it | `nested_env_okcb` → `nested_okcb` (`vblock_okb`): `mrbox` is not registered (its field is a beta-redex) |
| Q3 `supported_declb` / `sprop_elim_proofsb` | no gap (argument plus one lemma) | `mvp_source_shapeb_sprop_elim` (proved): `mvp_source_shapeb md = true -> sprop_elim_proofsb md = true`.  `supported_declb` follows from `nested_okcb` through its `rel_blockb` conjunct | none |
| Q4 `cont_okbA` | no witness | argument below; probe: a container whose domain contains a `tCoFix` | none |
| Q5 constraints φ | no witness | 34 pairs × 4 consistent φ (`u ≤ Set`, `Set = u`, `Set ≤ u`, `u = v`): the direct verdict never changes | none |

### Q3 argument

- `mvp_nested_block_checksb` and its capture-mode variant both start with
  `mvp_source_shapeb`, which forces non-propositional sorts and
  assumption-only constructor arguments.
- Non-propositional sorts make `sprop_elim_proofsb` true; this is the
  lemma above.
- Assumption-only arguments make `lets_no_occb` true.
- What `rel_blockb` needs beyond these is `rec_args_ok`: no later field
  depends on a recursive field.
- Probes:
  - `T1 := node (l : list T1) (b : lbox (list T1) l)` and
    `T2 := node (t : T2) (b : lbox T2 t)` are accepted by the kernel and
    rejected by **both** gates.
  - Prop and SProp sources nested through `list` or `W` are rejected by
    the old gate.

### Q4 argument

- `reg_okb` (ModelContRedex.v:373) already requires
  `forallb (wfm (fun c => negb (kn == c)) p1) (ce_doms _)`.
- So for an entry registered through `reg_okb`, `ce_freshb kn'` can fail
  only in two ways:
  - (i) `kn' = ce_kn`, a duplicate name, which `wf` excludes (fresh
    globals);
  - (ii) a domain mentions the later name `kn'`, which `wf` excludes by
    scoping, but the repo has no lemma "typed ⇒ names declared" outside
    model soundness.
- Entries registered through `valtC` (the alternative in `valtbP`,
  ModelNestedShape.v:266) have **no** `wfm` check on their domains.  This
  is the only route to a failure that is neither a name clash nor a
  scoping failure.
- Probe:
  - `cb (P : (fun _ : cs => nat) (cofix f := cc f) -> Type0)`, over a
    coinductive `cs`, is accepted by both gates as a plain block.
  - It is registered by neither route, so `cont_okbA` stays true.
  - Nesting a tree through it is rejected by the old gate.
- No witness found.

## Direct-route extensions needed

1. **E1 (Q1(c), size M):** register containers whose field is a product
   layer whose codomain is a higher-order parameter applied to the bound
   variable (`forall n, P n`).  This means extending the field view
   `pviewF` (Mutual/ModelContainerFam.v:484) and the check `vregck`
   (Mutual/ModelVirtualReg.v:173).  The non-product case `P n` (`pbox`)
   is already registered.
2. **E2 (Q2, size M–L):** reduce container fields by beta before
   registration, in `famc_okgb` / `regfs` (Mutual/ModelContAuto.v:351–370)
   and in `vblock_okb`.  It is L if the interpretation lemma has to be
   proved invariant under beta for fields.
3. **E3 (Q4, size S, optional):** add the `wfm` domain check that
   `reg_okb` already has to `valtbP`.  Then `cont_okbA` would follow from
   fresh names plus scoping.
   DONE (after run 317): the check was added in `valtC` (the instance of
   `valtbP` used by the direct gate, Mutual/Instance/ModelNestedShapeC.v),
   and `cont_okbA_wf : wf Σ -> cont_okbA (valtC φ) (Some φ) decls = true`
   is proved in Mutual/Instance/ContFreshTyped.v from fresh names and
   `typed_names_ok` (Mutual/TypedNames.v: a well-typed term mentions only
   declared names).  Corollary `mvp_env_okb_direct_okb_wf` in
   GateImplication.v.

## Smallest extra hypothesis (stated, not proved)

Together with `cont_okbA`, it replaces `nested_gap_ok` in
`mvp_env_okb_direct_okb_restricted` (GateImplication.v:86).  Its
sufficiency follows from the Q3 argument (`rel_blockb` inside
`nested_okgb` gives `supported_declb`; `mvp_source_shapeb` gives
`sprop_elim_proofsb`):

```coq
Fixpoint nested_reg_ok φ (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => nested_reg_ok φ rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md = false ->
     E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
     D.nested_okcb φ rest kn md = true) /\ nested_reg_ok φ rest
  end.
```

## Not examined

- The `mvp_env_okb_x` / `_u` / `_n` gates under `up_orc`, and their
  environments (`ubox`/`utree`, `sbox`/`stree`, `k1`, `nbox`, `pallc`).
- Variants of `pfbox` / `mrbox` other than the two witnesses.
- Constants inside environments.
- Inconsistent φ: `wf` excludes them anyway.
- Whether `valtC` can register an entry with non-`wfm` domains.  Only one
  `tCoFix` probe was tried.
