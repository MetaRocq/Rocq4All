# Run 284: `vmd` in theories; the block check rejects `typing` for two more reasons

Base 5942a6288 (run 283). Commits (author tabareau, no trailer):

- 62908c344 T1 step 1: `theories/Mutual/ModelVirtualMember.v`, holding the virtual-member builder `vmd` and its field check `vmd_fields_okb`.
- docs (this note, design/r284, handoff block, README).

T1 steps 2-5, T2 (the env_model instance) and the goal `env_chk = (true,true,_)` did NOT land.
The reason is a finding of this run, given below. The goal cannot be reached by registering convSpec0
alone.

## Finding [m]: `vblock_okb` fails on `typing` and convSpec0 outside the fields

Up to run 283, "typing 228/229" and "convSpec0 661/661" counted only the field part of the block
check, `forallb tfield_okb (allfields md)`. `vblock_okbT` (ModelTupleField.v:892) also requires
`qbody_ok`, `qass_tel`, the npars check, `qsortsb s0 (ptel md)`, a non-propositional sort and an
instance-invariant sort.

Probe P8 (`r284/P8.out.txt`) lists every block of `tyenv` that is not plain-positive, with
(supported, rel_blockb, qbody_ok, qass_tel, npars, qsortsb, ¬prop, inst):

| block | sup | rel | qbody_ok | qass_tel | npars | qsortsb | ¬prop | inst |
|---|---|---|---|---|---|---|---|---|
| typing | T | T | **F** | T | T | **F** | T | T |
| convSpec0 | T | T | **F** | T | T | **F** | T | T |
| term | T | T | T | T | T | T | T | T |

The two failures have these causes (P7, P9):

- **qsortsb.** Every parameter type must be a `tSort s` with `s ≤ s0`. The parameter heads are:
  - typing: [ind; ind] (`checker_flags`, `global_env_ext`);
  - convSpec0: [ind; ind; prod; other; other], where "other" means neither tSort, tInd, tProd nor tRel.

  Value parameters are not supported by the nested-block theory (`tsat_sorts`, ModelContOk.v:398, is
  the only reason qsortsb is needed).
- **qbody_ok.** `qtel_ok` refuses let-in fields (`decl_body = Some _`). The constructors with
  let-in fields are:
  - typing: `type_Case`, with lets at depths 12 and 13;
  - convSpec0: `conv_Case` (4 lets), `conv_iota_rel` (2) and `conv_iota_irrel` (5).

  Their indices pass `qfree`.

`env_chk`'s second component is therefore false on `typing`, independently of the container
registration of convSpec0. `env_model_wf_nestedc` needs the full `nested_okcb`, so T2 cannot be
stated as a closed instance before both points are handled.

## What landed: `ModelVirtualMember.v`

The file contains the syntax only, generic in the parameter position `p1`:
- `vdoms`, `vsort`, `vptype`;
- `vlamp` (the graph of the virtual member on its last r arguments);
- `shead`, `phd`;
- `vt`/`vargs`: a full spine becomes `tInd (kn,1)`, a partial spine becomes `vlamp`, a `tUpA` of a
  P-headed term is dropped, and the self-occurrence slot `p1` is kept;
- `vfld`, `vmd`.

It also has a functor `ModelVirtualMember` (Include ModelTupleField) with
`vmd_fields_okb kn p1 mdecl cs φ bf cdf cwalk := forallb (tfield_okb … md …) (allfields md)`.

This transform differs from run 283's probe `vmd`. It does NOT β-reduce the original redexes
`(λΣΓj. …) a b c` of the fields. Those reductions are not sound in the model when an argument lies
outside the λ's domain. It only reduces the parameter spines it introduces.

Measurements [m]:
- P4: 10 of the 661 fields differ from the run-283 `vmd`, and all 10 pass `tfield_okb`.
- P5: the theory `vmd kn 2 md0` has exactly the fields of the P4 `vmd2` (`allfields` equal, 661).

So `vmd_fields_okb … convSpec0 … = true` is inferred [i] from run 283's 661/661 plus P4. It was not
re-run, because the 661-field scan is forbidden.

## T1 step 2 (partial): the field simulation `vt_sim` and its instantiation

Commits 24c9c8394, 0bbadc39f (`theories/Mutual/ModelVirtualMember.v`):

- `vsafe kn p1 m o pok k t` (syntactic fragment of fields the simulation covers:
  every self occurrence `tInd (kn,0)` keeps `tRel P` in slot `p1`, no
  `tInd (kn,j>0)`, P only as a spine head, partial spines gated by `pok`,
  every other subterm kn-free and P-free).
- Section `VSim` (hypotheses `hc`, `hg`, `hctor`, `hself`, `hbare`, `hfull`, `hpart`):
  `Lemma vt_sim k γ γ' t : Rk k γ γ' -> vsafe kn p1 m o pok k t ->
     interp gA w γ t ≡ interp gB w γ' (vt kn p1 vlp m o k t)`
  where `Rk k γ γ' := γ (k+o) ≡ Fg ∧ γ' (k+o) ≡ D ∧ ∀ i ≠ k+o, γ i ≡ γ' i`.
- Section `VInst` discharges two of the hypotheses for
  `gA := gV g0 kn md (RX X)`, `gB := gV g0 kn (vmd kn p1 md) (RX X')`:
  `vinst_self` (→ `hself`, from `X (fcode 0 l) ≡ X' (fcode 0 (setq p1 D l))`
  when `nth p1 l ∅ ≡ Fg`) and `vinst_full` (→ `hfull`, from
  `X' (fcode 1 l) ≡ appN Fg l` and `appN Fg l ⊂ bbnd (vmd..) _ 1`).

### Not landed: `hpart` is FALSE without a domain fact [semantic, not a proof failure]

`hpart` asks, for a partial P-spine `P a1..an` (0 < n < m),
`interp gB w γ' (vlamp kn md PT (m-n) (map vt args)) ≡ appN Fg (map (interp gA w γ) args)`.
The left side is `lamN (rest of Ds) (fun l => fib … (args ++ l))`, the right side is
`appN (lamN Ds F) args`. When some `interp a_i ∉ D_i` the right side is `∅` while
the left side is a graph over the remaining domains (nonempty when they are).
On convSpec0 the 6 `ctx_inst`/`primitive_typing_hyps` fields apply P to the
parameter `Σ` (#21/#17/#18): the QΦ codes only carry `Gp` (smallness) on
parameters, so `Σ`'s value is arbitrary and the identity fails off typed
parameter fibres. P10 [m] shows the checker needs the partial β (4 fields fail
without it). So step 2 needs ONE of:
 (a) a typed-parameter fibre restriction (value of parameter 3 in
     `interp global_env_ext`), i.e. the same "value parameters" extension as
     finding (1) above, carried into `Rk` together with a binder invariant
     (λ-bound arguments lie in their annotation, which `pok` checks is the
     matching domain);
 (b) a checker that accepts the β-redex `(vlamp m []) @ a` (no partial β),
     after which `hpart` is not needed at all (P10 lists the 4 fields).

Exact next lemma (hbare, provable, not yet written):
`Lemma vinst_bare γ' PT : forallb (closedn 0) (map (fun '(_,_,A) => A) (vdoms PT)) ->
   Sort.is_propositional (vsort md) = false ->
   Fg ≡ lamN (map (fun '(_,_,A) => interp gB w γ' A) (vdoms PT)) (fun l => X' (AC.fcode 1 l)) ->
   (forall l, X' (AC.fcode 1 l) ⊂ bbnd (vmd kn p1 md) (subst_instance_valuation (abstract_ind_instance md) w) 1) ->
   interp gB w γ' (vlamp kn md PT #|vdoms PT| []) ≡ Fg.`

## Next (decision needed)

The plan for `env_chk = (true,true,_)` now needs three theory extensions:

1. **Value parameters in nested blocks.** Generalise `qsortsb` to accept a parameter of type
   `tInd ind u args` of a block registered earlier whose sort is ≤ s0, with values small by
   `bf_of_small`. In the statement of `vblock_parts` (ModelTupleField.v:897), `qsortsb s0 (ptel
   mdecl)` becomes `psmallb s0 (ptel mdecl)`. The consumer `tsat_sorts` needs
   `∀ γ bs, tsat gb w Q γ bs → ∀ i, nth i bs ∅ ∈ 𝕍 (lvl w s0)` from the earlier blocks' smallness
   (`bf_small`-type hypothesis already in `nested_shape_gen`).
2. **Let-in constructor fields.** Extend `QTS`/`QCT` (ModelNestedGen) and `qtel_ok` to let-in
   declarations. The let is interpreted as a substitution, so the field set is unchanged and the
   QΦ codes do not change.
3. **convSpec0 registration** (the old T1 steps 2-5). The next lemma, stated in the r283 notation
   (`Y` the block family, `F` the P part, `D` a fixed small dummy graph in slot 2), is:
   `QΦ[convSpec0] w (Y ∘ erase2) (fcode 0 (ins2 (graph F) l)) ≡ QΦ[vmd kn 2 convSpec0] w (J F Y) (fcode 0 (ins2 D l))`,
   with `J F Y (fcode 0 a) := Y (fcode 0 a)` and `J F Y (fcode 1 xs) := {x ∈ bbnd 1 xs | xs ∈ Ds ∧ x ∈ F xs}`.
   `ModelNestJoin`'s `hJX` must be restricted to a domain predicate (the tag-1 fibre exists only on
   Ds).

Points 1 and 2 are needed for `typing` itself, whatever is decided for convSpec0.
