# Run 296 resume note (nested list guard: N3/N4 blocked on a design point)
Landed: 300f1fac9 (`outer_okb` checks `T == tInd ci_ind (puinst p) (pparams p)`; rose test accepted).

Obstruction: the planned N4 route via `fix_sol_rec` cannot work.
`fix_sol_rec`/`rval_eq` (Core/ModelWfRec.v, `Hext`) need: for every `rec` typed ONLY on the
children of node `t`, `fstep t rec` depends only on `rec` at the children. But `fstep t rec`
interprets the inner `tFix [d] 0` with slot `f := curn rec = lam ⟦T⟧ (a ↦ rec a)`; its value
is `lam in_L (lfold ..)` (`inner_fix_value`) only if the inner solution is in `Π L Q`, i.e.
`cons_ok` for ALL `a ∈ ⟦T⟧` (`app (γ F) a ∈ P`), which a rec typed on children does not give
(otherwise `interp (tFix ..)` is the no-unique-solution junk, and depends on rec off children).
Same for `Hinv`: the application tree around the inner fixes in a branch (rose: `S (sizes l)`)
is typed only through `hbody`, which needs `f` typed on all of `⟦T⟧`. IZFU is intuitionistic,
so a typed `f` agreeing with `rec` on the children cannot be built (no decidable membership).
Uniqueness is fine (a solution is typed globally); existence is what fails.
Needed decision (pick one):
(A) add an outer obligation to `nested_obligations`: per outer fixpoint,
    `[x : T; y : Q] ⊢ tCase ci p (tRel 0) brs' : P` where `brs'` replaces every leaf
    `tFix [d] 0 · tRel j` by `tRel (S #|bcontext|)` (the slot of f), with checker side
    conditions: in each branch all leaves are the same term, all inner fixes have the same
    codomain `Q`. Rose passes (one branch, one leaf). The test only assumes `wf_ext`, so
    no extra proof there. Then: V := rval of a semantic step
    `fstep' x rec := interp [x; Y x rec; γ] case'` with `Y` = selected branch's
    `lfold` on its list field; Hext by lfold congruence on the field spine, Hinv by the new
    obligation + nil/cons obligations (local lfold typing by induction on the spine); then `fix_sol_of_nodes` (ModelFix.v:551) with `fstep V ≡ fstep' V` for globally typed V
    (inner_fix_value + a leaf-replacement lemma like `repl_interp`).
(B) per-branch obligation over `bcontext` (needs field values in its types): harder.
(C) IZFU_EM: not compatible with the current NoChoice/IZFU instantiation.
Either way N3 is still needed: (i) the list field of a node is in `g_ind list [⟦T⟧]`
(checker must also check the ctor argument type `tInd list u [tRel _]`), (ii) induction on
`⟦T⟧` with IH on spine elements of list fields (block_lfp_ind_on, Mutual/ModelLfpOn.v:66).
