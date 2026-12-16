# R299 resume (set-model run 299) — stopped for context, no proof landed, tree clean
Nothing proved this run; R298-resume.md route stands. New findings for N3 (block_lfp_ind_on), each checked
against the sources:
1. Valuation guard. block_lfp_ind_on's IH is `vagree w1 w -> P ..`. Under gV R the leaf field type
   L = tInd lst pu' [tInd ind pi pparams] (closed; leaves_okb/inner_okb: pi = outer match p.(puinst))
   is read at w1 = subst_instance_valuation pi w, w = subst_instance_valuation pi v. Nothing in
   env_model/params_below gives vagree w1 w for arbitrary pi.  It holds for pi = [] (poly := val _ zero,
   mono unchanged) and for pi = abstract_ind_instance (ModelGlobal.vagree_abstract, needs the length).
   Proposed narrowing (decision needed, not done): add `(p.(puinst) == [])` to outer_okb
   (rose test has instance []; size_nested should still compute).
2. Where lst lives. single_declb holds for kn (plain_blockb in outer_okb) and lst (list_shapedb).
   Split Σ.decls = pre ++ (kn, InductiveDecl mdecl) :: rest at the first kn; kn ∉ pre ∪ rest.
   Needed Leibniz helpers (easy inductions on decls, cbn through ind_of/genv_of):
   - (genv_of (pre ++ rest)).(g_ind) i = (genv_of rest).(g_ind) i when i.mind ∉ names pre;
   - (genv_of d).(g_ind) i _ _ _ = ∅ when i.mind ∉ names d.
   Cases: lst ∈ rest → g0.g_ind lst ≡ (genv_of Σ).g_ind lst, then list_model_spine Σ m with X := fib R;
   lst ∈ pre → field ∈ ∅, absurd; lst = kn → leaf type ≠ both cons field types (cons_argsb: tRel 0,
   tInd _ _ [tRel 1]), absurd.
3. genv_of_rec needs block_noocc kn mdecl = false: from the leaf field type (no_ind_occ kn false on
   tInd lst _ [tInd ind ..], ind.mind = kn) via variant_ctor_b of the k-th ctor.
4. Field extraction from ctor_fits (gV R): tsat over ctel = rev cstr_args; candidates
   ModelSound.tsat_ass_nth (Core/ModelSound.v:356), ModelCase.tenv_assumption_context; field q of
   cstr_args is tRel q in the branch (g_branch list is innermost-first, branch_sem_ass).
NEXT exact lemma (unchanged): N3 interface, then `nested_cover`; then N4 as in R298-resume.md.
