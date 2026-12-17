# R298 resume (set-model run 298, option 3) — stopped for context, nothing open in tree
Landed: c1069c91c probe (design/r298/probe.txt); 830fdf679 premise restated (`params_below Σ`
after `env_model Σ` in `guard_solutions_at`/`nested_list_semantics`, supplied by
`params_below_nestedc`/`params_below_defs`; `direct_params_below`; before: design/r298/stmts-before.txt);
76b17857d `repl_leaves_interp`, `lrun_ext`, `lfold_ext` (NestedListSem.v, after Section InnerFix).
R297 obstruction is moot: `block_lfp_wit` gives G with `ctor_mono_on G`, `gclosed G` (see probe.txt);
`block_lfp_ind_on` then needs only `genv_ok` (block_base_ok/genv_of_ok), npars (gm_closed/ic_npars),
hpar (`probe_hpar` in probe.txt from params_below + fresh_global via single_declb).
NEXT (N4 route, do NOT use fix_sol_of_nodes/rval directly): `ModelNestedFix.fix_sol_nested`
(Guard/ModelNestedFix.v:169) with defs=[d], m=fun _ => 1, inner 0 = tCase ci p (tRel 0) brs,
body := ordinary_fix_bodies, ok := ordinary_fix_headok (ModelFix.v:862/887; fix_prems components 3,4).
Nodes: fnodes (0,e) = e ∈ dsetn 1 dtype γ (e = ⟨x;∅⟩, x ∈ ⟦T⟧), nodes k≥1 are FalseS; fconcl = ⟦P⟧;
fvals r = [lam ⟦T⟧ (fun x => r (0,⟨x;∅⟩))]; fstep (0,e) r = interp [pfst e; f; γ] (tCase .. brs).
Define H (0,e) r := interp [x; Y x r; γ] obterm (obterm = outer obligation term), with
Y x r := case_sel x (mapi (fun k br => Lval (E_k x r) (leaves br.bbody)) brs),
E_k x r := ctx_env #|bcontext| (g_branch ci k puinst v pv x) [x; lam ⟦T⟧ r0; γ],
Lval E ((tFix [d'] 0, j) :: _) := lfold (ibase d') (istep E (S n) d') (E j), default := ibase of first leaf
(ibase/istep = in_base/in_step read off d'.dbody by a match).
agree (r typed): case_sel congruence at ctor_guard k x, pred_noccur 1 p for params, then per branch
`repl_leaves_interp` with y0 := Lval, leaf value via `inner_fix_value` (nil/cons from inner obligations,
app (E_k F) a = r0 a) and app-lam at E_k j ∈ ⟦L⟧.  determined/cover: H reads r only on the spine
elements of the leaf field (`lfold_ext` + `list_model_spine`); typing from `obligation_at` (outer, y := Y).
N3 interface still to prove (block_lfp_ind_on on fib/bbnd of `ind_of`, blockΨ → ind_sem_v → is_ctor_val
→ ctor_fits/tsat (ctel) of the fields under gV R): for x ∈ ⟦T⟧ there is k < #brs with ctor_guard k x,
the leaf field E_k j ∈ g_ind list [⟦T⟧], and induction on ⟦T⟧ with IH on its spine elements.
Exact next lemma: `nested_cover` (x ∈ ⟦T⟧ -> nested_lfp (determined D B H) (0,⟨x;∅⟩)) from that interface.
Then: nested_list_semantics_holds, T2 (drop hypothesis from list_nested_solutions … rose_size_consistency),
closing verification, docs (brief tasks 4–6).
