# R303 resume (set-model run 303) — stopped for context inside E2; tree clean
Landed (NestedListSem.v, end): 1c3720671 `obt`, `Hout`, `fstep_outer`, `Hout_agree_at`, `inner_Q_small` (hQv
derived from the base obligation's sorting, no longer a hypothesis); 18ac38178 `Hout_agree_nil`, `Hout_agree_cons`
(explicit: `hlu` inner list lookup/instance length, `hF` f typed, `hj` leaf field ∈ ⟦L⟧), `branch_okb_leaf`,
`inner_okb_shape`, `benv_slot`; e9ea02bbe `inner_cons_ok_at` (local hF), `lval_local` (leaf value ∈ ⟦Q⟧ and equal
for E/E' agreeing on app (E F) a for a on the field spine l, E j ≡ spine l).
Gap found: leaves_okb allows LEAFLESS branches; there Ysel = ∅ and the outer obligation needs y ∈ ⟦Q⟧. Fix: y0 :=
⟦bn.bbody⟧ of any leaf's inner fix (closed, ∈ ⟦Q⟧ by inner_nil_ok; a leaf exists since brs_codom = Some), and
obt[∅] ≡ case[f] ≡ obt[y0] by outer_case_agree twice (leaf premise vacuous).
NEXT lemma (E2, typing/locality of the outer step at node x with ctor_guard k x):
  Lemma Hout_local ... (hy0 : y0 ∈ ⟦Q⟧) ... (hrs : forall a on the leaf field spine, r (0,⟨a;∅⟩) ∈ ⟦P⟧ ∧ ≡ s ..) :
    Hout g v γ d ci p brs (0,e) r ∈ fconcl .. (0,e) ∧ Hout .. r ≡ Hout .. s
  via Ysel_at + case_sel_at2, lval_local (E := benv r, E' := benv s, F := S #|bcontext|), obligation_at on
  outer_obligation (ctx [ob_bind sT T; ob_bind sQ Q], vals [y; x]). Then hstep for nested_cover, then E3 with
  NF.fix_sol_nested (agree from Hout_agree_nil/cons; node inversion x ∈ g_ind ⇒ ctor_val/ctor_guard/field ∈ ⟦L⟧ still
  to prove: ctor_val k bs = ⟨tag k; enc bs⟩ gives ctor_guard; g_branch = branch_sem for the block; spine ∈ list type).
