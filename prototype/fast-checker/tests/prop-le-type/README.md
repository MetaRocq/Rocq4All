# Prop <= Type in the unproved fast checker

`fast_constant.ml` accepts `Prop <= Type@{u}` at its cumulativity test (`leq`),
for any `u`. Conversion is unchanged. The theory and the proved pipeline have no
such rule, so the proved checker still rejects inputs that need it.
`FAST_CHECKER_PROP_LE_TYPE=0` turns the rule off; a run that used it prints
`fast_checker Prop<=Type uses=N` on stderr.

Inputs (rocq4all dialect, run with `--rocq --prop --template-first`), each is
`pipeline/tests/nat_prop.ndjson` plus one constant `F`:

| File | Constant | Rule on | Rule off |
|---|---|---|---|
| `p_in_prop.ndjson` | `F : Prop := forall A : Prop, A` | ACCEPT | ACCEPT |
| `p_le_set.ndjson` | `F : Set := forall A : Prop, A` | ACCEPT (1 use) | REJECT |
| `p_le_sprop.ndjson` | `F : SProp := forall A : Prop, A` | REJECT | REJECT |
| `type_le_prop.ndjson` | `F : Prop := Prop` | REJECT | REJECT |

The 105 files of `pipeline/tests` give the same verdicts with the rule on and
off, and none uses it.
