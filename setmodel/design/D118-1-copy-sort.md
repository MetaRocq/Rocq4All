# D118-1: the sort of a copy whose key has a moved type argument

Run 119 design study. Nothing here is implemented. Numbers marked
*recorder* come from the native recorder (untrusted, see
`design/upb-recorder/r119/`), under the universe table certified in Rocq
to a fixed point (377 true pairs, 79 false pairs).

## 1. The phenomenon

A born key is a container applied to arguments, `C@{u} a1 .. an`. An
argument `a` at parameter position `j` is *moved* when it does not mention
the target but mentions local binders of the constructor it sits in
(`mvp_bix_mvb target d a`), or when it sits at a non-uniform parameter
(`mvp_bixn_mvb`, `theories/NestedMvpBornNu.v:102`). A moved argument is
replaced in the key by a variable, and the key gets one more capture: the
moved binder built by `mvp_bixn_binders` (`NestedMvpBornNu.v`), whose type
is the type of parameter `j` and whose sort is the sort of that parameter:

    nb_sort := subst_instance u dc.(decl_sort)
    nb_type := subst (rev prev) 0 (subst_instance u dc.(decl_type))

When the parameter is a type parameter `A : Type@{l}`, the moved binder is
`X : Type@{l}`, a capture of sort `l+1`.

Captures are, in the generated block, both indices of the copy and
arguments of each of its constructors (forced indices):
`nested_body_indices view := nested_binders_context (nbv_captures ++ nbv_indices)`
and `nested_parameters_prepend` (`theories/NestedMutualDeclarations.v:89,120`).
PCUIC counts them as constructor arguments, so the sort of the copy must
be above every capture sort. The born table computes

    nbv_sort := mvp_cap_sort_u kc k.1.2 cmd (ind_sort@[k.1.2])

(`mvp_copy_body_bixk_n2`, `NestedMvpBornNu.v:351`; `mvp_cap_sort_u`,
`mvp_cap_sorts_okb_u`, `theories/NestedMvpBornIxW.v:36,39`; `mvp_sort_lift`,
`mvp_cap_sort`, `theories/NestedMvpCompile.v:975-984`): the container sort
when every capture sort is below it, its supremum with the capture sorts
otherwise. With a moved type argument at level `l` and a container at sort
`l` (`prod@{l,l}`, `sigT`, ...), the copy lands at `l+1`.

The copy replaces a field of the parent copy. That field was
`C@{u} a1 .. an` at the declared field sort `l` of the parent container;
the born field check `mvp_born_sortb_n3u` (`theories/NestedMvpBornUp.v:116`)
needs copy sort `<=` field sort, that is `l+1 <= l`, which is false (17
such pairs were refuted in Rocq in run 118, the remaining ones in run 119).

Measured on `PCUICTyping.typing` (*recorder*, 78 entries): the field test
fails on exactly 14 entries, each on one field, always with the sort test
false and the capture test true:

| entries | field |
|---|---|
| 26 | `All3_cons` field 6 |
| 39 | `All2_cons` field 4 |
| 49, 50 | `All2i_cons` field 4 |
| 34, 36, 37, 38, 62-67 | `existT` field 1 |

The copies responsible are the 17 entries with a capture sort containing
`+1` (23 24 41 51 52 55 57 58 59 60 61 72-77). Example: entry 26, key
`All3 branch branch term (fun ...)`; field 6 of `All3_cons` has declared
sort `Type@{All_Forall.537}`; its born key is `prod@{537,537} [Rel 0, ...]`
with last capture `Sort(Type@{537}) : Type@{537+1}`; the copy sort contains
`All_Forall.537+1`.

This is not the sort difference seen on the 18 old copies in `hcpsa`
(T3, run 119): that one is the capture lift of term-level captures
(`global_env_ext`, `context`, `term`, ...), with no `+1`.

## 2. Option A: do not count moved binders in the sort of the copy

Idea: a moved binder is determined by the index of the copy, so it adds
nothing to the size of the copy; the copy could stay at the container sort.

Two readings.

**A1, moved binders as parameters.** Not available. The parameter context
of a mutual block is shared by all its bodies (`ind_params`; the generated
block is `nested_declaration_block target univs (mvp_params md) originals cps`,
the same `mvp_params md` for originals and copies). A moved binder belongs
to one key, takes different values at different occurrences inside the same
block, and the originals have no value to supply for it.

**A2, forced indices not counted.** Semantically sound: the model
interprets the copy at its captures as the container at the key arguments
(copy = container), a set of the universe `l` of the container. But the
syntactic typing of the born environment Σ′ fails. The places that consume
"capture sort `<=` copy sort":

- `theories/NestedMvpBornBody.v`: `mvp_born_copy_body_check` (:217) builds
  the PCUIC `check_ind_sorts` of the copy from that of the container
  (`mvp_check_ind_sorts_gen`, `constructor_arg_smaller`), with
  `mvp_cap_sort_okb_smaller` (`NestedMvpTarget.v:8384`),
  `mvp_cap_sort_okb_u_smaller` (`NestedMvpBornIxW.v:59`),
  `mvp_copy_universes_smaller_sh` (:58), `mvp_copy_universes_smaller_id_sh`
  (:94) and the `mvp_sort_lift_*` lemmas of `NestedMvpCtorTyping.v`
  (Section SortLift);
- from there `mvp_born_bodies_check` (:416), `mvp_born_target_environment`
  (:443) and the born-environment step theorem
  `nested_target_step_born_env` (`theories/ModelNestedBornStep.v:17`);
- the old block has the same chain in `theories/NestedMvpBodyCheck.v`
  (`mvp_copy_universes_smaller` :205, `_id` :242);
- the typing of the constructors of a copy is stated at that sort:
  `nested_constructor_typed Σt target uabs .. (mvp_cap_sort (kcT k) k.1.2 cmd bc.(ind_sort)@[k.1.2]) ..`
  (`born_ctor_typed_gb`, `theories/NestedMvpBornCtor.v:142`).

With A2 the born block does not satisfy `check_ind_sorts` unless
`l+1 <= l`, so Σ′ is not a well-formed PCUIC environment. Either PCUIC gets
a universe rule aware of forced indices (outside `setmodel/`, a change of
the typing judgment, hence of the public statements), or the born-env step
theorem and the planned link back to Σ stop going through `wf Σ′`. Both
are in the category "stop and report": A changes the planned link back.
No public statement changes only if the whole link is redone semantically,
which is a new proof of the step theorem, not an adjustment.

Estimated work for A2 in its semantic form: a new step theorem (several
runs), with an open design question on what replaces `wf Σ′`. Not
recommended.

## 3. Option B: do not move type-valued arguments

Idea: an argument at a parameter whose type is a sort is kept in the key.
Its local variables become ordinary lexical captures (term-level
variables, with their own sorts), as for any kept argument; no binder
`X : Type@{l}` is created.

Measured in the recorder by a scratch copy of the table construction
(`design/upb-recorder/r119/diag20.v`, Section D20; movability test
`(mvp_bix_mvb tg d a && negb (tyv pars j)) || ((nr <=? j) && no_ind_occ tg a)`
with `tyv pars j` = "parameter `j` has type `tSort _`"). With the switch
off the scratch copy reproduces the real table (same 78 keys), which
validates it.

| | real construction | option B |
|---|---|---|
| passes to closure | 2 (16, 72, 78) | 2 (16, 68, 74) |
| terminates, closed under one more pass | yes | yes |
| entries | 78 | 74 |
| captures, total | 400 | 341 |
| captures, maximum per copy | 12 | 11 |
| entries with a `+1` capture sort | 17 | 0 |
| entries with `mvp_cap_sorts_okb_u` false | 19 | 4 (11 12 23 24) |
| entries failing the sort/capture field test | 14 | 0 |
| born fields, total | 179 | 175 |
| container heads | prod 37, others below | prod 33, others identical |

(other heads: sigT 12, All 6, ctx_inst 4, All2 3, All2i 2,
case_branch_typing 2, case_side_conditions 2, primitive_typing_hyps 2,
target 2, and one each of All3, All_local_env, conv_ctx_inst,
All_def_body_c, All_def_type_c, All_local_env_c.)

The four entries with the capture test false under B (11, 12, 23, 24) are
copies whose term-level captures are above the container sort; their sort
is lifted by the captures as today, and their parent fields pass the field
test (0 failures).

The capture growth feared in D83-1 does not occur on the real block: the
table is smaller and the captures fewer.

Not measured: the index conversion (`ixcv`), the constructor lead, the β
key check and the per-entry cap under B. They read the compiled copies,
and `mvp_copy_constructor_bixk_n2` calls the real `mvp_bixk_at_n2`; a
measurement needs scratch copies of the whole compile. Entries 11, 15 and
18 fail today for reasons independent of D118-1 (see the run 119 block of
`NESTED_MODEL_HANDOFF.md`) and will keep failing under B until those are
solved.

What B changes: the table construction (`mvp_bixn_mvb` and what is built
on it: `mvp_bixn_kept/mvs/args/binders`, `mvp_bixn_key`, `mvp_bixk_at_n2`,
`mvp_bixk_step_n2`, `mvp_bixk_pass_n3`, `mvp_bixk_iter_n3`,
`mvp_btab_bixk_n3`, `mvp_bshare_bixk_n3`, `mvp_copy_constructor_bixk_n2`,
`mvp_copy_body_bixk_n2`), and with it the keys of the table. It does not
change copy = container, the model, the sort computation, the born-env
step theorem or the link back to Σ: Σ′ stays a PCUIC environment. No
public statement mentions the table.

How to do it additively: the construction and its lemmas become a section
over the movability test `mvb : nat -> nat -> nat -> term -> bool`, with
the properties the proofs use as hypotheses (a moved argument has no
occurrence of the target; the test agrees with `mvp_bix_mvb` on what the
lemma `mvp_bixn_mvb_uniform` states); the present construction is the
instance at `mvp_bixn_mvb`, the new one the instance at the guarded test.
The gate does not read the born table of the n3 construction (the n3
acceptance is not linked to a consumer theorem yet), so its evaluation
time is not concerned.

A variant B′ keeps an argument only when its moved binder would be above
the container sort (a test on universes, asked to the oracle, in place of
the syntactic test on the parameter type). It moves strictly more than B
and gives the same 14 fields; it makes the construction depend on the
universe oracle. B is simpler and was the one measured.

Estimated work: one run to parametrise the construction and the recorder,
and to measure all conjuncts under B before any proof is restated (the
measurement decides whether B introduces new failures in `ixcv`, lead or
β); one run for the lemmas that mention the movability test by name
(`NestedMvpBornNu.v`, `NestedMvpBornChecksN3.v`, `NestedMvpBornUp.v`,
`NestedMvpBornLeadGx.v`, `NestedMvpBornLx.v`, `NestedMvpBornLp.v`).

## 4. Option C: raise the field sort

The field of the parent copy would take the sort of the born copy. The
field sort then exceeds the sort the container declares for it, the parent
copy rises in turn, and so on up to the block; copy = container is lost
for sorts and the link back to Σ changes. Not wanted, not studied further.

## 5. Other options considered

- **Instantiate the container one level up** (`prod@{l+1,l+1}` in the
  key). The born field still has to be compared with the parent's declared
  field sort `l`: same false pair, it is option C seen from the key.
- **Capture the type argument by its local variables only.** This is what
  a kept argument does (lexical captures): it is option B.
- **Refuse the block.** 14 entries of the reference block depend on it;
  not an option for the acceptance.

## 6. Recommendation

Option B. It removes the 14 failures at the place where they are created,
keeps Σ′ a PCUIC environment and the planned link back untouched, changes
no public statement, and on the real block it gives a smaller table with
fewer captures (*recorder*). Its unknowns are the conjuncts that could not
be measured without a full scratch compile; the first step of the next run
should be that measurement.

Option A is sound in the model but cannot be typed in PCUIC as it stands;
choosing it means redoing the born-env step theorem without `wf Σ′`.

Decision needed: approve B (the born table of the reference block changes:
74 entries in place of 78).
