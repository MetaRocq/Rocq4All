# PROTOTYPE benchmark harness (lazy port, WP-B2).  Run from lazy/bench after
# `make safechecker` at the top: `make` builds the Rocq side and the
# extraction, `make harness` the OCaml binary, ./run.sh the measurements.
all: coq

# A git-ignored metarocq-config (absolute -R lines, e.g. pointing at another
# worktree's built MetaRocq, as lazy/Makefile's) replaces the relative
# MetaRocq lines of _RocqProject.in.
_RocqProject: _RocqProject.in $(wildcard metarocq-config)
	if [ -f metarocq-config ]; then \
	  { cat metarocq-config; grep -v '^-R \.\./\.\./' _RocqProject.in; } > _RocqProject; \
	else cp _RocqProject.in _RocqProject; fi

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

BenchRows.v: gen_rows.py
	python3 gen_rows.py > BenchRows.v

export OCAMLPATH := $(abspath ../../template-rocq):$(OCAMLPATH)

# BenchExtract.v writes extracted/; its row data is then shrunk by
# share_literals.py (hoisting repeated literals).  ulimit: extraction of
# large quoted environments can use tens of GB (see gen_rows.py, BIG_ENV).
coq: Makefile.rocq BenchRows.v
	mkdir -p extracted
	bash -c 'ulimit -v 16000000; $(MAKE) -f Makefile.rocq'
	python3 share_literals.py extracted/BenchRows.ml

# WP-U5: `make harness` is the unary build (cyclic infinite fuel, the
# checker's numerals); the int-numeral build is `make harness-int`.
harness: unary

harness-int: coq
	./build_harness.sh

# WP-V7 step 6b: the same drivers without the numeral directives (nat,
# positive, N, Z as Rocq's inductives, as in pipeline/), on the cyclic fuel.
BenchExtractUnary.v: BenchExtract.v gen_unary.py
	python3 gen_unary.py

unary: coq BenchExtractUnary.v
	mkdir -p extracted-unary
	bash -c 'ulimit -v 16000000; rocq compile $$(grep "^-R" _RocqProject | tr "\n" " ") BenchExtractUnary.v'
	python3 share_literals.py extracted-unary/BenchRows.ml
	UNARY=1 ./build_harness.sh

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean
	rm -rf extracted _build extracted-unary _build-unary BenchExtractUnary.v

.PHONY: all coq clean harness harness-int unary
