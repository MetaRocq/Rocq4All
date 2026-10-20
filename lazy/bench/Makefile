# PROTOTYPE benchmark harness (lazy port, WP-B2).  Run from lazy/bench after
# `make safechecker` at the top: `make` builds the Rocq side and the
# extraction, `make harness` the OCaml binary, ./run.sh the measurements.
all: coq

_RocqProject: _RocqProject.in
	cp _RocqProject.in _RocqProject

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

harness: coq
	./build_harness.sh

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean
	rm -rf extracted _build

.PHONY: all coq clean harness
