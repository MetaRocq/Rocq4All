# Distributed under the terms of the MIT license.
# Run from safechecker: make -f benchmarks/Makefile
.DEFAULT_GOAL := run
Makefile.safechecker.conf: _RocqProject.in metarocq-config Makefile
	$(MAKE) Makefile.safechecker

include Makefile.safechecker.conf

.PHONY: run
run:
	$(MAKE) theory
	"$(COQBIN)rocq" compile -q $(COQMF_COQLIBS) benchmarks/ConversionBenchmarks.v
