# Shared component wrapper. MODEL_COMPONENT is set by the including Makefile.
.DEFAULT_GOAL := all
MODEL_MAKEFILE ?= Makefile.rocq
all: coq

-include ../Makefile.conf
ifneq ($(ROCQBIN),)
  export PATH := $(ROCQBIN):$(PATH)
endif
ifeq ($(METAROCQ_CONFIG),local)
  export OCAMLPATH := $(abspath ../template-rocq):$(OCAMLPATH)
endif

_RocqProject: _RocqProject.in metarocq-config Makefile ../tools/model-recursion-component.mk ../tools/merge-rocq-project.awk
	awk -f ../tools/merge-rocq-project.awk _RocqProject.in metarocq-config > $@

# This per-component graph is kept for installation and maintenance operations.
# Compilation uses the shared graph so cross-component dependencies are built.
$(MODEL_MAKEFILE): _RocqProject Makefile ../tools/model-recursion-component.mk
	rocq makefile --no-rocq-package-warning -f _RocqProject -o $@

.PHONY: all coq theory vos quick install uninstall clean mrproper .merlin html
coq:
	$(MAKE) -C .. -f tools/model-recursion.mk MODEL_COMPONENT=$(MODEL_COMPONENT) coq

# Keep the safechecker entry point available to external callers.
theory: coq

vos:
	$(MAKE) -C .. -f tools/model-recursion.mk MODEL_COMPONENT=$(MODEL_COMPONENT) MODEL_EXTENSION=vos coq

quick:
	$(MAKE) -C .. -f tools/model-recursion.mk MODEL_COMPONENT=$(MODEL_COMPONENT) MODEL_EXTENSION=vos COQEXTRAFLAGS='-unset "Universe Checking"' coq

%.vo %.vos %.vok:
	$(MAKE) -C .. -f tools/model-recursion.mk MODEL_COMPONENT=$(MODEL_COMPONENT) MODEL_TARGETS=$(MODEL_COMPONENT)/$@ coq

html: coq $(MODEL_MAKEFILE)
	$(MAKE) -f $(MODEL_MAKEFILE) html

install: coq $(MODEL_MAKEFILE)
	$(MAKE) -f $(MODEL_MAKEFILE) install

uninstall: $(MODEL_MAKEFILE)
	$(MAKE) -f $(MODEL_MAKEFILE) uninstall

clean: $(MODEL_MAKEFILE)
	$(MAKE) -f $(MODEL_MAKEFILE) clean
ifeq ($(MODEL_COMPONENT),safechecker)
	rm -f benchmarks/*.vo benchmarks/*.vok benchmarks/*.vos benchmarks/*.glob benchmarks/.*.aux
endif

mrproper:
	rm -f $(MODEL_MAKEFILE) $(MODEL_MAKEFILE).conf _RocqProject metarocq-config
	$(MAKE) -C .. -f tools/model-recursion.mk mrproper

.merlin: $(MODEL_MAKEFILE)
	$(MAKE) -f $(MODEL_MAKEFILE) .merlin
