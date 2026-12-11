# Invoke from the repository root. Component targets share this source graph.
.DEFAULT_GOAL := coq
-include Makefile.conf
ifneq ($(ROCQBIN),)
  export PATH := $(ROCQBIN):$(PATH)
endif
ifeq ($(METAROCQ_CONFIG),local)
  export OCAMLPATH := $(abspath template-rocq):$(OCAMLPATH)
endif

SHARED_COMPONENTS := common pcuic safechecker setmodel recursion
COMPONENT_PROJECTS := $(addsuffix /_RocqProject,$(SHARED_COMPONENTS))
MODEL_COMPONENT ?= setmodel
ifeq ($(filter $(MODEL_COMPONENT),$(SHARED_COMPONENTS)),)
$(error Unsupported shared component: $(MODEL_COMPONENT))
endif
MODEL_EXTENSION ?= vo
MODEL_SOURCES := $(shell sed -n '/^[^#].*\.v$$/p' $(MODEL_COMPONENT)/_RocqProject.in)
MODEL_TARGETS ?= $(addprefix $(MODEL_COMPONENT)/,$(MODEL_SOURCES:.v=.$(MODEL_EXTENSION)))

# Editors discover the standard component project files, not the shared one.
# Generate them through their canonical rules even when compilation uses only
# the shared graph. This also keeps their paths current after configuration.
$(COMPONENT_PROJECTS): %/_RocqProject: %/_RocqProject.in %/metarocq-config %/Makefile tools/model-recursion-component.mk tools/merge-rocq-project.awk
	$(MAKE) -C $* _RocqProject

_RocqProject.model-recursion: $(COMPONENT_PROJECTS) $(addsuffix /_RocqProject.in,$(SHARED_COMPONENTS)) $(addsuffix /metarocq-config,$(SHARED_COMPONENTS)) tools/model-recursion-project.py
	python3 tools/model-recursion-project.py > $@.tmp
	mv $@.tmp $@

Makefile.model-recursion: _RocqProject.model-recursion tools/model-recursion.mk
	rocq makefile --no-rocq-package-warning -f $< -o $@

.PHONY: coq graph validate-graph mrproper
coq: Makefile.model-recursion
	$(MAKE) -f Makefile.model-recursion $(MODEL_TARGETS)

# Resolve the shared dependency graph without compiling a theory.
graph: Makefile.model-recursion
	$(MAKE) -f Makefile.model-recursion .Makefile.model-recursion.d

# Check source-level dependencies without building an entire component.
validate-graph: _RocqProject.model-recursion
	rocq dep -sort -f $< > /dev/null

mrproper:
	rm -f _RocqProject.model-recursion _RocqProject.model-recursion.tmp Makefile.model-recursion Makefile.model-recursion.conf .Makefile.model-recursion.d
