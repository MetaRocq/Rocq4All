all: coq

_RocqProject: _RocqProject.in metarocq-config
	cat metarocq-config > _RocqProject
	cat _RocqProject.in >> _RocqProject

Makefile.rocq: _RocqProject Makefile
	rocq makefile --no-rocq-package-warning -docroot MetaRocq/SetModel -f _RocqProject -o Makefile.rocq

coq: Makefile.rocq
	$(MAKE) -f Makefile.rocq

.PHONY: install html clean mrproper all tests long-test long-test-par long-test-cs long-test-typing long-test-envmodel check-cs-extracted

# Run 213: optional tests live in tests/ and ../guard/ (same namespaces as theories/,
# MetaRocq.SetModel.Legacy.X) and are NOT part of the default build.
#   make -j8 tests      builds the theories, then every file listed in _RocqTests.in
# The generated Makefile.tests tracks the dependencies on theories/ and between tests.
_RocqTests: _RocqTests.in _RocqProject Makefile
	grep '^-[RQ] ' _RocqProject > $@
	cat _RocqTests.in >> $@

Makefile.tests: _RocqTests
	rocq makefile --no-rocq-package-warning -docroot MetaRocq/SetModelTests -f _RocqTests -o Makefile.tests

tests: Makefile.tests | coq
	$(MAKE) -f Makefile.tests

.PHONY: guard guard-tests
guard: Makefile.rocq
	$(MAKE) -f $< $(addsuffix o,$(filter ../guard/%.v,$(shell cat _RocqProject.in)))

guard-tests: Makefile.tests | coq
	$(MAKE) -f $< $(addsuffix o,$(filter ../guard/%.v,$(shell cat _RocqTests.in)))

# Long tests (NOT part of the default build; see the header of
# tests-long/TypingAcceptance.v for what is checked and the run 123 block of
# NESTED_MODEL_HANDOFF.md for the cost: 72 min and 3.2 GB for each of the two
# files of long-test, 38.5 min of wall time for long-test-par).  The rule does
# not track theories/: remove tests-long/*.vo to force a re-run.
#   make long-test          the acceptance of typing, two oracles and one oracle
#   make -j4 long-test-par  the one-oracle statement in three parallel parts,
#                           and part 3 (the run 129 bundle extrab3, 419-pair table)
LONGT = tests-long
LONGDEFS = $(LONGT)/TypingAcceptanceDefs.vo
LONGPARTS = $(LONGT)/TypingAcceptanceP0.vo $(LONGT)/TypingAcceptanceP1.vo $(LONGT)/TypingAcceptanceP2.vo

long-test: $(LONGT)/TypingAcceptance.vo $(LONGT)/TypingAcceptanceOne.vo

long-test-par: $(LONGT)/TypingAcceptancePar.vo $(LONGT)/TypingAcceptanceP3.vo

LONG_COMPILE = rocq c $$(grep '^-[RQ] ' _RocqTests) -Q $(LONGT) ""
$(LONGT)/%.vo: $(LONGT)/%.v | coq tests
	$(LONG_COMPILE) $<

$(LONGT)/TypingAcceptance.vo $(LONGT)/TypingAcceptanceOne.vo $(LONGPARTS): $(LONGDEFS)
$(LONGT)/TypingAcceptancePar.vo: $(LONGDEFS) $(LONGPARTS)
$(LONGT)/TypingAcceptanceDefs3.vo: $(LONGDEFS)
$(LONGT)/TypingAcceptanceP3.vo: $(LONGDEFS) $(LONGT)/TypingAcceptanceDefs3.vo

# Run 151: the wrapper gate accepts the environment ending in convSpec0
# ([tests-long/ConvSpec.v]); six kernel-checked parts, run them in parallel
# (make -j7 long-test-cs; run 154: about 35 min, the longest parts are ConvSpecC1 and C2).
CSDEFS = $(LONGDEFS) $(LONGT)/TypingAcceptanceDefs3.vo $(LONGT)/ConvSpecDefs.vo
CSPARTS = $(LONGT)/ConvSpecA.vo $(LONGT)/ConvSpecB.vo $(LONGT)/ConvSpecT.vo \
  $(LONGT)/ConvSpecC1.vo $(LONGT)/ConvSpecC2.vo $(LONGT)/ConvSpecC3.vo
long-test-cs: $(LONGT)/ConvSpec.vo
$(LONGT)/ConvSpecDefs.vo: $(LONGDEFS) $(LONGT)/TypingAcceptanceDefs3.vo
$(CSPARTS): $(CSDEFS)
$(LONGT)/ConvSpec.vo: $(CSDEFS) $(CSPARTS)

# Run 162: the wrapper gate on the environment ending in PCUICTyping.typing (opt-in).
TYDEFS = $(LONGDEFS) $(LONGT)/TypingTopDefs.vo
long-test-typing: $(TYDEFS)
$(LONGT)/TypingTopDefs.vo: $(LONGDEFS)

# Run 289: the set model of the quoted typing environment, env_model via
# env_model_wf_nestedc ([tests-long/TypingEnvModel.v]; opt-in, about 2 min
# since run 290: the vm_compute of env_chk is 107 s, was 1161 s).
long-test-envmodel: $(LONGT)/TypingEnvModel.vo
$(LONGT)/TypingEnvModel.vo: $(LONGDEFS)

# Quote with opaque proof bodies and check the remaining type declarations.
.PHONY: long-test-transparent
long-test-transparent: Makefile.rocq _RocqTests
	$(MAKE) -f Makefile.rocq theories/Legacy/Pipeline/NestedMvpElab.vo \
	  theories/Inductive/Instance/NestedDirectConsistency.vo
	$(LONG_COMPILE) $(LONGT)/TypingTransparent.v
	$(LONG_COMPILE) $(LONGT)/TypingTransparentGuard.v
	$(LONG_COMPILE) $(LONGT)/TypingTransparentDirect.v
	$(LONG_COMPILE) $(LONGT)/TypingTransparentModel.v

# Run 154: opt-in extracted check of the same statement (not kernel-checked; see
# tests-extracted/README.md).  Build products go to CSX_BUILD only.
CSX_BUILD ?= $${TMPDIR:-/tmp}/check-cs-extracted
check-cs-extracted: $(CSDEFS) | _RocqTests
	bash tests-extracted/run.sh $(CSX_BUILD)

install: Makefile.rocq
	$(MAKE) -f Makefile.rocq install

uninstall: Makefile.rocq
	$(MAKE) -f Makefile.rocq uninstall

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean
	if test -f Makefile.tests; then $(MAKE) -f Makefile.tests clean; fi

mrproper:
	rm -f Makefile.rocq Makefile.tests

vos: Makefile.rocq
	$(MAKE) -f Makefile.rocq vos

.merlin: Makefile.rocq
	$(MAKE) -f $< $@

quick: Makefile.rocq
	$(MAKE) -f Makefile.rocq COQEXTRAFLAGS="-unset \"Universe Checking\"" vos
