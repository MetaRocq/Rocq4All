# The vendored rocq-partial (see README.md).  Built by the top-level
# Makefile before export/, safechecker/, lazy/, UntypedSafeChecker/ and
# pipeline/, which bind it as the logical path Partial (configure.sh).
all: coq

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

coq: Makefile.rocq
	$(MAKE) -f Makefile.rocq

install: Makefile.rocq
	$(MAKE) -f Makefile.rocq install

uninstall: Makefile.rocq
	$(MAKE) -f Makefile.rocq uninstall

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean

mrproper:
	rm -f Makefile.rocq Makefile.rocq.conf

vos: Makefile.rocq
	$(MAKE) -f Makefile.rocq vos

quick: Makefile.rocq
	$(MAKE) -f Makefile.rocq COQEXTRAFLAGS="-unset \"Universe Checking\"" vos

.merlin: Makefile.rocq
	$(MAKE) -f Makefile.rocq $@

.PHONY: all coq install uninstall clean mrproper vos quick
