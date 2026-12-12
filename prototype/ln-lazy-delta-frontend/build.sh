#!/bin/bash
# build.sh : compile the instrumented copy dbg/src into r188/ld2/ld.checker.exe (untrusted, profiling only)
cd /tmp/claude-1004/r188/ld3/exp && export PATH=/opt/opam/rocq-dev/bin:$PATH OCAMLPATH=/home/rocq4lean/wt-lnshort/template
ulimit -s unlimited; ulimit -v 16000000
timeout 3000 ocamlfind ocamlopt -g -w -a -package rocq-runtime.kernel,unix,zarith -c $(ocamlfind ocamldep -sort *.mli *.ml | tr ' ' '\n' | grep -v -e '^export_tests.ml$' | tr '\n' ' ') > build.log 2>&1; echo rc=$?
timeout 600 ocamlfind ocamlopt -g -w -a -package rocq-runtime.kernel,unix,zarith -linkpkg $(ocamlfind ocamldep -sort *.ml | tr ' ' '\n' | grep -v -e '^main.ml$' -e '^export_tests.ml$' -e '^$' | sed 's/\.ml$/.cmx/') main.cmx -o /tmp/claude-1004/r188/ld3/ld.checker.exe >> build.log 2>&1; echo link=$?
grep -v WARN build.log | grep -i -B2 -A5 error | head -20
