#!/bin/bash
# mk.sh NAME : incremental rebuild of r159/build, link NAME.exe (bench) and NAME.checker.exe
# needs the opam switch used for the extracted checker on PATH
export OCAMLPATH=${LN_TEMPLATE:?set LN_TEMPLATE to the template/ directory of a built checkout}
ulimit -v $((8*1024*1024)); ulimit -c 0; ulimit -s unlimited
cd ${LN_BUILD:?set LN_BUILD to the prototype build directory}
PK=rocq-runtime.kernel,unix,zarith
order=$(ocamlfind ocamldep -sort $(ls *.ml *.mli | grep -v -e "_tests.ml" -e "^r160_bench")) || exit 1
stale=0; todo=""
for f in $order; do
  if [ $stale = 0 ]; then
    case $f in *.mli) o=${f%.mli}.cmi;; *) o=${f%.ml}.cmx;; esac
    if [ ! -f $o ] || [ $f -nt $o ]; then stale=1; fi
  fi
  [ $stale = 1 ] && todo="$todo $f"
done
echo "recompiling $(echo $todo | wc -w) files, first: $(echo $todo | cut -d' ' -f1)"
[ -n "$todo" ] && { timeout 3000 ocamlfind ocamlopt ${OFLAGS:--g} -w -a -package $PK -c $todo 2>&1 | grep -v WARNING | head -40; }
ocamlfind ocamlopt -a -o pipeline.cmxa $(echo $order | tr ' ' '\n' | grep '\.ml$' | grep -v -e '^main.ml$' | sed 's/\.ml$/.cmx/') 2>&1 | grep -v WARNING
cp ../bench.ml r160_bench.ml
timeout 600 ocamlfind ocamlopt -g -w -a -package $PK -linkpkg pipeline.cmxa r160_bench.ml -o ../$1.exe 2>&1 | grep -v WARNING
ocamlfind ocamlopt -g -package $PK -linkpkg pipeline.cmxa main.cmx -o ../$1.checker.exe 2>&1 | grep -v WARNING
echo "mk $1 done $(date +%T)"; ls -la ../$1.exe ../$1.checker.exe
