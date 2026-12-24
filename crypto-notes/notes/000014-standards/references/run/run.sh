#!/bin/bash
# run.sh cryptol|hacl SPECS BUILT FILE…: SPECS is a copy of cryptol-specs, and BUILT the folder that hacl.mk fills.
# Lines with wrong answers come first, and none may pass.
here=$(dirname "$0"); which=$1 specs=$2 built=$3; shift 3; t=$(mktemp -d) || exit; trap 'rm -rf "$t"' EXIT
if [ $which = hacl ]; then
  cp $here/hacl.ml $t; export OCAMLPATH=$(fstar.exe --locate_ocaml):$OCAMLPATH; run=$t/hacl
  ocamlfind opt -w -a -package fstar.lib -linkpkg -I $built/ml $built/hacl.cmxa $t/hacl.ml -o $run 2> $t/log || { cat $t/log; exit 1; }
else run="python3 $here/cryptol.py $specs"; fi
python3 $here/plant.py "$@" > $t/planted; MOST=8 $run $t/planted > $t/out
tail -1 $t/out | grep '^0 the same,.* [1-9][0-9]* differ' || { awk '$2 ~ /^[1-9]/' $t/out; echo "a planted line passes, or none ran"; exit 1; }
set -o pipefail; $run "$@" | tee $t/out && tail -1 $t/out | grep -q '^[1-9]'
