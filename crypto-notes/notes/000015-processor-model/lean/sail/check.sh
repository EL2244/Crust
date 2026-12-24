#!/bin/bash
# check.sh [STAGE..]: the stages models, build, report, doubles, replay and mutants, by default all.  README.md gives the costs; LEAN_NUM_THREADS and JOBS limit the processes.
set -euo pipefail
cd "$(dirname "$0")"; export LAKE_ARTIFACT_CACHE=false LEAN_STACK_SIZE_KB=8000000; ulimit -s unlimited
models() { bash models.sh; }
build() { cp ../Isa/A64/Decode.lean .lake/Decode.lean; python3 decoders.py; cmp ../Isa/A64/Decode.lean .lake/Decode.lean
  lake build | tee .lake/build.log; sed -n 's/.*Built \(.*\) (\(.*\))/\1 \2/p' .lake/build.log > .lake/times.txt; }
axioms() { grep "^$1" theorems.txt | while read module space names; do { echo "import $module"; for n in $names; do echo "#print axioms $space.$n"; done; } | lake env lean --stdin; done; }
arm() {      # the files with statements, the number of rows, the axioms of each theorem in theorems.txt
  sha256sum Compose/Core.lean SailArm/{WP,Relation,Step,Ends,Calls}.lean
  printf 'import Isa.Fetch\n#eval Isa.A64.Decode.rows.length\n' | lake env lean --stdin
  grep ^SailArm theorems.txt | while read module space names; do { echo "import $module"; for n in $names; do echo "#check $space.$n"; done; } | lake env lean --stdin; done
  axioms SailArm; }
x86() {
  sha256sum X86Ext.lean SailX86/{WP,Relation,Step,Whole,Call,Reads}.lean SailX86/encodings.txt
  grep -cwE 'phys_read|phys_write|__read_mem|__write_mem|PT_Execute' .lake/models/x86/X86/*.lean | grep -v :0      # what goes around the log of sail-x86
  printf 'import Isa.Fetch\n#eval (Isa.X86.legacyRows.length, Isa.X86.vexRows.length, Isa.X86.evexRows.length)\n' | lake env lean --stdin
  { echo 'import SailX86.Closing'; echo 'import SailX86.Encodings'; echo '#print SailX86.twoBlocks'      # the theorems' own statements
    grep ^SailX86 theorems.txt | while read module space names; do for n in $names; do echo "#check $space.$n"; done; done; } | lake env lean --stdin
  axioms SailX86; }
report() {
  if grep -nwE 'read_ram|write_ram|readBytes?|writeBytes?|readBytesVec|writeByteVec' .lake/models/armv9/Armv9/*.lean | grep -v '/Specialization'; then exit 1; fi      # patch L sees every access
  for a in arm x86; do $a | diff - ../../results/sail-report-$a.txt; done
  if grep -h axioms ../../results/sail-report-*.txt | grep -vE 'axioms: \[propext(, Classical.choice)?(, Quot.sound)?\]$'; then exit 1; fi
  if grep -rnwE 'sorry|axiom|native_decide|bv_decide|implemented_by|extern|ofReduceBool|skipKernelTC' Compose Sail* X86Ext.lean; then exit 1; fi; }
doubles() { grep -qw fma /proc/cpuinfo || { echo 'skip doubles: needs x86-64 with FMA'; return; }; cc -O1 -mavx2 -mfma -ffp-contract=off -o .lake/doubles ../../test/doubles.c; .lake/doubles 100000 > .lake/doubles.txt; lake env lean --run DoublesTest.lean .lake/doubles.txt; }
replay() { ls Compose/*.lean Sail*/*.lean | sed 's/.lean$//; s|/|.|' | xargs -n 1 -P ${JOBS:-4} lake env leanchecker; }
mutants() { [ -f .lake/times.txt ] || { echo 'needs the stage build'; exit 77; }
  { sed 's/toNat x : Int/toNat x/' .lake/models/armv9/Armv9/Builtins.lean; echo 'example σ : Armv9.Functions.asl_Int 0xFF#8 false σ = .ok 0 σ := rfl'; } | lake env lean --stdin      # without patch A
  python3 mutants.py > .lake/mutants.txt; cat ../../results/sail-mutants-{arm,x86}.txt | diff .lake/mutants.txt -; }
for stage in ${@:-models build report doubles replay mutants}; do $stage; echo "ok $stage" >&2; done
