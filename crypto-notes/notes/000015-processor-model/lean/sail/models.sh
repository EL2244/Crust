#!/bin/bash
# models.sh: fetches Sail and the two models at the commits below into .lake/models, builds Sail, writes the models' Lean and patches it.
# Sail is built by Nix where nix-build is installed, and otherwise by dune (REQUIREMENTS.md).  The Lean has to have the sums in generated.txt.
set -euo pipefail
command -v nix-build dune > /dev/null || { echo 'needs nix-build or dune'; exit 77; }
cd "$(dirname "$0")"; here=$PWD; m=$here/.lake/models; rm -rf "$m"; mkdir -p "$m"; cd "$m"
fetch() { git clone -q -n https://github.com/$1; git -C ${1#*/} checkout -q $2 -- ${3:-.}; }
fetch rems-project/sail 9bd2f40e655dbd8bbc6f717bf0eef466be04acde
fetch rems-project/lean-sail e4745c82fe329f162700020dcd31da6b342473b9
fetch rems-project/sail-arm 329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8 arm-v9.4-a
fetch shina-lab/sail-x86 1829cb6ecc5f924b0fd920582953a2402357a12a model
if command -v nix-build > /dev/null; then nix-build $here/sail.nix --argstr sail $m/sail -o inst; else
  export LEMLIB=${LEMLIB:-/usr/share/lem/library} OCAMLPATH=${OCAMLPATH:-/usr/local/lib}
  (cd sail; rm -rf .git aarch64 aarch64_small arm old test; dune build --release; dune install --prefix $m/inst)
fi
export PATH=$m/inst/bin:$PATH; ulimit -s unlimited

python3 $here/patch.py lean-sail lean-sail
python3 $here/patch.py x86-sail sail-x86/model X86Ext.lean
(cd sail-x86/model; sail --lean --lean-force-output --lean-output-dir $m -o x86 --lean-noncomputable --lean-line-width 100000 --lean-import-file $m/X86Ext.lean --memo-z3 --all-modules x86.sail_project)
python3 $here/patch.py x86-lean x86/X86

make -C sail-arm/arm-v9.4-a lean.stamp SAIL=sail SAIL_DIR=$m/inst/share/sail
ln -s sail-arm/arm-v9.4-a/lean/armv9; python3 $here/patch.py arm-lean armv9/Armv9

for p in armv9 x86 lean-sail; do echo "$p $(find $p/ -name '*.lean' | LC_ALL=C sort | xargs cat | sha256sum)"; done | diff - $here/generated.txt
