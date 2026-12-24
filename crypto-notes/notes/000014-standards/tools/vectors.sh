#!/bin/bash
# vectors.sh DOC DIR SET…: writes the vectors of these sets (vectors/DOC/sources.tsv) and random ones into DIR.
# short and long run on the definitions themselves, and fast only through Fast.lean. The note keeps a sample of
# the large files, which complete.sha256 lists. They are used too if the folder VECTORS has them.
set -e; shopt -s nullglob; here=$(realpath "$(dirname "$0")"); doc=$1 out=$(realpath "$2"); shift 2
view=$(mktemp -d); trap 'rm -rf "$view"' EXIT
cp -rs "$(realpath "$here/../vectors")"/* "$view"
if [ -n "$VECTORS" ]; then
  for list in "$view"/*/complete.sha256; do
    d=$(basename "$(dirname "$list")"); grep -q "\.\./$d/" "$view/$doc/sources.tsv" || [ $d = $doc ] || continue
    (cd "$VECTORS/$d"; sha256sum --quiet -c "$list"; cut -c67- "$list" | xargs cp --parents -t "$view/$d")
  done
fi
cd "$view/$doc"
for set; do
  [ ! -e sample/$set.vec ] || cp sample/$set.vec "$out/$doc-sample-$set.vec"
  grep -P "^$set\t" sources.tsv | while IFS=$'\t' read -r _ format files; do
    for f in $files; do
      [ -e $f ] || ! grep -q " $f$" complete.sha256 || continue
      python3 "$here/convert.py" $format $f > "$out/$doc-$set-$format-$(echo $f | tr / -).vec"
    done
  done
done
python3 "$here/random/$doc.py" ${SEED:-$RANDOM} ${COUNT:-20} > "$out/$doc-random.vec"
