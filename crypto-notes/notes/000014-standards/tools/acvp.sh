#!/bin/bash
# acvp.sh FOLDER [DOC…]: runs every case of NIST's ACVP files in FOLDER (gen-val/json-files, which fetch-vectors.py
# leaves under DIR/sources) and prints counts and case numbers. The files and formats are those that sources.tsv names
# as acvp/NAME.json, but for formats that end in -first or -parts. LIMIT is the seconds a case may take (600).
# WHY=1 runs nothing and describes the cases that are left out. PREPARE=DIR only fills DIR with what acvp.py needs.
set -e -o pipefail; root=$(realpath "$(dirname "$0")/.."); folder=$(realpath -m "${1:?usage: acvp.sh FOLDER [DOC…]}"); shift
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; ours=${PREPARE:-$tmp/ours}; mkdir -p "$ours"; ours=$(realpath "$ours")
cd "$root/vectors"
known=$(ls */acvp/*.json 2> /dev/null; grep -H ' acvp/' */complete.sha256 | sed 's|/complete.*  |/|')
for doc in ${@:-$(dirname */sources.tsv)}; do
  tail -n +2 $doc/sources.tsv | while IFS=$'\t' read -r _ format files; do
    [[ $format == *-first || $format == *-parts ]] && continue
    set -f; for f in $known; do for pattern in $files; do
      [[ ../$f != $pattern && $f != $doc/$pattern ]] || echo "$doc $(basename $f .json) $format"
    done; done; set +f
  done
done | sort -u > "$ours/table"
for doc in $(cut -d' ' -f1 "$ours/table" | uniq); do
  python3 "$root/tools/runner.py" $doc "$tmp/$doc" fast; strip -o "$ours/$doc" "$tmp/$doc/run"
done
cp -r "$root/tools/convert" "$root/tools/acvp.py" "$ours"
[ -n "$PREPARE" ] || { cd "$folder"; python3 "$ours/acvp.py" "$ours" ${LIMIT:-600}; }
