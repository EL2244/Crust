#!/bin/bash
# shared.sh "DOC…" AUDIT CHECK…: runs the repository's tools/lean/check.py on the documents, under "lake env" in theorems/.
# The claims are the definitions in DOC.lean and DOC/Requirements.lean, and the theorems that clauses.tsv names (for a shared part, those in theorems/).
# The lists are claims.lock and basis.txt in lean/Standards/DOC/, and lean/basis.txt. WRITE=1 writes the lock of one document.
# ALL=1 says that these are all documents, so that a line of basis.txt that nothing reaches is a fault.
set -e; root=$(realpath "$(dirname "$0")/.."); docs=$1 audit=$2; shift 2; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
for doc in $docs; do
  own=$root/lean/Standards/$doc; mkdir -p "$own"; rows=(); [ ! -e "$own/clauses.tsv" ] || rows=("$own/clauses.tsv")
  awk -F'\t' -v doc=$doc 'FILENAME != "-" {if ($2 == "proved") {n = split($3, a, " "); for (i = 1; i <= n; i++) named[a[i]]}; next}
    {short = $2; sub("^Standards[.](" doc "[.])?", "", short)}
    $1 == "definition" && $3 ~ "^Standards[.]" doc "([.]Requirements)?$" {print "witness", $3, $2}
    $1 == "theorem" && $3 ~ "^(Standards|Theorems)[.]" doc "($|[.])" && (short in named || doc !~ /[0-9]/ && $3 ~ /^Theorems/) {print "claim", $3, $2}
    ' "${rows[@]}" - < "$audit"
done > "$t/claims.txt"
printf 'spec Standards Theorems\nheavy *Kernel* *Vectors*\n' >> "$t/claims.txt"
cat "$root/lean/basis.txt" "$root"/lean/Standards/*/basis.txt > "$t/basis.txt"; ln -s "$own/claims.lock" "$t/claims.lock"
[ -n "$ALL" ] || part=(--part '')
[ -e "$root/../../tools/lean/check.py" ] || { echo "tools/lean is missing"; exit 77; }
python3 "$root/../../tools/lean/check.py" -C "$t" ${part[@]+"${part[@]}"} ${WRITE:+--write} "$@"
