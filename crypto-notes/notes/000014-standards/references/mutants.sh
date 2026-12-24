#!/bin/bash
# mutants.sh FOLDER [LAKE OPTION…]: each change in FOLDER/mutants (file, line, column from 0, characters to drop, text
# to put there) must leave the outside files compiling and break a proof. Run it after check.sh.
# JOBS (4) copies of the folder work at once.
set -e -o pipefail; cd "$(dirname "$0")"; folder=${1:?usage: mutants.sh FOLDER}; shift; jobs=${JOBS:-4}; trap 'rm -rf .copy*' EXIT
lib=$(sed -n 's/^defaultTargets = .*, "\(.*\)"]/\1/p' "$folder/lakefile.toml"); all=$(awk 'END {print NR}' "$folder/mutants")
for i in $(seq $jobs); do
  cp -a "$folder" ".copy$i"
  (cd ".copy$i"; lake "$@" -q build $lib Agree > /dev/null # the proofs hold before a change
   awk "NR % $jobs == $i % $jobs" mutants | while IFS= read -r change; do
    file=${change%%$'\t'*}
    f=.lake/outside/$file; cp "$f" "$f.kept"
    python3 -c 'import sys; f, c = sys.argv[1:]; _, i, j, n, new = c.split("\t"); i, j, n = int(i) - 1, int(j), int(n)
L = open(f).read().split("\n"); L[i] = L[i][:j] + new + L[i][j + n:]; open(f, "w").write("\n".join(L))' "$f" "$change"
    if cmp -s "$f" "$f.kept" || ! lake "$@" -q build $lib > /dev/null 2>&1; then echo "void: $change"
    elif lake "$@" -q build Agree > /dev/null 2>&1; then echo "not caught: $change"
    else echo caught; fi
    mv "$f.kept" "$f"
  done > ../.copy$i.out) &
done
wait; n=$(cat .copy*.out | grep -cx caught || :); cat .copy*.out | grep -vx caught || :
echo "$n of $all changes caught"; [ $all -gt 0 -a $n = $all ]
