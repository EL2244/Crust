#!/bin/sh
# Runs second.c on every test vector except that of the four full-size runs, and compares each line with KAT.txt.
cd "$(dirname "$0")/.." || exit; B=$(mktemp -d) || exit; status=0; count=0
gcc -O3 -march=native -o "$B/second" tools/second.c || exit
while read -r file v rest; do
  [ "$file" = four-runs.txt ] && continue
  count=$((count + 1))
  if [ "$("$B/second" "params/test/$file" "$v" 2> /dev/null)" = "$file $v $rest" ]
  then echo "$file $v: same"; else echo "$file $v: different"; status=1; fi
done < src/tests/KAT.txt
[ $count -gt 0 ] || status=1
rm -r "$B"; exit $status
