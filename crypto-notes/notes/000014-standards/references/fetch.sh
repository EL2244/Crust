#!/bin/bash
# fetch.sh FOLDER: puts the files that FOLDER/pins.tsv names into FOLDER/.lake/outside, checks their hashes and
# makes the edits that FOLDER/cuts.tsv names. FROM is a copy of the repository to take them from instead of GitHub.
set -e -o pipefail; cd "$(dirname "$0")/${1:?usage: fetch.sh FOLDER}"; to=.lake/outside; rm -rf "$to"; read -r _ repo commit < pins.tsv
tail -n +2 pins.tsv | while read -r _ path; do
  mkdir -p "$to/$(dirname "$path")"
  if [ -n "$FROM" ]; then cp "$FROM/$path" "$to/$path"
  else curl -fsSL "https://raw.githubusercontent.com/$repo/$commit/$path" -o "$to/$path"; fi
done
tail -n +2 pins.tsv | sed 's/\t/  /' | (cd "$to"; sha256sum -c --quiet)
[ ! -e cuts.tsv ] || while IFS=$'\t' read -r path cut; do
  before=$(sha256sum < "$to/$path"); sed -i "$cut" "$to/$path"
  [ "$(sha256sum < "$to/$path")" != "$before" ] || { echo "no change in $path: $cut"; exit 1; }
done < cuts.tsv
