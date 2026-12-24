#!/bin/bash
# run.sh TEXT > ../appendix.vec: compiles the code in Appendices C to E of the RFC's text with driver.c and runs it.
# run.sh TEXT LENGTH…: prints the strings that the self-test hashes, as they stand in text.vec.
set -e; here=$(realpath "$(dirname "$0")"); text=$(realpath "$1"); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; cd "$t"
awk '/<CODE ENDS>/ {f = ""} /^Saarinen|^RFC 7693/ {next} f == "next" {f = $2} f {print > f} /<CODE BEGINS>/ {f = "next"}' "$text"
cc -I. -Dbb -o b "$here/driver.c" blake2s.c; cc -I. -o s "$here/driver.c" blake2b.c
shift; ./b "$@"; [ $# -gt 0 ] || ./s
