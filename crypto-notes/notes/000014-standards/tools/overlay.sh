#!/bin/bash
# overlay.sh DIR: copies the note into DIR with second/ laid over it, and keeps what DIR has built.
set -e; root=$(realpath "$(dirname "$0")/.."); to=${1:?usage: overlay.sh DIR}; mkdir -p "$to/theorems/.lake"
rsync -a --delete --exclude .lake "$root"/{check.sh,lean,theorems,tools,vectors} "$root/second/" "$to/"
[ ! -e "$root/../../tools" ] || ln -sfn "$(realpath "$root/../../tools")" "$to/../../tools"
mkdir -p "$root/theorems/.lake/packages"; ln -sfn "$(realpath "$root/theorems/.lake/packages")" "$to/theorems/.lake/packages"
