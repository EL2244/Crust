#!/bin/bash
# AENEAS is the folder for Aeneas's library and ARCHIVE names its two sources, as in tools/aeneas/get.sh, on a machine with no network.
set -e; cd "$(dirname "$0")"; ../fetch.sh symcrypt; port=$(realpath ../../../../tools/aeneas)
"$port/get.sh" "${AENEAS:-$port/library}" $ARCHIVE; ln -sfn "${AENEAS:-$port/library}" .lake/aeneas
[ -n "$ARCHIVE" ] || lake exe cache get
../audit.sh symcrypt "$@"
