#!/bin/bash
set -e; cd "$(dirname "$0")"; ../fetch.sh wychelean; [ -n "$FROM" ] || lake exe cache get; ../audit.sh wychelean "$@"
