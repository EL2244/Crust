#!/bin/bash
set -e; cd "$(dirname "$0")"; ../fetch.sh verified-garbage; [ -n "$FROM" ] || lake exe cache get; ../audit.sh verified-garbage "$@"
