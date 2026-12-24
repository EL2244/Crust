#!/bin/sh
# Builds and checks the development. See check/check.py for the options and the stages.
cd "$(dirname "$0")" && exec python3 -I -B -X pycache_prefix=/nonexistent check/check.py "$@"
