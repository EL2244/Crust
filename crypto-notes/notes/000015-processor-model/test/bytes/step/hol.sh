#!/bin/bash
# hol.sh DIR x64|a64 JOBS < cases > results. DIR as for build-hol.sh. Loading takes some ten minutes, a case 0.2 s.
export STEP=$(cd "$(dirname "$0")" && pwd) LINE_EDITOR=env; T=$(mktemp -d) || exit 1; cat > $T/c; cd "$1/s2n-bignum" || exit 1
printf '#load "unix.cma";;\nloadt "%s/hol-%s.ml";;\nserve machine "%s/c" %s;;\n' $STEP $2 $T $3 | $1/hol-light/hol.sh > /dev/null; cat $T/c.??; rm -r "$T"
