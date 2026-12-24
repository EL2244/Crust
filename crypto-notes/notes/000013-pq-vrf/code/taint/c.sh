#!/bin/bash
# c.sh valgrind|msan 'PROGRAM ARGUMENTS' CONTROL...: runs a C prototype, which must draw no report, and then once with each
# control as a last argument. A control must be reported, but for one written missed:NAME, which this checker cannot follow.
# valgrind-plain is the build of tools/ct/valgrind with PLAIN=1.
set -euo pipefail
tool=$1 program=$2; shift 2
export MSAN_OPTIONS=exitcode=99:symbolize=0
run() { if [ $tool = valgrind ]; then valgrind-plain -q --error-exitcode=99 --exit-on-first-error=yes --vex-guest-chase=no $program "$@"; else setarch -R $program "$@"; fi; }
clean=$(run); echo "$tool: $clean"
for control; do
    code=0; run ${control#missed:} > /dev/null 2>&1 || code=$?
    case $control:$code in
        missed:*:0) echo "  control ${control#missed:}: missed";;
        missed:*) echo "  control $control: exit $code"; exit 1;;
        *:99) echo "  control $control: reported";;
        *) echo "  control $control: exit $code"; exit 1;;
    esac
done
