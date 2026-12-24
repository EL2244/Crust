#!/bin/sh
# sh fewer_rules.sh > fewer_rules.out : the lines in which the files of ../fewer-rules differ from those that they replace
cd "$(dirname "$0")/.." || exit
for f in fewer-rules/*/*.lean; do echo "$f"; diff "${f#*/}" "$f" | grep '^[<>]'; done
