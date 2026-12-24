#!/bin/sh
# Prints results.md.
cd "$(dirname "$0")"
[ -x bin/long ] && [ -x bin/short ] || sh build.sh || exit 1
x=bin/long
title() { printf '\n## %s\n\n' "$1"; }
table() { title "$1"; $x header; }
echo "# Results"
echo
echo "The output of reproduce.sh. README.md explains the names and the columns."

table "The five examples of the paper"
$x row ex:five5 real 16; $x row ex:five5 five1 16; $x row ex:five sim 16
$x row ex:three six08 16; $x row ex:three sim 16
$x row ex:four six08 16; $x row ex:four sim 16
$x many six08 3 4 24; $x many sim+fast+cross 3 8 48
$x row ex:xor sim-xor 16; $x row ex:xor sim-distinct 16; $x row ex:xor sim 16
$x row ex:meet sim-meet 16; $x row ex:meet sim 8

# Each chain is printed as x0 | x1 | ... | x7. The chain set aside first, Z2, is solved last.
title "Example 12.2: the chain that waits"
echo "The two chains in the trace of ex:three with sim, and the order in which they are set aside."
echo
trace=$($x trace ex:three sim 0 | grep -E '^    (chain C|independent sides|3: )')
echo "$trace"
waits=$(echo "$trace" | sed -n 's/^    3: Z2 = \(C[0-9]*\),.*/\1/p')
x5=$(echo "$trace" | grep "chain $waits:" | awk -F ' [|] ' '{ print $6 }')
echo
echo "The chain that waits is $waits, with x5 = $x5."

table "Each kind of check is needed"
$x row omitted:first sim-first 16; $x row omitted:first sim 16
$x row omitted:561 sim-561 16; $x row mirror:omitted:561 sim-612 16; $x row omitted:561 sim 16

table "The five-round attack, in other rounds and other orders"
$x five 5

table "An attack on the 2008 simulator, in every order"
$x three 8

table "Seurin's attack on the ten-round simulator of 2009, and versions for fewer rounds"
$x ten 8

table "Situations that the extra procedures of the 2008 simulator guard against"
$x auxiliary 4

table "Many chains through the cipher, with related words"
$x family six08 6 3 40 6 0135
for t in 123 234 345 456 561 612 first; do $x family sim-$t+fast 6 6 300 10 7; done
$x family sim+fast 6 4 200 10; $x family sim+fast 6 8 40 10

table "Several keys, and random distinguishers"
for s in ex:three ex:xor ex:meet; do $x keys $s sim+fast 3 40; done
$x random sim+fast 6 20 3 2000 0; $x random sim+audit 6 10 3 100 0

title "The option +fast does not change the answers"
$x same sim 60

title "Growth of the table"
echo "| script | target | m | queries | entries: cipher, then rounds 1 to 6 | entries | most chains solved at once | cipher queries | tuples of the second kind | outcome |"
echo "|---|---|---|---|---|---|---|---|---|---|"
$x growth sim meet 1 3 0; $x growth sim+fast meet 4 8 0; $x growth sim+fast tight 1 8 0; $x growth sim+fast crossed 8 12 0

title "Short words, where coincidences happen"
echo "| attack | word length | runs | outcome | |"
echo "|---|---|---|---|---|"
bin/short short ex:five sim 10000 12 14 16 20 32
