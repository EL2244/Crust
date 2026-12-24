#!/bin/sh
# controls.sh FOLDER: changed parameters and a stronger claim, each of which must fail. FOLDER holds the binary of recursions.rs.
B=$(cd "${1:?usage: controls.sh FOLDER}" && pwd) && cd "$(dirname "$0")" || exit; S=sets/eKEX-402.txt
c() { awk "$2" $S > "$B/changed"; echo "$1 : $(python3 check.py "$B/changed" 2>&1 > /dev/null)"; }
tolerant() { c "tolerant parameters, $1" '$1=="main"&&!d++{'"$2"'}1'; }
chain() { c "chain parameters, $1" '$8=="chain"&&!d++{'"$2"'}1'; }
c 'every exponent P lowered by one' '$1=="source"{$4--}1'
c 'a triple left out' '$1!="source"||$2!=9060'
c 'a round left out' '$1=="cell"&&++d==5{next}1'
c 'l_1 + l_2 = 2043' '$1=="lock"{$3++}1'
c 't + d = 12' '$1=="samples"{$13++;$14++}1'
c 'fewer searches at the first message' '$1=="word"{$7-=20}1'
c 'one distinguisher fewer at the first step of Bob' '$1=="core"&&++d==2{$2--}1'
c 'omega raised by 5%' '$1=="core"&&!d++{$9*=1.05}1'
tolerant 'S lowered by 3%' '$3=int($3*.97)'
tolerant 'E_0 raised by three' '$7+=3'
tolerant 'E_1 raised by one' '$8++'
tolerant 'x doubled' '$9*=2'
tolerant 'beta raised by 20%' '$10*=1.2'
tolerant 'R doubled' '$12++'
tolerant 'one point fewer in the step' '$15--'
tolerant 's of the swap test lowered by one' '$18--'
c 'one repetition fewer at step 2 of a chain' '$1=="main"&&$21=="node"{$20--}1'
chain 'half of the passes' '$12=int($12/2)'
chain 'beta raised by 1%' '$14*=1.01'
c 'two per cent fewer samples' '$1=="lock"{$4=int($4*.98)}1'
c 'K0 raised by six' '$1=="batch"{$3+=6}1'
echo "quantum 130 : $(python3 check.py $S "$B/recursions" quantum 130 2>&1 > /dev/null)"
