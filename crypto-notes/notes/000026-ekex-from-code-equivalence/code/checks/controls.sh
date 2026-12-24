#!/bin/sh
# controls.sh FOLDER: changed reduction parameters and stronger claims, each of which must fail. FOLDER holds the binary of recursions.rs.
B=$(cd "${1:?usage: controls.sh FOLDER}" && pwd) && cd "$(dirname "$0")" || exit; S=sets/eKEX-321.txt
c() { awk "$2" $S > "$B/changed"; echo "$1 : $(python3 check.py "$B/changed" 2>&1 > /dev/null)"; }
c 'j below j_0' '$1=="core"&&!d++{$4--}1'
c 'q above q_t' '$1=="core"&&!d++{$4++;$5++}1'
c 'q lowered by one' '$1=="core"&&!d++{$5--}1'
c 'case (a) in a round with A_(t-1) > 0' '$3=="c"&&!d++{$3="a";$5=1;$7=1}1'
c 'case (b) with s = 2' '$1=="core"&&!d++{$3="b";$6=2}1'
c 'case (c) with s below B_*' '$1=="core"&&!d++{$3="c";$7=0}1'
c 'theta = 0.9995' '$1=="core"&&!d++{$8=.9995}1'
c 'omega raised by 5%' '$1=="core"&&++d==2{$9*=1.05}1'
c 'omega lowered by 5%' '$1=="core"&&!d++{$9*=.95}1'
c 'd_0 and k_0 raised by ten' '$1=="core"&&!d++{$10+=10;$11+=10}1'
c 'kappa raised by 0.001' '$1=="core"&&!d++{$12+=.001}1'
c 'd raised by three' '$1=="main"&&!d++{$3+=3}1'
c 'xi raised by 5%' '$1=="main"&&!d++{$6*=1.05}1'
c 'x lowered by 3%' '$1=="main"&&!d++{$8*=.97}1'
c 'every exponent P lowered by ten' '$1=="source"{$4-=10}1'
c 'a truncation with D = 0' '$1=="quantile"&&!d++{$6=0}1'
c 'n_1 halved' '$1=="truncation"&&!d++{$2/=2}1'
c 'n_1 = 1/4' '$1=="truncation"&&!d++{$2=.25}1'
c 'k = 0' '$1=="core"{d++} d!=1||$1!="truncation"'
c 'one distinguisher of coefficient 1/2 left out' '$1=="core"&&++d==2{$2--}1'
c 't_0 = 21' '$1=="walk"&&!d++{$2=21}1'
c 'the step of the final phase left out' '$1=="cell"{M++} $1=="step"&&++d==2*M-1{exit}1'
c 'a triple left out' '$1!="source"||$2!=5196'
for claim in 'classical 145' 'quantum 130'; do
  echo "$claim : $(python3 check.py $S "$B/recursions" $claim 2>&1 > /dev/null)"
done
