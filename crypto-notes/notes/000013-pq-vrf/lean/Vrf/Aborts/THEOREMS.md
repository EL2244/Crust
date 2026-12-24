# Theorems of this folder

Design or topic: Fiat-Shamir with aborts.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`Aborts.claim`](Main.lean#L4) | [`Claim`](Statement.lean#L52) | A prover of finite precision and a simulator that programs only the points it shows differ by at most the chance of a bad first step, the precision times the mean number of attempts, and 3 sqrt((W + n)(2ν + 1) n e) for work W on the hash, n attempts, ν hidden verdicts and points of mean mass e, or (h + n)(2ν + 1) n e for h classical queries and no quantum one. | 199 |
| [`Witness.claim`](Witness/Small.lean#L105) | [`Claim`](Witness/Small.lean#L49) | The premises hold together on 64 points with both bounds below 1 and a gap of 1/256, and the bound on masses, the precision, the count of hidden verdicts and the term for bad first steps are each needed. | 225 |
| [`pins`](Witness/Pins2.lean#L25) | [`Hosts`](Witness/Pins2.lean#L9) | Pins: the simulator's host answers from the newest programmed point and counts each attempt once, the premises bind each attempt, and the claim gives both bounds for each player with one attempt on 64 points. | 227 |
| [`deep`](Witness/Pins3.lean#L17) | [`Deep`](Witness/Pins3.lean#L8) | Pins: the quantum bound with no first step, written out at any counts. | 209 |
