# Theorems of this folder

Design or topic: Simulators, quantum counts and the ideal permutation, on strings.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`delta`](Main.lean#L5) | [`WrittenDelta`](Statement.lean#L59) | Each simulator for a typed scheme gives one for the scheme on strings with the same δ, and it still answers superposition queries. | 278 |
| [`counts`](Main.lean#L6) | [`WrittenCounts`](Statement.lean#L63) | The player and the tester of the typed scheme keep classical counts, slots and layers. | 265 |
| [`simulators`](Main.lean#L7) | [`Simulators`](Statement.lean#L88) | For m users of the crate on bytes, a typed simulator gives one on bytes with the same δ, and the typed player keeps slots and layers. | 1507 |
| [`bridge`](Main.lean#L8) | [`Bridge`](Statement.lean#L96) | For m users of the crate on bytes, one player bounds the advantage against pseudorandomness at Ascon's permutation and meets the listing bound at an ideal one. | 1654 |
| [`deltaBridge`](Main.lean#L9) | [`DeltaBridge`](Statement.lean#L107) | For m users of the crate on bytes, two players bound δ at Ascon's permutation and meet the bounds at an ideal one. | 1775 |
| [`owned`](Proof/Coded.lean#L17) | [`Owned`](Statement.lean#L27) | The typed oracles of the crate are the ciphers on bytes beside random oracles that the simulator holds. | 536 |
| [`bridgesTwo`](Witness/AppliedSecond.lean#L35) | [`BridgesTwo`](Witness/AppliedSecond.lean#L13) | For two users on bytes and 2^62 calls and requests of each kind, the error of both bridges is 2^-41 and the chances at an ideal permutation are at most 2^-37. | 1819 |
| [`keptAt`](Witness/AppliedSecond.lean#L65) | [`KeptAt`](Witness/AppliedSecond.lean#L58) | For the crate on bytes the typed player and tester keep 2^32 slots in 2^32 layers, and a simulator still answers superposition queries. | 1479 |
| [`bridgesAt`](Witness/Pins2.lean#L47) | [`BridgesAt`](Witness/Pins2.lean#L11) | Pins: for 2^32 keys and 2^62 calls of each kind, each bound on bytes is 2^-35 beside the games at Ascon's permutation. | 1816 |
| [`attackers`](MainQuantum.lean#L5) | [`WrittenAttackers`](Statement/Quantum.lean#L44) | A quantum attacker on strings gives a named one on the typed scheme with the same registers, slots, layers, classical calls and messages. | 323 |
| [`carries`](MainQuantum.lean#L6) | [`Carries`](Statement/Quantum.lean#L69) | For m users of the crate on bytes, the named typed attacker has the same counts and the same δ or advantage, so each typed bound in these counts holds on bytes. | 1652 |
| [`quantum`](MainQuantum.lean#L7) | [`Quantum`](Statement/Quantum.lean#L88) | For one owner of the crate on bytes, δ is at most the root of crateQuantum plus 2^-127, and a tester's advantage two such roots plus 2^-126. | 2051 |
| [`joined`](MainQuantum.lean#L8) | [`Joined`](Statement/Quantum.lean#L97) | The figures of crateJoined and testerJoined hold on bytes, for attackers that call Ascon's permutation. | 2117 |
| [`reduces`](MainQuantum.lean#L9) | [`Reduces`](Witness/Quantum.lean#L15) | On an attacker that acts, the reduction turns a hash of a claim into a query at its point, answers a stray string from one draw, and passes ciphers and requests on. | 1371 |
| [`met`](MainQuantum.lean#L10) | [`Met`](Witness/Quantum.lean#L49) | At the three sets an attacker and a tester on bytes with layers, a request and a challenge meet the premises, and fail smaller counts. | 1305 |
| [`heads`](MainQuantum.lean#L11) | [`Heads`](Witness/Quantum.lean#L81) | The bounds on bytes with their wrappers written out, and with 1/2 at four points near the end of the range. | 2147 |
| [`reaches`](MainQuantum.lean#L12) | [`Reaches`](Witness/Range.lean#L10) | A layer whose inputs name any strings or cipher calls costs its slots and one round, on bytes and after the reduction. | 1399 |
| [`whole`](MainQuantum.lean#L13) | [`Whole`](Witness/Range.lean#L21) | The bounds on bytes at all their parameters: any inputs, users, simulator, permutation and ν, both rows, and the whole range of W and d. | 2186 |
