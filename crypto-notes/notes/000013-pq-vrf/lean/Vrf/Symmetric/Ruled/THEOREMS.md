# Theorems of this folder

Design or topic: The Ascon VRF under the rules for quantum secrecy is unique and correct.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`anyKey`](Main.lean#L6) | [`RuledAnyKey`](../Statement/AsconRuled.lean#L27) | The schemes whose secrecy holds against quantum queries are unique and unbiasable under any key, with digests or a running transcript, and with or without a key for the coins. | 1202 |
| [`correct`](Main.lean#L7) | [`RuledCorrect`](../Statement/AsconRuled.lean#L39) | Their proofs are never wrong, and an attacker with the work W finds an input with no proof with at most W times the chance that all counters fail. | 1196 |
| [`cases`](Main.lean#L8) | [`RuledCases`](../Statement/AsconRuled.lean#L44) | With a hashed salt and no key for the coins they are the schemes of the theorem on hashed trees. | 981 |
| [`figures`](Main.lean#L9) | [`RuledFigures`](../Statement/AsconRuled.lean#L49) | The bound on wrong outputs is 1.04 W/2^128 up to the work 2^100, and all counters fail with chance at most 2^-1300 for 109 to 128 challenge bits. | 52 |
| [`runs`](Witness/Instances.lean#L58) | [`Runs`](Witness/Instances.lean#L18) | At nine trees with a running transcript, one scheme meets the premises of secrecy and has small chances of forks and gaps. | 1342 |
| [`digests`](Witness/Instances.lean#L65) | [`Digests`](Witness/Instances.lean#L23) | The same holds with a hashed salt and digests. | 1331 |
| [`broken`](Witness/Instances.lean#L78) | [`Broken`](Witness/Instances.lean#L76) | A verifier that refuses all proofs, or a prover that gives none, fails the claim of correctness. | 203 |
| [`priced`](Witness/Met.lean#L16) | [`Priced`](Witness/Met.lean#L11) | At nine trees with digests the premises of uniqueness hold together, and an attacker with one quantum query and a request has an effort. | 1296 |
| [`served`](Witness/ReadsSecond.lean#L9) | [`Served`](../Statement/AsconRuled.lean#L15) | Pin: a scheme is served just if no proof is wrong and gaps are bounded. | 195 |
| [`correctReads`](Witness/ReadsSecond.lean#L14) |  | With a key for the coins and with none, both chains are served, and the chain of digests is correct at its written rate. | 1186 |
| [`noKeyReads`](Witness/ReadsSecond.lean#L24) |  | Uniqueness with no key for the coins, and the cases with a hashed salt, written out. | 1207 |
