# Theorems of this folder

Design or topic: The self-salting chain.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`histories`](Main.lean#L8) | [`Histories`](Statement.lean#L13) | A follower accepts plain proofs just if they are a history, and each accepted run with skipped slots determines a history. | 26 |
| [`forks`](Main.lean#L9) | [`Forks`](Statement.lean#L18) | Histories with no pair that is both forked and confirmed differ only in the last slot, whose values have one answer. | 14 |
| [`mean`](Main.lean#L10) | [`Mean`](Statement.lean#L25) | Over n slots a sound set of histories has at most n + 30 values. | 7 |
| [`correct`](Main.lean#L11) | [`Correct`](Statement.lean#L32) | Under every hash a follower accepts the honest proofs for any pattern of skipped slots, with the owner's values. | 44 |
| [`sizes`](Main.lean#L12) | [`Sizes`](Statement.lean#L37) | A proof has 17 bytes, or 34 after a skipped slot, a key has 50, and the hash inputs are distinct strings. | 24 |
| [`loadFigures`](Main.lean#L13) | [`LoadFigures`](Statement.lean#L58) | There are 2^297 loads, and the term that pays for a load of 32 is below 2^-68 N/2^136 for N up to 2^128, or below 2^-75 under the square for up to 2^63 quantum queries. | 6 |
| [`figures`](Main.lean#L14) | [`Figures`](Statement.lean#L54) | At 136 bits the general bounds are below 249 (n + 2)/2^136, (n + 2)/2^128 and 10 (n + 2)^2/2^128. | 12 |
| [`noPair`](Main.lean#L15) | [`NoPair`](Statement.lean#L60) | A pair that is both forked and confirmed is shown with chance at most 8 (31 N/M + b), or 8 N^2 (sqrt(310/M) + b')^2 for quantum queries, where N = q + 2 and q counts all of the owner's queries. | 146 |
| [`unique`](Main.lean#L16) | [`Unique`](Statement.lean#L63) | Accepted runs give a slot two values before the last slot, or 32 values, with at most that chance and the chance of a load of 32, for classical and for quantum queries. | 172 |
| [`unique17`](Main.lean#L17) | [`Unique17`](Statement.lean#L66) | At 136 bits that chance is at most (q + s + 2)/2^128, or 10 (q + s + 2)^2/2^128 for quantum queries, where s slots are skipped and q counts all of the owner's queries. | 164 |
| [`outsiders`](Main.lean#L18) | [`Outsiders`](Statement.lean#L69) | An attacker who holds all values of honest keys gets another value accepted with at most the chance of a pair, with the keys' hashes counted. | 176 |
| [`outsidersAlone`](Main.lean#L19) | [`OutsidersAlone`](Statement.lean#L74) | Counting the attacker's calls alone, that chance is at most (q + s + 1)/M, or 10 (q + s + 1)^2/M for quantum queries, apart from equal salts. | 169 |
| [`secret`](Main.lean#L20) | [`Secret`](Statement/Secrecy.lean#L57) | The real game is within q/M, or 2 sqrt(d q/M) + h/M for quantum queries, of the named simulator's ideal game, apart from equal salts, and outputs are pseudorandom at twice that. | 394 |
| [`unbiased`](Main.lean#L21) | [`Unbiased`](Statement.lean#L79) | If messages name account, beacon and datum, a classical owner of m registered keys shows a wanted list with chance at most that of an ideal with up to 31 values at a last slot, a fork, q/2^256 and m (q' + s + 1)/M. | 121 |
| [`lastForks`](Main.lean#L22) | [`Catch`](Statement/Witness.lean#L19) | A named program with 2^68 + j hashes gives slot j + 1 two values with chance at least 1/3. | 103 |
| [`plainBreaks`](Main.lean#L23) | [`PlainBreaks`](Statement/Witness.lean#L30) | A named program with 2^65 hashes breaks the plain 128-bit chain in the same game with chance at least 1/5. | 95 |
| [`pins`](Main.lean#L24) | [`Pins`](Statement/Witness.lean#L35) | Soundness allows 31 last values and refuses 32 or a fork that goes on, a follower that checks nothing loses, and a refused run wins nothing. | 58 |
| [`wired`](Main.lean#L25) | [`Wired`](Statement/Witness.lean#L42) | The games on forks and outsiders use the scheme's follower, the game on pairs checks its three steps, and the bounds cover all programs and quantum attackers at their counts. | 193 |
| [`vectors`](Main.lean#L26) | [`Vectors`](Statement/Witness.lean#L52) | One hash input of each kind has the bytes that ref.py hashes. | 33 |
| [`noBeacon`](Main.lean#L27) | [`NoBeacon`](Statement/Broken.lean#L20) | If messages leave out the beacon, three hashes steer an output with certainty where the ideal allows 31/M. | 122 |
| [`noAccount`](Main.lean#L28) | [`NoAccount`](Statement/Broken.lean#L30) | If messages leave out the account, one key in two accounts gives equal outputs with certainty where the ideal allows 31^2/2^256. | 119 |
| [`laxLoses`](Main.lean#L29) | [`LaxLoses`](Statement/Broken.lean#L43) | A follower that checks nothing accepts an outsider's value at any slot of any key, with or without skipped slots. | 91 |
| [`bareLoses`](Main.lean#L30) | [`BareLoses`](Statement/Broken.lean#L54) | An output without the slot's value is told from random with one hash. | 163 |
| [`opens`](Main.lean#L31) | [`Opens`](Witness/Served.lean#L10) | In the game on secrecy an entry is open just if its owner acted at its slot or a later one. | 78 |
| [`gives`](Main.lean#L32) | [`Gives`](Witness/Served.lean#L16) | An act gives a proof that the follower accepts, with the value of the output, and one hash predicts that output if the act is not counted as opening its slot. | 337 |
| [`menu`](Main.lean#L33) | [`Menu`](Statement/Witness.lean#L64) | One output in a fixed set is allowed with 31 times its mass and not with less than its mass, and two slots of one key with 31 times its square. | 28 |
| [`inhabited`](Main.lean#L34) | [`Inhabited`](Statement/Witness.lean#L69) | The quantified types have members. | 29 |
| [`reach`](Witness/Reach.lean#L114) | [`AnyRuns`](Witness/Reach.lean#L9) | The game on any key judges any number of runs, and in the game on bias an owner shows any list of keys, slots and data, and acts on the beacon that the messages name. | 131 |
| [`atBytes`](Witness/Reach.lean#L115) | [`Levels`](Witness/Reach.lean#L30) | The bounds on forks, pairs, outsiders, secrecy and bias hold at 136 bits and the byte map for keys of up to 2^31 slots, and at 128 bits the chain withstands the 2^65 hashes that break the plain chain. | 495 |
| [`unbiasedApart`](Apart.lean#L25) | [`UnbiasedApart`](Statement/Apart.lean#L12) | If registration refuses a repeated salt, the term for a new history in the bound on bias is (q' + s + 1)/M for any number of keys, or (q' + s + 1)/2^136 at 136 bits, against the ideal with up to 31 values at a last slot. | 130 |
| [`refuses`](Apart.lean#L9) | [`Refuses`](Statement/Apart.lean#L24) | The rule asks for distinct salts and a wanted list, refuses one key in two accounts, passes keys with distinct salts, and still needs the beacon in the message. | 139 |
| [`apartPins`](Witness/Apart.lean#L33) | [`Spends`](Witness/Apart.lean#L8) | The game on bias allows the whole budget of skips and reads each accepted run, and at 136 bits and the byte map no term of the bound for distinct salts grows with the number of keys. | 140 |
| [`forked`](Witness/Met.lean#L9) | [`History`](Statement/Scheme.lean#L29) | Under a constant step two histories of two slots meet the premises on forks, and differ in the last slot. | 6 |
| [`named`](Witness/Met.lean#L18) |  | At 136 bits an owner of one key in two accounts meets the premises on bias at one slot, where messages name account and beacon. | 65 |
| [`apart`](Witness/MetTogether.lean#L9) |  | At 136 bits an owner of two keys with distinct salts and three hashes before the beacon meets the premises on bias under distinct salts at two slots with ε = 31/2^136, where messages name account and beacon. | 75 |
| [`unbiasedOne`](Single.lean#L6) | [`UnbiasedOne`](Statement/Single.lean#L14) | Against an ideal with one value for each slot, a classical owner of m registered keys shows a wanted list with chance at most that of the ideal, q²/M, q/2^256 and m (q' + s + 1)/M. | 112 |
| [`feed`](Single.lean#L7) | [`Feed`](Statement/Single.lean#L21) | In that ideal one output in a fixed set, at a given account, slot and datum, is allowed with exactly its mass, and at 136 bits an owner of up to 2^20 keys with 2^60 calls on each side of the beacon shows it with chance at most that mass and 2^-15. | 114 |
