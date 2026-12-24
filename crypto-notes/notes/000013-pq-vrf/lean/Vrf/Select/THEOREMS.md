# Theorems of this folder

Design or topic: Selection, chains and grinding on random oracles.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`selection`](Main.lean#L17) | [`Tuples`](Statement/Select.lean#L52) | The selection lemma: beside any side world, t distinct points of random oracles whose answers lie in a fixed set of density p are found with chance at most W^t p, where W counts one call for the output. | 194 |
| [`chains`](Main.lean#L19) | [`Digests`](Statement/Select.lean#L118) | The chain lemma: a chain of J digests with a lucky last answer is found with chance at most κ W (sqrt ε + J sqrt W / N)^2, with the largest share ε over all challenges, another κ for digests on one oracle, and n ε + 3 n²/(2 N²) for classical players. | 222 |
| [`expansion`](Main.lean#L22) | [`ExpandHash`](Statement/Expand.lean#L22) | The expansion lemma: if each lucky set holds a share ε ≥ 2^-150 of the strings at most, a hash or an ideal cipher in counter mode on at most 2^20 blocks makes a share (1 + 2^-19) ε at most of the 256-bit digests lucky in every context, but for exp(-2^64) a context. | 64 |
| [`grinding`](Main.lean#L24) | [`GrindLaw`](Statement/Grind.lean#L34) | An ideal cipher is π_h(i, r + F(h, i)) with one call of F a query, each point of F is valid with chance (1 + 2^-20) 2^-g at most but for exp(-2^22) over π, and the chain lemma holds with F and the hash for Δ as the last call. | 278 |
| [`selectClaim`](Witness/Claim.lean#L8) | [`Variant`](Witness/Tuples.lean#L90) | Distinct points, a fixed set and ordered links are needed for selection and chains, the counts bind, and the bound is below 1 at the work 2^120. | 178 |
| [`two_at`](Witness/Chains.lean#L76) | [`Ok`](Statement/Select.lean#L88) | A chain of two 256-bit digests meets the premises of the chain lemma. | 50 |
| [`ok`](Witness/Vole.lean#L53) | [`Ok`](Statement/Select.lean#L88) | The digests and challenges of the proof system form a chain in the sense of the chain lemma. | 160 |
| [`expandClaim`](Witness/Expand.lean#L97) | [`ExpandClaim`](Witness/Expand.lean#L44) | The premises of the expansion lemma and of grinding hold together, and the number of contexts, many digests and distinct counters are needed. | 224 |
| [`grindingAny`](Main.lean#L27) | [`GrindAtAny`](Statement/Grind.lean#L97) | The same two figures hold for valid sets of any density from 2^-32 up. | 220 |
| [`ground_at`](Witness/Grind.lean#L96) |  | The premises of grinding hold together with a digest, the cipher and the hash for Δ at the threshold of lean.c, where the last share is (1 + 2^-20)/2^128. | 63 |
| [`bound_zero`](Witness/Chains.lean#L11) |  | With no digest both bounds of the chain lemma are W ε. | 5 |
| [`shared_one`](Witness/Chains.lean#L13) |  | The bound for a shared oracle, written out for one digest. | 3 |
| [`shared_pin`](Witness/Grind.lean#L13) |  | The same for two and three digests. | 3 |
| [`shared_numbers`](Witness/Grind.lean#L17) |  | For twelve digests, the share 2^-128 and the work 2^120 it lies between 1/12 and 1/11. | 3 |
| [`classical_at`](Witness/Grind.lean#L25) |  | The classical bound, written out on the chain of two 256-bit digests. | 88 |
| [`pins`](Witness/Pins2.lean#L18) | [`Premises`](Witness/Pins2.lean#L8) | Pins: a passed test must be a win, the player has all three counts, the points of a tuple differ, and one context, or one key and counter, above the share makes an expander crowded or a cipher dense. | 132 |
| [`figures`](Witness/Pins2.lean#L33) | [`Figures`](Witness/Pins2.lean#L22) | Pins: the selection lemma costs one factor of work for each point, expansion has the excess 2^-19, and grinding the excess 2^-20 but for exp(-2^22). | 200 |
| [`voleMet`](Witness/Met.lean#L42) |  | The premises on the chain of the proof system hold together over a field of 2^32 elements with salts and digests of 256 bits, at the share 2^-64, and some table is lucky. | 225 |
| [`tuplesMet`](Witness/Met.lean#L63) |  | The premises of the selection lemma hold together for three equal values of 256 bits, at the density 2^-512, for a player with three classical calls and no side world. | 150 |
| [`chainsMet`](Witness/Met.lean#L93) |  | The premises of the chain lemma hold together on the chain of two digests of 256 bits at the share 2^-128, with a bad answer at one point, a classical player and no side world, and the honest run wins with that share. | 202 |
| [`plainMet`](Witness/Met.lean#L83) |  | The premises of the plain case of the selection lemma hold at values of 256 bits beside a free random oracle, for a player with one query on 64 points in superposition. | 130 |
| [`parts`](Witness/ReadSecond.lean#L10) | [`Tuples`](Statement/Select.lean#L52) | Pin: each of the five theorems keeps all its parts. | 432 |
| [`chainsRead`](Witness/ReadSecond.lean#L26) | [`ChainsRead`](Witness/ReadSecond.lean#L17) | Pin: the chain lemma holds for each quantum player, with and without a verifier after it, and only chainBound assumes separate oracles. | 189 |
| [`either_at`](Witness/ReadSecond.lean#L43) | [`Ok`](Statement/Select.lean#L88) | Witness: a chain whose messages may serve either digest meets the premises of sharedBound, and not those of chainBound. | 55 |
| [`tuplesRead`](Witness/ReadSecond.lean#L61) | [`TuplesRead`](Witness/ReadSecond.lean#L51) | Pin: the plain case of the selection lemma and the case with a free verifier keep the density. | 167 |
| [`expandRead`](Witness/ReadSecond.lean#L69) | [`ExpandRead`](Witness/ReadSecond.lean#L64) | Pin: Chernoff's value, and the excess 2^-19 for a cipher in counter mode. | 17 |
| [`grindRead`](Witness/ReadSecond.lean#L92) | [`GrindRead`](Witness/ReadSecond.lean#L74) | Pin: both bounds of the chain lemma with grinding, and the share (1 + 2^-20) 2^-g ε in the form with two points. | 220 |
