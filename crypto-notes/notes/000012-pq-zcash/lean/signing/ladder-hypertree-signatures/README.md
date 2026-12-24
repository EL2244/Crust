# Lean for ladder hypertrees

These files prove the reduction of Theorem 7 of [ladder hypertrees](../../../notes/signing/ladder-hypertree-signatures.md) for coded ladders and classical forgers with uniform secrets, and the counts that its terms rest on. Labels, points and addresses are abstract types, and a field carries the Reed–Solomon shares. Shared roots are not modeled. The files depend on [the Lean for walk signatures](../walk-signatures), and `WordPoints.lean` also on [the field of 64-bit words](../../shared/recursive-ledger/BlakeMatrices/Field.lean).

The arguments with random oracles other than Proposition 8(3), the second moment of Lemma 3, faults and the lower bounds beyond one counting step are proved on paper.

## The shape of a forgery

`CodedLadders.lean` and `SkipLadders.lean` define the two hypertrees, for given secrets and counters. Honest rows verify if the honest heads are valid and the index avoids the unused slots (`CodedHypertree.correctness`, `SkipHypertree.correctness`). `CodedHypertree.forge` and `SkipHypertree.forge` give the case split behind Lemma 5. A signature that is accepted under an honestly computed root contains one of five things:

1. a second preimage of a label;
2. another point at a head, with a valid output and the honest pattern;
3. the honest point of an unopened ladder node;
4. the honest point of a bottom node that no released signature opens;
5. a bottom path that released signatures cover.

The lemma's further claim, that the row can be located from public data, serves Theorem 6 and is on paper.

In `Interpolation.lean`, `LadderHypertree.circuit_form` is Lemma 2, and `LadderHypertree.repeat_frees` shows why the digits of a layer must be distinct: with too few distinct points, the polynomial can take any value at a new one.

## Theorem 7

`StaticForgery.lean` adds the digest, the counter searches and the static game, for coded ladders and $U$ keys. Randomizers and secrets are uniform tables, and $F$ and $G$ are any functions, one pair for each key. A forger is a decision tree over the oracles of the page's game (Section A). It has all that Up gives and calls Run and Release, so it is classical and its coins are fixed. The device signs if every head on the index has a valid counter (`CodedHypertree.Scheme.signs`). For parameters that meet `Shape`, its signatures verify if $G$ returns only indices that avoid the unused slots (`CodedHypertree.Scheme.sign_verifies`), and `CodedHypertree.Scheme.forge_le` proves

```math
\Pr[\mathrm{Forge}]\le\Pr[\mathrm{Cover}]+2\Pr[\mathrm{Found}]+\Pr[\mathrm{HasLonely}].
```

`Cover` is the cover game, played by the forger through `toCover`. `Found` is the second-preimage game, played through `toFinder`, which outputs the first row of the forger's output that wins it. `HasLonely` is the event of the sibling game. The pseudorandom function, tokens, the encoding, running time and quantum forgers are outside the model.

`GameWitnesses.lean` tests these definitions from the other side. Let the digest depend on the message alone, with one index on which the device signs. If the paths of two messages cover that of a third, two signatures give a forgery on a message that went to Run, and `toFinder` loses (`splice_forges`, with `main_splice` at the main set). Up gives away the rows above the bottom walk (`up_rows`). A win in the cover game is a path covered by at most $q$ others (`cover_spec`). For every hash, `toFinder` loses if the forger's rows are the honest ones (`not_found`).

`SiblingCount.lean` bounds the last term for a random function, as in Proposition 8(3). Let $F$ be uniform at the secret nodes and arbitrary elsewhere, and let every label belong to the same number of outputs (`EvenLabel`, which holds if the label is a part of the output, by `even_part`). Then, for any identifiers and secrets, `HasLonely` has probability at most $UN(1-1/|\mathcal{L}|)^{|X|-1}$, where $\mathcal{L}$ is the set of labels and $N$ is the length of a list of the secret nodes that a verifier can read (`CodedHypertree.Scheme.lonely_random`). At the main set over a field with $2^{64}$ elements, outputs of 256 bits have such a label (`main_even`), and some values of $F$ do make a node lonely (`main_some_lonely`).

## The parameter sets

The main set is `CodedHypertree.mainSet`. It carries its decoder, and leaves arbitrary the hash, the field and the 20 distinct points that stand for the integers 0 to 19.

| Theorem | Statement |
| --- | --- |
| `CodedHypertree.main_shape` | It meets the hypotheses of the theorems above |
| `CodedHypertree.main_words` | The points of the reference code are an instance: the 64-bit words 0 to 19, read as polynomials modulo $x^{64}+x^4+x^3+x+1$ |
| `CodedHypertree.main_rows` | The verifier's rows and the digest number 640, and no other row is read (`CodedHypertree.accept_congr`) |
| `CodedHypertree.main_valid` | At least one output in 752 is valid |
| `CodedHypertree.main_pattern` | At most a fraction $2^{-128}$ of the outputs is valid and has the pattern of a given valid output |
| `CodedHypertree.main_lonely` | With a field of $2^{64}$ elements, secrets of 136 bits, up to $2^{30}$ keys and a random $F$, `HasLonely` has probability at most $2^{-265}$ |
| `CodedHypertree.main_cover` | Case 5 has probability at most $2^{-122}$ for a fixed path and $2^{64}$ uniform digests |

The two counts of outputs come from `LadderHypertree.count_accept` and `LadderHypertree.count_hit` in `PatternCounts.lean`, through the certificate `LadderHypertree.cert_1_2_fours_11`. The uncoded ladder has the certificate `LadderHypertree.walk59`. `SkipHypertree.skip_shape` is the skip set, with 656 calls, and `SkipHypertree.sk60` gives its mean number of tries.

## Cover bounds

`LadderHypertree.certify` in `CoverCertificates.lean` bounds the probability that one key's signatures cover a given path, before the digest's $g_0$ zero bits are counted. It holds for any number $M\ge 2^{16}$ of walks with $q=cM$ messages, however the adversary chooses which signatures are released. Its instances are named by $c$, the window and the length.

| Theorem | Set | Bits |
| --- | --- | --- |
| `LadderHypertree.h_16_4_75`, `LadderHypertree.h_32_4_75` | Main set, at $2^{64}$ and $2^{65}$ messages | 122, 103 |
| `LadderHypertree.h_16_4_74` | Skip set | 120 |
| `LadderHypertree.h_16_4_92` | The longer walk of Section C | 148 |
| `LadderHypertree.h_8_4_66`, `LadderHypertree.h_32_4_86` | The sets of 580 and 454 calls | 118, 118 |
| `LadderHypertree.h_1_3_89` | Uncoded set | 150 |

For the worst of many keys, `WorstKey.lean` has the last two steps of Theorem 4 on finite probability spaces. `LadderHypertree.mean_variance` bounds the variance of a mean over independent walks, and `LadderHypertree.worst_key` bounds the expected excess of the worst key by the root of the summed variances. The passage to Poisson numbers of signatures is on paper.

## Nodes and quorums

`NodesAndQuorums.lean` contains `LadderHypertree.good_set_bound_nodes`, the counting step of Theorem 12, which puts a lower bound on the number of nodes needed to sign many children. Twice that many nodes are enough to satisfy its hypotheses (`LadderHypertree.good_all`). `LadderHypertree.quorum` assumes $t$ valid signatures on the same message under strictly increasing seats, where $f$ seats are corrupt. It concludes that at least $t-f$ honest seats approved, or that one of those signatures is under an honest seat that did not approve.
