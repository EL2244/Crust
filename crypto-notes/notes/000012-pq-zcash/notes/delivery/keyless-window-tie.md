# Tying lookup tables to block headers with a hash-based proof

This page continues [private batch lookup from one lying server](private-batch-lookup.md), which we call the lookup page. There a wallet reads tables privately with a lattice scheme, and decrypts the replies with *hints* that the server computes from the tables. A server that could falsify a row and the hint together would learn whether the wallet wanted that row, just by watching whether it gave up. So before it asks anything, the wallet checks the *tie*, a proof that tables and hints follow from the blocks under its headers. The tie is keyless: any server can make it from the blocks, with hashes and no secret.

The lookup page explains how the hints are proved. Here we prove the tables, and join the two halves. The difficulty is that a circuit has fixed wiring and blocks do not: one is empty, and the next holds hundreds of payments of all sizes. So our circuit is a loose pool of small gadgets, each of which consumes some tuples and emits others, and one product test checks that what is consumed is what was emitted. A single token, handed from gadget to gadget with an ever-rising position, keeps the payments in order. Recursion then shrinks everything to one proof.

There is one proof for each *window* of 512 blocks, and one for each *epoch* of 4,096. At ten payments per second, our implementation proves a window in about 690 CPU-seconds. The proof is 64 kB, and takes 68 ms to check. We prove soundness on valid blocks and epochs with no word of all ones (Theorem Tie), for the circuits and software release as defined here, with hashes as random oracles, assuming that the recursive step is sound and that extraction works through the recursion, which is a heuristic. All statements here cover classical attackers. The sharpest limit is capacity: at that load, four blocks of junk overflow our circuits and leave a window with no tie.

## What is to be proved

The chain is that of the recursive design, which checks sums and signatures inside hash-based proofs (Appendix A of [its specification](../systems/recursive-design-specification.md)). A block's *objects* come in three phases: *bundles*, the shielded parts of transactions; digests of *stamps*, the proofs that cover them; and *mints*, notes created in the clear. An object's *place* is its height and its index in the block. The header holds $`H_{\mathrm{head}}`$, a hash of the block's counts and of a Merkle tree over its objects. A second tree holds the block's *leaves*, among them its note commitments, and its top is the block's *root*.

A bundle consists of *actions*, which spend or create notes and come in groups of four. Its *memo* has an entry for each group. Our loads count one group as a payment. From the blocks the server builds four tables, the first three for each window and the last for each epoch. The blocks of a window belong to one *branch*, or set of consensus rules, which lists one version of memo as tagged.

| Table | What it holds | What is sent in the clear |
| --- | --- | --- |
| Words | A hash table of the 32-byte words, such as nullifiers, that the chain records for actions | The *surplus*: entries that are in no bucket |
| Tags | A short tag for each memo entry, by which payees find payments | The *filter*: a short item for each entry, on which wallets try their keys |
| Bodies | The bundles, in chain order | The *boundaries*: the places at which rows start |
| Files | The *epoch tree*: the epoch's words, as a sorted Merkle tree | A *prefix* of each row's first word, and the last row |

A table's *shape* is the number $R$ and the length of its rows. Each row ends with its Merkle path to a *cap*, the top nodes of a tree over the rows. Each table is randomized by a *salt*, the value of a separate random oracle on the window's last header or, for Files, on the first header that commits to the tree. A digest $\rho$ covers the shapes, caps, hints and clear data. The tie proves the relation $\mathsf{Rel}(\text{headers},\rho)$, spelled out as conditions T1–T5 in Section 3 of the lookup page. Jointly, these conditions say that the tables and hints follow from the blocks under the headers. Appendix A breaks it into six clauses: R-C for the chain, R-Wd, R-N, R-Bd and R-F for the four tables, and R-M for the hints.

Challenges come from random oracles, in a separate domain for each use, and $Q_H$ counts all queries, including the verifier's. To *grind* $b$ bits is to require that $b$ further bits of a challenge vanish, which divides the round's error by $2^b$. We write $\mathsf{CR}$ for the probability of finding a hash collision, of the kinds that Appendix C lists, and $\mathsf{Pre}(0)$ for that of finding a preimage of 0, the value of an empty subtree, under any of these hashes.

## 1. The link: proving the hints

The *link* is the proof of the hints. Section 4 of the lookup page gives its steps, and we use its notation. A hint $c$ is right if $MW+E=\mathrm{Rot}(c)$ modulo a prime $q$. Here $W$ is public, $M$ holds the coded table $D$ and some small digits, $E$ is small, and $\mathrm{Rot}(c)$ multiplies by $c$ modulo $X^n+1$, for $n=2048$.

But the rows are committed as bits, in a binary field. So the link tests the identity on random vectors $\varphi_t$, writes it over $\mathbb{Z}[X]$, and evaluates it at a random point $\zeta$ modulo the prime $P=2^{127}-1$. Then it moves the resulting sum into an exponent, a device of Soukhanov's that [Bloemen et al.](https://eprint.iacr.org/2026/2141) describe. The binary field of size $2^{127}$ has $P$ nonzero elements, so a sum modulo $P$ becomes a product there, which sumchecks can prove.

The columns of $D$ come in *panels* of $n$, and a group of $k$ panels shares a hint. One link covers a *slice* of whole groups, with at most 32 panels, $2^{17}$ rows and $2^{32}$ bits. It exports $\tilde{T}(r)$, the multilinear extension of its rows $T$, read as 16-byte symbols, at a random point, and that one value connects these rows to the rest of the tie.

**Theorem Link.** Let $q$ be prime, with $`2^{40}<q<2^{56}`$, and let the link's domain, the hashes that give the digests of its statement and hints, and the expansion of its seed be random oracles. If the link's verifier and the wallet accept, then decoding the link's two commitments from the log of queries gives $T$ and $(M,E)$, within the slightly wider ranges at the end of Section 2 of the lookup page, such that:

- $MW+E=\mathrm{Rot}(c)$ on every panel of the slice whose hint the wallet holds;
- $D$ is the coding of $T$ on the first $R$ rows, and 0 beyond;
- the exported $\tilde{T}(r)$ is true.

The error is at most $Q_H2^{-121}+2(Q_H+1)^22^{-256}$.

Theorem Link is Theorem 3 of the lookup page. Its proof depends on Appendix E, which sets out the link bit by bit and shows that it drops no claim. Grinding is applied to the rounds listed below, bringing the error of each to at most $2^{-121}$.

| Challenge | Error before grinding | Bits ground |
| --- | --- | --- |
| The $\varphi_t$, drawn with $r$ | $2^{-120}$ | 2 |
| $\zeta$ | about $2^{-115}$ | 7 |
| $\xi$, below | about $2^{-117}$ | 5 |
| $\vartheta$, in the change of field | below $2^{-115}$ | 6 |
| A fold, at code length $\ell$ | $(\ell+2)2^{-128}$ | $\max(0,\lceil\log_2\ell\rceil-6)$ |
| The columns to open | $2^{-99}$ | 22 |

One step needs a lemma of its own. The identity applies all $n$ automorphisms $X\mapsto X^{\pm 5^j}$ to a committed ring element $w$, and the link needs the value of each image at $\zeta$. Computed one by one, these would cost $n^2$ terms. Instead the prover sends them, and for each sign the link checks one combination, with weights $\xi_j=\xi^j/(1-\xi^{n/2})$. That combination is a sum of only $n$ terms $`w_i\Theta_{\pm i}`$. Each $\Theta_i$ is itself a long sum, but a one-step recurrence fixes them all, so the wallet can compute them. Let $Z(i)$ be the value of $X^i\bmod(X^n+1)$ at $\zeta$.

**Lemma ($\xi$-test).** Let $n\ge 4$ be a power of two. Work in $`\mathbb{F}_P`$, with indices modulo $2n$ and the sign rules $Z(i+n)=-Z(i)$ and $`\Theta_{i+n}=-\Theta_i`$. Then $\xi^{n/2}=1$ if and only if $\xi=\pm 1$. For any other $\xi$:

(a) The equations $`\Theta_i=Z(i)+\xi\Theta_{5i}`$, for $`i<n`$, have the unique solution $`\Theta_i=\sum_{j<n/2}\xi_jZ(5^ji)`$.

(b) For $`\iota\in\{0,1\}`$, the true values $`J_{2j+\iota}=\sum_{i<n}w_iZ((-1)^{\iota}5^ji)`$ satisfy $`\sum_{j<n/2}\xi_jJ_{2j+\iota}=\sum_{i<n}w_i\Theta_{(-1)^{\iota}i}`$.

*Proof.* We have $P-1=2(2^{126}-1)$, so $\gcd(n/2,P-1)=2$. The map $`(\Pi\Theta)_i=\Theta_{5i}`$ keeps the sign rule, as 5 is odd, and $\Pi^{n/2}=I$, as $5^{n/2}\equiv 1\pmod{2n}$. So $`(I-\xi\Pi)\sum_{j<n/2}\xi^j\Pi^j=(1-\xi^{n/2})I`$, which gives (a). For (b), swap the sums. ∎

[Lean](../../lean/delivery/private-batch-lookup) checks the two exceptional values and the uniqueness in (a) (`Tie.two_values`, `Tie.T_forced`), and three separate steps of Theorem Link. Given true tables for $w$ and the powers of $\zeta$, a false $J$ passes for at most $n/2-1$ values of $\xi$ (`xi_sound`). A false equation of degree below $2n$ with coefficients smaller than $P$ passes for at most a fraction $2n/P$ of the challenges (`false_rows`). And the link's equations, which involve a single secret, imply the matrix identity for all $k$ secrets of a group (`rows_suffice`).

## 2. The hash side: proving the tables

### Balancing the books

Suppose that a table must hold exactly the four leaves of a Merkle tree with a known root. Take a *gadget*, a small piece of circuit, that consumes a digest, shows two children that hash to it, and emits those. Emit the root once, and let each slot of the table consume what it holds. Three gadgets now balance the books, wherever they sit in the circuit. If the table omits a leaf, something is emitted and never consumed. If it invents one, something is consumed and never emitted. A large enough pool of gadgets serves a tree of any form.

Our gadgets pass a digest together with a label, which says what it is and where it belongs. A tuple $(a,b,\mathit{label},e)$, in which $a$ and $b$ are usually the halves of a digest, becomes the following linear form in four challenges from $`\mathbb{F}_{2^{128}}`$:

```math
\gamma+a+d_1b+d_2\cdot\mathit{label}+d_3e.
```

The test is that the product of the emitted forms equals that of the consumed ones. The label names the tuple's class, so one test serves all classes. An unused position of a table contributes $1+d_1p_1+d_2p_2+d_3p_3$, where the $p_i$ are its contents. This is offline memory checking, as used in proofs by [Setty, Angel, Gupta and Lee](https://eprint.iacr.org/2018/907) and by [Arun and Setty](https://eprint.iacr.org/2024/1605).

The circuits compute the products, so the prover knows the challenges before it commits to their inputs. To bind it earlier, each gadget hashes into a *list* the digest that it opens and every bit that the prover may choose. The challenges are then an oracle's hash of the lists, the caps, the row counts, the digests under $\rho$, the clear data, the keys that the salt gives for a PRF, the record of the shape (Section 3), the ends of the window, and the row and bit *none* of the last token (Appendix C). No circuit computes that oracle. The challenge $d_1$ has a second use: where two runs of a circuit must agree on 300 bytes, they compare them as polynomials of degree 18 at $d_1$. Call the runs *balanced* if the emitted and consumed tuples agree as multisets, all unused positions are 0, and these bytes agree.

**Lemma M (multisets).** Let the challenges be drawn in this way, with $b$ bits ground, and let each product have at most $N-18$ factors. If the runs satisfy their constraints, the products are equal and the comparisons pass, then the runs are balanced, except with probability $Q_HN2^{-128-b}+Q_H^22^{-256}+e_K$. Here $e_K=\sqrt{Q_H\mathsf{CR}}$, with $\mathsf{CR}$ taken at twice the time of whatever outputs the runs.

*Proof.* Fix the inputs of the runs, apart from the challenges. Both products are then polynomials in the challenges, and all their factors have degree at most 1. A tuple's form is monic in $\gamma$, and determines the tuple. The emitted side has only such forms, so by unique factorization the two sides are equal only if the factors without $\gamma$ are constants, which makes their contents 0, and the tuples agree. So if the runs are not balanced, a nonzero polynomial of degree at most $N$ must vanish at the challenges. By the Schwartz–Zippel lemma, a fresh answer of the oracle passes the grinding and is a zero of it with probability at most $\delta=N2^{-128-b}$.

The prover, however, knows the challenges when it chooses the inputs. The oracle hashes the surplus to a digest, then that digest and the other data to a seed, and then seed and nonce to the ground bits and the challenges, which we sample together. So we need to follow only one digest of this oracle in each query. The $j$-th answer equals an earlier answer, or the digest in this or an earlier query, with probability at most $(2j-1)2^{-256}$. These sum to $Q_H^22^{-256}$, and outside that event the data are fixed before the challenges. The data fix all the factors and compared bytes, up to a collision. The digests of lists fix what is listed, a listed digest fixes the words that it opens to, the caps and row counts fix the rows, and the digest of the filter fixes its items. Every other word is forced by a constraint, or is read only by a factor that a listed or forced bit has set to 1 (Appendix C).

Let $p$ be the probability that the tests pass on unbalanced runs with the data fixed first. Run the prover, and if this happens with the challenges from query $i$, rerun it from there with fresh answers. Let $p_i$ be the probability, given the state before query $i$, that it happens at $i$. The rerun does it again at $i$ with probability $p_i$, and without a collision only if its challenges are a zero of the first run's polynomial. So $\mathsf{CR}\ge\sum_i\mathrm{E}[p_i^2]-\delta p\ge p^2/Q_H-\delta p$, which gives $p\le Q_H\delta+e_K$. Only the analysis reruns the prover, and the extractor does not. ∎

Our two shapes have up to $2^{24.3}$ and $2^{25.5}$ [factors](../../code/delivery/keyless-window-tie/hash/factors.out), and $b=19$ brings the first term below $Q_H2^{-121}$. The square root is the weaker term: for a generic 256-bit hash it makes the bound vacuous at about $2^{85}$ queries. It becomes $Q_H^22^{-256}$ if we treat the hashes that the gadgets compute as random oracles, a further heuristic step like those of Assumption Ex in Section 3.

### From headers to rows

We name circuits by upright capitals, which are unrelated to the italic letters of Section 1. B is a pool of gadgets that open blocks and bundles, and O is a second pool, in other proportions, for what overflows the first. X, TW and TN hash the rows of Bodies, Words and Tags, and consume what the rows hold. The gadget BLK opens a block, HEAD a bundle and GROUP its actions, while STAMP and MINT take the other objects. NODE opens the trees over objects, groups and memos, CHUNK and two larger gadgets open memos, and LNODE and LRUN open the tree of leaves. CUT makes a boundary, and FILE and ENTRY emit a memo's entries. The circuit F, which gathers all the parts (Section 3), emits the first tuples and consumes the last.

Appendix C defines them, and proves the next four lemmas. The first three take balanced runs on a window of valid blocks of one branch, which pass the tests of Section 3 and show no collision and no preimage of 0.

**Lemma C (chain).** There is one BLK for each block. It holds the block's true counts, tree of objects, root and parity of the epoch, and it opens the root exactly if the block has leaves.

Each BLK advances the height and a *chain value*, which hashes the value before with $`H_{\mathrm{head}}`$ and the root. The wallet recomputes the last value from all the window's headers, and from roots that it has tested against the chain's own tree of roots.

To lay the objects out in order, the gadgets pass a *token* along. A row of Bodies is a sequence of 32-byte *units*, and a unit's *address* is its row and its *offset* in that row. The token says where the walk stands, both in the chain (height, phase, place and next leaf) and in the table (row and offset, or no offset if no row is open).

**Lemma B (bodies).** Bodies, its boundaries, and the words and entries emitted for Words and Tags satisfy R-C and R-Bd (1), (2) and (4), apart from the tree over the rows and the zeros past row $R$, which Lemma T gives.

The danger is a cycle of gadgets that feed one another, and so balance without touching a block. Each class has something that rules it out. A label holds a level in the tree, which falls at each opening. Tokens rise strictly in height, phase, place and whether a row is open, and no count may wrap around, so they form a single path, and the block's counts make it meet every object. A CUT consumes its block's root and emits it again with a counter stepped on, which would need $2^{128}-1$ steps to return. Then X, which holds each address once, keeps everything in its own place. A memo word that Tags needs is emitted as *pending*, and only the gadget that reads it can turn it into an ordinary unit.

**Lemma N (leaves).** The leaves of the objects are those under the roots, each at the index that the counts give. This is R-Bd (3).

It remains to show that the rows that were hashed are the rows that the link used. Each run of a circuit that hashes rows outputs its *share* of their multilinear extension at the link's point $r$.

**Lemma T (tables).** Let the link's domain be a random oracle, and let $T$ and $r$ be as in Theorem Link. If the runs satisfy their constraints, the tests of Section 3 pass and the shares of a slice sum to $\tilde{T}(r)$, then $T$ is that slice of the hashed rows, each with its true path to the cap and with zeros past row $R$, except with probability $25Q_H2^{-130}+e_K$ for all slices together, beside the collision term of Theorem Link. If also the hypotheses of Lemma B hold, then R-Wd and R-N hold.

Validity is a real hypothesis. The gadgets read only as many bits of a count as a valid block can fill, and they rely on the number of groups matching the number of actions. [A test](../../code/delivery/keyless-window-tie/hash/faults.out) plants faults in a small window, such as a bundle left out, two swapped, a false path, or a false tag in both table and filter, and each is refused. Where one constraint stands in the way, deleting it lets the fault through.

### The epoch tree

Files needs no gadgets, since the epoch tree has a regular form. Its proof, K, commits to the inputs of all nodes and checks all their hashes in parallel by layered sumchecks, as in the work of [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072). The hash is [TurboSHAKE](https://eprint.iacr.org/2023/342) (Bertoni et al.), whose permutation is twelve-round Keccak. K shows at every node that the hash of its input is its value, plus a constant if the node lies past the end of the tree. The constant is the hash of the padding, which is all zeros, or all ones at the bottom. Going down from the top, a node within the tree has its true value, and so its true input, while a node past the end has the value 0, so its input is the padding. The rows are a selection of words from these inputs, so their shares at the links' points are linear claims on the same commitment.

The tree's *size* is its number of words. They are sorted into positions from 1 on, with a word 0 at position 0 and words of all ones behind them. Leaf $a$ holds the four words from position $3a$ on, so the index $s'$ of the last leaf is a third of the size, rounded down. Let $\mathrm{top}(n)$ be the values of the highest nodes $n$, which the wallet computes from the cap. It also evaluates one polynomial in the prefixes. Appendix D gives the protocol and the proof.

**Theorem K (epoch tree).** Let the domain of K be a random oracle. Suppose that $s'$ and the values $\mathrm{top}(n)$ are true, and that K and the wallet's test of the prefixes accept. Then decoding the commitment from the log gives the true inputs of all nodes, and the shares and the prefixes are those of the true rows. The error is at most $Q_H2^{-121}+2(Q_H+1)^22^{-256}+\mathsf{CR}$.

The wallet tests the cap directly, outside any proof, against the *epoch record*, the tree's digest under its headers (step 0 in Section 5 of the lookup page). The last row, which is sent in the clear and tested against the cap, then fixes the size.

[Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack layered proofs of circuits crafted to compute their own challenges. The circuit of K is fixed in advance and computes just the tree's hash, and the link's computes no hash.

## 3. Joining the parts

A *recursive step* is a proof that verifies other proofs. We take ours, and the *final proof* that goes to the wallet, from [the one-proof design](../systems/one-proof-design.md), where they merge a block's payments. One step proves many runs of one circuit. The tie has four levels.

| Level | For a window | For an epoch |
| --- | --- | --- |
| 0 | The final proof, of circuit F, which verifies M and Z | The final proof, which verifies Y |
| 1 | M verifies B, X and TW. Z verifies E, E′, TN, O and the link for Words | Y verifies D and G |
| 2 | B, O, X, TW and TN. E verifies the links for Bodies, and E′ those for Tags | D verifies the links for Files, and G verifies K |
| 3 | Links | Links and K |

The link for Words is verified from level 1, but it shares the links' hash domain, and so belongs to level 3.

M and Z [check](../../code/delivery/keyless-window-tie/steps/levels.h) that their children share the challenges and, where they use them, the keys and the height at which the epoch changes. They carry out the tests on runs given at the end of the definitions in Appendix C. They also multiply together the quotients of emitted by consumed products, and none of these may divide by 0. B may arrive as two proofs. F compares the data that M and Z have in common and completes the product test with the tuples at the ends. It tests that the $R$ read by each link is its table's row count. It also compares the point and export of each slice with the point and sum of its shares. Z does the same for Tags, as does Y for Files.

A software release fixes the circuits. For each shape that they can prove it has a *record*, which gives the slices, parameters and limits, and the hash of the verification key. The links and the challenges of Lemma M absorb this record.

The wallet, too, has a part to play. It sets the window and checks that every one of its headers refers to the same branch. It looks up that branch's record for the shape specified by the server. It derives the following:
- the salts;
- the PRF keys;
- each table's segment of the public matrix $W$;
- the height at which the epoch changes;
- both chain values.

The wallet checks the roots of the blocks and the cap of an epoch tree directly against its headers. It also checks the following:
- each row count is at least 1, lies within the shape and is a multiple of the number of rows per run, and each cap has the number of nodes that its row count gives;
- no row of Words is missing;
- the boundaries begin at row 0 and rise in both row and place;
- the surplus does not exceed its limit;
- the filter contains no more than $17R$ items, each with its in-use bit set, and passes the tests of R-N in Appendix A;
- every hint it holds is covered by the slices.

After that, it generates the challenges of Lemma M, tests their ground bits, and reconstructs the public input of the final proof. That input hashes the following:
- the challenges and the keys;
- the digest of the lists;
- the product of the surplus;
- the chain values, the parities and the height at which the epoch changes;
- the row and the bit *none* of the last token;
- the chain of boundaries;
- the caps and the filter;
- the row counts.

Per slice and by position, it also hashes the statement of the link, the challenges and points that the link passes on to the wallet, and the values that the wallet recomputes from them (Appendix E, step 9). For an epoch, it also hashes for each slice the $R$ that the link read, which the wallet sets to the number of prefixes. These follow the statement of K: the digest of the record, the epoch record and the prefixes, the values $s'$ and $\mathrm{top}(n)$ of Appendix D, and the challenge and sum of the test of the prefixes.

A wallet that reads only some tables takes the others as digests, which precede the challenges. The exception is the surplus, whose factors every wallet multiplies itself, since a product supplied by the prover can hide an entry.

### Extraction

Each circuit has a *rank*, and each rank its own hash domain. A circuit computes only lower domains, and none computes the final proof's hash. A *level* is a set of domains, none of which is computed by a circuit proved in that set. The final proof and the challenges of Lemma M use SHA-256, and the other domains use BLAKE3 calls whose counter field names the domain. We assume that such calls act as random oracles (see [hash modes](../systems/hash-modes.md)).

A *format* is a circuit with the shape of its proof, and the formats of a release have distinct digests. A circuit is described by public *circuit tables*, which its verifier must evaluate at random points. A circuit that verifies a proof takes these values as *claims*. The step that proves this circuit merges the claims of all its runs and reduces them to one point (Lemma B9 of the one-proof design). So its own verifier needs one value of each table below, all at that point, and one of the circuit's own table, at a second point. These are claims one level up, and only the wallet evaluates any table.

We require each format to have round-by-round knowledge soundness for the verifier that is given the true values of the tables. This is condition (i) in Section 4 of [the short proof tower](../recursion/short-proof-tower.md).

- **(RBR)** For each round there is a set of bad challenges whose density, taking its grinding into account, is at most $\varepsilon$. This set is determined by the format and by the data absorbed so far, in which some committed columns may be missing. The absorbed data consists of the messages together with, from the second round onward, the public input. In the first round the challenges are the *pins* of Lemma B8: points where the prover's answers identify a unique decoding of the commitment. The bad set of this round depends on nothing but the commitment. Suppose the verifier is given true table values and accepts, without opening any missing column or encountering a bad challenge. Then an extractor recovers from the first commitment runs of the circuit on the public input in which every hash call, every constraint and every table claim holds.

Theorem B11 and Lemma B9 of the one-proof design say this of that design's formats, with $\varepsilon=2^{-132}$. Ours have the same verifier, pass the mechanical check stated there, and are [sized](../../code/delivery/keyless-window-tie/release.out) for the same $\varepsilon$. The proof of Theorem B11 is a sketch, so (RBR) is a hypothesis here. Its Reed–Solomon bound, Lemma B8, is proved in full as Lemma 3 and Theorem 1 of [the page on folded proofs](../short-proofs/folded-tower-openings.md), and Theorems 2 and 3 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md) prove two close relatives of its other rounds. The link, K and the proof S of Appendix B need only unique decoding.

Each query consists of three 32-byte *fields* and a tag indicating its kind. The fields are a chaining value and the two halves of a block. The absorbing queries form a chain in which each query takes the digest of its predecessor as its chaining value. The first query carries a flag in its tag, and where the chaining value would go it holds the format's digest. A query that ends a round yields the next digest, the ground bits and the first challenges. Any further challenges are taken from queries outside the chain that hold this digest in their block. Merkle roots, their nodes and columns, and the public input's digest each occupy a field of the query that reads them.

**Lemma (one step).** Let the domains of one level be random oracles, used in this way, and all others be code or independent oracles. Let an adversary output triples of a format from a fixed list that meets (RBR), a public input and a proof. Then a straight-line extractor, reading the log, succeeds on all of them at once, except with probability $Q_H\varepsilon+2(Q_H+1)^22^{-256}$. That is, whenever the verifier accepts and the table values that it takes are true, the extractor gives runs as in (RBR).

*Proof.* Sample the oracles lazily. The digest of the $j$-th new query equals an earlier digest, or a field of this or an earlier query, with probability at most $(4j-1)2^{-256}$, and these sum to less than $2(Q_H+1)^22^{-256}$. Suppose that this never happens. Then a field is the digest of at most one query, and that query came earlier. So from a query that ends a round we can walk back along chaining values to a first query, and down from the roots and the digest of the public input that the chain absorbs. What the walk finds is fixed when the query is made. It gives a format and what has been absorbed so far, with the columns that it does not reach as missing. No constraint computes these domains, so (RBR) does not depend on them, and the bad set is fixed too. The queries for further challenges hold the new digest, so they have not been made, and we can sample their answers at once. Hence the query passes the grinding with a bad challenge with probability at most $\varepsilon$.

If neither event happens, take an accepted proof. The verifier's own queries are in the log, so the walks from them read its transcript, and reach every column that it opens. No challenge is bad, and (RBR) gives the runs. Each query lies in one domain, so all the proofs of a level share one $Q_H$. ∎

This covers level 0. Below it, a higher circuit computes the domain's hash, so the hash must be real code and has no log ([Chapter 7](../../07-recursion.md)). We assume that extraction still works.

**Assumption Ex.** Fix the release, and an adversary $A$ whose work, including that of finding it, is that of $Q_H$ queries. Let $A_0$ be $A$, with random oracles for the hashes that no circuit computes. Let $`A_{j+1}`$ be $A_j$ together with the extractor of level $j$, whose runs hold proofs that the next levels' verifiers accept under the real code of their domains.

For each $j\ge 1$, some efficient straight-line extractor, in the same execution and on these proofs, meets the conclusion and bound that would hold if the domains of level $j$ were random, with the same $Q_H$. These are those of Lemma (one step), Theorem Link, Theorem K or Lemma S (Appendix B), by the kind of proof. For links they include the first part of Lemma T, on the runs that the levels above have given or on the true rows of Files, since the point $r$ comes from the links' domain. A level of several kinds has all their conclusions, and its error is $Q_H$ times the largest round error, plus the largest collision term and $\mathsf{CR}$, and for links the error of Lemma T. Here $\mathsf{CR}$ is taken at the time of $A$ and all the extractors.

The lookup page uses the assumption inside the games of its Theorem 5, so $A$ may exchange messages with wallets, as those games or their reductions run them. Times and $Q_H$ then include the wallets' side. One set of extractors serves all the games. They see $A$'s code, coins and messages, but not the coins of the wallets' side, and they answer as each tie is accepted. The bounds hold even when later messages to $A$ are computed from what was extracted earlier, as in Games 3 to 5. The extractor of level 0 reads the log, and has these properties by itself. Below level 0 we assume them, since extraction can fail beside a party with a secret, as [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show for some signing oracles.

Section 5 of [the tower's page](../recursion/short-proof-tower.md) takes a similar heuristic step for the tower's own circuits. It asks only for some attacker against the random hash, whereas we ask for knowledge. Proposition 1 there shows that sound formats alone do not give either. So we make the assumption only for our fixed circuits, none of which computes a domain of its own level.

### Keeping the circuit files small

So far the wallet evaluates the tables of every circuit, which it keeps in its *circuit files*. We can spare it that by committing to them once, in the release, and having the server prove their values, as in [Setty](https://eprint.iacr.org/2019/550)'s Spartan. Appendix B gives this proof, Protocol S. Two more recursive steps splice it in.

1. A recursive step V1 proves F or, for an epoch, Y.
2. Circuit U verifies V1. It takes on trust the values of the circuit tables, at most 14 at one point and one at a second, and outputs the hash of these values and their points. A step V2, of the next rank, proves U.
3. Circuit W verifies V2, taking the value of U's own table, at a third point, on trust too. It opens U's hash, and verifies a proof S, in a domain of its own, that all these values are true. The final proof now proves W.

W reads a 64-byte *release entry* $\mathit{ent}$, which is the format digest of U and the root of the committed tables. If $\mathit{pub}$ is the public input of F, that of W is $\mathit{pub}'=H(\mathit{pub},\mathit{ent})$. The wallet takes $\mathit{ent}$ from the record whose shapes it used for $\mathit{pub}$. This is essential, since a prover who could choose the entry could prove anything. U is padded to one shape and S has one shape, so one verification key serves all entries. Claims on the *gate tables*, which describe BLAKE3, are passed upward as before, so the wallet evaluates only these and W's table.

**Theorem S (small circuit files).** Take the hypotheses of Lemma (one step), two more uses of Assumption Ex, one of which gives the conclusion of Lemma S, and a release with these properties.

1. One circuit digest covers the verification key and the records. The key holds every field of W's format that the verifier reads. A record fixes every shape that the wallet evaluates, and is used whole.
2. Each entry's root is that of the exact codeword of a list (Appendix B), and all lists have the layout that W expects.
3. The list's tables are those of U, F and the circuits below F, with the points and numbering that their verifiers use.
4. Every listed circuit passes the mechanical check and respects the ranks. U and W are the circuits described, and pass the check.
5. The entry's format digest is that of the U in its list. This U has the shape that W expects, and holds the digest of the format in which V1 proves the record's F.

Then an accepted final proof on $\mathit{pub}'$ yields a run of F on $\mathit{pub}$ with true table claims, as a final proof of F would, or a collision. The error grows by twice $Q_H\max(2^{-121},\varepsilon)+2(Q_H+1)^22^{-256}+\mathsf{CR}$.

*Proof.* Lemma (one step) gives a run of W in which the claims on gate tables, those that V2's verifier makes, are true. Barring a collision, it reads the wallet's $\mathit{pub}$ and $\mathit{ent}$. It holds accepted proofs S and V2, and neither computes the other's domain, so they form one level. By Assumption Ex the values in S are true, among them that of U's table. So all the values that V2's verifier takes are true, and we get a run of U on $\mathit{pub}$ in which every claim holds. These are the claims on gate tables that V1's verifier makes. Barring a collision, the values that U hashed are those that W opened, so U verifies V1 on true values. A second use of the assumption gives the run of F. ∎

Anyone can test property 3 by evaluating list and tables at a fresh point, with error $51\cdot 2^{-128}$ for each table. Property 2 takes more work, since Protocol S does not test that the root is that of a codeword. Under a root with half its columns, evenly spread, taken from another list's codeword, that list's values would pass the 15 columns that S opens in one draw out of $2^{15}$. To test property 2, read the list's layout and build the root again. For each entry that means encoding the list into $2^{25}$ columns of 192 committed symbols, or 103 GB, and hashing them in $1.6\cdot 10^9$ calls. This is done once for a release, and the times of Section 5 leave it out. The server keeps the nodes of each entry's tree, 2.1 GB, and computes an opened column afresh from the list.

A wallet that is about to send reads several windows. To *join* their ties, a recursive step proves W in place of the final proof, and a final proof verifies four or eight of these, on the hash of their public inputs. The circuit digest also covers the verification keys of the joins, one for four ties and one for eight. The wallet must still rebuild each public input, and places left over repeat one of the ties.

### The theorem

Assumption Ex gives runs of circuits. The theorem adds that these runs amount to the right tables and hints, which is what hypothesis (D) of the lookup page asks for.

**Theorem Tie.** Take Assumption Ex, the hypotheses of Theorem Link and Lemma (one step), and those of Theorem S if it is used. Of the hashes that they name, only those that no circuit computes are random oracles here, and Assumption Ex stands in for the others. Let the circuits and the release's records be those described here and in Appendix C, and let $N2^{-b}\le 2^7$ in Lemma M. Then on valid blocks, and epochs in which no word is all ones, a straight-line extractor finds a witness for $\mathsf{Rel}$ from every tie that a wallet accepts, except with probability

```math
\kappa=L\big(Q_H\max(2^{-121},\varepsilon)+2(Q_H+1)^22^{-256}+\mathsf{CR}\big)+2Q_H2^{-121}+Q_H^22^{-256}+2e_K+\mathsf{CR}+\mathsf{Pre}(0).
```

The number of levels $L$ is 4, or at most 6 with Protocol S, or 7 with a join as well. Assumption Ex is used $L-1$ times, and $\mathsf{CR}$ and $\mathsf{Pre}(0)$ are taken at the time of the adversary and all the extractors, or twice that in $e_K$. The last $\mathsf{CR}$ pays for one event, that the extracted runs, the wallets' values and the blocks show a collision anywhere.

*Proof.* The wallet evaluates the tables that the final proof's verifier takes, so their values are true, and Lemma (one step) gives a run of its circuit in which all claims on tables hold. If that circuit is a join, its run holds accepted proofs of W on true values and, barring a collision, on the public inputs that the wallets rebuilt, and one use of the assumption gives their runs. From a run of W, the argument of Theorem S gives a run of F. In each case we have a run of F with true claims, whose public input is the wallet's. So the proofs of M and Z in it are accepted on true values, and the assumption gives their runs, again with true claims. A further use gives the runs of level 2, and a last one the conclusions of Theorem Link and of the first part of Lemma T for every link. Each level costs one term in the bracket, whatever the number of proofs and ties, since its bound holds for all its proofs at once. When ties of different depths are accepted together, levels go by domain, in order of rank, and a tie skips those that it lacks. Lemma T adds $Q_H2^{-121}+e_K$.

Barring a collision, F read the values that the wallet hashed, and a step passes its child's public input to the verifier as it is. So all runs of level 2 have the challenges that the wallet drew, under the lists and data that it hashed. M, Z and F divide only by nonzero products, so the product over all emitted tuples equals that over all consumed ones. The oracle of Lemma M is computed by no circuit, so the lemma applies to the adversary together with the extractors. It makes the runs of every accepted tie balanced, at the cost of $Q_H2^{-121}+Q_H^22^{-256}+e_K$: apply its proof to the first tie that is not. The wallet has tested that the window lies in one branch, so Lemmas C, B, N and T now give R-C, R-Bd, R-Wd and R-N for the links' tables $T$, unless the runs and the blocks show a collision or a preimage of 0. Each link has the statement that the wallet computed for its position, so Theorem Link gives R-M.

For an epoch, the same descent gives runs of Y, D and G, and the conclusions of Theorems Link and K, on the statements that the wallet hashed. The wallet's tests make the cap and the size true (end of Appendix D), so the prefixes and shares are those of the true rows. Y compares shares and points with the links' exports. The true rows are fixed by the cap up to a collision, so the argument of Lemma T makes them the links' $T$. This gives R-F and R-M.

Theorem Rel gives T1–T5. The blocks of the witness are what B and O opened, with stamps and mints as digests. ∎

Assumption Ex asks only that the extractors be efficient, so $\kappa$ has a value only once their time is fixed. If the adversary and the extractors take the time of $t$ calls in all, then for a generic 256-bit hash $e_K$ is about $t\sqrt{Q_H}\,2^{-127.5}$. It reaches 1 at $Q_H=2^{85}$ if $t$ is about $Q_H$, and at $2^{51}$ if $t$ is about $Q_H^2$.

## 4. The implementation, and where the tie stops

[Our code](../../code/delivery/keyless-window-tie) has the links, the hash side, K, Protocol S, all the recursive steps, joins and the wallet's checks. It runs on synthetic blocks, which have the chain's hashes and trees around random contents, under short headers with no proof of work. [On small shapes](../../code/delivery/keyless-window-tie/small.out), a wallet accepts the ties of a window, an epoch and a join. It refuses them when a bit of the tie or of the clear data is flipped. We also ran cheating provers, which make a false table, hint, list or release entry and adjust their other inputs and messages to hide it. They aim at the checks of [the link](../../code/delivery/keyless-window-tie/link/faults.out), [K](../../code/delivery/keyless-window-tie/epoch/faults.out), [Protocol S](../../code/delivery/keyless-window-tie/tables/test.out), and [the upper circuits and the wallet](../../code/delivery/keyless-window-tie/steps/faults.out), one at a time. All are refused. For most of them we also deleted the check at which they aim, and the proof then passed. These are tests, and Theorem Tie still assumes that the circuits are the ones that this page defines.

An honest server has a tie only if the window fits a shape in the release. We have two shapes for windows, which [hold up to](../../code/delivery/keyless-window-tie/hash/capacity.out) 3.6 and 11.1 payments per second. The first runs out of entries in Tags, and the second of rows in Bodies. Full blocks, with $2^{21}$ bytes of 2,272-byte payments every 75 s, come to 12 per second, and need a third shape. A window across a change of branch has no tie. The two shapes for epochs hold 6.3 and 12.6 million words, or 5.1 and 10.2 payments per second.

Junk fills a shape sooner. A full block of payments takes 63,000 hash calls to open, and 70 rows of 32 kB. A block of the smallest bundles with one word of memo takes 306,000 calls. One in which bundles of 129 actions alternate with small ones takes 860 rows. We tried eleven kinds of block, and a single block of any kind fits either shape. But 7 blocks of the worst kind overflow a window at 3 payments per second, and 4 do at 10. An epoch is overflowed by 93 blocks of nothing but actions at 3 payments per second, and by 12 at 10. Wallets must then wait, or download every bundle. Pools that fit a block of any of these kinds at every height need 6.8 times the calls of full blocks of payments.

## 5. Cost

[The figures](../../code/delivery/keyless-window-tie/costs.out) are for ties with Protocol S, on a Xeon 8488C, each from the median of three runs. Proving times are summed over 8 cores, and include building the tables and the hints. The wallet uses one core, and its times are for a second run, with the circuit files, hints and clear data already in memory. The sizes are those of the tie alone. Section 8 of the lookup page counts the hints and clear data, which the check also reads.

| Payments per second | Proving a window | Its tie | Checking | Proving an epoch | Its tie | Checking |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 336 s | 62.4 kB | 42 ms | 373 s | 65.4 kB | 106 ms |
| 10 | 687 s | 64.1 kB | 68 ms | 758 s | 69.2 kB | 172 ms |

At 10 payments per second, the hints and links take 383 s of a window's time, the 50.7 million hash calls of level 2 take 241 s, and the recursion 37 s. The final proof [has](../../code/delivery/keyless-window-tie/release.out) 60.3 kB for every shape. The rest of a tie is mostly the points at which the wallet evaluates the links' public values. A wallet that reads only Words needs 0.9 kB beside the final proof. The proof of a join has 63.6 kB for up to four ties, and 73.8 kB for up to eight.

The wallet keeps 11.7 MB of circuit files, or 21.5 MB with joins. Without Protocol S it needs 263 MB for the larger window alone, and the tie has 68.3 kB.

To serve recent blocks, the server proves the latest 512 afresh every 8 blocks, and again after a reorganization. At 10 payments per second that keeps 1.1 cores busy, with up to 41 GB of memory. A shape costs about the same however full the window is. We estimate from these times that a shape for any window of our eleven kinds of block would take about 5,700 s. It would have 440,000 rows of Bodies, so it also needs two more bits for a row in the labels, and a wider link than the one that we lay out. Proved every 8 blocks, that shape would keep 9.4 cores busy.

## Related work

[De Castro and Lee](https://eprint.iacr.org/2024/341) and [Rathee, Lee and Popa](https://eprint.iacr.org/2025/1714) make lattice retrieval verifiable against a digest that the server chooses. The tie adds that the digest is the right one for the chain. Section 5 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md) estimates the cost of such a proof for one epoch tree.

Our proofs use the binary-field commitments and ring switch of Diamond and Posen ([2023](https://eprint.iacr.org/2023/1784), [2024](https://eprint.iacr.org/2024/504)), and open by folding and recommitting, as do [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). The link, K and Protocol S switch rings by powers of Frobenius, the form in Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster). The link evaluates multilinear extensions of small automata, as do [Hemo et al.](https://eprint.iacr.org/2025/917) Other ways to prove arithmetic in polynomial rings are those of [Abdugafarov et al.](https://eprint.iacr.org/2026/855) and [Nguyen, O'Rourke and Zhang](https://eprint.iacr.org/2026/156) and, for homomorphic encryption, of [Cascudo et al.](https://eprint.iacr.org/2025/286) and [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127).

## Appendix A. The relation, clause by clause

The relation is exacting because a flaw in one row makes the wallet fail just when it asks for that row. So whatever the wallet tests or acts on must be forced, and whatever is left *free*, for the prover to choose, must change no answer. The public inputs are the parameters, headers, salts and $\rho$. The witness is the blocks, the rows and $(M,E)$. All free values and clear lists are hashed before the challenges that test them.

Each table's clause includes that its shape is from the parameters' list and that every row ends with its true path to the cap, and the rest of the clause speaks of the row before its path. Below, $\mathsf{P}$ is a PRF, and a bundle has $c$ groups.

**R-C (chain).** The wallet fixes the window, of 512 blocks of one branch, and the segments of $W$. The salt is as defined at the start. The objects are those under the headers, each met once, with their true counts and at their true places.

An action shows two 32-byte words. A bundle names an epoch, its block's or the one before, and the chain records the word for the block's epoch. So an action emits the first word if the two epochs have the same parity, and the second otherwise. A memo emits its entries $`a<c`$ and its *mark*, a tag for the payer's own use, if and only if $c\le 32$, it has exactly $3+57c$ words, and its version is the tagged one. Other memos are left out, never refused, and wallets read by the same rule.

**R-Bd (Bodies).** Appendix C gives the layout of a row.

1. Each used unit holds one word of one object or path, at the address that the layout gives, and the other units are 0. The Merkle tree covers every byte, and nothing lies past row $R$.
2. The boundaries are pairs (row, place), each on a bundle or a mint. The first is at row 0, on the first such object, and rows and places rise. A boundary's row holds the bundles and mints up to the next boundary or the end of the window, in order and without gaps, with the last one marked and no other. The true path of the boundary's first leaf is in the rows on both sides, at fixed units, and its index is in unit 0 of the new row.
3. The leaves of the objects are those under the roots.
4. A wide memo, of over 128 words, has word $i$ in row $\mathit{rowM}\oplus\lfloor i/256\rfloor$. A bundle with wide actions, $c>32$, is alone between a boundary and the next one or the end of the window, in a row $h$, and has group $j$ in row $h\oplus\lfloor j/32\rfloor$. The number of rows to fetch depends only on the bundle's counts, the index wanted, and constants that are equal in all shapes.

The boundaries, and the row and lane of a wide memo, are free. So is the shape, within the parameters' list of row lengths and the code's limit on $R$.

**Reading Bodies.** The wallet fetches the row of the last boundary at or below the place that it wants, or row 0 if there is none. It walks from offset 16, where each object's first two units give its kind, place and counts, and so the offset of the next. It stops at the object that is marked last, or at once if there is no boundary at all. Only a bundle matches, and otherwise the answer is "none"; a stamp takes a place but no unit.

The *direct test* climbs from the row's leaves to their blocks' roots, outside any proof. It takes the first index from unit 0, and restarts at 0 in each new block. It uses the path at the end only if the next boundary is in the block of the row's last object. It does not run on "none", on the later parts of a wide bundle, or on the first part of one with wide actions. Unused fields and neighboring objects are never output, and of them only the neighbors' leaves are tested. The first part of a wide bundle is fetched as a request of its own, and the other parts after it.

**R-Wd (Words).** A word's *print* is $\mathsf{P}(\mathit{salt},\text{kind},\text{word})$, and an emitted entry is (bucket, the next 44 bits of the print, in-use bit, place). The used slots and the surplus together hold the emitted entries, and the other slots are 0. All buckets are present, two in a row, and their number is a power of two. One table serves a window even across the end of an epoch. The shape, the order within a bucket and the surplus, up to its limit, are free. A match in the surplus counts like any other.

**R-N (Tags).** Entry $a$ has the nonce $\nu=H(A,a)$, where $A$ is the digest of the bundle's last group, and the multipliers $(s,s')=\mathsf{P}(\mathit{salt},\text{version},\text{branch},\nu)$. Its filter item holds $\nu$, whether $a=0$, and the top 27 bits of $s\cdot\mathit{tag}$ and, if $a=0$, the top 15 of $s'\cdot\mathit{mark}$, in every shape. The tag is the last 8 bytes of word $8+57a$ of the memo, and the mark is bytes 8 to 15 of word 0. The table's entry is (tag, mark or $a$, place, $c-1$). The pairs of item and entry, taken in the filter's order, are the emitted ones. Later positions are 0, and consecutive rows overlap by 15 entries.

The wallet rehashes the filter and the cap. It tests the filter's order, fields and length, and refuses it if a *run*, the entries of one nonce, is longer than 16. A variant could send such a run in the clear. The order of equal items is free.

**R-F (Files).** The wallet tests the cap against its headers. The rows are the true ones under the tree's size and that cap, and the prefixes are the top 32 bits of their first words. The last row fixes the size, if no word is all ones, and the size fixes the row length. To look up a word, the wallet fetches the rows with its prefix and the one before. It must take the level of the cap from the release's record. The salt comes from the first header that commits to the tree, which for epoch $e$ is at height $4096(e+1)+511$.

**R-M (hints).** The slices cover every hint that the wallet holds, and the conclusion of Theorem Link holds on each. A slice's $T$ is the part of the table's rows at that slice's position, and it is taken under the segment, salt and $R$ that the wallet uses (Section 3). The same number $k$ of panels share a hint throughout a table, and a slice consists of whole groups.

**Theorem Rel.** On valid blocks, and epochs in which no word is all ones, the six clauses imply T1–T5, unless a collision or a preimage of 0 is found.

*Proof.* We check the clauses of Theorem 2 of the lookup page. *Chain* is R-C with R-Bd (3), and *Paths* opens each table's clause. *Bodies* is R-Bd (1) and (2), since an object's true counts give the offset of the next. *Wide bundles* is R-Bd (4) with the rules for reading: over 128 actions means $c>32$, the base is $\mathit{rowM}$ with the lane, or the head's own row, and a last boundary has the end of the window in place of a next one. *Words*, *Tags* and *Files* are R-Wd, R-N and R-F, which has the test of the cap. For *Hints*, R-M gives the identity on every panel whose hint the wallet holds. The slices' $T$ are parts of one table and a group lies within one slice, so the matrices of the slices together form the $(M,E)$ of T3. ∎

## Appendix B. Proving the values of the circuit tables

The circuit tables are huge and almost entirely zero, so we commit to a list of their terms. A table's value at a point is then a sum of coefficients times $\mathrm{eq}(\text{point},\text{address})$, where $\mathrm{eq}(r,b)=\prod_i(1+r_i+b_i)$. We store every four bits of an address in unary, as sixteen bits with a single 1. That turns $\mathrm{eq}$ into a product of 15 factors, each linear in the committed bits, which a small product tree can prove. This is the one-hot addressing of Shout, by [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105), who also apply it to Spartan's circuit tables. As there, the addresses are committed honestly in advance, by property 2 of Theorem S, so no proof has to show that the groups are unary. Letters here are local, the field is $`\mathbb{F}=\mathbb{F}_{2^{128}}`$, and a tilde marks a multilinear extension.

**Lists.** There are 16 tables $T_t(x,i)$, where $x$ has 37 bits and $i$ has 14. For a circuit, $x$ names an operand of a constraint and the outer place of a word, and $i$ the place of a bit inside it. There are three points $r^p=(r_x^p,r_i^p)$, and table $t$ is read at point $p(t)$, which is the first for $t\le 13$, the second for 14 and the third for 15. A table that is not used is 0. A *list* has $2^{24}$ slots $e=(\mathit{bl},\mathit{lo})$, in 128 parts $\mathit{bl}$. A public layout gives each part a point $p$ and a kind: its slots hold *terms* $(x,t,v;c)$ with $p(t)=p$, or *items* $(i,v;c)$, or nothing. Here $c\in\mathbb{F}$, the index $v$ has 17 bits, and all slots with the same $v$ have the same point. The list defines $T_t(x,i)$ as the sum of $cc'$ over terms $(x,t,v;c)$ and items $(i,v;c')$.

A slot has 512 bits $B(e,y)$. They hold its address, padded with zeros to 60 bits and written as 15 unary groups, then 16 zeros, the 128 bits of $c$, and 128 zeros that are not committed. An empty slot is 0. Packing every 128 bits over a basis $(\beta_u)$ of $\mathbb{F}$ gives a table $P$ in 26 variables. The *root* is that of a Merkle tree over the columns of the interleaved Reed–Solomon codeword of $P$, at rate 1/128, under a fixed $\mathbb{F}$-linear encoding. A column has $2^{k_0}$ symbols, indexed by $k_0=8$ of the variables, and $k_1=6$. A *fold* is a sumcheck round on a variable that indexes a column's symbols.

**Protocol S.** Each message is absorbed before the next challenge.

0. Absorb the root, the points and the 16 claimed values $a_t$. The challenge is $\tau\in\mathbb{F}^4$.
1. Let $\mathrm{Push}(v)$ be the sum of $`c\,\mathrm{eq}(\tau,t)\,\mathrm{eq}(r_x^p,x)`$ over the terms with index $v$, and $\mathrm{IP}(v)$ that of $`c\,\mathrm{eq}(r_i^p,i)`$ over the items. Prove $\sum_t\mathrm{eq}(\tau,t)a_t=\sum_v\mathrm{Push}(v)\mathrm{IP}(v)$ by a sumcheck of 17 rounds, ending at $s$. Send $\widetilde{\mathrm{Push}}(s)$ and $\widetilde{\mathrm{IP}}(s)$. The challenge is $\lambda$.
2. For each part, let $\hat{r}$ be $(r_x^p,\tau,s)$ or $(r_i^p,s)$, by its kind, padded with zeros to 60 coordinates. For $`j<15`$, the leaf $\mathrm{Lf}(e,j)$ sums the bits of group $j$, each times $\mathrm{eq}$ of its index and the matching four coordinates of $\hat{r}$. The leaf $\mathrm{Lf}(e,15)$ is $c$ for a term and $\lambda c$ for an item. Prove $\widetilde{\mathrm{Push}}(s)+\lambda\widetilde{\mathrm{IP}}(s)=\sum_e\prod_j\mathrm{Lf}(e,j)$ down the product tree. This takes sumchecks of 24, 25, 26 and 27 rounds, each followed by two values and a challenge that merges them. It ends in a claim on $\widetilde{\mathrm{Lf}}(r_b,r_l,r_j)$.
3. Each leaf is a public linear form in its slot's bits. So the claim is on $`\sum_{\mathit{bl},y}\mathrm{Wt}(\mathit{bl},y)\tilde{B}(\mathit{bl},r_l,y)`$, for weights $\mathrm{Wt}$ whose extension the verifier evaluates. A sumcheck of 16 rounds leaves a claimed value of $\tilde{B}(q_0,q_1)$ times that extension, where $q_0$ is the 7 packed coordinates.
4. Send $y_u=\tilde{B}(u,q_1)$ for $`u<128`$, and test that value with $\sum_u\mathrm{eq}(q_0,u)y_u$ in place of $\tilde{B}(q_0,q_1)$. Put $s_i=\sum_u\beta_u^{2^i}y_u$ for $`i<128`$. For a challenge $\sigma\in\mathbb{F}^7$, the new claim is $\sum_i\mathrm{eq}(\sigma,i)s_i^{2^{-i}}=\sum_x\alpha(x)P(x)$, where $`\alpha(x)=\sum_i\mathrm{eq}(\sigma,i)\,\mathrm{eq}(q_1^{2^{-i}},x)`$.
5. Fold $P$ to $`f^{*}`$ in $k_0$ rounds. Commit to a codeword for $`f^{*}`$, with $2^{k_1}$ rows of length $2^{17}$ and rate 1/32. Grind 22 bits and open 15 columns under the root. Each, once folded, claims one symbol of $`f^{*}`$ in the first code. Merge these with the running claim by powers of a challenge, which is drawn with the positions of the columns.
6. Fold $k_1$ more times, grinding 11 bits each time, and send the result $g\in\mathbb{F}^{2^{12}}$. Grind 22 bits and open 104 columns of the second commitment. Each, once folded, claims one symbol of the codeword of $g$. Merge these in the same way, and test the claim on $g$ by 12 more rounds.

Columns are drawn in groups, of sizes 8, 4, 2 and 1 or 64, 32 and 8. Each group picks one column from each of that many equal strata. [The code](../../code/delivery/keyless-window-tie/tables/verifier.h) implements these steps.

**Lemma S (circuit tables).** Let the domain of S be a random oracle, used as in Lemma (one step). Fix finitely many lists with the verifier's layout and map $p(t)$, each with the root of its exact codeword. Except with probability $Q_H2^{-121}+2(Q_H+1)^22^{-256}+\mathsf{CR}$, every accepted proof under one of these roots has $`a_t=\tilde{T}_t(r^{p(t)})`$ for all $t$.

*Proof.* As in Lemma (one step), it suffices to bound the error of each round, on the transcript read from the log. A column opened under the root is the true one, or gives a collision. Let some $a_t$ be false. We follow a false claim.

The identities in steps 1, 2 and 4 hold for true values. The first holds because each $v$ has one point. In the second, the first 15 leaves of a used slot multiply to $\mathrm{eq}(\hat{r},\text{address})$, and an empty slot gives 0. For the third, squaring fixes bits, so true $y_u$ give $s_i=\sum_x\mathrm{eq}(q_1,x)P(x)^{2^i}$; now invert the automorphism $a\mapsto a^{2^i}$.

In units of $2^{-128}$, the error is 4 for $\tau$, at most 3 for a sumcheck round, and 1 for $\lambda$ and for each merge of two values. So some $y_u$ is false. The Moore matrix $(\beta_u^{2^i})$ of a basis is invertible, so some $s_i$ is false, and the error for $\sigma$ is 7. After $k_0$ more rounds the claim is false of $`f^{*}`$. Read the second commitment from the log, with missing columns as 0, and let $e_0=2^{17}\cdot 31/64$, just below half the code's distance.

Suppose that it differs from every codeword in more than $e_0$ columns. Then so does its fold, for all but $2^{17}$ challenges, by Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) and, for interleaved codes, Theorem 3.1 of [Diamond and Gruen](https://eprint.iacr.org/2024/1351). With the sumcheck's own error and the grinding, a fold errs with probability $(2^{-111}+2^{-127})2^{-11}$. At the end, the codeword of $g$ agrees on under 33/64 of the columns. So one of the 104 claims is false of $g$, and stays so in the merge, whose columns the log fixes before the round, except with probability $`((33/64)^{104}+104\cdot 2^{-128})2^{-22}<2^{-121.3}`$. The last rounds then keep the claim false, and the test fails.

Otherwise it decodes to one $f$, fixed before the 15 columns are drawn. If $`f=f^{*}`$, the running claim is false of $f$. If not, their encodings in the first code agree on under 1/128 of the positions, so one of the 15 claims is false of $f$, except with probability $2^{-105}\cdot 2^{-22}$. The merge adds 15 units before grinding. The later rounds keep the claim false of the folded $f$, and the folded commitment stays within $e_0$ of its codeword. If $g$ is the folded $f$, the claim stays false in the last merge, which adds 104 units before grinding, and the last test fails. If not, the two codewords differ in over $2e_0$ positions, so that of $g$ differs from the folded commitment in over $e_0$, and the 104 columns catch it as before. Strata give the same bounds, by the inequality of arithmetic and geometric means. ∎

## Appendix C. The gadgets

This appendix defines the circuits of Section 2 and proves its lemmas. The code has the same definitions down to the bit, in [`gadgets.h`](../../code/delivery/keyless-window-tie/hash/gadgets.h), [`bundles.h`](../../code/delivery/keyless-window-tie/hash/bundles.h) and [`tables.h`](../../code/delivery/keyless-window-tie/hash/tables.h). Section numbers with § refer to Appendix A of [the chain's specification](../systems/recursive-design-specification.md).

### What the proofs use

A block has $w$ bundles, $r$ stamps and mints together, and $\ell$ leaves. A bundle has $n$ actions, $c$ groups, $m$ words of memo and an epoch $e$. Heights $h$ count from the start of the window. We use three consequences of validity. They depend on parameters that a branch row can change (§16), so a release must have records only for branches whose rows keep them true.

- **(V1)** The header's $`H_{\mathrm{head}}`$, the block's root and all digests below them are computed from the block as in §8 and §9. A stamp's digest and a mint's commitment are values of $H$ under tags of their own, and $\ell$ is the number of mints plus the sum of $n+1$ over the bundles.
- **(V2)** $1\le n\le 4095$, $c=\lceil n/4\rceil$ and $`m<2^{16}`$. Group $j$ has $\min(4,n-4j)$ actions. The epoch $e$ is the block's or the one before, and the branch is the window's, with its options off as in every branch row (§16).
- **(V3)** A body takes at least $60+32c+64n+32m$ bytes, the bodies fit in $2^{21}$ bytes, and there are at most 32 stamps and 512 mints (§15.1, §16, §17). A body thus has at least 156 bytes, at least 69 for each leaf and at least 17 for each unit that it takes below. So a block has fewer than $2^{14}$ places, $2^{15}$ leaves and $2^{17}$ units.

A *collision* is a pair of different inputs whose outputs agree, under $H$ with any tags, under the epoch tree's hash, under the keyed BLAKE3 that our trees use, or under one of the tie's *chains*, which iterate BLAKE3's compression from a constant under a counter of their own. Lemma M adds two kinds to these: a collision for a single compression from one of the 16 sums of the four tags' chaining values in NODE, and a collision for the step of the chain value from any chaining value, which is a [free-start collision](../systems/hash-modes.md).

### Numbers and tuples

Let $g$ be the class of $x$ in $`\mathbb{F}_{2^{128}}=\mathbb{F}_2[x]/(x^{128}+x^7+x^2+x+1)`$, which [has order](../../code/delivery/keyless-window-tie/hash/factors.py) $2^{128}-1$. Offsets in a row and indices of leaves are held as powers of $g$, called *pointers*, so that adding a constant costs nothing. A power $g^u$ of a number in bits is the product of the factors $1+u_i(g^{2^i}+1)$. A test for zero is $\mathrm{nz}(u)=uv$, for a free $v$ with $(uv+1)u=0$, and is 1 exactly if $u\ne 0$. Heights and places are numbers of 10 and 14 bits. To add 1 to $u$, the prover gives carries with $c_0=1$ and $`c_{i+1}=c_iu_i`$, and the last carry must be 0, so that no count wraps around. A *level* $t$ in a tree is written in unary, as $2^t-1$.

A tuple $(a,b,\mathit{label},e)$ has the form $\gamma+a+d_1b+d_2\cdot\mathit{label}+d_3e$. The top four bits of the label name its class, and the fields below them do not overlap. Where $a$ and $b$ are the halves of a 32-byte word, the table gives the word.

| Class | $a$, $b$ | Fields of the label | $e$ |
| --- | --- | --- | --- |
| chain | the chain value | height, parity of the epoch | 0 |
| token | a pointer into the row, or 0; the pointer of the next leaf | height, phase, place, row, the bits *none* and *fresh* | 0 |
| node | a digest | kind (four bits: block, memo, cells, proving), a level for each kind (14, 13, 10 and 10 bits), height, place, parity, row, index | a pointer |
| leaf | a digest | height, level (15 bits) | the pointer of its first leaf |
| root | a digest | height | a counter |
| unit | a pointer, plus $\kappa$ if *pending*; the word's second half | row | the word's first half |
| boundary | a value of the chain of boundaries | row, *none* | 0 |
| file | the pointers of $A$ and of the memo | height, place, row, $c-1$ | the memo's row |
| entry | $A$ | height, place, the memo's row, $c-1$, and $a$ as the word $2^a$ of 32 bits | the memo's pointer |
| word | bucket; entry of Words | none | 0 |
| tag | 0; filter item | place, $c-1$ | tag, and mark or $a$ |

Fields that we do not mention below are 0 in a new tuple, and are copied from parent to child. The constant $\kappa$ is [neither a power](../../code/delivery/keyless-window-tie/hash/pending.c) $g^i$ nor a sum of two, for exponents below $2^{27}$. In tables, a place is 9 bits of height and 14 of index.

Each gadget has a bit that says whether it is *active*, and an idle one contributes the factor 1 to both products. It lists the digest that it opens, every other part of a tuple that it consumes, and its free bits.

### Rows of Bodies

A row has $U$ units, of which the last $d$ are its path to the cap. A row that a boundary opens holds the index $\lambda$ of the boundary's leaf in unit 0, and that leaf's 15 siblings in units 1 to 15. Objects follow from offset 16, with no gaps. If another boundary follows, its leaf and siblings fill the 16 units before the path.

A mint takes two units, a descriptor and its commitment. A bundle starts with six: a descriptor, which also holds $c$ and $m$, then the word with $n$, the value, the branch and the expiry, the identifier and digest of the transparent part, the word with $e$ and the fee, and the fee note's commitment. A descriptor names the kind and place of its object and has a bit *last*. For a wide memo it also has the row $\mathit{rowM}$ and a *lane* of two bits. Group $j$ takes its digest $A_j$ and its pairs of words, 9 units if it is full, at $9(j\bmod 32)$ units after those six and in the row XOR $\lfloor j/32\rfloor$. The groups take $c+2n$ units of the bundle's row, or 288 if $c>32$. A memo of at most 128 words follows them. A longer one has word $i$ in row $\mathit{rowM}\oplus\lfloor i/256\rfloor$, at offset $16+256\cdot\mathit{lane}+(i\bmod 256)$.

### Circuits B and O

Both are pools of the following gadgets, in numbers that the release fixes. To *open* a digest under a tag is to compute it as $H$, with that tag, of words that the gadget holds. An *object* gadget (HEAD, STAMP, MINT) consumes a token of its phase, 0, 1 or 2, and the node tuple of kind block and level 0 that has its digest, the token's height, the token's place as index, and a free parity $\sigma$. It emits a token with the next place and $\mathit{fresh}=0$.

- **BLK** at height $h$ opens $`H_{\mathrm{head}}`$ to $(w,r,\ell)$ and the tree of objects. It has a word $\omega$ and a bit *has*, and uses as the block's root either 0 or, if *has* is set, ten steps $`z\mapsto H_{\mathsf{node}}(z,0)`$ from $\omega$. It consumes the chain tuple $(x,h,\sigma)$ and emits the compression of $`H_{\mathrm{head}}`$ and the root under $x$, with $h+1$, and with $\sigma$ flipped when $h+1$ is the public height where the epoch changes. It emits the tree, of kind block, with $h$, $\sigma$ and a free level, unless it *skips* the tree, which is allowed only when the tree is 0. When *has* is set, it emits $\omega$ as a leaf tuple of level 15 with pointer 1 and as a root tuple with counter 1, and consumes it as a root tuple with a free counter. It performs three moves on tokens of height $h$ with $\mathit{fresh}=0$: from phase 0 at place $w$ to phase 1, from phase 1 to phase 2, and from phase 2 at place $w+r$ with leaf pointer $g^{\ell}$ to phase 0 of height $h+1$, with place 0 and leaf pointer 1. It reads 14 bits of $w$ and $r$ and 15 of $\ell$, and obtains $w+r$ as the 14-bit $s$ for which $g^s=g^wg^r$.
- **NODE** consumes a node tuple in which the lowest bits of the four levels have odd parity, and opens its digest under the tag of its kind to two children. They have all levels shifted down by one, and the indices $2i$ and $2i+1$. The right one may be skipped if it is 0. At level $t+1$, its pointer is multiplied by $g^{4\cdot 2^t}$ for proving. For memo the factor is $g^{8\cdot 2^t}$ and for cells $g^{9\cdot 2^t}$ if $t\le 4$, and 1 otherwise. If $t\ge 5$, bit $t-5$ of its row is flipped, for all three kinds. These values are sums over the bits of the levels.
- **LNODE** does the same for a leaf tuple whose level has lowest bit 1, with the factor $g^{2^t}$. **LRUN** consumes one of level 3, opens three levels at once, and emits all eight leaves.
- **STAMP** needs $\mathit{fresh}=0$, and passes both pointers on. **MINT** consumes its digest also as the leaf at the token's leaf pointer, which it multiplies by $g$. It emits its two units at the token's row and pointer $\pi$, and passes on $\pi g^2$, or 0 if *last* is set.
- **HEAD** opens its digest as in §8, with stamp digest 0, down to the roots over memo, descriptors and pairs. It computes whether $c>32$ and whether $m>128$, and $c>32$ requires *fresh* and *last*. It emits its six units, consumes the fee note as the leaf at $\lambda+n$, multiplies the leaf pointer by $g^{n+1}$, and advances $\pi$ by its size in the row, or sets it to 0 if *last* is set. It emits the roots of kinds cells and proving with one free level, the token's height, place and row, and the parity $\sigma+e$. Their pointers are $\pi g^6$ and the token's leaf pointer. It emits the memo's root, unless that is skipped as 0, with a free level and the memo's row and pointer. If $c\le 32$ and $g^m=g^{3+57c}$, it emits a file tuple, with the pointer $\pi g^{6+9(c-1)}$ of $`A=A_{c-1}`$.
- **GROUP** consumes a tuple of kind cells and one of kind proving, of level 0 and equal in all other fields of the label. It opens the second to 1 to 4 pairs of words, by three bits $m_0\ge m_1\ge m_2$ that say how many blocks precede the last. It emits the first digest as a unit, pending or not, and the pairs after it. For action $i$ it consumes the first word as the leaf at pointer $g^i$ times its own. It takes the first word if the parity is 0 and the second otherwise, and emits a word tuple for its print and place.
- **CHUNK** consumes a tuple of kind memo and level 0, and opens it to 1 to 8 words. **RUN32** and **RUN60** consume one of level 2 or 3, and open it to four full chunks, or to seven and one of four words. Each emits its words as consecutive units from its pointer, each pending or not.
- To *settle* a word at a row and pointer is to consume it as a pending unit and emit it as an ordinary one. **FILE** consumes a file tuple, settles $A$ and word 0 of the memo, and tests whether the version in that word is the tagged one. If so, it settles word 8, emits the tag tuple of entry 0 as in R-N, and if $c>1$ emits the entry tuple with $a=1$. **ENTRY** consumes an entry tuple whose 32-bit word has odd parity, settles word $8+57a$ at its row and pointer, and emits the tag tuple of entry $a$. If $a\ne c-1$, it emits the entry tuple with that word shifted up by one.
- **CUT** consumes a token of phase 0 or 2 with pointer 0 and $\mathit{fresh}=0$, and emits it with a free new row, the pointer $g^{16}$, $\mathit{none}=0$ and $\mathit{fresh}=1$. If *none* was set, the new row must be 0. It climbs 15 levels from a leaf by the bits of $\lambda$, where $g^{\lambda}$ is the token's leaf pointer. It consumes the result as a root tuple of the token's height with a nonzero counter, and emits it with the counter times $g$. It emits units 0 to 15 of the new row and, unless *none* was set, the 16 units before the path of the old one. It consumes a boundary tuple with the old row and *none*, and emits, with the new row, the compression of (place, new row) under it.

F emits the first chain value with height 0 and the wallet's first parity, the token at height 0 with pointer 0, leaf pointer 1 and *none* set, and the boundary value 0 with *none* set. It consumes the last chain value, with the wallet's last parity, and a token with pointer 0 and leaf pointer 1, both at height 512, and the wallet's hash of the boundaries, under that token's row and *none*. It also consumes the surplus.

### Circuits X, TW and TN

Run number $k$ takes the $2^a$ rows from row $2^ak$, and has a bit *live*, which is always 1 in TW. It hashes each row up to its path, builds the tree over these rows, and climbs on to the cap by the bits of $k$, with free siblings. If the run holds several nodes of the cap, it chains them into one digest. The paths of its rows are these nodes and siblings. For each slice it exports its share, the sum of the rows' 16-byte words, paths included, weighted by $\mathrm{eq}$ at the coordinates of the link's point that lie inside a run. A run that is not live has product 1 and shares 0.

All three circuits only consume. A bit $u$ marks whether a position is *used*. If $u=1$, the position's factor is its form. If $u=0$, the factor is that form with $\gamma$, $a$ and the part of the label that the position fixes left out, plus 1.

- X has a listed bit $u$ for each unit before the path, and the form of a unit tuple with that row, offset and word.
- TW reads 192 entries of 72 bits in a row, 96 to a bucket. The bit $u$ is the entry's in-use bit.
- TN reads the first 17 of the 32 entries of a row, each with the next item of the filter, whose in-use bit is $u$. It chains the items into a digest. It requires the last 300 bytes of entries in a row to be the first 300 of the next. At the two ends of a run it exports these bytes, as polynomials of degree 18 evaluated at $d_1$, or 0 if the run is not live.

M and Z test that run $k$ has the number $k$, that the live runs come first and number $R/2^a$, that live runs under one node of the cap agree on it, and that each run's last export in TN is the first of the next, or 0 at the end. They chain the nodes of the cap, the digests of lists and those of the filter, and add up the shares with the weights $\mathrm{eq}$ at the remaining coordinates.

### Proofs

Throughout, we have runs that satisfy their constraints and are balanced, the tests of M, Z, F and the wallet pass, the blocks are valid, and neither the runs nor the blocks show a collision or a preimage of 0. We speak only of active gadgets and live runs. Match each consumed tuple with an equal emitted one. A *move* consumes one tuple of a class and emits others of that class that are computed from it. Any other emission is a *source*, and any other consumption a *sink*. The *parent* of a consumed tuple is the move or source that emitted it. Two facts recur.

- **(Descent)** If the moves of a class admit no cycle of parents, every consumed tuple descends from a source.
- **(Path)** Let a class have one source and one sink, and moves that emit one tuple each, with no cycle. Then all the moves form one path from source to sink.

A gadget that opens a true digest under its true tag holds the true words, and their true number, since otherwise we have a collision. It cannot open that digest under another tag, nor can it open 0.

*Proof of Lemma C.* A BLK raises the height of the chain tuple by exactly 1, so by (Path) there is one BLK for each $`h<512`$, and the parities are those that the wallet derived. The wallet's last value comes from the same first value by the true heads and roots. Compare the two chains from the end. They agree in all inputs, or give a collision. So each BLK has the true $`H_{\mathrm{head}}`$ and root, and hence the true counts and tree. By (V3) the bits that it reads are the whole counts, and $s=w+r$ because these exponents are below the order of $g$. If *has* is 0, the root is 0, so the block has no leaves. If it is 1, the root is a value of $H$, so it is not 0 and the block has leaves. They are fewer than $2^{15}$, so the true root is ten such steps above the true node of level 15, which is therefore $\omega$. ∎

*Proof of Lemma B. Step 1: tokens.* Order tokens by height, phase, place and whether the pointer is nonzero. A move of BLK raises the height or the phase, an object raises the place, and CUT changes only the last item, from no to yes. So by (Path) all the moves lie on one path, from height 0 to 512. Within block $h$ the place starts at 0 and rises by 1 at each object. The three moves of its BLK force HEADs at the places below $w$, then STAMPs, then MINTs, up to place $w+r-1$, and no other objects.

*Step 2: objects.* A NODE consumes a tuple with some level nonzero and halves all four, so the sum of the levels falls and (Descent) applies to nodes. The kind is copied. Hence tuples of kind block and height $h$ descend from the one tree tuple of that block's BLK, in which the other three levels are 0. Let $w+r\ge 1$, so that an object consumes such a tuple and the tree was emitted, with some word $\Lambda$ as level. Left children are always emitted, and a tuple of this kind is consumed only by a NODE, if the lowest bit of its level is 1, or by an object, if its level is 0. So $\Lambda=2^{t'}-1$ with $t'\le 14$, the tuples at depth $t'$ have level 0, and their indices spell their paths. Let $t$ be the true depth. The object at place $w+r-1$ needs that index, so $t'\ge t$. Down to depth $t$, each tuple holds the true node or 0. If $t'>t$, a NODE would open the first member of the list under the block's tag, although by (V1) it is a value of $H$ under another. So $t'=t$, and the object at place $p$ has member $p$ as its digest and the block's parity. Each HEAD thus holds the true fields and roots of its bundle.

The leaf pointer starts at 1 in each block, and only HEAD and MINT change it. It ends at $g^{\ell}$, so by (V1) the MINTs are as many as the mints. Hence STAMPs hold the stamps and MINTs the mints, and the pointer always names the true index of the next leaf.

*Step 3: groups and memos.* Tuples of the other three kinds descend from HEADs. For cells and proving, height and place name the HEAD. Take its root of kind proving, whose true depth $t$ is that of a list of $c$ members. As in step 2 its level is $2^{t'}-1$. A GROUP opens under the tag of pairs and a NODE under that of proving, so the leftmost path gives $t'=t$. A true node over a nonempty part of the list is a value of $H$, so it is not skipped. A node over an empty part is 0, and must be skipped, because whatever consumed it would open it. So there are exactly $c$ GROUPs for this bundle, with indices $`j<c`$ and the true pairs. GROUP $j$ also consumes a tuple of kind cells with level 0 and index $j$. That descends from the same HEAD, whose root of this kind has the same level and, by (V2), the same true depth. So its digest is $A_j$, and nothing more is needed of that tree. The steps and flips along the bits of $j$ give it the row and offset of the layout, and the leaf pointer $g^{\lambda+4j}$.

If $m=0$, the memo's root is 0 and must be skipped, and otherwise it cannot be. CHUNK, RUN32 and RUN60 open only true nodes of levels 0, 2 and 3, and NODE only those of level 1 or more. So the leftmost path again forces the true level, the same argument on skipping applies, and each word of the memo is emitted once, at its row and offset. By (Descent) no GROUP, CHUNK or RUN has any other origin. By (V2) and Lemma C, the parity in a GROUP is 0 exactly if $e$ is the block's epoch. So the word tuples emitted are those of R-C.

*Step 4: paths of leaves.* In the class of roots a BLK is a source and a sink, and the CUTs are the moves. A cycle of them would multiply a nonzero counter by a power of $g$ and return to it, which takes $2^{128}-1$ gadgets. So the tuple that a CUT consumes descends from the BLK of its height, and its digest is the true $\omega$. By step 2, $\lambda$ is the index of the next leaf. Only HEAD and MINT consume a fresh token, so one of them follows at the same place, and leaf $\lambda$ exists. The climb ends at $\omega$, so leaf and siblings are true.

*Step 5: entries, by their labels.* The tests in HEAD are exact, as all exponents are small, so it emits a file tuple if and only if $c\le 32$ and $m=3+57c$, and then with the true $c-1$. Each is consumed by one FILE, and there are no other FILEs. In a cycle of ENTRYs a nonzero word of 32 bits would return to itself under shifts, which end in 0. So each ENTRY descends from a FILE. The chain from a FILE that found the version has $a=1,2,\ldots$, and it starts and goes on exactly while $`a<c`$.

*Step 6: units.* Call a unit tuple emitted by HEAD, GROUP, MINT, CHUNK, a RUN or CUT an *origin*. A token's pointer is 0 or $g^o$, where $o$ is 16 plus the sizes of some true objects, and so below $2^{26}+16$ by (V3). By steps 3 and 5, every pointer in an origin or a settling is 0 or a power with exponent below $2^{27}$. By the choice of $\kappa$, pending and ordinary tuples then differ. So the pending origins are the tuples that FILE and ENTRY consume, and each comes back as an ordinary one. What X consumes is therefore the multiset of origins with $\kappa$ removed. By the tests on $R$ and on the runs, the live runs of X take exactly the rows below $R$, as the proof of Lemma T shows first. So X consumes at most one tuple for each row below $R$ and offset before the path, with a nonzero pointer and the word that it hashed there. So every origin has such an address, no two share one, and the row holds the origin's word there. All other units are 0, since the runs are balanced. This is R-Bd (1), apart from the tree over the rows and the zeros of $T$ past row $R$, which Lemma T gives. With step 3 it also gives the addresses in (4), where the numbers of rows follow from $c$ and $m$ alone.

No HEAD or MINT has pointer 0, so each follows a CUT. The first CUT meets *none*, and opens row 0. A CUT is the origin of unit 0 of its new row, so no row is opened twice. The bundles and mints from one CUT to the next lie in its row without gaps from offset 16, as STAMPs and the moves of BLK pass the pointer on. The next CUT, or F, needs pointer 0, which only *last* produces and only a CUT undoes. So *last* is set on the final one of them and on no other. A bundle with $c>32$ is both first and final. With step 4, the rows on both sides of a boundary hold the true path.

The boundary tuples emitted have distinct labels, as the rows are distinct and only F's has *none*. A CUT consumes the label of the token's row, which is that of the CUT before it on the path, or F's. So the values chain in the order of the path, and F consumes the last. The wallet's list has the same hash. Compare the two from the end: they are equal, unless there is a collision or one chain passes through 0. So the wallet's test that rows and places rise is a test of the CUTs. This completes (2) and (4).

*Step 7: entries, by their contents.* A settled word is that of the one origin at its address. By step 3 these addresses are those of $`A_{c-1}`$, word 0 and word $8+57a$ of the bundle's memo. So the test of the version is on the true word, and with step 5 the tag tuples emitted are those of R-C and R-N, each once. ∎

*Proof of Lemma N.* An LNODE halves a nonzero level, and an LRUN takes level 3 to 0, so leaf tuples descend from BLKs, one root for each height with leaves. Its level is the constant 15, and its digest is true by Lemma C. So a tuple of level 0 with pointer $g^i$ holds leaf $i$ under the root, or 0 if there is none, and only zeros are skipped. By steps 1 to 3 above, the objects of the block consume one tuple of level 0 for each index below $\ell$, with their own leaves as digests, and nothing else consumes at level 0. ∎

*Proof of Lemma T.* The wallet tests that $R$ is a multiple of $2^a$ within the shape, and is the whole table for Words. So by the tests of M, Z and F the first $R/2^a$ runs are live, as both counts are at most $2^{10}$. The digest over their nodes of the cap is the wallet's, so these nodes are the wallet's cap. Let $T^h$ hold the rows of the live runs with their paths, and zeros elsewhere. Each of these rows climbs by its path and its index to the cap, and so passes $\mathsf{Chk}$. The sum of the shares of a slice is the extension of that slice of $T^h$ at $r$.

Every word of $T^h$ enters a hash on the way to the cap. So two sets of runs with the same cap and $R$ have the same $T^h$, or give a collision. The link absorbs the cap and $R$, and its first commitment fixes $T$, before the query that draws $r$, outside the event that the collision term covers. If $T\ne T^h$ on the slice, their difference is a nonzero multilinear polynomial in at most 25 variables, and two bits are ground at $r$. Rerun the prover from that query, as in the proof of Lemma M, with $\delta=25\cdot 2^{-130}$.

For Words, every row is live. The word tuples consumed are the used entries, under the buckets of their positions, and the surplus. By balance they are the emitted ones, and unused entries are 0 in all 72 bits. For Tags, the digest over the items is the wallet's, so TN read the wallet's filter, in order and padded with zeros. The wallet tests that the filter has at most $17R$ items, so all of them lie in live runs. The used positions are thus the first ones, their pairs of item and entry are the emitted ones, and the first 17 entries of a row are 0 at later ranks. The other 15 are copies from the next row, or 0 in the last, as the runs are balanced. ∎

## Appendix D. The proof of the epoch tree

This is [Protocol K](../../code/delivery/keyless-window-tie/epoch/verifier.h), with the proof of Theorem K. Letters are local, the field is $`\mathbb{F}=\mathbb{F}_{2^{128}}`$, and a tilde marks a multilinear extension.

**Numbering.** The record gives the shape: $2^m$ leaves at most, rows of $2^c$ leaves, and the level $h_c$ of the cap. We have $(m,c,h_c)=(21,4,7)$ at 3 payments per second and $(22,5,7)$ at 10. Node $a$ of level $l$ gets the number $2^{m-2l}+a$, so the children of $n$ are $4n,\dots,4n+3$, and the leaves are the numbers from $2^m$ on. We continue the tree above the epoch record's level by the same rule, up to the numbers 1 to 3. With $s'=\lfloor\text{size}/3\rfloor$, a number below $2^{m+1}$ is *live* if it is $2^{m-2l}+a$ with $a4^l\le s'$, and *dead* otherwise, as are 0 and the numbers that name no node. The true value of a dead number is 0. Its true input is the *padding*: all ones for a leaf, and all zeros above.

**The table.** The prover commits to $f(8n+k)\in\mathbb{F}$, the $k$-th 16-byte word of the input $\mathrm{In}(n)$ of node $n$. The words for $`2^{m-1}\le n<2^m`$ are not committed, and count as 0. The value of $n$ is read from its parent's input, as the words $f(2n)$ and $f(2n+1)$, whose 256 bits we write $\mathrm{Val}(n,p)$. The wallet hashes the cap up to the values $\mathrm{top}(n)$ of $`n<4`$, and we put $\mathrm{top}(n)=0$ for $n\ge 4$. Let $\mathrm{Out}(n,p)$ be the bits of the hash of $\mathrm{In}(n)$, under the tag of a leaf if $n\ge 2^m$ and of an inner node otherwise, and let $\kappa(n,p)$ be those of the hash of the padding if $n$ is dead, and 0 if it is live. K proves that $\mathrm{In}(0)=0$ and that, for all $n$ and $p$,

```math
\mathrm{Out}(n,p)=\mathrm{Val}(n,p)+\mathrm{top}(n,p)+\kappa(n,p).\tag{K}
```

A row of Files is a selection of words of $f$: its words of the set come from its leaves' inputs, and its siblings of level $l$ from the input of its ancestor of level $l+1$. So the share of slice $j$ at its point is $\sum_J\omega_j(J)f(J)$, with weights that vanish on the rows past the last. The prefix $\pi_i$ of row $i$ is the top 32 bits of $f(8n_i+1)$, where $n_i$ is the row's first leaf. Past the last row it is $2^{32}-1$.

**Protocol K.** Each message is absorbed before the next challenge.

0. Absorb a digest, from a random oracle that no circuit computes, of the release's record, the epoch record and the prefixes, then $s'$, the values $\mathrm{top}(n)$ and the links' points. Commit to $f$, and send the shares. Grind 10 bits for a challenge $\theta$.
1. For $`u<128`$, send $`x_u=\sum_i\theta^i\,\mathrm{bit}_u f(8n_i+1)`$. The wallet tests the top 32 of them against $\sum_i\theta^i\pi_i$, reading a prefix as a field element. The challenge is $(r,\sigma,\sigma')\in\mathbb{F}^{m+1}\times\mathbb{F}^7\times\mathbb{F}$.
2. For $`u<128`$, send $`y_u=\sum_{n,b}\mathrm{eq}(r,n)\,\mathrm{eq}(\sigma',b)\,\mathrm{bit}_u f(2n+b)`$. Weight (K) by $`\mathrm{eq}(r,n)\,\mathrm{eq}((\sigma,\sigma'),p)`$ and sum. The verifier computes the right side $v$ from the $y_u$, the values $\mathrm{top}(n)$ and the bits of $s'$. Let $A_l(n,q)$, for $`q<1600`$, be the state of node $n$ after $l$ rounds of Keccak. The claim is $`v=\sum_q w(q)\tilde{A}_{12}(r,q)`$, where $w$ is $\mathrm{eq}((\sigma,\sigma'),\cdot)$ on the first 256 bits and 0 elsewhere.
3. For $l=11,\dots,0$: a round is $`A_{l+1}=\chi(LA_l)+\mathrm{RC}_l`$, with $L$ linear and $\chi$ quadratic. Remove the constant from $v$. The claim is now $`v=\sum_n\mathrm{eq}(r,n)\,\Phi(n)`$ for $`\Phi(n)=\sum_qw(q)\,\chi(L\tilde{A}_l(n,\cdot))(q)`$, of degree 2 in each bit of $n$. Run $m+1$ eq rounds, which end at a point $\rho$. Send $a_q=\tilde{A}_l(\rho,q)$ for all $q$, and test $v=\sum_qw(q)\chi(La)(q)$. If $l>0$, draw $\zeta\in\mathbb{F}^{11}$, and continue with $r=\rho$, $w=\mathrm{eq}(\zeta,\cdot)$ and $v=\sum_qw(q)a_q$. For $l=0$ only the 1,024 values $`a_{k,u}`$ on the input are sent. The others are public: constants, and one bit of the tag, whose extension is $1+\rho_m$.
4. For a challenge $(\tau,\tau',\tau'')\in\mathbb{F}^3\times\mathbb{F}\times\mathbb{F}$, put $`z_u=\sum_k\mathrm{eq}(\tau,k)a_{k,u}+\tau'y_u+\tau''x_u`$. Its true value is $`\sum_J\omega(J)\,\mathrm{bit}_uf(J)`$, for one public weight $\omega$. With the basis $\beta_u$ in which words are read, put $t_i=\sum_u\beta_u^{2^i}z_u$ for $`i<128`$. The true value of $t_i^{2^{-i}}$ is $\sum_J\omega(J)^{2^{-i}}f(J)$.
5. Draw $\varsigma\in\mathbb{F}^7$, one $\mu_j$ for each slice, and $\nu\in\mathbb{F}^8$. Merge the 128 claims of step 4 by $\mathrm{eq}(\varsigma,i)$, the shares by $\mu_j$, and the claims $f(k)=0$, for $`k<8`$, by $\nu_k$. Open the merged claim by Lemma 6 of the lookup page.

In an eq round on a variable with coordinate $r_b$, the prover sends the two upper coefficients of a quadratic $h$. The verifier takes the third from $v=(1+r_b)h(0)+r_bh(1)$, and continues with $v=h(\rho_b)$. This round is from Section 3.2 of [Gruen](https://eprint.iacr.org/2024/108). Step 4, like step 4 of Protocol S, is the ring switch by powers of Frobenius, as in step 7 of S2 in [the supplement on the flat ledger](../systems/flat-ledger-theorems-details.md). The weights in steps 2 and 5 have short forms: each is a sum of a few products over the bits of the index, or such a product summed over the indices up to a bound given by the bits of $s'$.

The opening has one tree at level 0, with 24 rows at rate 1/2 and 240 columns opened. The later levels, and the ground bits, are those of the link.

*Proof of Theorem K.* As in Lemma (one step), we bound the error of each round on the transcript read from the log, and the second term is the same. By Lemma 6, either the commitment decodes to a table $f$, fixed before $\theta$, or the opening fails. Define $\mathrm{In}$, $\mathrm{Val}$, $A_l$ and $\mathrm{Out}$ from $f$. Call a sent value false if it differs from the value that $f$ gives it.

First suppose that (K) fails somewhere, or $\mathrm{In}(0)\ne 0$, or a share is false, or the wallet's prefixes differ from those of $f$. We show that the merged claim of step 5 is then false of $f$, outside errors that we count in units of $2^{-128}$.

If the prefixes differ, the two sums in step 1 are different polynomials in $\theta$, of degree below $2^{17}$. They are fixed before $\theta$, since the digest is absorbed. So some $x_u$ is false, with error $2^{17}\cdot2^{-10}=2^7$.

If (K) fails, the weighted sum of its two sides is a nonzero polynomial of degree at most $m+9\le 31$ in $(r,\sigma,\sigma')$. Outside that error, either some $y_u$ is false, or the claim of step 2 is. Follow the false claim through step 3. In an eq round, the true $h$ satisfies the verifier's relation with the true $v$. So a false $v$ makes the verifier's $h$ differ from the true one, and they agree at $\rho_b$ with error 2. After the last round, the true value is $\Phi(\rho)=\sum_qw(q)\chi(L\tilde{A}_l(\rho,\cdot))(q)$. The test then makes some $a_q$ false. For $l>0$ the new claim is false, with error 11 for $\zeta$. For $l=0$ the public values are true, so some $`a_{k,u}`$ is false.

Now let some $`a_{k,u}`$, $y_u$ or $x_u$ be false. For that $u$, the error of $z_u$ is a nonzero polynomial of degree at most 3 in the challenge of step 4, because $\mathrm{eq}(\tau,k)$, $\tau'$ and $\tau''$ are linearly independent. The Moore matrix $(\beta_u^{2^i})$ of a basis is invertible, so some $t_i$ is false. Squaring fixes bits, so true $z_u$ give $t_i=\sum_J\omega(J)f(J)^{2^i}$, and the claims on $t_i^{2^{-i}}$ follow by inverting the automorphism. In every case, then, one of the claims merged in step 5 is false. Its weights are linearly independent polynomials of degree at most 7, so the merged claim is false with error 7. Lemma 6 catches it, with rounds ground to $2^{-121}$. Every round above has error at most $2^7\cdot 2^{-128}$.

So (K) holds, $\mathrm{In}(0)=0$, and the shares and prefixes are those of $f$. It remains to show that $f$ is true, by induction on $n$. For $`n<4`$ we have $\mathrm{Val}(n)=0$, so $\mathrm{Val}(n)+\mathrm{top}(n)$ is the true value. For $n\ge4$ the value $\mathrm{Val}(n)$ is part of $\mathrm{In}(\lfloor n/4\rfloor)$, which is true by induction, and the true input of an inner number other than 0 consists of its children's true values. If $n$ is live, (K) says that $\mathrm{In}(n)$ hashes to the true value, as does the true input under the same tag. If $n$ is dead, its value is 0, and (K) says that $\mathrm{In}(n)$ hashes to the hash of the padding. Either way $\mathrm{In}(n)$ is true, or we have a collision. ∎

**The size and the top.** The wallet gets both outside any proof. Row $i$ holds the words at positions $3\cdot 2^ci$ to $3\cdot 2^c(i+1)$, both ends included. With $R$ the number of prefixes, the wallet takes as size $3\cdot 2^c(R-1)-1$ plus the number of words in the last row that are not all ones, and requires $R=\lfloor s'/2^c\rfloor+1$ and $s'\ge 4^{h_c}$, so that the cap is not above the record's level. A smaller tree needs a smaller shape, or is sent whole. It also refuses a shape if one with shorter rows holds the tree. The wallet hashes the cap up to the record and to the top, and tests the last row against the cap. The test of a row gives each dead node that it computes the value 0, and refuses a dead sibling that is not 0. It refuses the row unless its words past position $3s'+3$ are all ones and its bytes after the siblings are 0, since no hash binds these. Suppose that no word of the epoch is all ones, and that no collision or preimage of 0 is found. The last row's test descends from the record to hashes under the tag of a leaf, so the levels are the true ones, and the cap is true. The test hashes the row's first leaf and each node above it, so none of them has the true value 0. Hence that leaf is live, and the row is the true row $R-1$. If a later row existed, this one would have no word of all ones, and the count would give $\lfloor s'/2^c\rfloor=R$. So it is the last row, and the count is the size.

## Appendix E. The layout of the link

This is the link bit by bit, as [the program](../../code/delivery/keyless-window-tie/link/verifier.h) checks it. We keep the notation of Section 4 of the lookup page. A table in $m$ variables is indexed by $m$ bits, which we list from the lowest up, and coordinate $b$ of a point goes with bit $b$. A slice has $2^a$ rows in its cube and at most $2^{\pi}$ panels, with $3\le\pi\le 5$ and $11\le a\le 12+\pi$. The exact code has $l=n$ and $a\le 15$. The automorphism $`\tau_{2j+\iota}`$ is stored at the index $m=(j,\iota)$, with 10 and 1 bits.

### What is committed

A byte $y$ of a limb stands for $y-128$. Three limbs with weights $1,2^2,2^9$ hold a ring digit, and three with weights $1,2^4,2^{11}$ a remainder, so $B_d=128\cdot 517\le 1.012\cdot 2^{16}$ and $B_r=128\cdot 2065\le 1.012\cdot 2^{18}$. The packing's dropped part has two limbs, with weights 1 and 32, which gives $B_0=4{,}224$. The remainder in (d) is one limb of weight $2^{14}$, so $B_c=2^{21}+B_r\le 1.127\cdot 2^{21}$. A hint's 31 bits $z$ stand for the integer $2^{22}z+2^{21}-2^{52}-2^{35}-2^{18}$, as the wallet reads them, and then (d) holds over $\mathbb{Z}$ with no quotient. Queries and quotients have 7 or 14 limbs with weights $256^l$.

| Block | Index of a byte | Contents | Commitment |
| --- | --- | --- | --- |
| Dg | $(m,i,\nu,\kappa)$: $11,11,\pi,3$ bits, $`\kappa<7`$ | Coefficient $i$ of $`d_{\nu,\chi_{\kappa},m}`$ for $`\kappa<5`$, and of the two limbs of $`d_{\nu,1,m}`$ for $\kappa=5,6$ | first |
| Sm | $(l,i,\nu)$: $6,11,\pi$ | Limbs 0 to 17: $`d_{\nu}^A`$, $`d_{\nu}^B`$, $`d_{\nu+1}^S`$. 18 to 26: $`r_{\nu+1}^S`$, $`r_{\nu}^A`$, $`r_{\nu}^B`$. 27: the remainder in (d). 32 to 38 and 40 to 53: the quotients in (c) | first |
| T | (byte of the row, row) | The slice's part of each row, filled out to a power of two | first |
| Qu | $(l,t,i,\nu,s)$: $5,2,11,\pi,2$ | Limbs 0 to 6: $w_t[e]$. 8 to 14 and 16 to 29: the quotients by $q$ and $X^n+1$. Here $s=0$ is equation (b) of panel $\nu$, $s=1$ is (a) for key $`\nu<8`$ in the order $\chi_0,\ldots,\chi_4,1,\lambda_0,\lambda_1$, and $s=2,3$ is (a) for the block of rows $\nu+2^{\pi}(s-2)$ | second |

Sixteen consecutive bytes make a symbol of $\mathbb{F}$, in the polynomial basis. Each block starts at a multiple of its size, rounded up to a power of two. A row of level 0 has $k=2^{\pi+16}$ symbols. Dg fills 28 rows, and Qu is the one row of the second commitment. What the table does not name enters none of the equations (a) to (d). The honest prover fills it with limbs of value 0 in Qu, and with zero bytes elsewhere.

The export is $\sum_J\mathrm{eq}(r,J)f(J)$ over the symbols of T.

### What is public

The following depend only on the challenges, $\mathsf{par}$, the salt and the hints. The wallet computes them, and the link's verifier takes them as inputs that it passes on. Put $\varphi=\sum_t\eta_t\varphi_t$. As integers, the masks are taken centered modulo $q$, and the entries of $\varphi_t$ lie in $[0,2^{40})$.

- $A_e=\psi^{a_e(\zeta)\varphi(\zeta)-\mathrm{gd}_e(\varphi)(\zeta)}$ for every key and block of rows, $H_g=\psi^{c(\zeta)}$ for the hint $c$ of each group $g$, whose entries are read as above and must be below $2^{31}$, and $c_1=\psi^{128\sum_i\zeta^i}$.
- One value of the *public table* $\mathrm{Pb}$, in $11+7+3$ variables. Its eight parts hold the bits of $\Theta_i$, $`\Theta_{-i}`$, $Z(i)$ and $Z(-i)$, indexed by $(i,j)$ for bit $j$; the powers $`x_{j'}^{2^j}`$; the powers $y_i^{2^u}$ of $y_i=\psi^{\zeta^i}$; the weights $E$ of tree Y below; and the bits of the exponents $C$ below. The wallet finds $\Theta$ from the recurrence of the $\xi$-test, in $O(n)$ steps, and refuses $\xi=\pm 1$.
- For the sparse code, two forms in $\mathrm{Cd}$.

The prover sends in the clear the $6n$ values $`J_{e,m}`$ for $e=\chi_0,\ldots,\chi_4,1$, and the four values $`o_{g,\iota}`$ of $w[\lambda_g]$ and $\overline{w[\lambda_g]}$ at $\zeta$. Only the low 127 bits of a word are read. Doubling modulo $P$ rotates these bits and negation complements them, so $J'(\kappa,m)$, which is $`J_{\chi_{\kappa},m}`$, $`J_{1,m}`$, $`32J_{1,m}`$ or 0 for $`\kappa<5`$, $\kappa=5$, $6$ or $7$, is a rearrangement of the bits of $J$.

### The trees

All limbs are read through one cube $(m,\nu,\kappa)$. For $`\kappa<7`$ the limb is that of Dg. For $\kappa=7$ write $m=(l,h)$ with 7 and 4 bits. The limb is number $l\bmod 64$ of Sm if $`h<4`$, number $l$ of Qu at $s=h-4$ if $`4\le h<8`$, and has zero bytes if $h\ge 8$. So each limb of Sm can be used in each of four *parts* $`h<4`$, where $C(h,l)=0$ for $l\ge 64$. The exponent $C(h,l)$ is the coefficient, at $\zeta$ and with its weight, of limb $l$ in an equation: the terms of (b) for $h=0$ and $h=4$, summed over $t$ with the $\eta_t$; those of (c) without $`\langle d_{\nu}^S,\mu\rangle`$ for $h=1$; $`\langle d_{\nu+1}^S,\mu\rangle`$ for $h=2$; (d) for $h=3$; and (a) for $h=5,6,7$. Twelve entries of $C(0,\cdot)$ are rotations of the $`o_{g,\iota}`$. The others are public.

Each tree below is a product of leaves $1+\beta(\omega+1)$ over the variables listed, taken in that order from the root down. In a tree over bytes, bit $u$ has the index $(u_2,u_1,u_0)$, with $u=u_0+2u_1+4u_2$. In a *power tree*, $\omega=B^{2^j}$ for a base $B$ and $`j<128`$, and $\beta$ is bit $j$ of the exponent, 0 for $j=127$.

| Tree | Index | Product over | Bit $\beta$ | Weight $\omega$ | Value |
| --- | --- | --- | --- | --- | --- |
| L | $(m,\nu,\kappa)$ | $i,u$ | Of the limb | $y_i^{2^u}$ | $c_1\mathrm{Lm}$, where $\mathrm{Lm}=\psi^{\text{limb}(\zeta)}$ |
| Y | $(i,\nu,s,\pm)$ | $`l<8`$, $t$, $u$ | Of Qu, flipped if $u=7$ | $E=\psi^{\pm\eta_t2^{8l+u}}$, inverted if $u=7$, and 1 if $t=3$ or $l=7$ | $Y^{\pm 1}$ |
| G | $(i,\nu)$ | the row, or its rank in the slot; $u$ | Coded bit, flipped if $u=7$ | As in Lemma 4(b), from $Y'$ | $`\psi^{\langle D_{\nu i},w\rangle}`$ |
| $P_1$ | $\nu$ | $i,j$ | Of $Z(i)$ | Base G | |
| $P_2$ | $\nu$ | $m,\kappa,j$ | Of $J'(\kappa,m)$ | Base Lm | |
| $P_3$ | $(\nu,h)$, $`h<8`$ | $l,j$ | Of $C(h,l)$ | Base Lm at $\kappa=7$ | |
| $P_4$ | $(\iota,e)$, $`e<8`$ | $j',j$ | Of $`J_{e,(j',\iota)}`$, 0 for $e\ge 6$ | Base $`x_{j'}`$ | |
| $P_5$ | $(\iota,e)$ | $i,j$ | Of $`\Theta_{\pm i}`$ for $`e<6`$, of $Z(\pm i)$ for $e\ge 6$ | Base $`Y_{e,i}`$ | |

In the exact code the rows enter G with their bits reversed, so that neighbors are multiplied first.

### The steps

Every message is absorbed before the next challenge. Rounds are over $\mathbb{F}'$ up to step 8, and their degrees are in parentheses.

1. Absorb the statement's digest and $R$, then send the first root. Draw $r$ and a 32-byte seed, grinding 2 bits. ChaCha20 expands the seed to the $\varphi_t$, and we model this expansion as a random oracle, as we do the box's masks.
2. Send the second root, then draw $\zeta,\eta_1,\eta_2$ with 7 bits of grinding.
3. Send $J$ and the $`o_{g,\iota}`$. With 5 bits ground, draw $\xi$.
4. Send all values of $P_1$ and $P_2$, those of $P_3$ for $h\le 4$, and those of $P_4$ for $`e<6`$. The verifier sets $P_3(\nu,h)$ for $h>4$ to $A_e$, or to 1 where there is no $e$. It sets $P_4=1$ and $`P_5=\psi^{o_{g,\iota}}`$ for $e=6+g$, and $P_5=P_4$ for $`e<6`$, which is test (i).
5. Test $P_1(\nu)P_2(\nu)P_3(\nu,0)P_3(\nu,4)=1$ for every panel, $P_3(\nu-1,2)P_3(\nu,1)=1$ for every panel but the first of a group, and $P_3(\nu,3)=H_g$ for the last. Equation (c) has no instance at a group's first panel, where (b) alone ties $`c_{\nu}`$ to the table. With the values set in step 4, this is test (ii).
6. Take the trees in the order $P_2,P_3,\mathrm{L},P_1,\mathrm{G},P_4,P_5,\mathrm{Y}$. A power tree starts from the extension of its values at a fresh point (at most 8), by Lemma 3(a). Each of L, G and Y starts from the claims that its readers left, merged as in Lemma 3(e) (at most 8, then 2). Go down by Lemma 3(b) (2 and 1). At the leaves use Lemma 3(c) (2), with rounds only on the variables that $\beta$ and $\omega$ share; the others keep their coordinates, since the sum over them factors. A claim on the weights of a power tree with base Lm, G or $Y$ is opened to 127 values, as in Lemma 3(d). From the claim on the bits of $C$, the verifier subtracts the twelve entries that it holds.
7. After G, with claims on the coded bits and on the weights at one position: run sum rounds on $z'$ for the coded bits (2), merge the two claims (1), and run sum rounds on the row $i$ for both together (2). The public factors are those of Lemma 4(c), which the verifier evaluates from the bits of $R$, or the two forms of Lemma 4(d). What is left is a claim on $\tilde{T}'$, and one on the weights by row, which is opened to seven values of $\tilde{Y}$ and one of its inverse, as in Lemma 4(b). After Y, merge the six claims on public tables (3), each written as a point of Pb, and run sum rounds (2). The claim on the bits in $P_5$ has the coordinate $e_1e_2$ where Pb selects $Z$ or $\Theta$.
8. Five claims on bits remain: from L, on T, from Y, and two on $J$. The first is a sum of three claims, on Dg, Sm and Qu, with factors for $\kappa=7$ and the top bits of $h$, and with weight 0 on the unused part $\kappa=7$ of Dg's block. Merge the five (1) and change fields by Lemma 5(a), with 6 bits ground, and call this round's challenge $\vartheta$. The quotient is sent as at most 33 whole words, so this round has degree at most $33\cdot 128+126=4{,}350$. Open each to 128 values, send the export, and merge as in Lemma 5(b) (10), separately for the committed symbols and for $J$. On $J$, run 14 sum rounds (2) and evaluate $J$ and $J'$ directly. Open the commitments by Lemma 6, on levels of rates $1/2,1/4,1/8,1/16$ with $240,148,120,112$ columns, which fold $\mu=5$ or 6 and then 4 variables at a time, or 3 at the end, down to at most $2^{10}$ coefficients that are sent. The rounds are ground as stated after that lemma. The last level's equations are merged like the others, and sum rounds on the remaining variables (2) end the proof.
9. The wallet receives the seed, $\zeta,\eta_1,\eta_2,\xi$ and the point of Pb, which are 27 words, and for the sparse code the $2a+18$ coordinates of the two forms. It recomputes the public values.

A level's $t$ columns are drawn in groups of $2^g$, one group per bit $g$ of $t$. Each group takes one column from each of $2^g$ equal strata. The bound of Lemma 6 holds for each group separately.

**Lemma (layout).** Let the public values be true, and fix the decoded commitments $\mathsf{W}$ and the values sent in step 3. Suppose that one of the tests (i) and (ii) fails for the true values of the trees. Then in steps 4 to 8 either the verifier rejects or the claim on $\sum_J\alpha(J)f(J)$ is false, unless a challenge is a root of a nonzero polynomial that is fixed before it, of degree at most 8 over $\mathbb{F}'$, at most 4,350 for $\vartheta$, and at most 10 for the other rounds over $\mathbb{F}$ before the opening. The same holds if the export is false.

*Proof.* First, the trees have the values in the table. A limb with bytes $b_i$ has the value $\sum_i(b_i-128)\zeta^i$ at $\zeta$, and the leaves of L multiply to $\prod_iy_i^{b_i}=c_1\mathrm{Lm}$. Lemma 4(b) gives Y and G, and a power tree is $\prod B^{\text{exponent}}$, because $B^{2^{127}}=B$ has the bit 0. So the products in step 5 are $\psi$ to the two sides of (b), (c) and (d), and $P_3(\nu,h)=A_e$ is (a). Test (i) is $P_4=P_5$ for $`e<6`$, and $P_5=\psi^{o}$ for $e\ge 6$.

The verifier's tests in step 5 hold for the values that it holds. So if a test fails for the true values, one of the values held differs from the true one, and the first claim on that power tree is false. Follow it. Each move is one of Lemmas 3 to 5 or a merge, and passes a false claim on to one of the claims that it leaves. It remains to see that every claim left is taken up. $P_2$ leaves claims on Lm and $J'$; $P_3$ on Lm and $C$; L on limbs and Pb; $P_1$ on G and Pb; G on T, on $Y^{\pm 1}$ and on the code; $P_4$ on $J$ and Pb; $P_5$ on $Y$ and Pb; Y on Qu and Pb. In the order of step 6, every tree comes after its readers. The claims on Pb and on the code end in values that are true, so a false one is rejected, and so is a false claim on $J$, which the verifier holds. The others are the claims of step 8. There the extension of the cube of limbs is the sum of the three terms, since the regions $`\kappa<7`$, $`h<4`$ and $`4\le h<8`$ are disjoint, a repeated limb loses the coordinates that it does not read, and the rest is 0. No term has more than 33 coordinates outside $\mathbb{F}_2$. The export is a claim linear in $f$, with an index of its own. ∎

The limbs bound every coefficient of (a) to (d) by $2^{113}$, for any $`q<2^{56}`$. A value in $j$ limbs of weights $256^l$ is below $128\cdot 256^j/255$. So the quotient by $X^n+1$, which meets a coefficient once, adds less than $2^{111.01}$, and $q$ times a quotient less than $2^{56+55.01}$. A product with $\varphi_t$ or its conjugate adds at most $n2^{56+40}=2^{107}$, since the other factor is a mask, or is below $`B_d(2^{36}+2^{19})+2B_r<2^{53}`$. There are at most two. Of the other terms, at most five, the largest is the packing's, below $`n^2(5\cdot 128+4{,}224)2^{55.01}<2^{90}`$.

The transcript, the leaves and the nodes of the trees are calls with a 32-byte key and a 64-byte block, tagged with their kind, rank, tree and position, as in the recursive step. So a query has three fields, as in Lemma (one step). The link and K pad what they absorb first with a zero word where needed, so that the statement's digest and each root fill a field.
