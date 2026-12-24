# Simulation extraction for the cell's proof, and who can prove a payment again

In the [cell design](../systems/cell-design.md), a transaction is built from identical *cells*, each with its own proof. A cell has two *actions*, and an action spends one note and makes one. The proofs refer to an *anchor*, the root of the note tree at some height, and expire 64 blocks after it. The signatures stay hidden inside the proofs and last until a later deadline. So a wallet can prove a stalled payment again at a newer anchor, making a new *version* of it without another approval. Can a stranger, who has seen one version but shares no secret with its owner, do the same, and keep alive a payment that the owner wants to drop?

A proof does not show which deadline it was made with, even to someone who knows what the owner chose. One made at height 1,000 with deadline 1,112 looks like one with deadline 1,064. Had the owner signed only the shorter deadline, a version at any later anchor would be theft. The stranger's view is indistinguishable in the two cases, so extending the payment is about as hard as stealing (Theorem V1). This needs each account that spends in the approved cells to have its threshold of keys made by signing devices.

To rule out lower anchors and those on a fork as well, we use *simulation extraction*: a reduction makes the honest proofs without their witnesses, and still extracts a witness from any proof of a new statement. We prove this for the cell's proof (Theorem T1′). A stranger's version at a new anchor then yields a forged signature (Theorem V2). This second argument stops once proofs are *merged*, that is, verified inside another proof.

The results are for the design's *keyed-data mode*, which feeds data into BLAKE3's key input. Theorem V1 also holds in the standard mode (Appendix C of [the page on that mode](../systems/cell-standard-blake3-mode.md)). The results cover classical and quantum attackers, and the query counts [model these hash calls as random oracles](../systems/hash-modes.md).

## 1. The constants of the cell's proof

In this mode the cell uses [variant F](pinned-folding-level.md) of our [hiding proof for BLAKE3 circuits](../zero-knowledge/hiding-binary-iop.md), a version that shortens the proof by combining its last level's rows with random polynomials. The prover extends its witness by a *zone* of random 64-bit words and encodes it as $R=26$ Reed–Solomon rows and a masking row. It commits to the $n_0=40\cdot2^{13}$ columns in a Merkle tree, and opens $t_0=40$ of them.

A chain of hash calls takes column $u[x]$ to a digest $d_x$. One more call, the *seal*, gives the leaf $`d'_x=H(d_x+M(s_x),s_x)`$. Here $s_x$ is a 512-bit salt, and the affine map $M$ is given by a random *sealing key*, sent with the root.

Each hash call carries a *tweak* that names its position. There are $`N_{\mathrm{pos}}=2^{21.3}`$ tweaks, grouped into *classes* such as the nodes at one height. The other constants depend on the depth of the note tree. The counts and the round error are [those of the prototype](../../code/shared/cell-prototype/counts-keyed.out) in this mode. The classes are the 217 or 222 calls of its transcript, and 82 for its trees.

| | Least depth, 30 | Greatest depth, 36 |
|---|--:|--:|
| Hash calls in the circuit, with two preimage-proof signature checks | 634 | 646 |
| Calls to verify a proof, $k_V$ | 1,023 | 1,029 |
| Calls to derive the prover's seed, $c_9$ | 4,008 | 4,080 |
| Classes of tweaks | 299 | 304 |
| Grinding bits $g$, by round | 14, 17 | 16, 18 |
| Largest knowledge error of a round, $\varepsilon$ | $2^{-132.57}$ | $2^{-133.03}$ |

Sealing hides with any hash function, by step D2 of variant F. Write $p=2^{-256}$ and $\kappa=n_0p=2^{-237.7}$. With true randomness, $N$ runs of the prover are witness indistinguishable up to advantage $d_W=\sqrt{2N\kappa}$. That is $2^{-118.3}$ for one run, and $2^{-98.3}$ for $N=2^{40}$, the count that we use throughout. The design's [privacy theorem](../zero-knowledge/cell-privacy-theorem.md) pays it twice, for $2^{-97.3}$.

Expanding the randomness from a seed adds $`2e_{\mathrm{coin}}`$ to that theorem. Its Lemma (seeded coins) bounds this term, treating the hash calls of the expansion, whose outputs have 32 bytes in this mode, as oracle queries. Allow the attacker $2^{64}$ queries while the wallets run. If they are quantum, the term of the bound on $`2e_{\mathrm{coin}}`$ that counts these alone is $2^{-62.5}$. The term for guessing a seed counts all queries, these and later ones, and brings that bound to 1 at $2^{215}$ classical or $2^{106}$ quantum queries.

A run aborts with probability about $2^{-64}$, and the prover then tries again. Our figures take a fresh seed for every run, as our prototype does. The prover in [the specification](../systems/cell-specification.md) instead keeps its seed and hashes in the number of the attempt. The lemma covers that prover only until the first abort. This adds $N\cdot2^{-64}=2^{-24}$ to $`e_{\mathrm{coin}}`$, and so $2^{-23}$ to the privacy theorem's bound.

## 2. Simulation extraction with sealed leaves

Theorem T1 of [extraction beside honest proofs](../quantum-proofs/closing-atomic-runs.md) treats the proof without seals. Its part (a) says that honest proofs can be simulated, and part (b) that proofs of new statements still yield witnesses. The simulator chooses the hash values in each honest proof. This goes unnoticed as long as the attacker cannot guess their inputs beforehand, or the inputs under an unopened leaf afterward.

There the salt enters the first call of each chain. Here it comes last, so the column must be hard to guess by itself. The zone sees to that: it hides any 64 columns, and only 40 are opened.

**Theorem T1′ (sealed leaves).** Take variant F with more than one code level ($J>0$), $R\ge16$ and $t_0\le63$, and without the fixed-key hashing of Section 4.7 of the hiding proof. Read prefixes as in that variant's Lemma (new hashing), which covers D1 (64-byte challenge blocks) and D4 (top nodes hashed in the root chain). Let each geometry (choice of size parameters) have its own tweaks, and give the attacker every $`d'_x`$ where Theorem T1 gives it every $d_x$. Then, under that theorem's conditions, its parts (a) and (b), its classical form and its corollaries (i) to (v) hold, with these changes:

- $k_h=320$, the fewest hidden bits in an input under an unopened leaf;
- the halting rule (h4) is dropped, and $`p_{\mathrm{ab}}`$ counts only aborts up to $\lambda_3$, the challenge that weights the masking row;
- $\eta=NT(2^{g+1}+3+t_0)p$ for $T$ queries, with $n_0$ in place of $t_0$ in (iv).

The number $N$ counts runs of the prover, retries included, and verifying $m$ proofs takes $v=mk_V$ queries. The theorem covers several registries of circuits only if their tweaks are disjoint too. The prototype's tweaks have a 4-bit field for the registry's number, which is a constant of the build. One build therefore separates tweaks only within one registry, and each further registry, up to 16 in all, needs a build with its own number.

*Proof.* We follow the proof of Theorem T1, in its notation. It *closes* an honest call by answering it privately, and later *releases* the calls that the attacker can recompute. Seals are one more kind of tree call, with a class of their own. Close the chain steps and then the seals, and release both for opened $x$ only. Under D1 a cell is a bundle of 64-byte blocks, and that proof reads only its digest and the density of bad challenges. Under D4 each call of the root chain is still a class by itself, with three slots that obey Rule T.

*Inputs are unpredictable beforehand.* The first step of a chain holds 12 row entries of $u[x]$, and any one column is uniform. A seal holds $s_x$, and a call of the root chain holds fresh digests. So the bounds $p_j$ stand.

*Unopened inputs stay hidden.* Leave the zone and the masking row $G$ out of the randomness on which we condition. Apply the proof of Theorem 3 of the hiding proof, as steps D3 and D5 change it, to the opened columns and one more. Since $t_0+1\le64$, the row entries of an unopened $u[x]$ are uniform given the witness and the view. So is each word of its $G$ entry, since a run does not get this far unless the weights that combine the rows span the extension field. The first step therefore has 768 hidden bits. Each later step has a hidden digest and a hidden word, $256+64=320$ bits, and the seal has 512.

*Late aborts are simulated.* After $\lambda_3$ the prover may abort on a fold challenge or, with probability $2^{-64}$, on the challenge $\zeta$. These tests read only oracle answers and the masked vector $f_1$, and the proof of Theorem 3 needs only the earlier tests. So we do not halt. Such a run opens no leaf and releases its other calls. It counts like any other in Rel, Tab and Hon, the records of released calls and honest digests, and in the definition of a fresh proof.

*The bad event.* Hon and the rule (h3) cover every $`d'_x`$, and $d_x$ if $x$ is opened. The extractor walks down from a transcript through the recorded queries, and reads the sealing key from transcript calls 1 to 3. An attacker can put an honest root under a key of its own. An honest seal then names a digest other than $d_x$, so the walk can leave the released calls. But it still names one value per chain tweak, fixed by higher classes, and we charge that value to the recorded entry at transcript call 3. So a new digest still has at most one value per recorded entry to avoid, whether it would start or end a bad walk. In the parallel case and in (v), such a value is treated like one named in a recorded query, and not as an honest digest. A run releases $t_0$ fresh digests $d_x$, which in the simulation are independent of the opened indices. Each equals the value that an entry recorded before the run names with probability $p$, which gives the new term of $\eta$. An open prover of (iv) releases all $n_0$ digests. An entry recorded later can name a released digest on purpose, since the key has a free shift. That is harmless: links are still unique, and the walk reads a column that is in Tab before the entry's challenge is drawn.

The rounds' bad challenges and the extractor are those of Theorem A for variant F. ∎

At the constants above, with $`p_{\mathrm{ab}}<2^{-184}`$ from Lemma 7 of the hiding proof, [we compute](../../code/recursion/cell-leaf-extraction/bounds.py) that the extraction bound (b) reaches 1 at $2^{128.4}$ classical or $2^{64.9}$ quantum queries, or $2^{89.9}$ if the quantum queries have depth $2^{40}$. The simulation bound (a) lasts to $2^{198}$ classical or $2^{139}$ quantum queries. Seeded randomness, with a fresh seed for every run, lowers that last figure to $2^{107}$. Theorem T1 treats the seed itself, and pays once for guessing it. The privacy theorem pays twice, which is why Section 1 has $2^{106}$.

## 3. Who can prove a payment again

We need a few objects from [the specification](../systems/cell-specification.md). A *device* holds a signing key, and a *host* makes the proofs. An account's policy asks for $t$ signatures among its keys. They approve a *range* of whole cells, by signing a hash of the transaction's digest $sh$ and a *scope*: the range, the deadline $D$ and a cap on the fee.

A cell's statement includes $sh$, the anchor's height $h$ and root, the fee, and a salt $s$ for the version. The scope is in the witness, and the circuit checks that $h+64\le D$. Neighboring cells share their state through a *link*, a hash with its own secret salt, and the links inside a range commit to its scope.

**The game.** The challenger runs the devices and hosts of some honest accounts. The attacker runs everything else, and has the full viewing keys, note openings, scopes and all proofs. It may ask to be handed other secrets, but only as they are first made, so a repeated call hands over nothing new. As in the privacy theorem's game, a prover's seed comes with its cell's witness, which includes the salts of the cell's links. Hosts prove with fresh randomness, or mix in a key that the attacker lacks. A host derives the salts and seeds of a proving, those of retries included, from one secret, whose input includes the height. They count as made when the proving starts, and provings at different heights share none. Both theorems take a fresh seed for every run. For the specification's prover, add the probability of any abort, about $2^{-24}$, to each bound.

The attacker *holds* a key's signature on a message if it made or obtained the key, made the device call, or was handed the signature or its cell's witness or prover's seed. It outputs a chain, a version of $sh$ at height $h'$ with accepted proofs covering its $m$ cells, and an action $a$ whose nullifier it opens under an honest account. Below, $t$ and the keys are that account's, and a *message* is one on $sh$ whose range contains $a$.

Both proofs start with steps 1 and 2 of the privacy theorem. These replace the secret from which a host derives its salts and seeds by a uniform value, one for each distinct call. In that page's notation they cost $`K^*=2K(3n)+\mathrm{col}+P_{\mathrm{sig}}+P_N2^{-192}`$. So both theorems take its model M0, in which the hashes outside the circuit are random oracles, and its hypotheses S0, SYM and DF on how devices and hosts use their secrets.

That theorem states its quantum form for a narrower game, but here the two steps need no such limit. Every full viewing key is shown, so no account is closed and every trial runs under shown keys. The terms for enrollment, indices and trials vanish, and a repeated diversifier only repeats an address. What remains, besides collisions and repeats among fresh values, is the closing of keys of at least 256 bits, which $K$ prices for quantum queries too (Lemma BT there).

The circuit also accepts a *simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a hash preimage of a public constant. Nobody generates it, but whoever found one could forge proofs. The privacy theorem's assumptions TD′ and EC say that it exists and gives a witness for every statement.

### Later anchors

**Theorem V1 (later anchor).** Count the signatures of one device call on a message as held together. The attacker, whose proofs may be merged to any level, wins if all of these hold:

1. At least $t$ of the keys were made by devices. The same holds, with its own threshold, for every account that spends beside $a$ in a range that the challenger proved.
2. No proving of $sh$ showed it the salt of a link inside a range containing $a$.
3. $h'$ exceeds every height at which the challenger proved a range of $sh$ containing $a$.
4. Every message on which it holds the signatures of $t$ keys has $`D<h'+64`$.

If every range that the challenger proves is one cell, it wins with probability at most

```math
K^*+e_{\mathrm{coin}}+d_W+\mathrm{Adv}_{\mathrm{I3}},
```

where the last term is the probability of theft (the specification's event I3) for an attacker that also runs the hosts, and makes at most two more device calls for each key and proving. For longer ranges, assume TD′ and EC, and add $d_W+2e_P$, where $e_P$ is the multi-user pseudorandom-function advantage against the link hash keyed by its salt. It covers all inner links at once, and distinguishers of the attacker's kind, classical or quantum, that run the rest of the game and hold the trapdoor as advice.

*Proof.* The challenger can test for a win, so we may pass through indistinguishable games. Make the hosts' secrets uniform, and then the provers' randomness. Call a proving of a range *hidden* if each account that spends in it has its threshold of device-made keys, and none of its seeds, witnesses and inner links' salts is shown. Secrets are handed over only as they are made, so the challenger knows this when it proves, whatever $sh$ and $a$ turn out to be. Give each hidden proving, at height $h$, the *short scope*, which is its scope with the deadline $h+64$, and signatures on that scope under device-made keys. The new witnesses are valid. Each proving keeps its salts and randomness, and a repeated call reuses the new signatures, so the same proofs repeat as before.

In a one-cell range both witnesses fit the same statement, so the change costs $d_W$. In a longer range the links change too. There we switch to the trapdoor witness in the same step, make the inner links random, make them commit to the new states, and switch back. The resulting game does not use the trapdoor.

A proving of a range containing $a$ that is not hidden breaks condition 1 or 2, or hands over a witness. In a one-cell range that witness contains all the signatures that the proving needs. In a longer range it shows the salt of an inner link, and so breaks condition 2.

A thief can now run the attacker and all the hosts. It signs for leaked keys itself, and asks the devices to approve each short scope. It puts off asking for a true scope until the attacker is to hold those signatures, or a proving that is not hidden needs them. It gets any signatures on transparent (public) inputs from a request with $D=0$.

Suppose that the attacker wins without theft. Then $t$ keys, counting those that the attacker has, approved a message with $D\ge h'+64$. By condition 3 its scope is not a short one. So, by conditions 1 and 2, the attacker holds all $t$ signatures, against condition 4. ∎

Theorems 0 and 2 of the [cell design](../systems/cell-design.md) bound theft from accounts with no transparent key. Their hypotheses include correct circuits and the random-oracle heuristic at each level of merging. By Appendix C.11 there, the bound reaches 1/2 at $2^{125.6}$ classical queries, or $2^{62.3}$ quantum ones. The quantum figure is for machines that can record an oracle's queries at the price of one hash call each, and have a separate budget of classical work (class X of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)).

Our reductions also do the honest hosts' work, scans included, which the privacy theorem counts as $2^{76}$ calls. With it, [the whole bound](../../code/recursion/cell-leaf-extraction/bounds.py) for one-cell ranges keeps both figures, but at a single query it is already $2^{-52}$ for a classical attacker and $2^{-45.6}$ for a quantum one. The quantum figure, here and for V2, needs either a heuristic that keeps this work in the classical budget, or at most $2^{57}$ calls of it in all.

### Any new statement

Theorem V1 leaves room for a version at a lower anchor, or on a fork, up to the greatest height proved. Proofs that were never released count toward that height, and such a version is dead 64 blocks after it. Outside the theorem's conditions, a version may live until the deadline.

Simulation extraction closes these gaps for unmerged proofs. Call a cell of the attacker's version *old* if the challenger ran a prover on its statement's digest, even one that aborted.

**Theorem V2 (any new statement).** Assume correct circuits and the hypotheses of Theorem T1′. Model the hash calls of the cell's proof and of its seed expansion as random oracles. The challenger releases only unmerged proofs. The attacker outputs only unmerged proofs, and its query count includes the $mk_V$ calls that verify them and the calls of any prover whose randomness it knows beforehand. It wins if, on every message, fewer than $t$ keys have a signature that it holds or that the challenger counted toward the policy in an old cell. This has probability at most

```math
K^*+\Big(\Delta+\sqrt{b^2+2(mk_V+N)p+\mathrm{halt}+\mathrm{CR}+\mathrm{TD}+\mathrm{EUF}}\Big)^2.
```

Here $\Delta$, $b$ and $\mathrm{halt}$ are Theorem T1's error terms for seeded randomness, as T1′ changes them for corollary (iv). CR, TD and EUF are the probabilities that the simulator, run with the challenger, finds a collision, the trapdoor or a forged signature. For a classical attacker, the second term is the error of the classical form of Theorem T1′ plus $\mathrm{CR}+\mathrm{TD}+\mathrm{EUF}$.

A version with a new height, root, fee or salt $s$ has no old cell, barring a collision. So it needs $t$ held signatures, and V1's conditions play no part.

*Proof.* Apply part (b) of Theorem T1′. Cells whose seed is handed over are the open provers of (iv), and provers whose randomness the attacker knows beforehand are part of the attacker. The simulator needs no witness for the other cells, so the challenger asks the signing oracle only for signatures that are held.

Take the extracted witness for each new cell, and for each old one the states, keys and messages of any one of the challenger's provings of its digest. An extracted witness that uses the trapdoor falls under TD, and two different openings of one link under CR. Otherwise the proof of Lemma T of the specification, which reads only these values, shows that the cells together count $t$ distinct keys on one message. If the attacker wins, one of these signatures is neither held nor in an old cell. It was therefore extracted and never requested, which makes it a forgery. ∎

[We compute](../../code/recursion/cell-leaf-extraction/bounds.py) that this bound reaches 1 at $2^{127.4}$ classical or $2^{64.3}$ quantum queries, or $2^{83.9}$ at depth $2^{40}$. At a single query it is already $2^{-56}$ for a classical attacker and $2^{-55}$ for a quantum one, since the challenger's $2^{76}$ calls count against the signature's round error. All this takes the privacy theorem's counts, with every query online, and charges CR, TD and EUF at the simulator's budget from Theorem T1's page. CR and TD have their values for a random function. EUF is Theorem A of [the preimage-proof signature's analysis](../signing/preimage-proof-signature.md), at that page's counts of keys and signatures and for the set that the cell checks, the tighter one with round error $2^{-132}$. It takes the random-oracle heuristic for the signature's own hash, and public keys as hard to invert as a random function.

The exception for old cells is needed. Take a three-cell payment with $t=1$, whose one approval lies in the first cell, and give a prover the witnesses of the last two. It can change the salt of the link between them and prove both again. [In the prototype](../../code/recursion/cell-leaf-extraction/runs) the result is mined. That version has the same height, salt $s$, transaction identifier, effect and lifetime.

### What depends on this

A prover that is given the witnesses can keep a payment alive until its deadline, 48 more blocks by default and 1,152 at most. It can also pick the anchor with the highest fee, up to the cap, or hold off a cancellation. These are the powers that V1 and V2 deny to strangers.

The specification's Theorems 1 to 5 use neither result. There the attacker runs provers, and wallets treat a payment as pending until its deadline. Only the last clause of Lemma Y(b), on retrying without paying twice, uses V2. For merged proofs V2 remains a heuristic. Our argument would need the random-oracle heuristic for a challenger that proves with secrets, and that is equivalent to the claim.

## 4. A leak under repeated randomness

The zone is proved to hide only 24 columns beyond those that one proof opens, so it must not be reused. Our prover outputs the least valid grinding nonce, but later ones verify too, and they can select other columns.

Suppose that several nonces are used with one choice of randomness, and that an observer wants to test a guess at the witness. The zone takes the 256 lowest coefficients of each row, and the guess fixes the others. Seven proofs open up to 280 columns, which leaves 24 linear equations on each row that the zone does not enter. An observer who also has the masked vector $f_1$, as in our theorems, needs fewer. The guess gives the true values of the messages in steps 1 and 2 of the hiding proof, and hence their 99 pads. From these and $f_1$ it gets 99 coefficients of the folded row, so 157 remain, and four proofs open up to 160 columns. [A test on the prototype](../../code/recursion/cell-leaf-extraction/runs) tells two witnesses apart at exactly these counts. Deterministic FAEST signers have [the same pitfall](../../../000011-bitcoin-upgrade/17-faest-pitfalls.md#a-deterministic-signer-must-take-the-least-counter) with their counter, as note 000011 shows.

Two builds of the prover could choose different nonces from the same randomness, so the specification hashes the build's identity into it. Within one build, a fault could still change the challenges while the randomness stays the same, much as in the attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic lattice signatures. It remains open to protect our prover against such a fault when its random generator is stuck.
