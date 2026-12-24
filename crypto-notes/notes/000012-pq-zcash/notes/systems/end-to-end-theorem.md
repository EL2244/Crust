# A shielded ledger with one end-to-end theorem, and what it costs

[Tachyon](../../01-tachyon.md) lets [anyone aggregate payment proofs](../../goals.md#r26), by recursion over curves. Hash-based proofs can recurse too, but the security argument then has a seam at every level, where a hash that one proof treats as a random oracle is computed by the circuit of the next. Can a shielded ledger aggregate without that seam, so that one theorem runs from what validators check to the safety of the money?

It can, if validators derive every Fiat–Shamir challenge themselves. Each proof leaves a few digests on chain, from which its challenges follow, and a *block proof* vouches for the rest of it. No circuit then evaluates the oracle. We prove that such a ledger resists inflation, double spending and theft, given correct circuits and the other hypotheses listed with the theorem. Our proofs cover classical attackers in the random-oracle model, and for our parameters the bound gives 101.1 to 123.8 bits.

The ledger is the *oracle-free variant* of [the cell design](cell-design.md), which builds each transaction from identical units, called cells, and aggregates them by recursion. So we can ask what the theorem costs. At 112 bits, a cell takes 32% more bytes on chain, before block proofs. In our prototypes a signing device does eight times the work and a validator about fifteen times, while aggregating a full batch becomes more than twice as fast.

## The problem

The seam is a real obstacle. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that the random-oracle model has no succinct arguments for computations that call the oracle. One can move to richer oracle models, as [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383) and [Chen et al.](https://eprint.iacr.org/2023/587) do. The cell design instead relies on the *random-oracle heuristic*, replacing an oracle by a hash that a circuit computes. Its bound of 122 to 126 bits against inflation and theft (C.11 there) rests on 13 or 14 such steps.

Taking the oracle out of the circuits brings a difficulty of its own. A hash-based proof commits to a table with a Merkle tree, and opens a few of its columns. If the tree is built from the oracle, an extractor reads the whole table from the attacker's queries. But a circuit is going to check our Merkle paths, so our trees use an ordinary hash, and the extractor sees only what is opened. At 112 bits that is 16 of the 65,536 columns of Appendix E, and decoding a witness takes [about 700 columns](../../code/systems/end-to-end-theorem/round_errors.out). To see more, the extractor rewinds the attacker and gives it a fresh challenge. An attacker with $Q$ queries to choose from may finish the same proof in only one rerun out of $Q$.

So an attacker of time $T$ becomes an extractor of time about $cQT$, for some overhead $c$. With $Q$ near $T$, the work is squared. A collision between extracted witnesses has cost that much to find, and it contradicts nothing unless the hash is wide. With 32-byte commitments the argument runs out at $cT^2=2^{128}$, so it proves only 64 bits at $c=1$, and about 52 at $c=2^{24}$.

## The construction

We use two hashes. $G$ is the random oracle, and no circuit calls it. $h$ is a fixed function that circuits do compute: either TurboSHAKE256, the hash of [Bertoni et al.](https://eprint.iacr.org/2023/342) on twelve rounds of Keccak, or SHAKE256, on 24.

A *cell* holds two *actions*, each of which spends one note and creates another. It comes with three proofs, each sent in one message. The *cell proof* shows that the spends and outputs are in order, in 84 calls of $h$ (Appendix A). It is made by the *host*, the untrusted computer that runs the wallet. Each of two *key proofs* shows knowledge of a spending key. A key proof comes from a *device*, which holds the seed and approves payments, or else it is a filler.

### Stubs stay on chain

Each of the three is a four-round interactive oracle proof, or *oracle proof* for short, with Merkle trees under $h$. After each round the prover hashes everything so far to a digest, using $h$, and gives that digest to $G$ to get the challenge. It may also have to *grind*, trying nonces until some bits of the answer are zero. The four digests are the proof's *stub*, and everything else is its *body*.

Only stubs go on chain. A validator [computes the challenges from them](../recursion/native-challenge-aggregation.md), outside any circuit. What is left of verifying a proof is calls of $h$ and low-degree checks, and a *block prover* proves these for all the bodies together. Its proof comes in a *long* and a *short* form, described below.

![A cell proof and two key proofs, each split into a body and a stub. The bodies go to the block prover, and the stubs go on chain beside its block proof.](figures/end-to-end-theorem-1.svg)

*One cell at 112 bits. Bodies (blue) go to the block prover, and relays drop them after 64 blocks. Stubs (orange) stay on chain.*

### Ports keep wide values off the chain

To survive the squared work, any value on which the argument compares two witnesses is 64 bytes wide. That adds 96 bytes per cell on chain, and it would add more but for the following trick. The extractor gets the *bodies* from the block proof without rewinding, so a collision between values in bodies costs only about $T$ to find.

Take the nullifier, the value that a spend publishes so that its note cannot be spent again. The cell computes a 64-byte *wide nullifier* and writes it into its body in the clear. The chain gets only a 32-byte hash of it. Now suppose that two different notes give the same nullifier on chain. If their wide nullifiers differ, we have a 32-byte collision without rewinding. If they agree, rewinding gives a 64-byte collision. Either way, the hash is wide enough for the time spent.

We call such a value a *port*. It sits in the body, hashed under the first digest, where the block proof can refer to it. Two other kinds of value are ports too: a *blinded key*, which joins a key proof to its cell, and a *link*, which carries the hidden running balance and the state of approvals from one cell to the next. The block prover proves three *ties*. Each nullifier is the hash of its wide nullifier. Cells and key proofs agree on blinded keys. And each link matches the neighboring cell's or, at either end of a transaction, a constant that the validator computes.

## The theorem

The attacker runs every host, block prover and miner, and may ask honest devices for any number of approvals, whose work counts toward its time $T$. It wins by inflation, double spending or theft. Theorem 7 in Appendix B bounds the probability of all three at once, when the corrupt devices are fixed in advance. Appendix B also sketches its extension to adaptive corruption and to four more ways of winning, such as blocking an honest owner's payment, which Appendix A lists. In outline, the bound is

```math
\Pr[\text{win}]\le\kappa+\beta+T\max_i\frac{K_i\varepsilon_i}{2^{b_i}}+\frac{2T^2}{3}\max_i\frac{K_i}{2^{b_i}}\Big(\frac{1}{W_i}+\frac{c_i}{W}\Big).
```

Here $\kappa$ is the block proof's error, and $\beta$ collects birthday and PRF terms at time about $2T$. The index $i$ ranges over the rounds of both types of proof. Round $i$ has error $\varepsilon_i$ and $b_i$ bits of grinding, so the third term is the usual probability of a lucky challenge. On a first reading, take $K_i=1$.

The last term is the price of rewinding. $W_i$ is the work to find $K_i+1$ preimages of one round-$`i`$ digest, and $W$ is the work to find a 64-byte collision. For the cell proof, $c_i$ is ten times the number of columns in the first round, about 900 in the last, and zero between.

*Long digests*, of 46 to 60 bytes, have $K_i=1$ and need only ordinary collision resistance, for which we take the work to be half the birthday level. For example, the first digest of a key proof in our 112-bit parameter set has 55 bytes, so $W_i=2^{219}$, and its round grinds 6 bits. The last term is then about $\tfrac23T^22^{-225}$, which reaches 1/2 at $T=2^{112.3}$. *Short digests*, of 25 to 34 bytes, take $K_i$ up to 15, and need the further assumption that collisions of up to 16 inputs have their generic cost.

By "bits" we mean the $\log_2T$ at which the whole bound [reaches 1/2](../../conventions.md#security-bounds). With long digests and the short block proof, [we compute](../../code/systems/end-to-end-theorem/bound.py) 101.1, 112.2 and 123.8 bits for the 100-, 112- and 124-bit sets of Appendix C. Their bounds reach $2^{-20}$ at $\log_2T=84$, 96 and 105. For short digests we use the bound of [a companion theorem](ledger-theorem-no-oracle.md), which does not cover the cuts described below. With the short block proof it [gives](../../code/systems/end-to-end-theorem/margins.py) these sets 99.9, 111.8 and 123.9 bits.

### What it assumes

These figures rest on the following hypotheses, and on some further ones in Appendix C.

- **Correct circuits.** The constraints of the cell proof and of the block proof express the stated relations. Given that, Appendix E proves the round-by-round soundness of both oracle proofs.
- **The block proof's error.** For the long block proof, Appendix E bounds it, with parameters that give an error of $2^{-128}$ per round. For the short one we use Theorem S of [its own page](../short-proofs/short-block-proof.md), whose Assumption (row form) fixes the circuit's shape, with the parameters of Appendix C.
- **Consensus.** Validators record nullifiers and notes as Theorem 5 requires.
- **The cost of rewinding.** A rerun is undone step by step, rather than replayed from the start, at the cost assumed in Appendix B. This gives the factor $2/3$. The companion theorem, worked out for a simpler ledger, does without it.
- **Devices.** For theft, devices keep only a seed, derive keys and randomness from it as Theorem 7 requires and suffer no faults, and $h$ is a PRF under many keys, with the advantage given in Appendix C.

The figures are for ideal oracles. Our prototype builds $G$ from SHA-256 and from BLAKE3 under public keys, and [we assume](hash-modes.md) that such calls act as a random oracle.

## How the proof goes

**Read the bodies first.** The block proof has an extractor, its *reader*, that works from the log of queries to $G$ and never rewinds. So all bodies and ports are known by time $2T$. Every comparison of 32-byte values is made at this stage.

**Fork at the last challenge.** The last challenge picks the columns to open. We rerun the attacker from that query until about 800 reruns have finished the same cell proof, keep one or two columns from each, and decode the witness from those. With 20 bits of grinding, only one such query in $2^{20}$ is usable, which brings the overhead $c$ for cell witnesses below 1. Only the search for collisions in the proof's own Merkle tree runs longer. A rerun counts only if it opens the digest as the real run did, so the witness matches the real ports.

**Use two witnesses.** Every violation of the ledger's rules shows up as a collision between at most two witnesses. If a note is spent for more than it was created with, for example, the spender's witness and the creator's open one commitment in two ways. So we need not extract them all. If an attempt at extraction succeeds 97% of the time, then one attempt per proof catches the guilty pair 94% of the time, however large the ledger is.

**Turn a forgery into a collision.** A spending key has 128 bytes and its digest has 64, so the digest almost always has a vast number of other preimages. We first replace the devices' proofs by simulated ones, a step that takes time about $T$. The attacker's view then depends on an honest key only through its digest. A key extracted from a forged approval is therefore almost surely a different preimage, and so a collision. This argument sets no limit on the number of approvals, so reruns cannot exhaust one.

## The block proof

The simplest block proof builds all its trees from $G$, so that its reader finds the bodies in the log. For this *long* block proof (Appendix E) [we count](../../code/systems/end-to-end-theorem/long_block.py) 0.66 MB, with 1,024 cells at 112 bits. The usual way to shrink a proof is to wrap it in another, and [one wrap gives](../../code/short-proofs/short-block-proof/prover/run.out) 58 to 67 kB. But the inner trees must then use $h$, and the bodies are visible only by rewinding.

That puts the 32-byte values under the squared work. If reading the bodies takes time $c2^{-b}T^2$, with $b$ bits of grinding at the fork, the bound gains the term $c2^{-b}T^2/2^{127}$. The inner table is a code of length $n_0=2^{19.3}$ and rate 1/2, of which a run opens 266 columns. Lemma 6 of [the short batch proof](../short-proofs/short-batch-proof.md) reads it at $c=20n_0$, and decoding needs at least $n_0/(2\cdot 266)$ runs. For $b$ from 16 to 22, [we estimate](../../code/systems/end-to-end-theorem/plain_wrap.py) that our bound would fall to between 59 and 69 bits.

[The *short* block proof](../short-proofs/short-block-proof.md) wraps, and makes the prover show its data to the oracle anyway. The prover encodes the data with a Reed–Solomon code and commits to a short oracle tag of each symbol, and validators spot-check the tags. To pass, the prover must have asked $G$ about enough true symbols to decode. It may have asked about many false ones too, but a later random fingerprint tells the reader which are genuine (Lemma 8). This adds 29 to 39 kB to the wrapped proof.

A block proof may cover a transaction that has since been mined. That transaction can be *cut* from a short block proof with no new proving, leaving 48 bytes per cell (Theorem FC there). At 112 bits, allowing for cuts takes the proof for 1,024 cells from 99 kB to 110 kB.

A block proof leaks information about the bodies cut from it. So when a transaction loses a conflict and is never mined, honest miners prove again without it. Consensus does not enforce this, and whether it suffices is Question (privacy with open bodies) on that page.

## Three ways to authorize

A note belongs to a *policy*: a list of key digests, and a threshold of them that must approve each spend. The ledger of Theorem 7 shows an approval by a separate key proof. Two other ways put fewer digests on chain.

**A separate key proof.** The device proves that it knows the key $sk$ behind the blinded key $rk=h(\alpha,\text{scope},h(sk))$. Here $\alpha$ is a secret of the signing session, and the *scope* says which actions are approved, until when, and up to what fee. The proof's first query includes the *sighash*, the digest of the transaction, so the proof acts as a signature. The cell proof opens $rk$ to a member of the policy. Every cell carries two key proofs, real or filler, so a threshold of two does not show on chain.

We conjecture that this allows [signing and proving in either order](../../goals.md#r6), within a few blocks, once the signers are chosen and provided that the host holds a secret of its own.

**A two-round key proof (a sketch).** The public key could be two AES-192 blocks, which the cell reads through one masked linear form (compare [hidden-key authorization](../signing/hidden-key-authorization.md)). A key proof's stub would then have two digests in place of four. This adds an assumption on the strength of AES, caps the number of keys, aims only at static corruption, and must come before proving. Theorem 7 does not cover it, and the wallet rules needed to prevent leaks are open.

**A hidden signature.** The cell could instead verify an ordinary signature in its circuit. Unforgeability up to $2^{64}$ signatures is then not enough, because every rerun can ask the device to sign again. The repair is for the cell also to encrypt the signature, and the scope that it signs, under the spent note's own secrets. A reduction knows the victim's note, so it decrypts the forgery without rewinding. Ordinary unforgeability then suffices, up to a factor of the number of keys. That is Theorem 9, which does not cover cuts. It takes a sound oracle proof for this cell as an assumption, with the errors as parameters, so it gives no figure in bits. A cell then has one stub in place of three, but a former host can go on reading who signed. Whether wallet rules can hide the signing device from outsiders is open. [The page on hidden signatures](../signing/hidden-stock-signatures.md) treats the check of ML-DSA inside a proof.

## Cost

The table compares the ledger, using separate key proofs and the short block proof, with the cell design. Figures are per cell, except that the device's is for one approval and the block's are for 1,024 cells.

| | 100-bit set | 112-bit set | 124-bit set | Cell design |
| --- | --- | --- | --- | --- |
| On-chain bytes, long digests | 2,921 | 2,979 | 3,046 | 2,250 |
| On-chain bytes, short digests | 2,646 | 2,680 | 2,718 | – |
| Upload, kB | 97 | 104 | 110 | 59 |
| Wallet, s | 0.11 | 0.10 | 0.20 | 0.07 |
| Device, million cycles | 549 | 595 | 982 | 70 |
| Aggregation, ms | 3.7 | 3.9 | 4.5 | 10 |
| Block proof, kB | 98 | 110 | 118 | 60 |
| Checking the whole block, ms | 342 | 353 | 371 | 24 |

On-chain bytes are [computed](../../code/systems/end-to-end-theorem/wallet_sizes.py), with a 512-byte memo. In all four columns they leave out the transaction's header and the share of the block proof. The device is [an emulated Cortex-M4](../../code/systems/end-to-end-theorem/key-proof/run.out), at the mean cost of grinding. The other figures for our three sets are the [sizes](../../code/short-proofs/short-block-proof/prover/run.out) and [times](../../code/short-proofs/short-block-proof/prover/times.out) of a prototype on TurboSHAKE256, with long digests, full batches and cuts allowed. The last column is from [the cell design's page](cell-design.md), for its standard mode. Its times are from a Xeon 8375C, and ours from an 8488C. Appendix C has further notes on the table.

The columns are at different levels of security. The cell design's bound reaches 1/2 at 121.8 classical bits, under its heuristic and the other hypotheses of C.11 there. That lies between the 120- and 124-bit sets of Appendix C. With long digests, these two take 35% more bytes on chain, and [8.6 and 14 times](../../code/systems/end-to-end-theorem/key-proof/run.out) the device's work. If that design's long hash inputs are charged by blocks, which is one more heuristic, the 121.8 [becomes](../../code/systems/cell-standard-blake3-mode/figures.out) 125.3, above all four sets. The cell design's bound also gives 62.2 bits against the quantum attackers of C.11, where ours gives none.

Appendix C also gives a wider variant, which reaches 127.5 bits by the companion theorem. It uses the long block proof only, and takes 3,084 on-chain bytes per cell and a block proof of about 0.68 MB. The count takes the variant's proof errors as assumptions, since Appendix E does not cover its parameters. It also assumes that no value which the argument compares is left at 32 bytes.

## Where it stops

**Privacy.** The theorem says nothing about privacy, and publishing key proofs gives some away. If the signing session of a shared account is cloned, and a transaction is broadcast from each copy, the mempool can [tell that custody is shared](../../goals.md#z10). A member of the account sees where its own proof was used. And a device's output is published, which gives it a covert channel.

**The device.** It needs 57 kB of RAM, against 20 kB in the cell design. The hypothesis that it suffers no faults matters. In our emulated device, [one flipped bit](../../code/systems/end-to-end-theorem/key-proof/faults_run.out) in the length of a message makes it send its seed, although none of 600 random faults did. [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) and [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102) study fault attacks on lattice-based and hash-based signatures.

**History and scale.** Stubs and block proofs are permanent, and a new node repeats all the validators' work. Appendix D sketches why stubs seem unavoidable. Block proofs also grow with load. At 100 one-cell transactions per second, a block of 75 s has 7,500 cells. Eight proofs for 1,024 cells each then take 15 times the bytes of the cell design's one.

**The rest of a ledger.** Pruning, upgrades, liveness and the recovery of notes are outside the theorem. It assumes only the few consensus rules that it uses. Which further rules a running chain would need, against theft or chain splits, is open.

**The prototype.** It has [the cell proof, a host's key proof and the short block proof with its reader](../../code/short-proofs/short-block-proof/README.md), and [the device's key proof](../../code/systems/end-to-end-theorem/README.md), which has an encoding and an oracle of its own. It proves and aggregates up to 1,024 cells, and keeps no ledger around them. Of 25 false witnesses, each breaking one rule of the relation, the cell's constraints reject 22, and the other three fail the tie of the last link to its end constant. That is a test, and correct circuits remain a hypothesis.

Two more questions remain. Does the ledger, with a few more hash calls and the long block proof, have a reduction against quantum attackers to collision resistance and collapsing, its quantum strengthening? Our proof reads the oracle's log and forks at its queries, so it does not carry over, but [such reductions are explored for a related ledger](../quantum-proofs/quantum-ledger-reductions.md). And can one prove that, under static corruption, viewing keys and public data are not enough to move a broadcast transaction to another *anchor*, the state of the note tree that it was proved against? The cell design has this only heuristically.

## Related work

Deriving challenges outside the circuit has good precedents. [Chen](https://eprint.iacr.org/2025/1905)'s Symphony turns a folding scheme into a SNARK with no Fiat–Shamir hash in the proved statements, and [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) move the hashing of a long transcript out of a recursive circuit. Stubs resemble the half-aggregation of Schnorr signatures by [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350), which keeps each first message so that the verifier can query the oracle. Among [our own designs](../../11-designs.md), [the flat design](flat-design.md) and [the logged design](logged-design.md) also have validators derive challenges from digests on chain.

Rewinding over concrete commitments is analyzed by [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) under Fiat–Shamir, and by [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) in expected time, with a table of first openings like the one in Theorem 4. [Attema, Fehr, Klooß and Resch](https://eprint.iacr.org/2023/1945) and [Attema, Klooß, Lai and Yatsyna](https://eprint.iacr.org/2024/2038) give extractors for general forms of special soundness. [Abe et al.](https://eprint.iacr.org/2026/1679) extract by branching only from a late round.

The statement of our key proof is that of [Bellebaum](https://eprint.iacr.org/2025/1193)'s key blinding from symmetric primitives. Ports serve the same end as the hidden common inputs of [Rosenberg, Maller and Miers](https://eprint.iacr.org/2021/1577). [Ganesh et al.](https://eprint.iacr.org/2022/1618) and [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655) make a prover show its witness to the oracle, as the short block proof does. [Kosba et al.](https://eprint.iacr.org/2015/1093) encrypt the witness under a public key from a setup, so that a reduction reads it without rewinding. We encrypt a hidden signature to the same end, under a note's secrets. Notes and nullifiers follow Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and a commitment that holds the nullifier spent beside it follows Zcash's Orchard.

## Appendix A: The relation and the game

In the relations, every call of $h$ reads a single block of 135 bytes: four 32-byte slots, a 51-bit word and a 5-bit tag. Outputs have 64 bytes unless the table says otherwise.

| Value | Hashed from |
| --- | --- |
| key digest | the spending key, of 128 bytes |
| policy | a binary tree of depth 4 over key digests, whose top call also reads the signature scheme and the threshold |
| owner | the nullifier key and the policy |
| address key | a blinding value and the owner |
| note commitment (32 more bytes of output are the note key) | randomness, the nullifier spent beside it, the address key and the value |
| leaf | the two commitments of a cell, the fee deducted, and a bit of the tag that marks a *mint*, or issue of new value |
| wide nullifier | the nullifier key, a 32-byte hash of the blinding value and the note key, the leaf, and the side of the leaf that holds the note |
| nullifier, of 32 bytes | the wide nullifier |
| blinded key | the session secret, the scope (range, deadline and fee cap) and the key digest |
| link | a salt, the running value, the scope, the progress of approvals and the policy |

A path in the note tree has 29 levels and ends in a public table of 512 roots. Each action takes 12 calls plus its path, and the two links take one each, for $2(12+29)+2=84$.

An approval covers a *range* of consecutive actions. A range is divided into *runs of actions*, each under one policy, and each of these must collect that policy's threshold of approvals. Every action has one *approval check*, which may count its blinded key toward the threshold. Appendix E states the cell and key relations in full.

In the game, the challenger runs only the devices, and logs each approval. The attacker outputs a valid chain and openings of notes. A *note* is a filled position of the note tree together with a side of the leaf there, which for a mint can only be side 0. An opening gives the inputs of all the calls in rule 1 of the cell relation and of the policy's tree, with the leaf that the chain appended at that position. The note is *worth* the value $val$ of that rule: the committed value, less the fee if the leaf deducts one there, or for a mint the issued value. Whether the attacker has won is decided from the chain, the openings and the log, never from a witness. So an opened note counts as *spent* when its nullifier is recorded.

A leaf of a policy's tree is a *filler* if the opening shows it to be an output of $h$ under a tag for fillers, and each other leaf among the first 15 is a member's key digest. A policy is *honest* if its key digests are distinct and it has fewer corrupt members than its threshold, where any digest that is not an honest device's counts as a corrupt member. An approval is *for* a spend if it is on the sighash of the spend's transaction, its range contains that action, and the transaction keeps to its scope. That is, the deadline lies 64 to 1,216 blocks above the anchor's height and, for a range that starts at the transaction's first action, the fee is at most the cap, as rule 4 of Appendix E requires. The game reads the deadline against the anchor alone, so the deadline ends an approval only on a chain that accepts an anchor for at most 64 blocks, as rule C2 of [the cell design](cell-design.md) does. There are three main ways to win.

- *Inflation.* The opened, unspent notes are worth more than the shielded pool.
- *Double spending.* A nullifier is recorded twice, or a note has two openings with different nullifiers.
- *Theft.* A note under an honest policy is spent, but the members with logged approvals for that spend fall short of the threshold, even when the corrupt members are added.

We treat four more in outline.

- *Loss.* An owner loses more than the devices displayed.
- *Burning.* An honest owner's properly made transaction is refused, for a repeated nullifier or for the pool's balance, although no approved transaction shares a nullifier with it.
- *Worthless receipts.* A payee is credited with a note that cannot be spent, for instance because it shares its nullifier with another.
- *False payer proofs.* A proof of who paid verifies for an honest account that did not approve it.

These follow events I1 to I6 and I8 in C.3 of [the cell design](cell-design.md). Its event I7, a payment that is mined but that a wallet cannot find, belongs to the recovery of notes, which we do not cover.

## Appendix B: Statements and proofs

### Setting

An oracle proof has $r$ rounds. Its first message is a table of $\ell$ columns, the proof's *oracle*, of which the verifier reads a few. Later messages are read whole. The positions of the columns are divided into $t$ *strata* of sizes $n_1,\ldots,n_t$, and the last challenge picks one position in each. We use two properties, both about a value $`E^{*}`$ that is fixed by the transcript up to the second message.

1. In round $i$, each prefix of a transcript has a set of *bad challenges* of density at most $\varepsilon_i$. If an accepted transcript has no bad challenge, then $`E^{*}`$ is a witness.
2. Call a column *good* if it equals the oracle's and passes the verifier's check, and *bad* otherwise. If $`E^{*}`$ is a witness, a decoder returns it from any columns at distinct positions among which the good outnumber the bad by at least $d$, the *lead*.

Appendix E proves properties (1) and (2) for the four-round key proof and, given a correct circuit, for the cell proof.

The *main run* is the one real execution of the game, followed by the reader. The time $T$ counts the steps of all parties before the reader: the attacker, the devices and the validators. So each approval is charged at the device's full work. The limit is strict: a run that would pass $T$ stops without a win. The term in $T^2$ needs this, since an attacker that runs for $T/p$ steps with probability $p$ has expected time $T$, but its reruns cost $1/p$ times as much as those of one that always runs for $T$.

A few things can go wrong within the main run: the reader fails, a value is guessed, or a short value collides. We call their probabilities the *time-$`T`$ terms*, and Theorem 7 lists them. Otherwise every accepted proof has a body.

Let $\tau_i$ be everything hashed under the digest $d_i$, that is, the ports and all messages so far, with the oracle given by the top of its tree. The leaves and nodes of the Merkle tree are 64-byte outputs of $h$. The messages are chained by 64-byte hashes too, and $\tau_i$ contains $`\tau_{i-1}`$. Query $i$ holds the statement, $d_1,\ldots,d_i$ and 256 bits of the previous answer, which forces the queries to be asked in order. A cell's statement holds not the table of roots itself but its *name*, a 32-byte digest under $G$ that the validator computes.

A proof is *used* if it is the earliest accepted proof with its first query, and that query was not programmed by a simulator and, for a cell proof, came after the query that names the table of roots. So a query belongs to at most one used proof. A later proof with the same first query has the same statement and, unless the first digest collides in the main run, the same ports, so one witness serves for both.

A *fork point* is the moment in a query at which its grinding bits have come out zero and its challenge is yet to be drawn. A *rerun* continues the game from there with fresh randomness and, like the main run, ends with the reader. A run has *value* $\tau_i$ at a fork point if that query is the $`i`$th of a used proof whose body, as the reader returns it, passes its checks and holds $\tau_i$; many runs have no value. Write $P_u$ for the probability that a rerun has value $u$. Let $N_i$ be the expected number of round-$`i`$ fork points in the main run, and $\Theta_i$ the expected time of one rerun from each, in total.

A *finder* is a program, built from the attacker, that searches for a collision. A search problem has *work* $W$ if a finder of expected time $s$ solves it with probability at most $s/W$.

### Extraction

An attacker might open one digest in different ways, depending on the challenge. The first lemma holds it to a list of $K$ values that does not depend on the real challenge.

**Lemma 1 (first-$`K`$ filter).** At a fork point, the *filter* for a value $u$ draws reruns until $u$ appears (*pass*) or $K$ other values have appeared (*fail*). Let $\pi(u)$ be its probability of passing. Then $\sum_u\pi(u)\le K$. Run the filter on the main run's value, and not at all if there is none. Averaged over the main run, this costs at most $K$ reruns per fork point, and a failure shows $K+1$ preimages of the digest.

*Proof.* The filter passes exactly when $u$ is among the first $K$ distinct values in the sequence of reruns, and that list has at most $K$ members. The filter draws $u$ once if it passes and otherwise never, so by Wald's identity it makes $\pi(u)/P_u$ draws on average. It is entered with value $u$ with probability $P_u$, so the costs sum to $\sum_u\pi(u)\le K$. ∎

The same cancellation recurs below: a rare value takes long to come back, but we rarely have to wait for it.

**Lemma 2 (late loop).** Fix a last-round fork point, a value $\tau$ and any table $\Pi$ of columns. Let $\delta$ be the probability that a rerun opens a column that differs from $\Pi$, given that it has value $\tau$, and put $`y=\varepsilon_r/P_{\tau}`$. The *loop* waits $M$ times for a rerun of value $\tau$, keeps up to $j$ columns at new positions each time, and decodes. The number $j$ may vary from step to step. The loop *fails* if it ends with neither a witness nor a collision. If $`E^{*}`$ computed from $\Pi$ and $\tau$ is a witness, $\delta\le\delta_0$ and $y\le 1$, then the loop fails with probability at most the number $\eta$ given by the recursion in the proof.

*Proof.* Suppose that the loop holds $a$ good columns and $e$ bad ones, and take its next sample. Every column that it holds has passed the verifier's check, so the bad ones are those that differ from $\Pi$. With probability at most $\delta_0$ the sample differs from $\Pi$, and then it adds at most $j$ bad columns and removes no good one. Otherwise it agrees with $\Pi$. If it opens a position at which we hold a bad column, the two Merkle paths give a collision. If not, each of its positions outside the $a$ good ones offers a new good column.

So a sample that agrees with $\Pi$ makes no progress only if all its positions are among the $a$. By the inequality of means, at most a fraction $(a/t)^t/\prod_q n_q$ of last challenges are like that. More generally, by Maclaurin's inequality, the fraction with at most $s$ positions outside the $a$ is at most

```math
\binom{t}{s}\Big(\frac{a}{t}\Big)^{t-s}\frac{(\max_q n_q)^s}{\prod_q n_q}.
```

Conditioning on the value $\tau$ divides these bounds by $`P_\tau`$, which is at least $\varepsilon_r$. By property (2), the loop succeeds if $a-e\ge d$ after the last step. Now bound the probability of failure from all states with at least $a$ good columns and at most $e$ bad ones. Induction on the steps left, taking at each step the worst distribution that the bounds allow, gives $\eta$. ∎

[We compute](../../code/systems/end-to-end-theorem/late_loop.py) that $\eta=0.03$ serves for all our parameter sets, with $\delta_0=0.1$ and $M=812$ for the cell proof, and $\delta_0=0.16$ and $M=240$ for the key proof. The loop keeps two columns per sample for its first 300 or 140 steps, respectively, and one afterward.

The witnesses that we will need are not known until all have been extracted. The next lemma says that choosing them afterward costs nothing.

**Lemma 3 (decoupling).** For each proof $c$, run independent attempts, identically distributed and independent of those for other proofs, each of which fails with probability $`f_c<1`$, and let $w_c$ be the outcome of the first success. Let $J$ be any set of proofs chosen as a function of $w=(w_c)$. Given $w$, the first attempts of all proofs in $J$ succeeded with probability $`\prod_{c\in J}(1-f_c)`$.

*Proof.* The first success comes at attempt $i$ with outcome $o$ with probability $f_c^{i-1}\Pr[o]$. So the index and the outcome are independent, and the indices of different proofs are independent given $w$. ∎

**Theorem 4 (extraction).** Let every type of proof have properties (1) and (2), and fix an integer $K_i\ge1$ for each of its rounds. Let Win be an event of the main run on which, for every choice of witnesses for the used proofs, each for its own ports, some set of at most two of them yields, with the run's clear data, a collision of $h$ or an honest key. Then $\Pr[\text{Win}]$ is at most the time-$`T`$ terms plus, for each type of proof,

```math
\sum_iK_i\varepsilon_iN_i+\sum_i\frac{T+K_i\Theta_i}{W_i}+\frac{T+K_1(\ell+1)\Theta_1+K_r\Theta_r}{\delta_0W}+\frac{T+K_r(M+1)\Theta_r+t'}{(1-\eta)^2W}+\frac{H}{(1-\eta)^2}.
```

Here $W_i$ is the work for $K_i+1$ preimages of a round-$`i`$ digest, and $W$ for a collision of $h$. The numbers $\delta_0\le1$ and $M$ are those of Lemma 2, with one $\eta$ for all types. The time $t'$ is spent on decoding and on comparing witnesses. And $H$, which Lemma 6 bounds, is the probability that one loop on each proof yields an honest key from a proof that can be in such a set.

*Proof.* To every fork point, attach the list of the first $K_i$ distinct values in a sequence of reruns, the one that the filter reads. For each first-round fork point and value $u$, define a table $\Pi$ from further reruns: $\Pi(p)$ is the column at position $p$ in the first rerun of value $u$ that opens $p$, or a fixed column if such reruns have probability zero. The table stands in for the proof's oracle, which nobody sees, and so turns each listed value into a prefix of the oracle proof. Given the state at a fork point, the main run's challenge there is uniform, and independent of the list there and of the tables defined at or before it.

If a used proof has a value that is not on its list, the filter shows $K_i+1$ preimages. This gives the second sum. Before round $r$, a challenge is bad for one of the at most $K_i$ listed prefixes with probability at most $K_i\varepsilon_i$. This gives the first sum, but for its last term.

Suppose that neither happens, and take a used proof, with $\delta$ and $y$ as in Lemma 2. If $`E^{*}`$ on $\Pi$ is no witness, then every rerun of this value that agrees with $\Pi$ has a bad last challenge, so $\delta+y\ge 1$. Let Ev be the event that some used proof has $\delta/\delta_0+y\ge 1$. Its probability is at most the expectation of $\delta/\delta_0+y$ for the first such proof, and we bound the two parts in turn.

A listed value $\tau$ occurs with probability $`P_\tau`$ and has $`y=\varepsilon_r/P_\tau`$. So the expectation of $y$ is at most $K_r\varepsilon_rN_r$, which completes the first sum. For $\delta$, a finder runs the filters at the first and last fork points of every used proof. It takes the rerun that passed the last one, which is distributed as the main run is given its value, and evaluates $\Pi$ at its positions. It gets a collision with probability $\delta$. Let $P(u,p)$ be the probability that a rerun from the first fork point has value $u$ and opens $p$. At most one used proof starts at that fork point, so the finder evaluates $\Pi(p)$ with probability at most $\pi(u)P(u,p)$. An evaluation costs $1/P(u,p)$ reruns on average. Summed over $u$ and $p$, that is at most $K_1\ell$ reruns per fork point. With the two filters, this gives the third term.

Outside Ev and the two events before it, Lemma 2 applies to every used proof. So given the main run, the lists and the tables, each loop fails with probability at most $\eta$. Repeat independent loops until each proof has a success. On Win, either one of these outcomes is a collision, or all are witnesses and at most two of them yield a collision or a key. By Lemma 3, a finder that runs only one loop per proof gets the outcomes in question with probability at least $(1-\eta)^2$. It starts a loop only once the filter has passed, and so makes at most $K_r(M+1)$ reruns per last fork point on average, the filter included. This gives the last two terms. ∎

We sketch how this becomes the bound in the main text. A query belongs to one round of one type of proof, and is a fork point with probability $2^{-b_i}$. So the rounds share one budget of queries, and the sums sharpen to maxima. It remains to price a rerun.

**Assumption (undo cost).** A rerun returns to its fork point by undoing its steps. In all, including the undoing and the reader's work on that rerun, it costs one unit of time for each challenge query of a cell or key proof after the fork point, and two for each other step of any party after that point.

The reader's work can be charged to those steps because a rerun needs only the block proof that covers the forked proof. The long proof's reader looks that proof's trees up in the log. The short proof's reader filters tag queries that are keyed by the block proof's first query, which comes after the last challenges of the proofs that it covers. Validating and decoding a chain of bounded length is negligible beside $T$.

An attacker of time $T$ then does best to make its $Q$ challenge queries first, and one rerun from each takes $Q^2/2+2Q(T-Q)$ in total. This is largest at $Q=2T/3$, where it equals $2T^2/3$. An attacker that adapts to the outcomes of its grinding gains almost nothing. With $p=2^{-b}$, the number of fork points so far is $p$ times the number of queries plus a martingale of variance at most $pT$. By Doob's inequality this adds at most $4T\sqrt{pT}$ to $2pT^2/3$, a relative change of $6/\sqrt{pT}$.

[The companion theorem](ledger-theorem-no-oracle.md) needs no such assumption. It extracts every witness by replaying the attacker, and bounds inflation and theft for an example ledger. Applied here, it takes our proofs' errors and zero knowledge, our circuits, ledger lemmas and block proof as given, and does not cover cuts, SHAKE256, two-round key proofs or hidden signatures. It also needs validators to refuse a proof that repeats the type, statement and first digest of an earlier one. For theft, it assumes that only an oracle reads a device's seed, and that the device's fresh bytes stay hidden. Appendix C evaluates its bound for short digests.

### The ledger

**Assumption (consensus).** A transaction has cells numbered from 0, at least one, whose statements all hold its anchor height, fee, public value and sighash. The validator computes the sighash by hashing the transaction's nullifiers, commitments and other effects, and it is also the statement of each of the transaction's key proofs. A valid chain records both nullifiers of every cell, and each nullifier at most once. It appends one leaf for each cell, made from the statement's two commitments and an amount, which is the transaction's fee for cell 0 and zero for the others, with the mint bit clear. It appends one leaf for each mint, with the mint bit set, the issued value as its amount and a position that no other mint has. It takes each table of roots from the tree of these leaves at the anchor's height. Unfilled positions of the tree hold a value that consensus computes with $h$, under a tag of its own. The pool starts at zero, gains the issued value of each mint, and loses $pv+\phi$ for each transaction with public value $pv$ and fee $\phi$.

**Theorem 5 (the ledger, given witnesses).** Take a chain that meets Assumption (consensus), bodies whose ports meet the three ties, and a witness for each cell on its own ports. Collect all calls of $h$ made by consensus, the challenger, the openings, the bodies and the witnesses, and call them *clear* if they are known without the witnesses. Suppose that no two distinct calls have equal 64-byte outputs, that no two distinct clear calls have equal 32-byte outputs, and that $G$ has no collision. Let a note that nobody opens be worth what its leaf and its creator's witness give it, and call it spent if an action of some witness has its leaf and side. Then the pool equals the worth of the unspent notes, an opening shows that same worth, and each note is spent at most once. Moreover, every run of actions under a policy has as many approval checks as the threshold, at distinct leaves among the first 15 of the policy. Each has a blinded key that opens to its leaf and the range's scope, and that is the port of a key proof on this transaction's sighash.

*Proof.* *Names.* We show that a nullifier names at most one note, and a note has one nullifier. A witness's wide nullifier is its port, which is clear, so equal nullifiers give equal wide ones. Following the calls down from there fixes the leaf, side, commitment, address key, owner, policy and value. In the other direction, a leaf and a side fix the commitment's input, and hence the nullifier. Two leaves of the tree differ, because their first commitments hold different recorded nullifiers, or they are mints at different positions, or only one is a mint. So an opened note has its nullifier recorded exactly when an action of some witness has its leaf and side, and the two meanings of *spent* agree.

*Membership.* Descend a path from its public root. Equal outputs give equal children, so the witness's leaf is the entry at some position of the tree. That position is not an unfilled one, since the tags differ. So an input of nonzero value lies in a leaf that consensus appended.

*Tiling.* Equal links open to equal states, so the cells of a transaction make one pass through the rules of Appendix E, from one end constant to the other. A range opens only at its first action, and closes only at its last, with no approval owed. In a run of actions, the number owed starts at the threshold. It falls only at an approval check whose blinded key opens to the range's scope and to a later leaf of the policy than any counted before, among the first 15 (rule 6), and that blinded key is tied to a key proof on this sighash. Values are range-checked integers, and their sum telescopes along the links.

*Supply.* The commitment of an input or an opened note opens as it did in its creator's witness, so it has the value given at creation, and its leaf opens to the amount that consensus put there. A mint is worth that amount alone. By rule 4 the fee is at most the value from which it is deducted, so a transaction lowers the worth of the unspent notes by $pv+\phi$, as it does the pool. Two spends of one note have one nullifier, which is recorded only once. ∎

Each step compares two calls, so a failure names at most two witnesses, as Theorem 4 requires. It remains to turn key proofs into approvals.

**Lemma 6 (spend authority from collisions).** Let keys be uniform, let a device use a key only to compute its digest and as the witness of its key proofs, and let these proofs be simulated. Suppose that an approval check counts a filler, or an honest, unrevealed key for which no approval of this sighash and scope is logged. Then the witnesses give a collision or the key itself. The latter has probability $H\le 2^{-373}$ for up to $2^{127}$ keys.

*Proof.* Suppose first that the key proof shares its first query with a simulated one. Then its sighash is logged, and its port is the logged blinded key, unless the first digest collides at time $T$. The cell opens that port to something other than the logged key digest and scope, which is a collision, or else it counts a filler equal to that digest, whose two calls have different tags and so collide.

Otherwise the key proof has a witness. Barring a collision, this opens the blinded key to the same key digest as the cell does, and so holds a preimage of that digest under the tag for keys. For a filler, this collides with the call that the opening shows. For a key, the preimage either is the key or collides with it.

The key is 128 uniform bytes, and while unrevealed it is read only for its 64-byte digest. Given the digest, a guess at it succeeds with probability at most $2^{512}\cdot 2^{-1024}$ on average, as in the proof of Theorem 4 of [the companion page](ledger-theorem-no-oracle.md). Only the key proofs of the transaction that the main run names can be among the two witnesses, and there are at most $2^{12}$, two for each of at most $2^{11}$ cells (Appendix E). The finder's reruns read each key only through its digest, and its test for a hit does not steer them. So $H\le 2^{127}\cdot 2^{12}\cdot 2^{-512}$. ∎

**Theorem 7 (composition).** Let the cell and key proofs have properties (1) and (2), and let Assumption (consensus) hold. Let devices have independent seeds, at most $2^{127}$ keys in all and no faults, and let corruption be static. Let a device derive its keys, and the randomness of each approval, from its seed at distinct inputs of the PRF, where the input for an approval names the key and the parameter set, and holds the sighash, the scope, the session secret, any fresh bytes and a digest of the device's program, which is deterministic. Let it use a key only as in Lemma 6, and release nothing of an approval before it has asked all the oracle queries of that proof. With the derived values taken as uniform, let the salts and later nonces of a key proof be independent of each other, of its masks and of all other randomness, with distributions that do not depend on the witness. Then the probability of inflation, double spending or theft is at most the sum of:

- the probability of guessing a device's seed or randomness;
- the error of simulating the devices' proofs, which includes the advantage against $h$ as a PRF under many keys (Appendix E bounds this error, using Lemma 7 of [the companion page](ledger-theorem-no-oracle.md));
- the probability, in the main run, of a guessed answer of the oracle, or of a collision in the oracle, in 32-byte values, or in first or last digests;
- the block proof's error $\kappa$, which bounds the probability that its reader fails;
- the terms displayed in Theorem 4, where a finder's time includes its tests and decoding on every run.

*Proof.* First bound, in the real game, the probability that the reader fails, or that a 32-byte name given by the oracle collides or is used before it is queried. From here on we follow the event that the attacker wins and none of this happens. Replace the values derived from seeds by uniform ones, and then simulate the devices' proofs. The event can be decided from the main run, reader included, so both steps take the time of that run, at most $2T$. Exclude collisions of short values in the main run; those of 64-byte values are among the collisions that Theorem 4 pays for.

Now take any witnesses. If they give no collision and no honest key, Theorem 5 excludes inflation and double spending. Under static corruption every honest key is unrevealed. So by Lemma 6, a run of actions counts no filler, and each honest key that it counts has a logged approval. That approval has the range's scope, and so is for every spend in the run. The counted keys lie at distinct leaves among the first 15 of the policy, and in an honest policy these belong to distinct members. So a spend under an honest policy is covered by approvals, in the sense of C.3 of [the cell design](cell-design.md), which excludes theft. This is the hypothesis of Theorem 4. For inflation and double spending alone, give the devices to the attacker and skip the two replacements. ∎

The condition on salts and nonces is needed: without it, a body can show the key. Theft is judged against the device's log, so users must check what the device displays. The game concerns notes only, and transparent coins rest on their own signature scheme.

*Sketch of the extensions.* Loss is excluded because the sighash fixes what the device displayed, and burning because recording an honest nullifier needs covering approvals and the pool backs every unspent note. The step *Names* of Theorem 5 excludes worthless receipts, and payer proofs follow by the same steps on a tagged sighash.

For adaptive corruption, label each approval check by the key that its cell opens, and loop only on reruns that leave that key unrevealed. The weights of the labels sum to at most one, and the labeling adds small terms to the bound. Compare Lemma 9 of [the companion page](ledger-theorem-no-oracle.md). This sketch needs the devices' fresh random bits to stay hidden. If they can be replayed, then either corruption is static or the victim is guessed in advance, at a loss of up to $2^{15}$ for shared accounts.

### The short block proof's reader

The next lemma is one level of Lemma TK of [the short block proof](../short-proofs/short-block-proof.md), in notation of its own. The data is encoded as $N$ symbols $s_y$ of a Reed–Solomon code of dimension $k$. The prover commits to $\tau$-bit tags $G(y,s_y)$, receives a uniform linear fingerprint $u$ that maps a symbol to $f$ bits, and proves the fingerprinted codeword. It then sends the symbols at $t$ random positions in the clear, and proves their tags and values. Let $L$ be the log of tag queries $(y,s)$ asked before $u$. The reader keeps those that match the fingerprinted codeword, erases any position at which two survive, and decodes.

**Lemma 8 (reading data under a concrete tree).** Let the data and its tags be fixed before the fingerprint, let $u$ be linear over the field of the code, and let the reader hold the true fingerprinted codeword. For any integers $e,x\ge0$, the reader fails with probability at most the inner proof's error plus

```math
\frac{\vert L\vert\,2^{-f}}{e+1}+\Pr[\mathrm{Bin}(N,2^{-\tau})>x]+\Big(\frac{k+e-1+x}{N}\Big)^t,
```

where the first two terms are counted once per query for a fingerprint, and the third once per query for positions.

*Proof.* A wrong logged pair survives with probability $2^{-f}$. By Markov's inequality, the first term bounds the probability that more than $e$ survive. A true symbol that was not logged has a fresh tag, so the second term bounds the probability that more than $x$ of these match the committed tags.

Suppose that fewer than $k+e$ true symbols were logged. Then the third term bounds the probability that the true symbols at all $t$ positions have matching tags. If one does not, either a check of a tag fails or a false linear claim enters the inner proof. And if $k+e$ true symbols were logged, the wrong survivors erase $e'$ of them and cause $e''$ errors elsewhere, with $e'+e''\le e$. The true symbols that remain outnumber the errors by at least $k$, so decoding succeeds. ∎

The fingerprinted codeword is shorter than the data, and the reader gets it in the same way. The hypothesis that the data is fixed beforehand comes from the short block proof's Theorem S, under its hypotheses. It fixes each tree under $h$ by its most likely openings, and charges any deviation to a finder of collisions.

### Hidden signatures

Here the cell verifies signatures in its circuit, each on a tagged, injective encoding of the sighash and a scope, which devices sign only as an approval. Each run of actions has a fresh encryption key, a further field of the state, which rule *Switch* sets, rule *Close* clears with the policy, and the links carry. Every action has a port that holds the key of its run, encrypted under the nullifier secrets of the note that the action spends. Each approval check has another port, which holds its scope $sc_a$ and its signature encrypted under the run's key. To encrypt is to add a pad that $h$ derives from the key, the kind of port and the action's index in the transaction. An action has one approval check, and so one port of each kind, so no two ports of a transaction share a pad. The scope is included because a forgery must come with its message, and nothing else outside the witness reveals it.

**Assumption (signature cell).** Take the cell relation of Appendix E, with these ports and the signature check in place of the blinded keys. The oracle proof for this relation has the shape, digests and queries of the setting above, and properties (1) and (2), with its errors and lead as parameters. Property (1) includes that the circuit is correct, signature check and all. Its block proof has a reader, which returns bodies that pass their checks and meet the ties for nullifiers and links, except with an error that is a further parameter.

**Theorem 9 (signatures encrypted under the victim's key).** Suppose that Assumptions (consensus) and (signature cell) hold, that nothing is cut, that devices have independent seeds and no faults, and that corruption is static. Let a device derive its keys and its signing randomness from its seed at distinct inputs, where the input for a signature names the key and holds the message and any fresh bits. Let every build of the device's program compute the same signature from the same key, message and randomness. Then theft is bounded as in Theorem 7, with the simulation error and $H$ replaced by two terms at the time of the main run, at most $2T$. One is the advantage against these derivations as a PRF under many keys. The other is the number of keys times the EUF-CMA advantage against the signature, at the main run's number of signatures.

*Proof.* The event supplies an opening of an honest note. With it, decrypt the key at that note's action, then the ports of the transaction's approval checks under that key, and test each result against the honest keys of the note's policy. A valid signature under an unrevealed key, for which no approval of this sighash and scope is logged, is found in the main run. Once the derived values are replaced by uniform ones, it is a forgery against one of the keys. The reduction guesses which, and answers a repeated input with the signature that it stored.

If there is none, the event can still be decided from the main run, and a finder that holds all the seeds applies Theorem 4. Barring a collision, the spender's witness has the nullifier secrets of the opening, and so the key that we read. The links carry that key through the run of actions, so each approval check of the run has the scope and signature that we read, under the public key behind the leaf that it counts. That leaf is the digest of the public key under the tag for keys, so it is no filler. Hence every honest approval that the run counts is logged. ∎

The circuit computes the signature's hash, so the EUF-CMA term is for the scheme with its concrete hash, and a proof that models this hash as a random oracle does not bound it. In outline, loss and burning follow as before.

The encryption has a price in privacy. A full viewing key and the body together show the signer, the scope and the signature, so members of the account, former hosts and provers can read all three.

## Appendix C: Parameters

The four sets differ mainly in how many columns a proof opens, how much it grinds and how long its digests are. More columns make a lucky last challenge rarer, longer digests pay for the rewinding, and grinding helps with both.

| | 100-bit set | 112-bit set | 120-bit set | 124-bit set |
| --- | --- | --- | --- | --- |
| Cell proof: columns opened | 14 | 16 | 17 | 18 |
| Cell proof: grinding bits, by round | 16, 16, 16, 20 | 16, 16, 16, 20 | 16, 16, 16, 20 | 19, 17, 17, 21 |
| Key proof: columns opened | 23 | 25 | 26 | 27 |
| Key proof: grinding bits, by round | 0, 0, 0, 8 | 6, 6, 9, 10 | 6, 6, 8, 10 | 13, 13, 13, 13 |
| Stub bytes per cell, long digests | 591 | 649 | 697 | 716 |
| Stub bytes per cell, short digests | 316 | 350 | 380 | 388 |
| Bits, long digests and long block proof | 101.2 | 112.2 | 120.1 | 124.5 |
| Bits, long digests and short block proof | 101.1 | 112.2 | 120.1 | 123.8 |
| Bits, short digests and long block proof | 100.0 | 111.8 | 120.4 | 124.3 |
| Bits, short digests and short block proof | 99.9 | 111.8 | 120.3 | 123.9 |

The bits are for TurboSHAKE256, rounded down. For long digests [we compute](../../code/systems/end-to-end-theorem/bound.py) the bound of this page. For short digests [we compute](../../code/systems/end-to-end-theorem/margins.py) the companion theorem's bound, which does not cover cuts, with Lemma 10 of [its supplement](ledger-theorem-extractor.md) for the short block proof. By that bound, stubs of 318 and 352 bytes reach 100 and 112 bits under both block proofs. The cell design quotes the work at which its bound reaches 1, rather than 1/2. That convention would add 0.5 to 0.8 bits to the rows for long digests.

A cell's on-chain bytes are the cell design's 2,250, plus 32 for each of the two wider commitments and 32 for the wider address in the sender's record, less a 16-byte salt, plus the stubs.

With long digests the margins over the targets are thin, and with the short block proof the 124-bit set falls just short. If the other steps cost 3 units in Assumption (undo cost), instead of 2, the 112.2 bits become 112.0, and at 8 units they become 111.4. One more byte in each digest, or 12 per cell, restores them. [The companion theorem](ledger-theorem-no-oracle.md) replays the attacker instead, and its work for a collision is the birthday level over $\sqrt2$ rather than 2. It gives the first three sets the same 101.2, 112.2 and 120.1 bits under the long block proof. If steps other than queries replay five times slower, [these fall](../../code/systems/ledger-theorem-no-oracle/replay_cost.py) to 100.8, 111.9 and 119.8, by the method of the same Lemma 10.

Commitments could be a little narrower than 64 bytes. By the companion's bound, with long digests and the long block proof, [the least widths](../../code/systems/end-to-end-theorem/variants.py) that meet the four targets are 54, 59, 63 and 63 bytes. For supply integrity alone they are 51, 57, 61 and 62, and Section 1 of the supplement lowers these by rewinding at the last challenge.

### The short block proof's parameters

The short block proof has three shapes, with round errors of about $2^{-106}$, $2^{-118}$ and $2^{-128}$ after grinding. The 120- and 124-bit sets share the last, which is the 128-bit shape of [its page](../short-proofs/short-block-proof.md). The table gives them for 1,024 slots, in the notation of that page.

| | 100-bit set | 112-bit set | 120- and 124-bit sets |
| --- | --- | --- | --- |
| Grinding bits after a root; after a hidden word; at positions | 16; 0; 20 | 18; 0; 20 | 22; 8; 22 |
| Opening, level 0: columns opened, of $n_0$ | 272 of 557,056 | 288 of 589,824 | 304 of 622,592 |
| Opening, pinned level 1: columns opened, of its length | 21 of 43,008 | 24 of 49,152 | 26 of 53,248 |
| Keel: rows $J$; symbols sent, by level | 6; 88, 44, 30, 23, 16 | 7; 100, 50, 34, 26, 18 | 7; 108, 55, 38, 30, 23 |
| PP: $k$, $r$, $`A^{*}`$, positions | 2,304, 543, 3,861, 21 | 2,816, 667, 4,338, 25 | 3,072, 737, 4,591, 28 |
| PP: bytes in a node | 28 | 32 | 32 |

PP grinds 22 bits before its positions. Apart from pins and positions, every round has an error $d/2^{128}$, counted as in Theorems S and FC there, and grinds as many bits as bring it to the shape's round error. [A script](../../code/systems/end-to-end-theorem/short_block.py) lists the parameters for every power of two from 64 to 8,192 slots, with cuts allowed and PP as in the table, and evaluates the quantities in Theorem S. The bits above take the worst value of each over these sizes, with $Q=T$ and $T_1=2T$. No round grinds more than 23 bits. In the two larger shapes the prototype grinds only 17 bits before the positions of level 1, which still meets the round error.

### Further hypotheses

Besides the hypotheses in the main text, the figures assume the following.

- Each role of $G$ is an independent oracle.
- The chain has fewer than $2^{24}$ blocks, and validators keep the full set of nullifiers.
- A key proof's Merkle leaves hide their columns, and its first digest is unpredictable. Simulation needs both (Appendix E).
- A device's screen is honest, and its firmware is one of a fixed set of constant-time builds.
- A device's seed, the salts of a key proof's leaves and the random part of its first nonce (Section 3(f) of [the supplement](ledger-theorem-extractor.md)) have 32 bytes. Each costs a device at least one step, so we charge at most $2T^22^{-256}$ for guessing any of them. With 16-byte seeds on $n$ devices, the first term of Theorem 7 would be about $nT/2^{128}$, which reaches 1/2 at $T=2^{107}$ for $n=2^{20}$.

We take the advantage against $h$ as a PRF from the claim of [Bertoni et al.](https://eprint.iacr.org/2023/342) for TurboSHAKE256: in a single-stage game, an attack with $N$ calls does at most $N^2/2^{513}$ better than against a random oracle, unless it exploits the function's short description. For SHAKE256 we assume the same bound. The claim does not depend on where a key sits in the input. An argument for privacy would need that, since some of our calls put their key after known slots.

If a chain admits more than one parameter set, the weakest determines the bound on supply integrity for the life of the pool.

### Notes on the cost table

The device works in two passes, and its figure counts both. The first pass asks all the oracle's queries and sends nothing, as Theorem 7 requires. At the 99th percentile of grinding, the 100-, 112- and 124-bit sets take 561, 642 and 1,561 million cycles.

The wallet's time is for the cell proof and one filler key proof. The table is for full batches of 1,024 cells, aggregated once, and aggregation includes the check of each cell on arrival. A block prover that keeps aggregating a growing set of pending cells proves each of them again, whereas the cell design merges finished proofs. Small batches save few bytes: a short block proof for 64 cells still takes 67 kB at 112 bits.

The cell design merges at 9 ms per cell in batches of 512, and we add about a second for the last merge and the block proof. Its check of a block is scaled from [blocks of 256 and 511 cells](../../code/shared/cell-prototype/times.out), and includes the ledger's updates. Ours counts only the challenges and the block proof.

### The wider variant

Near 124 bits, the block proof's error and the 32-byte values begin to limit the bound (Appendix D). The wider variant has 34-byte nullifiers, and all the names in its statements have 64 bytes. It allows at most $2^{100}$ keys and approvals. Its proofs build their oracle only from BLAKE2b, whose chaining value and output have 64 bytes. Its long block proof grinds four more bits per round and has 34-byte tree nodes, and accordingly we assume an error of about $T2^{-132}+5T^22^{-272}$. The bound needs all of these choices from the first block on.

The cell and key proofs open as many columns as in the 124-bit set, and we assume that set's round errors. They grind more in total, and their stubs take 750 bytes per cell.

| | Grinding bits, by round | Digest bytes, by round |
| --- | --- | --- |
| Cell proof | 22, 15, 16, 20 | 60, 61, 61, 60 |
| Key proof | 14, 12, 14, 12 | 62, 64, 64, 64 |

By the companion's bound, [we compute](../../code/systems/end-to-end-theorem/variants.py) 127.5 bits. A device that grinds about twice as long (16, 11, 13 and 12 bits, on digests of 61, 62, 62 and 62 bytes) would bring this to 128.1. Our emulated device [takes](../../code/systems/end-to-end-theorem/key-proof/run.out) 1,532 million cycles for that grinding, in place of 1,079, though its oracle is BLAKE3 and not the variant's BLAKE2b. Leaving the names, the block proof's nodes or the nullifiers at 32 bytes [would cost](../../code/systems/end-to-end-theorem/margins.py) 0.9, 1.2 or 1.3 bits. Any other value left at that width would cost 0.3 bits if the oracle makes it, and 1.3 if $h$ does. These figures are for the shielded pool's supply integrity and spend authority. They do not extend to the transparent pool's keys, headers, privacy, the recovery of notes, or moving a transaction to another anchor.

## Appendix D: Why it has this shape

Three limits explain the design's main costs. The first two apply to restricted classes of proofs and reductions, and come from Section 6 of [the companion page](ledger-theorem-no-oracle.md). They concern *critical* rounds, in which a prover with no witness would always be accepted if it saw the challenge before fixing its message. Rounds 3 and 4 of the cell and key proofs test a message at just one point or a few positions, and we show below that they are critical. We have no such limits for rounds 1 and 2.

1. **Stubs stay on chain (a sketch).** Whoever supplies a critical challenge in place of $G$ can forge, and our circuits cannot vouch for an answer of $G$. So for each proof that its prover makes alone and sends in one message, a validator must ask the critical queries itself. It needs the stub for that, and its work is linear in the number of proofs.
2. **Digests are long.** Take an idealized digest in a critical round, and a black-box reduction to finding $K_i+1$ of its preimages. To prove $\lambda$ bits, the reduction needs a digest of about $2\lambda-b_i$ bits, less at most $\log_2K_i+6$ (Proposition 1 there, and the list after it). In the cell proof's third round at 112 bits, $2\lambda-b_i$ comes to 26 bytes, and our short digest has 28. A reduction to ordinary collisions at the birthday level needs about twice the length, and our long digest has 53 bytes.
3. **Our bound stops near 124 bits.** Let nullifiers, the names in statements and the block proof's tree nodes have 32 bytes, and let the block proof's rounds have error $2^{-128}$. Then $\kappa+\beta$ alone [reaches 1/2](../../code/systems/end-to-end-theorem/variants.py) at 124.0 bits for the short block proof and 125.0 for the long one, even with 64-byte digests. No amount of grinding in the cell and key proofs gets past that.

To see that rounds 3 and 4 are critical, let a prover commit to the zero oracle and send $\mathsf{g}=z_1=z_2=0$, in the notation of Appendix E. If it knows the third challenge $\xi$ early, it sends $P=\mathrm{pub}+(\mathrm{pub}/\xi)Y$, which vanishes at $\xi$, and then $z_3=0$ (Section G of [the page on batching across provers](../recursion/cross-prover-batching.md)). If it knows the last challenge early, it sends $P=\mathrm{pub}$, and interpolates a $z_3$ that satisfies (V0) and vanishes at the opened positions. There is room for both, since (V0) reads $z_3$ only modulo a polynomial with no root in $B$. That takes 256 of its 768 coefficients in the cell proof, and 128 of 288 in the key proof. Either way the prover is accepted whenever the challenges are valid. An honest prover also has to try another nonce when a challenge is invalid, so we count validity as part of grinding.

## Appendix E: The two oracle proofs and the long block proof

Appendix B needs three things from the proof systems: properties (1) and (2), a simulator for key proofs, and a bound on the block proof's error $\kappa$. Here we supply them for the cell proof, the four-round key proof and the long block proof. All three adapt protocols from [the page on batching across provers](../recursion/cross-prover-batching.md), or *the batching page* for short, and we use the notation of its Sections D and E.

So $F=\mathrm{GF}(2^{128})$, $q=|F|$, $f=128$ and $B=\mathrm{GF}(2^{16})$, and $p$ is the Keccak permutation of $h$. Both oracle proofs have four rounds, and $r\ge 1$ now denotes a degree, with $R=16r$. An *instance* consists of the statement, the ports and, for a cell, the table of roots. It is fixed before the first challenge. Other letters are local to a subsection; in the key proof, for instance, $\kappa$ is a challenge.

### The relations

A cell sees only two actions, but balance and approvals concern the whole transaction. So we read a transaction as a small state machine, which takes one step per action. A cell opens its incoming link to a state, takes two steps, and commits to the result in its outgoing link.

For example, let a two-of-three account spend two notes in one cell. The first action opens a range and starts a run of actions, with two approvals owed. Its approval check counts the policy's first key, which leaves one owed. The second action counts the third key and closes the range, which it may do only when nothing is owed. Within a run of actions, keys are counted in increasing order, so none counts twice.

Each leaf of the note tree has an *amount*. For the first cell of a transaction this is the fee, which is deducted from the first note in the leaf. For other cells it is zero. For a mint it is the issued value, and the leaf's second entry is the mint's position.

**Cell relation.** The statement holds the cell's index $i$ among the transaction's $n_c$ cells, an anchor height $H$, the fee $\phi$, the public value $pv$, the name of the table of 512 roots, the sighash, two nullifiers and two commitments. The validator builds it, and tests that $`i<n_c\le 2^{11}`$, $`H<2^{32}-64`$ and $`\phi,|pv|<2^{51}`$. The ports are two wide nullifiers, two blinded keys and two links.

The incoming link opens to a state with these fields:

- a policy $pol$ and a running value $`u<2^{63}`$;
- a scope $sc=(lo,hi,D,cap)$, which gives the first and last actions of the range, the deadline and the fee cap, in 12, 12, 32 and 51 bits;
- a bit $open$, which is set inside a range;
- a byte $need$, the number of approvals owed, and a byte $last$, which marks the last key counted.

For $j=0,1$, action $a=2i+j$ has four control bits in the witness: $side$, $mint$, $sw$ (start a new run of actions) and $act$ (count an approval). The following rules hold over the integers, in order.

1. *Note.* The witness has a policy $pol_a$ of the ledger's scheme with threshold $1\le t_a\le 15$, an owner, an address key, a commitment of value $v$, and a leaf with amount $amt$ and mint bit $mint$ that holds this commitment at $side$. Together they give wide nullifier $j$. If $mint=1$, then $side=v=0$ and the note is worth $val=amt$. Otherwise $`val=v-(1-side)\,amt\ge 0`$.
2. *Path.* Either $val=0$, or the leaf hashes up 29 levels to an entry of the table.
3. *Output.* Commitment $j$ of the statement opens with nullifier $j$ and a value $v'$.
4. *Scope.* Blinded key $j$ opens to a scope $sc_a$ and a key digest $ak'$. If $open=1$, then $sc_a=sc$. Otherwise $sc_a$ has $lo=a$, and $sw=1$. In either case $sc_a$ has $a\le hi$ and $H+64\le D\le H+1216$, and if $a=0$ it has $\phi\le cap\le v'$.
5. *Switch.* If $sw=1$, then $need$ must be 0; it becomes $t_a$, and $last$ becomes 0. Otherwise $pol_a=pol$.
6. *Count.* If $act=1$, then $ak'$ is leaf $idx$ of the tree of $pol_a$, with $`last<idx+1\le 15`$ and $need>0$. In that case $last$ becomes $idx+1$, and $need$ falls by one.
7. *Close.* If $a=hi$ in $sc_a$, then $need$ must be 0, and $open$, $sc$, $pol$ and $last$ become 0. Otherwise $open$, $sc$ and $pol$ become 1, $sc_a$ and $pol_a$. In either case $u$ becomes $u+val-v'$, which must lie in $[0,2^{63})$.

The outgoing link opens to the final state. Values are hashed as in Appendix A, and each call has its tag, a 51-bit word in range, and zeros in its unused slots. At the two ends of a transaction the links have zero salt and zero fields, except that $u=2^{62}-pv$ at the start and $u=2^{62}$ at the end. So over a transaction, the differences $val-v'$ sum to $pv$.

**Key relation.** The statement is the sighash, and the port is $rk$. A witness is a pair of 1,600-bit Keccak states $In_1,In_2$, each read as 25 words of 64 bits. In both, word 16 is the constant that holds the call's 51-bit word, tag and padding, and words 17 to 24 are zero. Words 8 to 15 of $In_2$ equal words 0 to 7 of $p(In_1)$, and words 0 to 7 of $p(In_2)$ equal $rk$. So $In_1$ holds $sk$, $In_2$ holds $\alpha$, the scope and the key digest, and $rk=h(\alpha,\text{scope},h(sk))$.

### The value $`E^{*}`$ and the decoder

Both proofs follow the *row proof* of Section D of the batching page. The witness's bits are packed into *rows*, which are polynomials over $B$ of degree below $k$. Each row is made of several binary polynomials of degree below $m$, its *components*. The bits must satisfy quadratic *gates* and affine *glue equations*. The prover sends four messages.

1. The oracle holds the rows $`U_1,\ldots,U_{w_0}`$ and a mask $U_0$, evaluated at $\ell$ points, with one column for each point. The mask is a uniform polynomial over $\mathrm{GF}(2^{64})$ of degree below $k+r$.
2. The polynomial $\mathsf{g}$, of degree below $k+r$, is $U_0$ plus a combination of the other $U_i$. The first challenge supplies the multipliers, which are polynomials over $\mathrm{GF}(2^{64})$ of degree at most $r$.
3. The Laurent polynomial $P$ has a random combination of the gates and glue equations in its constant term. For a witness this term has a public value $\mathrm{pub}$, which the verifier fills in.
4. Three more combinations of rows, $z_1,z_2,z_3$, tell the verifier what $P$ should be at the third challenge $\xi$.

The verifier checks that value of $P$, by the equation called (V0) there. It also checks $\mathsf{g},z_1,z_2,z_3$ against each opened column, and we call these the *four identities*. The check in property (2) is the first identity, the one for $\mathsf{g}$.

The second message ties the prover to one candidate for its rows, though the candidate may consist of fractions with a small common denominator. Let $S$ be the set of positions whose columns pass the first identity, and fix a threshold $`a^{*}\ge k+3r`$. Suppose that $`|S|\ge a^{*}`$, and that there are polynomials $\Delta\ne 0$ and $P_i$ over $B$ such that, for all $i\ge1$,

```math
\deg\Delta\le r,\qquad\deg P_i<k+r,\qquad\Delta U_i=P_i\ \text{on}\ S.
```

Then the fractions $\phi_i=P_i/\Delta$ are unique, because cross-multiplying two solutions gives a difference of degree below $k+2r$ that vanishes on $S$. Expand their components as series at 0, and let $`w^{*}`$ consist of coefficients $0$ to $m-1$. The value $`E^{*}`$ is read from the bits $`w^{*}`$. If $S$ is smaller, or there are no such fractions, $`E^{*}`$ is a failure symbol. Either way it is fixed by the instance, the oracle, the first challenge and $\mathsf{g}$.

The extractor holds only some of the columns, and a few may be bad. It recovers the fractions by Berlekamp–Welch decoding, in which the bad positions become roots of the denominator.

**Lemma (decoder).** Property (2) holds with lead $d=k+2r$.

*Proof.* Take $N$ columns $u$ at distinct positions, of which $e$ are bad, with $N\ge k+2r+2e$. Put $j=\lfloor(N-k-2r)/2\rfloor\ge e$. Solve the linear system $`\Delta'u_i=P'_i`$ at these points, with $\Delta'\ne 0$, $\deg\Delta'\le r+j$ and $`\deg P'_i<k+r+j`$.

A solution exists, because the good points lie in $S$: multiply $\Delta$ and the $P_i$ by the polynomial that vanishes at the bad ones. For any solution, $`\Delta P'_i-\Delta'P_i`$ has degree below $k+2r+j$, and vanishes at the $N-e\ge k+2r+j$ good points. So $`P'_i/\Delta'=\phi_i`$. ∎

Two conventions serve the proofs of property (1). First, for strata of sizes $n_1,\ldots,n_t$, put $\mathrm{cov}(a)=(a/t)^t/\prod_jn_j$. By the inequality of means, this bounds the probability that all $t$ opened positions fall in a fixed set of at most $a$ points. Second, the verifier rejects certain challenges as *invalid*, so these lie in no bad set. After a bad or invalid challenge, we take the second and third bad sets to be empty.

### The cell proof

The cell proof is the row proof with $\ell=2^{16}$, $m=256$ and $k=512$, and three additions.

- Glue equations may read the ports as constants, and the table of roots as coefficients.
- The strata are the subtrees at nodes $t,\ldots,2t-1$ of the Merkle tree, numbered in heap order from 1 at the root. Their sizes may differ by a factor of two, so $t$ need not divide $\ell$.
- The ports are hashed with the top of the tree.

The gates apply to rows called *lanes*, each of which holds the states of four calls in one Keccak round. With TurboSHAKE256, the 84 calls fill $m_1=252$ lanes. There are 26 gates in two packs, 25 for the round map and one for other products. The remaining parameters of Section D are $m_Q=269$, $w_0=576$ and $r=93$.

The glue consists of at most 1,024 equations, each on words of at most 512 bits. Let $e_1,\ldots,e_4$ be the digits of an equation's number in base 8, lowest first. Its bit $j$, counted from 0, is weighted by the monomial $`\vartheta_1^{1+e_1}\vartheta_2^{e_2}\vartheta_3^{e_3}\vartheta_4^{e_4}\vartheta_5^{\,j}`$ in five challenges, so the degree is at most $`d_{\vartheta}=534`$.

The last step of *Path* shows why the table enters as coefficients. We want to select one of 512 public roots without revealing which. If we write the index in unary, the selected root is a sum of public differences, and so it is linear in the hidden bits. The products below go to the gate for other products.

**Lemma (table row).** Let bits $`y_0,\ldots,y_{511}`$ satisfy $`y_e(1+y_{e-1})=0`$ for $e\ge 1$. Let $`y_0\,o=\sum_ey_e\delta_e`$ over $`\mathbb{F}_2`$, where $\delta_0=tab[0]$ and $\delta_e=tab[e]+tab[e-1]$. Then either $y_0=0$, or $o$ is an entry of the table $tab$.

*Proof.* The bits are $a$ ones followed by zeros. If $a>0$, the sum telescopes to $tab[a-1]$. ∎

The circuit takes $o$ to be the top of the path, and adds $`(1+y_0)\,val=0`$. We leave the rest of the circuit as a parameter of the protocol. A *layout* is any choice of gates and glue equations of the shape above that reads none of the random values that hide the witness (the tails, masks and pads of Section D).

**Assumption (correct cell circuit).** Take any statement that passes the validator's tests, any table and any ports. Bits that satisfy all the gates and glue equations of the layout in use define a witness of the cell relation, by a fixed efficient reading. Conversely, every witness extends efficiently to such bits for the same instance.

**Theorem (cell proof).** Let Assumption (correct cell circuit) hold, and put $`a^{*}=\max(k+3r,\,k+2f+r)`$. The cell proof has property (1), with $\varepsilon_1,\varepsilon_2,\varepsilon_3$ as in Theorem D1 of [the batching page](../recursion/cross-prover-batching.md) and $`\varepsilon_4=\mathrm{cov}(a^{*}-1)`$. It has property (2) with $d=k+2r$. For $t\le 32$, valid challenges and a witness, the verifier's view is uniform among those that pass its checks.

*Proof.* The first bad set is the exceptional set of Fact 1 there, outside which the fractions exist whenever $`|S|\ge a^{*}`$. If they exist and $`w^{*}`$ violates a gate or a glue equation, the second and third bad sets are those in the proof of Theorem D1. Otherwise they are empty. That proof needs only three things of the glue: its errors are bits fixed before the second challenge, their monomials are distinct and nonconstant, and its weights read only coefficients $0$ to $m-1$. These hold here, since the instance precedes the first challenge.

If fewer than $`a^{*}`$ columns pass all four identities, the last bad set consists of the accepted challenges, which have density at most $`\mathrm{cov}(a^{*}-1)`$. Otherwise it is empty. So on an accepted transcript with no bad challenge, at least $`a^{*}`$ columns pass and (V0) holds. Then the fractions exist, and by the last step in the proof of Theorem D1, $`w^{*}`$ violates nothing. The assumption makes $`E^{*}`$ a witness.

The claim about the view is Theorem D2 there. Its proof does not use the sizes of the strata, and needs of the glue only that it reads no tail, mask or pad. ∎

### The key proof

The key proof covers only two calls of $h$. Its circuit is small enough to write out, so we need no assumption about it. The protocol is the row proof with shorter rows, which have 16 components where Section D interleaves 32. In the notation there, put $\mathsf{T}=X$ and $k=m=160$.

Take the basis of $B$ with $e_0=1$ and $`e_u^2+e_u=e_{u-1}`$. Then $e_0,\ldots,e_3$ span $\mathrm{GF}(16)$, and since $`e_0,\ldots,e_{14}`$ have trace zero, the trace of an element is its coordinate 15. A fraction $\phi=\sum_ue_u\phi_u$ has components $`\phi_u\in\mathbb{F}_2(X)`$, and the read-out map of Section D becomes $`\mathrm{rd}(\phi)=\phi_{15}`$. Lemma 4 there, which explains what $z_1,z_2,z_3$ tell the verifier, holds with the power of $X$ in part (b) dropped. This is because the dual basis $`e_u^{*}`$ has $`\mathrm{Tr}(e_u^{*}e_{u'})=1`$ for $u=u'$, and 0 otherwise.

**Rows.** A Keccak state of $5\times5\times64$ bits fills exactly ten components. With $\epsilon=z\bmod 2$, bit $(x,y,z)$ is coefficient $j=32y+\lfloor z/2\rfloor$ of component $\langle x,\epsilon\rangle=6+2x+\epsilon$, where $x$ is read modulo 5. The prover commits to the following rows:

- one lane for each round of each call, holding the state just before the round's quadratic map $\chi$ ($m_1=24$ lanes for TurboSHAKE256, or 48 for SHAKE256);
- two rows $O_1,O_2$ for the outputs of the calls;
- rows for the quotient polynomials that show the gates to hold in every lane, with the $m_Q+1=3\lceil(m_1+1)/3\rceil$ coefficients of each stored bit by bit in components 4 to 15;
- 11 rows for each of the *pads* $S_1,S_2$, which hide $P$;
- filler rows.

A pad uses components 4 to 15 of its rows. These 132 components carry fixed weights $\omega_a$ that span $F$, and they are uniform, except that in $S_1$ coefficient 0 is zero. In all the rows above, components 0 to 3 are a uniform *tail* that no gate, glue equation or weight reads, and unused components are zero.

Last come the masks. The rows $N_1,N_2,M_1,M_2,M_3$ are uniform, and $M'$ is uniform with component 15 zero. That makes $w_0=92$ rows, or 156 for SHAKE256. All of them enter $\mathsf{g}$, which is masked by $U_0$ as above.

**Gates.** Along five bits $b_x$ with the same $y$ and $z$, Keccak's quadratic map is $`\chi(b)_x=b_x+b_{x+2}+b_{x+1}b_{x+2}`$. So one gate per component is enough. There are ten gates $A_gB_g+C_g(l,j)=0$, indexed by $g=(x,\epsilon)$, and each applies at every lane $l$ and coefficient $j$. They form one pack, with $`\mathbb{F}_2`$-independent weights $\beta_g\in B$.

The factors $A_g$ and $B_g$ are components $\langle x+1,\epsilon\rangle$ and $\langle x+2,\epsilon\rangle$. The term $C_g(l,j)$ is the sum of components $\langle x,\epsilon\rangle$ and $\langle x+2,\epsilon\rangle$ at $(l,j)$, and of the matching bits of the round constant and the round's output. With $L$ the linear layer of a round, that output is $L^{-1}$ of the next lane. In the last round of call $c$, it is $O_c$.

**Glue.** Let $In_c$ be $L^{-1}$ of the first lane of call $c$. The glue says that words 16 to 24 of both inputs are the constants, that words 8 to 15 of $In_2$ are words 0 to 7 of $O_1$, and that words 0 to 7 of $O_2$ are $rk$. The error bits of the first two kinds form 52 groups of 32, and those of the third form 4 groups of 128. With challenges $\vartheta$ and $\tau$, and a basis $`\omega'_i`$ of $F$, they combine into

```math
\mathrm{Gl}=\sum_{e=1}^{52}\vartheta^e\sum_{i<32}\tau^i\,err_{e,i}+\sum_{e=53}^{56}\vartheta^e\sum_{i<128}\omega'_i\,err_{e,i}.
```

**Lemma (key rows).** Bits satisfy all the gates and glue equations exactly when $(In_1,In_2)$ is a witness of the key relation, and the lanes and outputs are those of its two calls.

*Proof.* The gates of a lane say that the round's output is $\chi$ of the lane plus the round constant. Since $L$ is a bijection, this gives $O_c=p(In_c)$. The glue is the rest of the relation. ∎

**Protocol.** The four steps, the four identities, (V0) and the argument for completeness are those of Section D. The second challenge is $(\zeta,\tau,\kappa,\gamma,\vartheta)\in F^5$. Here $\zeta$ combines the lanes into ten polynomials $a_c$, one for each component, and $\tau$ combines their coefficients. The gates have weights $\kappa_g=\kappa\beta_g$, the glue term is $\mathrm{Gl}$, and a further term of $P$ gives the $a_c$ the weights $\gamma,\ldots,\gamma^{10}$. The third challenge $\xi$ gives the points $\theta_1=\tau\xi$ and $\theta_2=1/\xi$ at which the verifier evaluates $z_1,z_2,z_3$, which have degree below $m+f$.

The oracle's domain consists of $\ell\le 8{,}192$ points of $B$ whose coordinates 15, 11 and 7 are 1, 0 and 0, in $t$ equal strata. Challenges are valid if $\tau\ne 0$, $\zeta\notin B$, and both $\theta_1$ and $\theta_2$ have degree 128 over $`\mathbb{F}_2`$.

For zero knowledge, the prover also applies a *rank test*, which reads only the challenge. It refuses to open points $x_1,\ldots,x_t$ unless evaluation at them maps the polynomials of degree below 32 with trace-zero coefficients onto $B^t$. This is a linear map from 480 bits to $16t$. It fails to be onto exactly when some nonzero $c\in B^t$ has $\mathrm{Tr}(\sum_ic_iP(x_i))=0$ for all such polynomials $P$, that is, when $s_j=\sum_ic_ix_i^j$ lies in $`\mathbb{F}_2`$ for every $`j<32`$. The sequences of this form over $B$ are the solutions of the linear recurrence with characteristic polynomial $\prod_i(X+x_i)$, which is $32-t$ equations in $B$. If each of the $2^{32}$ binary sequences meets them as a random one would, the test refuses with probability about $2^{32-16(32-t)}$, which is $2^{-48}$ at $t=27$ and less below. [Samples](../../code/systems/end-to-end-theorem/rank_test.py) at $t=29$ and $30$, where refusals can be counted, agree with the rate for a random linear map.

**Theorem (key proof, knowledge).** Put $`a^{*}=\max(m+3r,\,m+f+r)`$. The key proof has property (2) with $d=m+2r$, and property (1) with

```math
\varepsilon_1=\Big(\frac{w_0}{2^{64}}\Big)^{r+1}\binom{\ell}{m+2r+1}\Big/\binom{a^{*}-r-1}{m+r},\qquad\varepsilon_2=\frac{\max(R+m_1+11,\;m_1+m_Q+m+2r+1,\;87)}{q},
```

```math
\varepsilon_3=\frac{4R+2m+2r+2}{q},\qquad\varepsilon_4=\Big(\frac{a^{*}-1}{\ell}\Big)^t.
```

The difficulty is that a cheating prover's rows may be true fractions. If a lane has a pole away from 0, the term in $\gamma$ exposes it. If not, the constant term of $P$ shows the violated equation, much as it would for polynomials.

*Proof.* The first and last bad sets are as for the cell proof. The middle ones are empty unless the fractions exist and $`w^{*}`$ violates a gate or a glue equation. By Lemma (key rows), it is enough to show that in this case an accepted transcript has a bad challenge.

Let $`\nu\in\mathbb{F}_2[X]`$ be the product of the 16 conjugates of $\Delta$, which has degree at most $R$. Component $u$ of $\phi_i$ is $`\sum_{\sigma}\sigma(e_u^{*}P_i)/\sigma(\Delta)`$, summed over the 16 automorphisms of $B$. So $\nu$ is a common denominator for all the components, and each has degree below $m+r$ and a pole of order at most $r$ at 0. Let $`P^{*}\in F(Y)`$ be the formula for $P$ in step 3 of Section D, evaluated on the fractions, plus $`\mathrm{rd}(\phi_{M'})(1/Y)`$.

*The second challenge* is bad if it is valid and $`P^{*}`$ is a Laurent polynomial with constant term $\mathrm{pub}$. There are two cases, and which one applies is fixed before the challenge.

(i) One of the ten state components of a lane or of $N_1$ has a pole $\alpha\ne 0$. Take the largest order there, and let $`s_{lc}`$ and $`s_{Nc}`$ be the coefficients of that order. With $L_l$ and $Z$ the Lagrange basis and the vanishing polynomial of the lanes' points $\eta_l$, some $`s_c=\sum_lL_ls_{lc}+Zs_{Nc}`$ is nonzero, and it has degree at most $m_1$.

Unless $\tau=0$ or $\nu(\tau/\alpha)=0$, all the factors in $1/Y$ are regular at $Y=\alpha/\tau$. The polar coefficient of $`P^{*}`$ of that order is then a nonzero multiple of $\sum_c\gamma^{n(c)}s_c(\zeta)$, with distinct exponents $1\le n(c)\le 10$, plus terms free of $\gamma$. So $`P^{*}`$ has a pole there, once we exclude at most $R+1$ values of $\tau$, then $m_1$ of $\zeta$, then 10 of $\gamma$.

(ii) Otherwise the $a_c$ are Laurent polynomials, with exponents $`-r\le j<m+r`$. Expand $`P^{*}`$ in $F((1/Y))$. Its constant term plus $\mathrm{pub}$ is

```math
\kappa\sum_j\tau^j\Psi_j(\zeta)+\mathrm{Gl}+(\text{terms free of }\kappa\text{ and }\vartheta),
```

where $\deg\Psi_j\le m_1+m_Q$, and $\Psi_j(\eta_l)=\sum_g\beta_g\cdot(\text{gate error})$ for $`0\le j<m`$. If a gate fails, then $\tau^r\sum_j\tau^j\Psi_j(\zeta)$ is a nonzero polynomial of degree below $m_1+m_Q+m+2r$, and wherever it is nonzero, only one $\kappa$ cancels the sum. If a glue equation fails, then some power of $\vartheta$ has as its coefficient a nonzero polynomial in $\tau$ of degree at most 31. Wherever that is nonzero, at most 56 values of $\vartheta$ cancel the sum.

*The third challenge.* The $P$ that the prover sends now differs from $`P^{*}`$. Term by term, $`(P+P^{*})\,\nu(\tau Y)\,\nu(1/Y)\,Y^{R+m+r}`$ is a polynomial of degree at most $2(R+m+r)$, and it is nonzero. Its roots are bad, and so are the at most $2R$ values of $\xi$ with $\nu(\theta_1)\nu(\theta_2)=0$.

*The last challenge.* The multipliers that form $z_1,z_2,z_3$ have degree at most $f$. If their three identities hold at $m+f+r$ points of $S$, then each $\Delta z$ equals its combination of the $P_i$ identically. By Lemma 4 of the batching page, (V0) then says that $`P(\xi)=P^{*}(\xi)`$, which is false. So either (V0) fails, or fewer than $`a^{*}`$ columns pass and every accepted last challenge is bad. ∎

For zero knowledge, a row's tail must hide its openings. A tail has coefficients only in $\mathrm{GF}(16)$, while an opening is a whole element of $B$. The next lemma shows that on our domain this is enough.

**Lemma (points).** For $t\le 40$ distinct points of the domain, evaluation maps $`\mathrm{GF}(16)[X]_{<m}`$ onto $B^t$.

*Proof.* Squaring acts on coordinates as $1+s$, where $s$ shifts them down by one. So raising to the powers 16, 256 and 4,096 acts as $1+s^4$, $1+s^8$ and $(1+s^4)(1+s^8)$. On the domain, these set coordinate 11, 7 and 11 to 1, respectively. The three other conjugates of a point over $\mathrm{GF}(16)$ therefore lie off the domain. The points' minimal polynomials are $t$ distinct quartics, and since $4t\le m$, the Chinese remainder theorem applies. ∎

**Theorem (key proof, zero knowledge).** Fix a witness, and valid challenges that pass the rank test. The verifier's view, which is $\mathsf{g}$, $P$, $z_1,z_2,z_3$ and the opened columns, is uniform among those that pass its checks. That set is fixed by $rk$ and the challenges, and can be sampled efficiently.

*Proof.* We take the prover's randomness in blocks, and match each with a part of the view. Each part depends only on its own block and earlier ones, and is an affine onto function of its own. So the parts are independent and uniform. The rank test forces $t\le 30$. We split a row into a quotient and a remainder on division by $`m_{\theta}`$, the minimal polynomial of $\theta_1$ or $\theta_2$ as appropriate, which is binary of degree 128 and has no root in $B$.

1. Tails give the openings of the lanes and outputs, by Lemma (points).
2. The remainder of $N_1$ gives that of $z_1$, since its multiplier $[Z(\zeta)]$ is a unit modulo $`m_\theta`$. The quotient of $N_1$, of degree below 32, gives its openings. The same goes for $N_2$ and $z_2$. The quotients of the gates are now fixed.
3. $M_1$ and $M_2$ give the quotients of $z_1$ and $z_2$.
4. The pads give the $2m-1$ sent coefficients of $P$, which reads no tail. $S_1$ covers the negative exponents, and $S_2$ the positive ones.
5. Tails give the openings of the quotient, filler and pad rows.
6. Division by a binary polynomial acts on each component separately. So the remainder of $M'$ gives components 0 to 14 of the remainder of $z_3$. By the rank test, its quotient gives the openings of $M'$.
7. $M_3$ gives the quotient of $z_3$, and $U_0$ gives $\mathsf{g}$.

Whatever values these parts take, the checks determine the rest uniquely: (V0) fixes component 15 of the remainder of $z_3$, and the four identities fix the openings of $M_1,M_2,M_3$ and $U_0$. ∎

To simulate a whole key proof, with its tree and stub, we use Lemma 7 of [the companion page](ledger-theorem-no-oracle.md). The theorem is its hypothesis (Z1) for the challenges that the prover answers, which is enough by Section 3(e) of [the supplement](ledger-theorem-extractor.md). The simulation error in Theorem 7 is then the error of that lemma, plus the terms of Section 3(f) for seeded randomness and nonces. It rests on hiding leaves (Z2), unpredictable first digests (Z3), $h$ as a PRF, and the condition on salts and nonces in Theorem 7. The simulation also requires that a device never answer two different challenges of one round with the same masks. The derivation in Theorem 7 gives this, since equal masks come only from equal inputs, which give the same proof again.

### Column knowledge and round errors

The companion page states its needs a little differently. Its *column knowledge* (CK) concerns a transcript with no bad challenge before the last. If the accepted last challenges that stay inside a set $A$ of positions have density above $\varepsilon_4$, then the columns at $A$ must decode to a witness. The supplement's (CK+) takes $A$ to be everything, and calls a column *admissible* if some accepted transcript with the same prefix opens it. It asks for a witness from any admissible columns at distinct positions among which those equal to the oracle's outnumber the rest by at least the lead.

**Corollary (column knowledge).** The key proof has (CK) with the errors above, and (CK+) with lead $k+2r$. So does the cell proof, given Assumption (correct cell circuit).

*Proof.* Let no challenge before the last be bad, and let the accepted last challenges inside $A$ have density above $\varepsilon_4$. Then (V0) holds and at least $`a^{*}`$ columns of $A$ pass, so the last bad set is empty and $`E^{*}`$ is a witness. For (CK), decode the columns at $A\cap S$, which are all good. For (CK+), admissible columns pass the check, so those that equal the oracle's are good. ∎

[We compute](../../code/systems/end-to-end-theorem/round_errors.py) the following values for TurboSHAKE256. Errors are shown as $-\log_2\varepsilon_i$, rounded down and before grinding.

| Proof | Set | $t$ | $\ell$ | $r$ | $`a^{*}`$ | $d$ | $\varepsilon_1$ | $\varepsilon_2$ | $\varepsilon_3$ | $\varepsilon_4$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Cell | 100 | 14 | 65,536 | 93 | 861 | 698 | 143.6 | 117.2 | 115.3 | 86.8 |
| Cell | 112 | 16 | 65,536 | 93 | 861 | 698 | 143.6 | 117.2 | 115.3 | 100.0 |
| Cell | 120 | 17 | 65,536 | 93 | 861 | 698 | 143.6 | 117.2 | 115.3 | 105.7 |
| Cell | 124 | 18 | 65,536 | 93 | 861 | 698 | 143.6 | 117.2 | 115.3 | 111.5 |
| Key | 100 | 23 | 5,888 | 18 | 306 | 196 | 122.7 | 119.6 | 117.4 | 98.2 |
| Key | 112 | 25 | 6,400 | 19 | 307 | 198 | 145.4 | 119.5 | 117.3 | 109.6 |
| Key | 120 | 26 | 6,656 | 19 | 307 | 198 | 134.0 | 119.5 | 117.3 | 115.5 |
| Key | 124 | 27 | 6,912 | 19 | 307 | 198 | 123.0 | 119.5 | 117.3 | 121.4 |

With SHAKE256 some of these values of $r$ are too small, since $\varepsilon_1$ grows as $w_0^{r+1}$. The cell proof then has 504 lanes and more than 1,040 rows, so $r=93$ [leaves](../../code/systems/end-to-end-theorem/round_errors.out) under 64 bits in the first round, while $r=95$ gives 133 for up to 1,100 rows. For the key proof of the 124-bit set, the first round falls from 123.0 bits to 107.7, and $r=20$ gives 153.6.

### The long block proof

The long block proof is the batch proof of Section E of [the batching page](../recursion/cross-prover-batching.md), with a new front end. The prover commits, with trees under $G$, to the inputs of all the calls of $h$ that checking the bodies would make. The front end reduces every constraint on those calls to a single linear claim about their inputs and outputs. The rest of Section E carries that claim back through the rounds of Keccak, and tests it against the commitment. Ours differs in handling three proofs per cell, and the ties.

A *slot* holds one cell with its two key proofs, and there are $n=2^{\lambda'}$ slots, with $5\le\lambda'\le 12$. The *real* slots hold whole transactions, cell by cell and in order, which the verifier tests. The others repeat slot 0. The verifier builds all the statements, tables of roots and end links. It derives the challenges from the stubs, and tests their grinding bits and validity.

The committed table $In(i,c)$ holds the input of call $c$ in slot $i$, and $Out=p(In)$. A slot's calls are those that check its three bodies, and two that hash its wide nullifiers. The layout, again a parameter of the protocol, lists three kinds of constraint. Each is an equation in $F$, with strings of bits read in a fixed basis.

- The $N$ *fixed constraints* are affine in the bits of a slot, with public constants and with the same coefficients in all slots. They cover capacities, padding, positions, identifiers, the chain of digests and its agreement with the stub, and the ties for nullifiers and blinded keys.
- The *proof constraints*, for each of the three proofs, are the Merkle path equations with their public sides, the four identities at each point packed into one equation, and (V0), in which $\mathrm{pub}$ is affine in the bits of the ports.
- The *link constraints* read a link as four elements of $F$, indexed by $w$. The outgoing link of a real slot must equal the next slot's incoming link or, in a last cell, the end constant; call the errors $`o_{iw}`$. The incoming link of a first cell must equal its start constant; call the errors $`o'_{iw}`$.

**Assumption (correct block circuit).** If all the constraints of the layout in use hold on $In$, then the three bodies parsed from each real slot pass their checks (digests, paths, identities and (V0)) for the given statements, stubs and challenges, and the three ties hold on their ports.

**Protocol.** The first query holds the parameters, the layout, $n$, the number of real slots, all the statements and stubs, and the root of $In$. As usual, $\mathrm{eq}$ is the multilinear equality polynomial, and to *fold* a table at $z$ is to sum over its slots with weights $\mathrm{eq}(z,i)$.

*(A) The three proofs.* For each proof $\iota=1,2,3$ in turn, with fresh challenges, run Section E's front end for the row proof, but stop before its last sumcheck binds the slot index. Slots are weighted by $\mathrm{eq}(r_0,i)$, and proof constraints by distinct monomials of degree at most 2 in other challenges. The prover sends the quadratic part of (V0), and a cubic sumcheck over slots and gates reduces it to two sent values, which are checked against its end. A challenge $\mu$ merges the three linear claims, with weights $1,\mu,\mu^2$, and a quadratic sumcheck binds the entries within a slot. This leaves a claim $`c_{\iota}=\sum_iA_{\iota}(i)B_{\iota}(i)`$, where the verifier knows $`A_{\iota}`$, and $`B_{\iota}`$ is one linear form in the bits of a slot.

*(B) The links.* Link constraints are the only ones that read two slots. We give a slot's outgoing link and the next slot's incoming link the same random weight, so that equal links cancel and only the ends of transactions remain. Draw independent $\lambda_1,\lambda_2,\lambda_3,\nu'\in F$, $\mu'\in F^4$ and $r'\in F^{\lambda'}$. On real slots, put $`W_{\mathrm{out}}(i)=\mathrm{eq}(r',i)`$, and let $`W_{\mathrm{in}}(i)`$ be $`\nu'\,\mathrm{eq}(r',i)`$ for a first cell and $\mathrm{eq}(r',i-1)$ otherwise. On other slots both are zero. With $c_0$ the sum of the start and end constants under the same weights, the claim is

```math
c_0+\sum_{\iota}\lambda_{\iota}c_{\iota}=\sum_i\Big(\sum_{\iota}\lambda_{\iota}A_{\iota}(i)B_{\iota}(i)+W_{\mathrm{in}}(i)\langle\mu',lk_{\mathrm{in}}(i)\rangle+W_{\mathrm{out}}(i)\langle\mu',lk_{\mathrm{out}}(i)\rangle\Big),
```

where $`lk_{\mathrm{in}}`$ and $`lk_{\mathrm{out}}`$ are the links. A quadratic sumcheck binds $i$ to a point $z$. The prover sends the five linear forms, folded at $z$. The verifier folds their five weights itself, and checks the end of the sumcheck.

*(C) The fixed constraints.* Independent challenges weight the five sent values. The fixed constraints, folded at $z$, are weighted by distinct positive powers of one more challenge, with exponents up to $N+1$. The result is one claim on $`\langle U_{\mathrm{in}},S_{\mathrm{in}}\rangle+\langle U_{\mathrm{out}},S_{\mathrm{out}}\rangle`$, where the $S$ are the folded bits of $In$ and $Out$, and the verifier knows the $U$. The stages called *calls*, *layers* and *opening* then follow as in Section E, with as many levels in the opening as $In$ needs.

**Theorem (long block proof).** Let Assumption (correct block circuit) hold. In units of $1/q$, the round errors are:

- in (A), $\lambda'+2$, then 3 per round, then 2, then 2 per round;
- in (B), $\lambda'+2$, then 2 per round;
- in (C), $N+1$;
- for the calls, 2 per round, then 254.

Those of the layers and the opening are as in Lemmas 6 and 7 of the batching page, which rest on its Facts 2 and 3.

Let every round error be at most $\varepsilon_S$ after grinding, and let no oracle be programmed. Let the block proof's oracle be independent of the other roles, with 256-bit tree and chain values, and with all the challenges of a round read from the answer to one query. Let $Q$ count oracle queries in 64-byte blocks, the verifier's included. Consider the event that no 32-byte name given by the oracle collides or is used before it is queried, in a query of any role, and yet for some real slot of an accepted proof, the reader fails to return bodies that pass their checks and meet the ties. Its probability is at most

```math
\kappa=Q\varepsilon_S+4Q^2/2^{256}.
```

*Proof.* We define when a partial transcript is *doomed*, and show that each challenge leaves it doomed except with the stated probability. Let $In$ be the unique decoding of the first commitment, which is level 0 of the opening. If there is none, the transcript is doomed until the opening, where Lemma 7 of the batching page applies. Otherwise it is doomed for any of these reasons:

- (a) before (C), the table of errors of the fixed constraints is nonzero, when folded at the coordinates of $z$ drawn so far;
- (b) a proof that (A) has not yet started has a false constraint;
- (c) a check has failed, or something still to be used is false: a running or waiting claim, a finished $`c_{\iota}`$ before (B), or a sent value not yet merged;
- (d) before (B), a link constraint is false.

If any constraint fails, the transcript starts doomed. For each challenge we need follow only one reason, so errors do not add, and a reason that the challenge does not touch persists.

The first challenge of a proof in (A) turns (b) into (c). Indeed the $\mathrm{eq}(\cdot,i)$ are linearly independent, so the weighted sum of errors is a nonzero polynomial of degree at most $\lambda'+2$. The rest of (A) follows the proof of Lemma 5 there. In (B), with $`e_{\iota}`$ the error of $`c_{\iota}`$, the claim is off by

```math
\sum_{\iota}\lambda_{\iota}e_{\iota}+\sum_i\mathrm{eq}(r',i)\sum_w\mu'_w(o_{iw}+\nu'o'_{iw}).
```

If some $`c_\iota`$ or link constraint is false, this is again a nonzero polynomial of degree at most $\lambda'+2$. A round on $i$ makes a false claim true for at most two values, and folds a nonzero table to zero for at most one. A false claim can pass the check at the end only with a false sent value. In (C) the error is then a nonzero polynomial of degree at most $N+1$, and forms that are the same in all slots commute with the fold. The calls and layers keep a false claim false. The proof of Lemma 7 there treats one level at a time, so it allows any number.

It remains to pass from round errors to $\kappa$. Condition on the oracles of the other roles, so that the challenges of the cell and key proofs are functions of their statements and stubs. As no name collides or is used early, the log fixes each table of roots before the block proof's first query (Sections 3(a) and 3(b) of [the supplement](ledger-theorem-extractor.md)). So every query fixes its instance before it is answered, and the proof of Theorem E of the batching page applies. Except with probability $\kappa$, all the constraints hold on $In$, and the assumption gives the bodies and ties. ∎

Take $`N<2^{14}`$, where the short block proof's prototype [has](../../code/short-proofs/short-block-proof/prover/run.out) fewer than 6,000 of these constraints, and grind 4, 2, 2 and 2 bits in (A), 5 and 2 in (B), and 14 in (C). Then these rounds all have errors of at most $2^{-128}$. In the later rounds, an error of $d/q$ falls to $2^{-128}$ after $\lceil\log_2d\rceil$ bits of grinding. That is 1 and 8 bits for the calls, and 3, 9, 2, 5 and 8 for the five steps of a layer.

For the opening, let a slot have at most 1,280 calls, which [is enough](../../code/systems/end-to-end-theorem/wallet_sizes.py) for all four sets on TurboSHAKE256. Level 0 has four calls in a column and rate 1/2. Level 1 has 16 elements in a column and rate 1/4, later levels have 8 and rate 1/8, and the vector is sent once it has at most 2,560 elements. The challenge $(\mu,\Phi',u)$ and each fold at level $l$ grind $\lceil\log_2(n_l+3)\rceil$ bits, which is at most 22. Level 0 opens 266 columns after 18 bits of grinding, level 1 opens 166 after 16, and later levels open 135 or 136 after 16, whichever is the least that suffices. [We compute](../../code/systems/end-to-end-theorem/long_block.py) that these give $\varepsilon_S=2^{-128}$ for every $n$ from 32 to 4,096. For $n=1{,}024$ the three levels have lengths 655,360, 81,920 and 20,480, their folds grind 20, 17 and 15 bits, and we count about 0.67 MB for the proof, or 0.66 MB at the 1,152 calls that are enough for the 112-bit set.

The long block proof is malleable, hides neither ports nor bodies, and allows no cuts.
