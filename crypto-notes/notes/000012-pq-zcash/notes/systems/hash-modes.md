# What we assume of keyed BLAKE3, and the price of plain hash calls

Most security bounds in these notes treat a hash as a random oracle. A prototype has to call a real hash, and has to choose how. Many of ours save work by putting public data in BLAKE3's key, using its counter as a label, or reading 64 bytes where the usual digest has 32. We call these *keyed modes*, and we assume that such *keyed calls* act as a random oracle.

That leaves the question of what it would cost to stay closer to the published analyses of BLAKE2 and BLAKE3. In two of our designs, the bulk of the hashing can switch to *plain calls* (complete, unkeyed hashes with a digest of the default length), and the proofs there do not change in size. In [the flat design](flat-design.md), one of our experimental ledgers, which has no recursion, only the cipher inside the hash then needs to be idealized, and our bound against value creation drops by a single bit, from roughly 112 to 111. For [the recursive design](recursive-design.md), an experimental ledger of ours whose hash-based proofs anyone can merge, bounds on a single proof move by no more than a bit, and the chief cost is room in certain circuits. The benefit is smaller there, however, because neither kind of call yields a bound for a proof verified inside a circuit.

Here "112 bits" means that our bound reaches 1/2 when all parties together do $2^{112}$ work. For the recursive design and the signatures, work is counted in queries. Attackers are classical until the section on quantum attackers.

## Getting more from one compression

BLAKE3's compression function is built from a block cipher $E$ on 64-byte states. The state starts as a 32-byte *chaining value* $k$, followed by 16 constant bytes $\mathrm{IV}$, a counter $t$, a length $\ell$ and some flags $f$. The 64-byte message block $m$ selects the permutation, and the two halves of the result make the output:

```math
s\Vert s'=E_m(k\Vert\mathrm{IV}\Vert t\Vert\ell\Vert f),\qquad\text{output}=(s\oplus s')\Vert(s'\oplus k).
```

In a plain call, the caller supplies only the message. Each chaining value is a constant or comes from an earlier compression, the counter follows the position in the message, and the digest is the first half of the last output.

BLAKE3's standard interface opens up the rest. Its keyed hash takes a key as the first chaining value, and its extendable output returns all 64 bytes, for one counter after another. So the keyed hash of one block, read at offset $64t$, is a single compression in which the caller chooses $k$, $m$ and $t$, and sees the whole output.

Take one Fiat–Shamir step, which hashes a 32-byte transcript state and a 64-byte message under a label that says which step it is. As a plain call, that takes at least two compressions and returns 32 bytes. With the transcript state as the key and the label as the counter, it takes one and returns 64. The saving matters most when a circuit verifies the proof, because each compression is then a *hash call* that must itself be proved.

## The assumption

**Assumption (keyed modes).** With a public counter, a BLAKE3 call in a keyed mode acts as a random oracle on its key, message and counter, even if the attacker chooses the key and reads all 64 bytes. A message of several blocks passes through 32-byte chaining values, so for such calls we assume this only up to BLAKE3's 128-bit security level, however many bytes are read.

BLAKE3's designers claim that its keyed hash is a pseudorandom function (PRF). That concerns secret keys, and these keys are public, so the assumption is ours. Some of our prototypes call the compression function directly, with flags of their own, and assume the same of it.

The difference shows even in a Merkle tree. If a node puts one of its children in the key, then binding needs *free-start* collision resistance, in which the attacker chooses the chaining value too. That is more than collision resistance of BLAKE3 (Section E of [the proof system for BLAKE3](../short-proofs/blake3-leaf-proof.md)).

A 64-byte output also lets the attacker do something that a random oracle would not. Knowing $k$ and $m$, it can undo the two XORs and run the cipher backward. [Gunsing](https://eprint.iacr.org/2022/283) points out that this reveals the counter, which is why the counter must be public. Could the attacker also start from an output that it likes, such as a lucky challenge, and work back to an input? It would reach some state, but with an ideal cipher that state almost never has the right constants, length and flags.

Our proofs for the recursive design count exactly this. Their model is a *random slice*: a random function answers on the well-formed states, and the attacker may also query it backward. The slice holds at most a $2^{-208}$ share of all states, and each backward query adds that share to the bound. There, the assumption is that a random slice models the real calls.

## What the published analyses give

Two papers analyze how BLAKE2 and BLAKE3 turn a cipher into a hash. Both prove *indifferentiability*: a simulator that has only a random oracle can imitate the cipher. In a game with a single attacker, an attack on the hash then becomes an attack on the oracle, at the cost of running the simulator.

[Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) prove this for BLAKE2's compression function, in their Theorem 1. They take the cipher to be *weakly ideal* (their Section 3.1), which means random apart from a known symmetry of the real one: under a block whose words are all equal, a state with four equal columns maps to another such state. Appendix A of [the one-proof design](one-proof-design.md) says more about this symmetry.

Gunsing treats BLAKE3's mode over an ideal cipher, in Section 5.2 of the paper above. Theorems 1 and 5 there are stated for a truncated output and for a plain feed-forward, and the paper remarks that they adapt to the 32-byte digest and to 64-byte blocks of output at any public offset. For the blocks, the simulator may turn $q$ queries into $2^{12}q^2$ for each allowed offset. With offsets below $2^{32}$, a term $q/2^{128}$ then [reaches 1 at $q=2^{42}$](../signing/aes-proof-signature-blake3.md), and composing our bounds with this result is unresolved.

Our use of these analyses is limited to unkeyed calls. Luykx, Mennink and Neves do let the attacker choose the chaining value, counter and flags (their Section 2.2), but BLAKE2 returns only half as many bytes as its state holds. Neither paper treats BLAKE3 under chosen keys with a 32-byte output.

For BLAKE3 under chosen keys, read to 64 bytes, indifferentiability fails even over an ideal cipher. Draw a random $k$, hash one block $m$, undo the two XORs and query the cipher backward. The real cipher returns $k$. A simulator sees only $m$, $s$ and $s'$, which are independent of $k$ until it asks the oracle at that key, so with $q$ queries it finds $k$ with probability about $q/2^{256}$. The attacker learns nothing new from this, and for one-block calls the weaker notion of [Dodis, Ristenpart and Shrimpton](https://eprint.iacr.org/2009/177) (Section 6.1) survives: its simulator sees every call, and can look up the one behind a backward query. That notion does not cover calls on secret inputs.

Keyed modes are therefore still an assumption, and plain calls are of interest for the same reason. Modeling a real cipher as ideal or weakly ideal is, in any case, a heuristic.

## Where the modes are used

We refer to the main uses by row.

| Row | Use | Keyed mode | Model | Variant on plain calls |
| --- | --- | --- | --- | --- |
| 1 | Challenges in the flat design | BLAKE3 under public keys, with long outputs, beside some many-block BLAKE2b | Random oracle on whole inputs | A chain of one-block BLAKE2b calls |
| 2 | Its other parameter sets | As in row 1 | As in row 1 | The same chain |
| 3 | Its quantum bounds | As in row 1 | Quantum random oracle | The same chain, without a bound |
| 4 | Related ledgers and logs of merges | As in row 1 | As in row 1 | None |
| 5 | Trees, transcripts and challenges in the recursive design | BLAKE3 under public keys or the prover's, read up to 64 bytes | Random slice | Whole BLAKE3 hashes, read to 32 bytes |
| 6 | Its proofs that a note is unspent | One compression, keyed by data or an earlier output, with the counter as a label | Random slice | As in row 5 |
| 7 | Its signer, and a few other calls | Several, described below | Random functions for the signer | None for the signer |
| 8 | Our AES proof signature | As in row 6 | Random oracle | Whole TurboSHAKE256 calls; halfway, unkeyed BLAKE3 read in blocks |

Timings for these designs are taken on keyed modes unless a page says otherwise. The figures of [the tower design](tower-specification.md), [the lean payment proof](../short-proofs/lean-payment-proof.md), [the signature under a hidden key](../signing/hidden-key-authorization.md) and [the unmerged ledger](unmerged-ledger.md) also rest on keyed modes. So do those of the batch proofs, small final proofs and bounded-depth variant in [the recursive design's specification](recursive-design-specification.md). [The logged design](logged-design.md), which extends the flat one, counts its bits for ideal oracles and for the chain of rows 1 and 2.

## The flat design loses one bit (rows 1, 2 and 4)

In [the flat design](flat-design.md), validators derive every challenge from digests on chain, so no circuit computes its oracles. Circuits compute a different hash, TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)). Take an attacker who creates value, spends a note twice, or alters an approved payment while keeping its transaction identifier. Theorem A of [the flat design's theorems](flat-ledger-theorems.md) turns it, except with small probability, into a finder of collisions in truncated TurboSHAKE256.

That theorem takes ideal oracles. To carry it down to a cipher, we build the oracles from [a chain of BLAKE2b calls](../quantum-proofs/chained-blake2b-oracles.md). Each link hashes one 128-byte block, which holds an 8-byte header, 40 bytes of the previous output and 80 bytes of input. A one-block hash is a single compression, so Luykx, Mennink and Neves's theorem applies to it. Lemma B of the chain's page goes from single calls to the whole chain. An attacker on the cipher thus becomes an attacker on the oracles, who makes no more queries but takes up to four times as long, because it runs both simulators.

Why does a factor of four cost only one bit? The costliest collision finders rerun the attacker from each query that passes the grinding test. With up to $T$ queries and time $T$ for each rerun, their work is a fixed multiple of $T^2$ (at most $2^{-18}T^2$ for the digests of row 1), and the leading terms of the bound grow with that work. The simulators turn $T^2$ into $4T^2$, which reaches the same value at half the $T$.

For payments with two inputs, the table lists the value of $\log_2T$ at which the bound equals 1/2 and at which it equals $2^{-20}$, [as computed](../../code/systems/hash-modes/) under the hypotheses in the appendix. In row 2, both parameter sets use 60-byte commitments. For ideal oracles, [Lean proves](../../lean/systems/flat-ledger-theorems/) the two figures of row 1 (`ledger_bound_real`), taking as hypotheses those in Section 2 of [the flat design's assumptions](flat-ledger-premises.md). The move to the chain, like row 2, is argued on paper.

| Row | Parameters and upload | Ideal oracles, at 1/2 | Chain, at 1/2 | Ideal oracles, at $2^{-20}$ | Chain, at $2^{-20}$ |
| --- | --- | --: | --: | --: | --: |
| 1 | The flat design's own, 710 kB | 112.1 | **111.1** | 93.5 | 93.5 |
| 2 | [Set W](../quantum-proofs/quantum-ledger-reductions-set.md), 366 kB | 120.2 | 119.2 | 106.4 | 104.4 |
| 2 | [Set A](../short-proofs/shorter-proofs-priced.md), 287 kB | 120.2 | 119.2 | 106.9 | 104.9 |

At $2^{-20}$ other terms lead. In row 1 it is the probability of a lucky challenge, which does not depend on running time, so nothing is lost. In row 2 it is a collision among names and identifiers of about 32 bytes, whose finder runs the attacker just once, so the factor of four costs nearly two bits.

The bit lost at 1/2 is cheap to buy back. In row 1, lengthening a payment's six digests from 52 to 53 bytes gives 112.4 bits on the chain. In row 2, 61-byte commitments give 121.1, for 2 more bytes per payment. That width has to be chosen at genesis, and neither change helps at $2^{-20}$.

The chain adds nothing to the byte count; its cost is in time. A link is slower than a compression of keyed BLAKE3 and absorbs only 80 bytes, which is felt most in grinding. On a chain twenty years old, a wallet's proof takes about a tenth longer, by Section 4 of [the chain's page](../quantum-proofs/chained-blake2b-oracles.md). [The block prover](../../code/shared/keccak-block-proof/) takes 54 ms against 50 for each payment of a full block in row 1, and about as long either way in row 2. Validators take 13 to 25% longer for each such payment. These times are for prototypes. The bounds are for the ledger as specified, from which the prototypes depart in places.

Row 4 brings together related ledgers and logs of merged proofs, for which no variant on plain calls exists. Their figures are for ideal oracles, under further assumptions that each page sets out, and some of their statements about a whole ledger are sketches. The pages are [the ledger theorem with no oracle in any circuit](ledger-theorem-no-oracle.md), [the ledger with one end-to-end theorem](end-to-end-theorem.md), [the short block proof](../short-proofs/short-block-proof.md), [merging and cutting proofs](../recursion/merging-cutting-proofs.md), [merging with no declared size or depth](../recursion/uncapped-merge-ladder.md), [closing a log of merges with one proof](closing-merged-logs.md) and [blind logs](../recursion/blind-log-rewinding.md).

## The recursive design loses room (rows 5 and 6)

[The recursive design](recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. Row 5 is its *recursive step*, a proof that verifies others. Row 6 has two proofs that some steps verify. A *history proof* shows that a note's nullifiers, the values that would mark it as spent, are absent from past epochs of the chain. In a *service proof*, a sync service shows the same on a wallet's behalf, without holding the note's key.

In [the variant on plain calls](../short-proofs/plain-hash-calls.md), every input to these proofs' hash starts with a constant 64-byte prefix that names its use, and we read 32 bytes. That page proves extraction both for a random function on whole inputs and over an ideal cipher. On keyed modes, the corresponding results are Theorem 3 of [the proof format](../recursion/self-verifying-proof-format.md) and Theorem 2 of [the inner proofs](../short-proofs/recursive-inner-proofs.md).

All these bounds have the same shape. Each of $c$ queries may draw a lucky challenge, with probability at most the round error $\epsilon$, and any two may collide on 32 bytes. With a random function that comes to $c\epsilon+c^2/2^{257}$. The other models add negligible terms and at most triple the second one, so [the figures](../../code/systems/hash-modes/bits.py) all lie within a bit of the birthday bound:

| Row | Proof | $\epsilon$ | Keyed, random slice | Plain, random function | Plain, ideal cipher |
| --- | --- | --- | --: | --: | --: |
| 5 | Recursive step | $2^{-132}$ | 127.1 to 127.4, by shape | 127.9 | 127.1 |
| 6 | History proof | $2^{-160}$ | 127.99 | 127.99 | 127.2 |
| 6 | Service proof | $2^{-140}$ | 127.99 | 127.99 | 127.2 |

At $2^{-20}$ the step has just under 112 bits in all three models. A bound over a weakly ideal cipher is open for either kind of call.

Every entry is about one proof, verified outside any circuit, with an ideal hash that is independent of the circuits. The extractor's time is not counted, and the claims about circuit matrices that a step defers to a final check are taken to be true. In the design itself, circuits compute this very hash, and it is they that verify the history proofs, the service proofs and the earlier steps. No entry applies to those. On either kind of call the design has to assume extraction, as [Chapter 7](../../07-recursion.md) explains.

**Overhead.** The two principal variants of the design take their names from the size of a mergeable proof, 128 kB and 81 kB, and neither size changes on plain calls. Since a prefix occupies an entire block, its compression is a constant built into a circuit, and a binary-tree node still needs one hash call. [By our count](../../code/short-proofs/plain-hash-calls/calls.out), a verifier of these proofs makes 1 to 4% fewer calls than on keyed modes. With [a prover that runs in both modes](../../code/short-proofs/plain-hash-calls/prover/), on small relations in place of the ledger's, [proving times](../../code/short-proofs/plain-hash-calls/prover/times.out) change by less than 2%. The exception is block proofs, which are timed on one outcome of grinding (10% less at 81 kB, 5% more at 128). Checking a merge of two proofs takes 4 to 6% longer.

The cost is room in the circuits that check history and service proofs. Their keyed format places data in the key as well, so that one hash call takes in three digests where a plain call takes two. On plain calls these verifiers make 27% and 26% more hash calls. In the 81 kB variant, a step that brings a wallet up to date then covers 17 epochs instead of 65, or 62 instead of 98 with a service proof. A wallet that has been offline for ten years, about 1,030 epochs, needs 61 such steps instead of 16, each followed by a step that joins the result to what the wallet has proved so far. If it makes service proofs itself after one step of the first kind, it needs 18 such pairs instead of 11. In the bounded-depth variant the wallet's own proof verifies the history proof, and would have to take on 761 more calls. The 3,558 calls in all exceed the 3,104 hash blocks of the wallet proof's shape, so the verifier does not fit unless the shape grows (Section 5 of [the page on plain calls](../short-proofs/plain-hash-calls.md)).

**Extra assumptions.** Plain calls introduce three assumptions specific to them. The first is that no other call anywhere in the system, including the calls for memos and those made on devices, may begin with any of the prefixes. The second is that the hypotheses of our hiding theorems have to be assumed again.

The third concerns the *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). A hiding step accepts any claim from a prover who knows a 32-byte preimage of a public 64-byte constant. Nobody generates such a secret, and whoever found one could forge proofs. A random 64-byte constant has such a preimage with probability at most $2^{-256}$. Ours is SHAKE256 of a public string, and we treat it as random. A simulator plants a constant whose preimage it knows, which goes unnoticed if the map from 32 to 64 bytes is pseudorandom. On keyed modes the preimage is BLAKE3's key, so this is the designers' PRF claim. On plain calls the map is two unkeyed hashes, and we assume that it is pseudorandom.

**Lean.** The Lean proofs about these formats are written for keyed modes and do not transfer to plain calls (Section 8 of the proof format, and Section 7 of the inner proofs). One of them, `Gt.good` in [the Lean development](../../lean/shared/recursive-ledger), establishes extraction for a single step over an ideal cipher. Because its constants are less tight, its bound hits 1/2 slightly under $2^{122}$ queries, and one of its hypotheses is that the circuit files pass a mechanical check (Theorem A of [the machine checks](recursive-machine-checks.md)). Lean theorems in which each proof's witness is given are independent of the mode.

## Signatures and the remaining calls (rows 7 and 8)

Row 7 collects the calls that stay as they are when the recursive design moves to plain calls.

- **The signer's digest.** [The hash-based signer](../signing/recursive-hash-signer.md) reads 64 bytes from one unkeyed call, and changing that would need new keys. With random functions for its hashes, its Theorem B′ gives 150.98 bits for $2^{30}$ keys with 256-bit seeds and $2^{64}$ messages each. This exceeds BLAKE3's 128-bit target, so it describes only the model. Appendix E of [the graded tower](../short-proofs/graded-tower-seal.md) proves a form of the bound on a random slice.
- **The split nullifier call.** A nullifier is an unkeyed hash of a note's key together with an epoch number. A history proof receives the chaining value that comes after the key and evaluates, for each epoch, only the final compression. Treating that compression as a standalone function is an unquantified assumption. A whole call can take its place, at the price of a wider history proof and of room in the circuits that verify it. It changes the nullifiers' values, so it has to be chosen at genesis (Section 8 of the page on plain calls).
- **Seeds, key names and one option.** Some seeds and key names are derived by keyed calls outside the circuits. The option for [signing and proving in either order](../../goals.md#r6) sets the compression's counter directly.

Row 8 is [our AES proof signature](../signing/aes-proof-signature.md), which proves knowledge of an AES-256 key. Its *suite C* uses the keyed compression of row 6. *Suite P* goes halfway to plain calls. It drops BLAKE3's key, but still uses the counter and the long read, taking its output in 64-byte blocks at public offsets. Gunsing treats this output, but our bound is not composed with that result, so we assume that the blocks act as a random oracle. [*Suite K*](../signing/aes-signature-residue-tail.md) makes whole TurboSHAKE256 calls.

Assuming an ideal oracle and setting aside the term for AES itself, the forgery bound yields 126.7 bits for suite P when blocks read are counted, and [124.2 for suite K](../../code/signing/aes-signature-residue-tail/sizing/bits.out) when calls are counted. Each figure assumes $2^{30}$ keys and $2^{94}$ signatures in total, in the formats in which the public key appears.

## Quantum attackers

Three rows list figures for quantum queries to ideal oracles. For [the flat design's quantum reductions](../quantum-proofs/quantum-ledger-reductions.md) (row 3), the bound reaches 1/2 at $2^{51}$ to $2^{55}$ queries with the parameters the design itself uses ($2^{48}$ to $2^{55}$ with a more cautious value for the hash terms), and near $2^{63}$ with [set W](../quantum-proofs/flat-ledger-quantum-variants.md). These figures plug in estimated running times and model the circuits' hash as ideal. They do not include mining or the scans that wallets run, and these can lower the figures or make the bound vacuous. The hash-based signer in row 7 comes out at 74.49 bits. The AES proof signature in row 8 has 62.2 when its AES term is ignored, and 60.8 under suite K, which uses no grinding (Theorem 11Q of [its page](../signing/aes-signature-residue-tail.md)).

No figure here transfers to a cipher along the route that we took for the flat design, because the published results above are classical. The step from ideal calls to the chain has a quantum form (Theorem 25 of [our page on the sponge](../quantum-proofs/sponge-quantum-indifferentiability.md)), but its simulator searches its whole table at each query, so a bound that charges for time does not get by with a factor of four. The step from the cipher to a call is missing altogether. So a quantum bridge from oracles to the cipher of BLAKE2b or BLAKE3 is open for keyed and plain calls alike, and for the logged design's chain.

For sponges, such a bridge exists. [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) show that the sponge built on an ideal permutation is quantum indifferentiable from a random oracle, and Theorem 1 of [our page on the subject](../quantum-proofs/sponge-quantum-indifferentiability.md) sharpens the bound. Applying it to the oracles in the table is open.

## Appendix. The hypotheses behind rows 1 and 2

Both rows keep [every hypothesis of Theorem A](flat-ledger-premises.md). Among them, the circuits' constraints express the stated relations, and the transparent pool of public coins is sound.

**The chain's Transfer theorem** adds these.

1. BLAKE2b's cipher is weakly ideal, and independent of the circuits' hash.
2. No circuit, signer, KEM or encryption scheme calls BLAKE2b, nor does checking a wallet proof on given challenges.
3. Seeds reach BLAKE2b only through the wallets' oracle, and no other scheme calls it under our labels or our personalization string.
4. No honest party shows, passes on or accepts a value from inside the chain.

If all of these hold, the bound on any event decidable from the run itself transfers. It is evaluated at four times the running time and increased by a term below $2^{-69}$ for work up to $2^{124}$. The game must have a single attacker, which is classical and retains its state from start to finish, and $T$ counts all parties' work, including precomputation. Claims about the log of oracle queries, extraction for one, do not transfer, and the theorem guarantees nothing for other uses of BLAKE2b. As for privacy, Section 3 of [the chain's page](../quantum-proofs/chained-blake2b-oracles.md) sketches a transfer of the flat design's Theorem B and states which parts it omits.

**Collisions.** We use Claim 1 of TurboSHAKE's designers at the birthday level of each truncation. That is $2^{228}$ work for row 1's 57-byte commitments, and $2^{240}$ for row 2's 60-byte ones. The 53-byte digests use the claim at $2^{212}$ in place of $2^{208}$, and the 61-byte commitments at $2^{244}$.

Under the claim, a finder of $n$-bit collisions has success probability at most its expected time divided by $2^{(n-1)/2}$. Section 2 of [the flat design's theorems](flat-ledger-theorems.md) sets out this divisor together with its sources, and S1 of [their supplement](flat-ledger-theorems-details.md) works through a stricter reading of the claim.

**The sets of row 2.** Set W also rests on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) and on Lemma S16.1 of its own page. Set A's bound is Theorem 1 of [its format](flat-parameter-set.md) with Theorem R of [its block proof](../short-proofs/flat-block-proof.md), proved from Reed–Solomon bounds that include Theorem 2 of [the random-modulus test](../short-proofs/random-modulus-rows.md) and [the projected-quotient test](../short-proofs/projected-quotient-testing.md). For both sets, we compute the block proof's round error for a list of shapes and assume it for the others. Both bounds let an upgrade change only the block proof and the wallet proofs' circuits and parameters, as in Lemma B(a) of [the supplement](flat-ledger-theorems-details.md).

Other sets achieve between 118 and 128 bits with ideal oracles. [Sets U and C](../short-proofs/shorter-proofs-priced.md), whose digests are 29 to 40 bytes long, make assumptions about the hash beyond collision resistance. Of the wider sets in S9 of [a supplement to the quantum reductions](../quantum-proofs/quantum-ledger-reductions-segments.md), whose arguments are partly sketches, the 128-bit one has 511-bit commitments, and also needs Lemma S9.1 there.
