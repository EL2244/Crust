# The flat design: a pruned shielded ledger without recursion

To prove a shielded ledger safe, one *extracts* a witness from each proof on the chain and then does the accounting. Designs with recursion, such as [our recursive design](recursive-design.md), assume that extraction is possible. How much of [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, can we keep if we give up recursion and prove extraction instead?

In the flat design each payment has one hash-based *wallet proof*, which verifies no other proof. Six digests from it stay on chain, and validators derive its Fiat–Shamir challenges from those digests themselves. A *block proof* then does the rest of the checking for all the payments in a block. No circuit ever computes a hash that makes challenges, so we can model those hashes as random oracles.

A good deal survives. Nullifiers, the values that mark notes as spent, change with time, so validators can discard old ones. The signing device holds only a seed, and a wallet that loses its files can rebuild them from that seed, its account number and the chain. Against classical attackers, we prove the ledger safe, and private up to a stated leak. For payments with two inputs, our bound on supply integrity (that no value is created) is 112 bits, given ideal oracles, correct circuits and the collision resistance claimed for TurboSHAKE256.

In a full block of 910 payments, a payment leaves 908 bytes on chain, against our estimate of 0.77 kB for Tachyon. It must also carry a 1.2 kB encrypted memo for its payee. The larger costs are off chain: a wallet uploads about 700 kB to pay, and reads the whole chain to find what it has been paid. And we lose what recursion gave. Nobody can merge proofs on their way to a block, and no service can take over the work of proving that an old note is unspent.

The specification and proofs are on [the page of theorems](flat-ledger-theorems.md), whose Theorems A, B and C we describe here. Sections S1 to S9 are in [its supplement](flat-ledger-theorems-details.md).

## Keeping the oracle out of the circuit

The verifier of a hash-based proof uses hashing for two jobs: it checks commitments, such as Merkle paths, and it derives challenges. Recursion puts the whole verifier in a circuit, and a hash that a circuit computes [is no longer a random oracle](../../07-recursion.md). But only the challenges need an oracle. To make the commitments binding, collision resistance will do.

So we give the two jobs to different hashes. Commitments use a fixed function $h$, which is [TurboSHAKE256](https://eprint.iacr.org/2023/342), Bertoni et al.'s sponge on twelve rounds of Keccak. Challenges come from an oracle $G$. In each round the prover hashes its message to a short digest, and $G$ sees only the statement and the digests. For a statement $x$ and two messages, the outline is

```math
d_1=h(m_1),\qquad \rho_1=G(x,d_1),\qquad d_2=h(d_1,m_2),\qquad \rho_2=G(x,d_1,d_2).
```

The digests, which we call the *stub*, stay on chain, and every validator computes the challenges $\rho_1$ and $\rho_2$ from them. What remains to be checked is that the digests open to messages that the verifier accepts under those challenges. That claim mentions only $h$, so it can go in a circuit. The block proof establishes it for every payment in the block, using a second oracle $G'$ for its own commitments and challenges. The wallet's hundreds of kilobytes of messages and Merkle paths stay off chain.

This is the compiler of [the ledger theorem with no oracle in any circuit](ledger-theorem-no-oracle.md). [Another of our ledgers](end-to-end-theorem.md) takes the same approach.

### Rewinding needs wide hashes

If $h$ were an oracle, an extractor could read the witness from the prover's queries. Since it is not, our extractor works after the fact, by rewinding. It reruns the attacker with fresh challenges and collects what the attacker opens, until it has a witness or a collision of $h$ (Theorem C). This takes about the square of the attacker's work.

Squaring changes how wide a hash must be. An attacker who cheats in $2^{112}$ steps hands us a collision after about $2^{224}$, which for a 32-byte hash is no news. So the hashes that the safety proof compares across witnesses have 57 or 64 bytes.

Nullifiers can still be short on chain. The wallet sends a 64-byte value in the clear beside its proof, and the chain holds only a 32-byte hash of it, its *name*. The block proof checks that the two match. Because the block proof commits with an oracle, its own extractor returns the 64-byte values without rewinding. Two values with one name are then a collision found with no squaring, and 32 bytes are enough.

### A query for every payment

Could validators make a few oracle queries per block, instead of a few per payment? Under some natural hypotheses they cannot. Suppose that a payment is one message with one proof, whose zero-knowledge simulator works by programming the oracle. Suppose also that payments all look alike, even to validators, that only this proof shows them or the payee that the payer owns anything, and that making a block takes no secret key.

A forger with no witness can then run the simulator, and merely pretend that the oracle has been programmed. It is caught only if an honest party queries one of the programmed points. So in a sound ledger, honest parties must query such a point for nearly every payment, on average over a run with simulated proofs. This is Theorem 8 of [the page on what an audit of supply must ask](../commitments/named-spends-nizk.md).

Suppose that a shielded ledger, built in some other way, makes fewer queries than it has independent payments. Does it always yield a non-interactive zero-knowledge proof that uses no oracle? We do not know. LWE gives such proofs, so a yes would not make that ledger impossible.

## A payment, from approval to block

A wallet has two parts. The *device* holds the seed, shows the user each payment and signs it, with SLH-DSA-128f. The *host* is the untrusted computer that drives the device and makes the wallet proof. Notes and nullifiers follow [Ben-Sasson et al.'s Zerocash](https://eprint.iacr.org/2014/349) and Zcash's Sapling and Orchard. Evolving nullifiers, pruning and the capped fee follow Tachyon.

### Keys and notes are hashes

Curves give Tachyon its spending keys, rerandomized keys and value commitments. We check the signature and the balance inside the wallet proof, so our keys and commitments need no algebraic structure.

A *plan* is a payment laid out for approval. It has $n$ inputs, $n-1$ payees and one output for change, where $n$ is 2, 4, 8 or 16 and unused positions hold dummies. The table gives the main objects. Each use of $h$ has a tag of its own, which we leave out here, along with the ledger's identifier.

| Object | Definition | Where |
| --- | --- | --- |
| Blinded signing key | $\mathsf{ak}=h(\mathsf{bl},h(h(\mathsf{vk}),\mathsf{uw}))$ | $\mathsf{vk}$ is the device's public key, and $\mathsf{bl}$ is a secret of the address |
| Address | $\mathsf{pk}=h(\mathsf{ak},h(\mathsf{nk}))$, with an ML-KEM key | $\mathsf{nk}$ is a second secret of the address |
| Plan's name | $a$, the name of $h(\theta,\text{inputs, change, fee cap, deadline})$ | $\theta$ is random |
| Note commitment, 57 bytes | $`\mathsf{cm}=h(h(\mathsf{rcm},\mathsf{pk}),\ a\Vert j;\ v)`$ | The note is output $j$ of plan $a$, with value $v$ and randomness $\mathsf{rcm}$ |
| Note's nullifier key | $kx=h(\mathsf{nk},\mathsf{cm})\oplus h(\mathsf{rcm},\mathsf{cm})$ | Computing it takes both $\mathsf{nk}$ and $\mathsf{rcm}$ |
| Nullifier | $`\mathsf{nf}_f`$, the name of $h(kx,\mathsf{cm};f)$ | $f$ numbers the *epoch*, a period of about a month |

The *upgrade word* $\mathsf{uw}$ is a field reserved for a later change of signature scheme. Here devices and hosts set it to 0.

A commitment hashes the name of the plan that made it. This rules out [faerie gold](../../goals.md#r11), in which a payee accepts two notes but can spend only one. Two equal commitments would have to come from one plan that was mined twice, and a plan fixes its inputs, so some input would already have been spent twice. (A deposit has no shielded input, and its plan fixes the first public coin that it spends.) Conversely, nullifiers stop a double spend as long as commitments are distinct. One induction along the chain proves both.

### What the device signs

The device signs the transaction identifier. That covers the payees' commitments, the memos and the plan's name, which fixes the change before the fee is taken from it. It does not cover the fee itself, the nullifiers, or the *anchor*, the recent state of the chain to which the proof refers.

So if a payment is not mined, the host can prove it again from a newer anchor, or raise the fee up to the cap, without troubling the user. An approval lasts until the plan's deadline, the transaction's expiry or a network upgrade, whichever comes first.

Each payee's *memo* encrypts the note's value, its randomness and a short text, and takes 1,168 bytes with ML-KEM-768. Memos are required, because our wallets rely on no stored state and find their notes by trying to decrypt every payment. A dummy output carries a real encapsulation to a discarded key. Uniform bytes would stand out among ML-KEM ciphertexts, as [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086) explain in their Section 2.4.

### Nullifiers that validators can forget

A Zerocash validator remembers every nullifier forever. [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose evolving nullifiers: a note has a different one in each epoch, and its spender proves that the earlier ones never appeared. In this design an epoch has 32,768 blocks, or 28 days at 75 s per block. When it ends, validators sort its nullifiers into a Merkle tree, the *epoch tree*, and soon keep only the root.

Think of epochs as calendar months, and take a note that is made in January and spent in mid-April. The payment shows April's nullifier, which validators look up in the set that they still hold. Its proof shows that the nullifiers for January, February and March are missing from their trees, by opening the two neighbors between which each would sit. A second spend in April would repeat a nullifier that validators hold. A second spend in June would have to prove that April's is missing, and it is not.

The boundary between epochs needs an overlap. An anchor stays valid for 4,096 blocks (3.6 days), and validators have 512 blocks (11 hours) to build the tree. So a payment anchored in the last 3.6 days of an epoch, or the first 11 hours of the next, shows its nullifiers for both. Validators look up both, and record those for the epoch in which the payment is mined.

Validators drop a set four days after its epoch ends, plus the depth of any reorganization that they allow. At 910 payments per block, or twelve per second, they hold at most 2.2 GB of nullifiers from two-input payments. Without pruning they would hold 245 GB by year 10. The rules admit up to $2^{14}$ inputs per block, nine times the 1,820 of this load, so a flood could raise the 2.2 GB to 19.6 GB (Section S3).

Wallets still need the old sets to prove absence, so we assume that archives keep them. Losing an epoch's set freezes the older notes whose wallets have not saved a proof of absence from it.

### The wallet proof

The wallet proof shows that each input is a note on the chain, that its nullifiers are computed correctly, and that it went unspent in every closed epoch since it was made. It also shows that the amounts balance, that $a$ names this plan, and that the inputs' key $\mathsf{vk}$ has signed the transaction identifier. Observers see neither the key nor the signature.

To hide a note's age, every input pays for the same number of proofs of absence, whether or not it needs them: 128 cover a chain of 10 years, 256 cover 20, and 512 cover 40. The proof's shape then depends only on $n$ and the age of the chain. Our circuits stop at 40 years, and the ledger's format has room for 80. At [the 25 s per block that ZIP 218 sets](../../conventions.md#working-values), epochs of as many blocks would cut these to 13 and 27 years. Once the chain outgrows its largest circuit, even a new note cannot be spent until an upgrade adds a larger one.

The proof works on bits, over binary fields, where a round of Keccak is 1,600 ANDs and is otherwise affine. It checks constraints of degree four with three rounds of sumcheck, and commits to the witness with a Reed–Solomon code, in the style of [Ames, Hazay, Ishai and Venkitasubramaniam's Ligero](https://eprint.iacr.org/2022/1608). Its proximity test stays within half the code's distance, where it rests on Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654)

There are six rounds in all, and each leaves a 52-byte digest on chain. By themselves those digests would carry our bound only to about $2^{103}$ work, and the weakest round has an error of about $2^{-94}$. Grinding, a proof of work of 18 to 20 bits before each challenge, makes up the difference to 112 bits.

### The block proof

Relays verify wallet proofs directly, and can join or split lists of payments without proving anything. The *block prover* needs every wallet proof on its list. It commits to the inputs of all the hash calls that checking them takes, and proves the rounds of Keccak by sumcheck, without committing to the states in between (Section S2). Nothing in the design pays for this work, and a rival block can make it useless.

## What we prove

The theorems model $G$ and $G'$ as random oracles, and take a chain that has been validated from its first block. They assume correct circuits. We prove that our constraints express the intended relation, and we test that the code builds those constraints. They also assume that the *transparent pool*, the chain's public coins, is sound. Issuance and fees are paid there, so "supply" below means that of the shielded pool. [The ledger's assumptions](flat-ledger-premises.md) are listed in full on a page of their own.

### Supply integrity

Take any explicit program, without advice, that creates value, spends a note twice, or alters an approved payment while keeping its identifier. (Changing the anchor, the fee within its cap or the nullifiers of dummies is allowed.) Let $T$ be the total work of all parties. By Theorem A, the program yields a collision finder for truncated TurboSHAKE256, except with probability about $T/2^{113.6}$. The finder runs in about $T^2$ steps. This holds even if the attacker knows every seed.

Suppose that TurboSHAKE256 meets its designers' security claim up to $2^{228}$ work. Then, for payments with two inputs, our bound on the attacker's success [reaches 1/2](../../code/systems/flat-ledger-theorems-details/sizing/payment_proof.py) at about $T=2^{112}$, and $2^{-20}$ at about $2^{93}$. The attacker chooses $n$, so the weakest circuit that the ledger admits sets the bound. For $n=4$, 8 and 16 [we compute](../../code/systems/flat-ledger-theorems-details/sizing/payment_proof.out) the same 112 bits.

The work $T$ includes running the block proof's extractor. We allow it $2^{73}$ steps, enough by [our count](flat-ledger-theorems-details.md) (Section S2) for the largest chain that the rules admit. With that allowance the term $T/2^{113.6}$ never falls below about $2^{-41}$.

### Spend authority

We would like to turn a thief into a forger of signatures. But the signature is hidden in the witness, and a forger that rewound to extract it would take the squared time, and ask for new signatures in every rerun.

So the wallet proof comes with an encryption of the signature, under secrets of each note that it spends, and proves that the encryption is correct. In the security game the thief controls the victim's host, which knows those secrets, and it wins by revealing them for the stolen note. The reduction decrypts at once. Either it has a forgery, after a single run, or any witness for that proof gives a collision of $h$. Ordinary unforgeability (EU-CMA) of SLH-DSA is therefore enough, at the loss of a factor equal to the number of accounts.

Theft here means a spend that the device never approved, so the theorem is as good as the user's reading of the screen. The device shows the account, each payee with its value and text, the amount leaving the shielded pool, the transparent part, the fee cap and the last valid height. The user must check all of these, and approve each debt only once, since a second approval can pay it again from other notes. Likewise a payee must hand out the address that its own device shows, by a route that no host can alter, and must keep the account number shown with it.

Some things are not on the screen.

- The device does not see the chain, so heights and receipts are the host's word.
- Dummy outputs are not shown, so a host can turn one into a note of value 0 with a text of its own.
- An address does not name its ledger, so paying one that was made for another network burns the money.
- If the chain splits in two and both halves keep the ledger's identifier, the host chooses the half on which the payment is made.

The theorem trusts the device to compute without faults and to show what it signs. A wallet that pays twice because it has lost its records has made two approved payments.

### Notes stay spendable

Theorem A also bounds the chance that anyone freezes a note. Otherwise an approved payment of unspent notes can be proved, and validators will accept a next block that holds it beside payments that share none of its nullifiers. (Someone who holds the approved plan can race to publish a dummy input's nullifier first, which forces a new proof.) Like the bound on theft, this needs the seed to stay secret and SLH-DSA to be unforgeable, since a forger could spend the note first. The payment must be within its deadlines, the block must have room, and the transparent pool's tests must pass. The next block must also be possible, so we assume that rules on timestamps leave it a valid time, and that the block prover has enough nonces for its grinding. Whether a miner chooses to include the payment is another matter.

A wallet's scan finds its change, and every mined payment that an honest device approved to one of its addresses. So a user who has only the seed, the account number and the archives can find those notes and, under the same conditions, spend them. A scan could miss a note through a decryption failure. Our term for this is $T$ times the number of addresses times the KEM's failure rate, which FIPS 203 estimates at $2^{-164.8}$ for ML-KEM-768.

Safety carries across upgrades, fixed in advance, that change only the circuits and the block proof, if the new ones meet the same assumptions (Lemma B(a) of Section S3). Upgrades that change the timing of epochs and anchors, the depths of trees or the room in a block are more delicate. Moving the end of an epoch carelessly can let a note be spent twice, for example. Lemma B(b) gives further conditions under which safety carries across such upgrades too.

### Privacy

In the privacy game, the attacker plays everyone but the honest wallets and builds every chain. Theorem B says that all the bytes which those wallets send can be simulated from a stated leak, even when payments are dropped, wallets are cloned or restored, and the chain reorganizes. The simulator also has stated powers to *credit* notes, that is, to make a wallet's scan accept them as received. These stand for the ways in which an attacker can make notes appear in an honest wallet.

The theorem is for the model written out with [the last step of its proof](../zero-knowledge/privacy-theorem-last-step.md). Its simulator is an explicit program that sees only the leak and the attacker's own bytes. The wallets must validate the chain themselves and ask no server for paths, proofs of absence or the status of a payment, and whether a secret may later be disclosed is fixed when it is first used. An honest wallet includes its host, which holds the keys that open the account's notes. An account whose host or seed is ever compromised counts as the attacker's from the start, so its earlier payments are not covered. The theorem is about the bytes of messages, not their timing or network addresses, and about a ledger whose timing of epochs and anchors, depths of trees and room in a block stay fixed.

Beyond the assumptions for safety, we need $h$ to be a PRF when keyed, and memos that cannot be told from dummy ones, even with a decryption oracle. Theorem S8.1 derives the latter, for one key and one memo, from the KEM and the cipher. Of a KEM that rejects implicitly, as ML-KEM does, it assumes correctness and the properties that [Xagawa](https://eprint.iacr.org/2021/1323) calls SPR-CCA and SSMT-CCA, with our dummy encapsulations as the simulator. The whole ledger loses a further factor of keys times memos.

The bounds on privacy, theft and freezing are stated in terms of these advantages and the signature's. With many users and the prototype's signature and cipher, they give [well under 112 bits](flat-ledger-theorems.md#where-the-assumptions-come-from). Take $2^{30}$ memos, about three years' worth at twelve payments per second. The privacy bound's term for a forged authentication tag on a memo then [reaches 1/2](../../code/systems/flat-ledger-theorems/many_users.out) at $T=2^{69.7}$. It counts only the part of $T$ spent trying posted memos under each address, and not the extractor's allowance.

Every payment shows its fee, its expiry, its transparent part and the amount leaving the shielded pool. The leak itself is listed in Section 5 of the page of theorems. These are the practical consequences that we know of, for it and for the powers to credit.

1. **Retries are linked.** A payment that is relayed but never mined has exposed nullifiers that stay current for 4 to 32 days. A retry near an epoch boundary shows two epochs' nullifiers, and so carries the link forward. In [a simulation](../../code/systems/flat-ledger-theorems-details/models/eras.py), retries about five days apart stay linked for 126 days on average. Retries whose anchors are under four days apart always show a nullifier for a common epoch, so they stay linked for as long as they go on.
2. **The shape shows.** Nullifiers can be told from commitments, and $n$ is visible. A payment has at most 16 inputs, all from one account.
3. **A relayed proof can be recognized on chain.** The chain keeps its stub and its anchor, which merging would hide.
4. **A hired prover learns a lot.** A wallet may hand an approved payment to another party to prove. That party sees the account, holds the approval, and keeps the secrets $\mathsf{nk}$ and $\mathsf{bl}$ of the inputs' addresses. It recognizes the later spend of any note at those addresses whose randomness it knows. That covers the inputs of a payment that is never mined, notes from a payer who colludes, and a copy of a note that it has proved and pays to the wallet. (Copying a change note to a new plan succeeds with probability $2^{-56}$ per mined attempt.)
5. **Approvals expire.** A late retry is visibly a new plan.
6. **Addresses are reused.** An account has only a few, and one of them takes all its change.
7. **Memos can be replayed.** Whoever is told a note, or proves it, can have its memo credited a second time by paying the note's value again. Section S17 of [a supplement on memos](../quantum-proofs/quantum-ledger-reductions-memos.md) sketches a repair for most of this, given honest payers and secret KEM keys.
8. **Reactions show.** What a user passes on, such as a refusal or a new choice of inputs, is outside the leak. An attacker who shows a wallet a fork without some note can test in this way whether a plan spends it.

### Real hashes and quantum attackers

Replacing the oracles by real hashes is the usual heuristic. Our prototype uses keyed BLAKE3 for $G$ and BLAKE2b for $G'$, and [we assume](hash-modes.md) that its keyed calls act as a random oracle. Both oracles can instead be [built from plain BLAKE2b calls](../quantum-proofs/chained-blake2b-oracles.md). In an ideal model of BLAKE2b's cipher, the bound on supply integrity is then [111 bits](../../code/quantum-proofs/chained-blake2b-oracles/bits.out). This slows wallets by [8–16%](../../code/quantum-proofs/chained-blake2b-oracles/bench.out), and validators of full blocks by about 13%, or up to 25% with other parameter sets ([chained](../../code/shared/keccak-block-proof/times-chain.out), [keyed](../../code/shared/keccak-block-proof/times.out)).

The heuristic deserves a second look for the block proof, which leaves Keccak's inner states uncommitted. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir for proofs of that shape, with circuits that compute the challenge hash. Our circuits are fixed, and their uncommitted part is one permutation deep. Whether that rules out such attacks is open.

Quantum attackers are the subject of [a variant](../quantum-proofs/flat-ledger-quantum-variants.md), in which each payment also encrypts part of its witness. Only the prover holds the 32-byte key, so the reduction has to find it by Grover's search. Tachyon asks for [privacy against later readers of the chain](../../goals.md#r19), who may have a quantum computer. Theorem B does not give that by itself. [Its extension to such readers](../quantum-proofs/quantum-ledger-privacy.md) does, in the quantum random-oracle model, if the keyed hash and the memo encryption are pseudorandom against them and nobody's action depends on quantum work.

### What Lean checks

[The Lean development](../../lean/systems/flat-ledger-theorems/) proves that pruning the shielded state changes no verdict, that the interactive wallet proof is knowledge sound (coding theorem included) and that its verifier's view does not depend on the witness, and that a word-level model of the constraints expresses the relation. It proves the bound on supply integrity at the real sizes, taking as hypotheses the block proof's error, the bounds on collisions, the transparent pool, uniform challenges, and the encodings and circuit tables. Time is a number in these hypotheses, not a model of computation. At the real sizes they are met by a run in which a deposit and a spend are accepted, with toys for the hash, the constraints and the signatures. Theft is followed as far as a forged signature, and freezing as far as the host's witness. Privacy is proved on paper.

## What it costs

Our figures are for a payment with two inputs, a payee and change. They come from a prototype of [the wallet proof](../../code/systems/flat-ledger-theorems/) and [the block proof](../../code/shared/keccak-block-proof/), at full size and on synthetic epoch trees. Section 7 of [the page of theorems](flat-ledger-theorems.md) describes it, and says where it departs from the theorems' model.

### Bytes

The table takes a chain that is 20 years old. Tachyon's on-chain figures are for a merged payment with the same two new notes, and a third note would add 0.2 kB.

| Per payment | Flat design | Tachyon ([our estimates](../../code/shared/tachyon-sizes/), December 2026) |
| --- | --- | --- |
| On chain without memo, at 910 payments per block | 908 bytes | 0.77 kB |
| The same, at 75 per block | 3.9 kB | 0.99 kB |
| On chain with memo, at 910 per block | 2.1 kB | 0.83–1.07 kB |
| Upload | 710 kB | about 7.0 kB, whether or not the proof is to be merged |
| Signatures sent by the device | 17 kB | 128 bytes |

Of [the 908 bytes](../../code/systems/flat-design/costs.out), 254 are the payment itself and 312 are its stub. The rest is its share of a 311 kB block proof. That proof still takes 253 kB for 75 payments, which is why small blocks are expensive. If blocks and payments arrive at random, with a mean of 910 per block, a payment takes about 1.0 kB (Section S4).

The row with memos compares two kinds of wallet. Ours send a KEM ciphertext with every payment. Tachyon's send one only at first contact, and [the range](../short-proofs/shorter-proofs-priced.md) allows for that in up to one payment in five. With memos like ours, its payment would take 1.9 kB. Conversely, our payments would take 1.0–1.2 kB in [a variant for stateful wallets](flat-ledger-memos.md), which rely on their files. [We compute](../../code/systems/flat-ledger-memos/prices.out) up to 1.5 kB with uneven blocks, ML-KEM-1024 and the state that a daily sender posts on chain. That variant has weaker theorems and leaks more.

The upload [grows with the chain](../../code/systems/flat-ledger-theorems/payment-proof/test-sizes.out), from 644 kB in year 10 to 841 kB in year 40. A third input or a second payee moves a payment to $n=4$, which uploads up to 1.1 MB and takes 4.6 kB on chain with its three memos. For $n=16$, with the same code and columns, [we compute](../../code/systems/flat-ledger-theorems-details/sizing/payment_proof.out) uploads of up to 2.7 MB.

Other coding arguments give shorter proofs. [Parameter sets](../short-proofs/shorter-proofs-priced.md) built on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) and [a test modulo a random polynomial](../short-proofs/random-modulus-rows.md) bring the 710 kB down to 366 and 287 kB, or to 194 kB with [our own hash-based signer](../signing/hash-signer-many-keys.md). They change the format, and our privacy theorem covers only the format on this page.

A wallet's heaviest cost is reading. At twelve payments per second, [we compute](../../code/systems/flat-ledger-theorems-details/sizing/wallet_reads.py) that every wallet reads 2.2 GB per day, and that restoring one in year 10 reads 8 TB. Across the three sets of ML-KEM, these run from 1.8 to 2.7 GB and from 7 to 10 TB. [The baseline wallet](daily-reads.md), our model of Tachyon's delivery flow, reads 5–10 MB per day to find its payments at ten per second, without padding. Relays carry every upload, or [675–882 GB](../../code/systems/flat-design/costs.out) per day. So twelve payments per second is the load that we model, and 100 is out of reach.

### Time

| Step | Cost in the prototype |
| --- | --- |
| The host makes the wallet proof, in years 10 to 40 | 0.44–0.66 s |
| A relay verifies it | 3 ms |
| The block prover proves 910 payments | 46 s, or 50 ms per payment |
| A validator verifies that block's proofs | 0.29 ms per payment |

These are medians of warm runs ([wallet](../../code/quantum-proofs/chained-blake2b-oracles/bench.out), [block](../../code/shared/keccak-block-proof/times.out)) on one core of a Xeon Platinum 8488C, from a ready witness and, for the validator, from the block's payments and roots. With AVX2 alone, without the GFNI instructions for binary fields, the wallet proof takes 1.1–1.6 s. On [one core of an Arm server](../../code/systems/arm-wallet-runs/flat.sh), from a fresh start, it [needs](../../code/systems/arm-wallet-runs/tables.out) 1.8–2.9 s.

The host starts proving only after the device has signed. Signing twice, as a check, [takes an emulated Cortex-M4](../../code/shared/slh-signer/run.out) 327 million cycles with the SHA-2 variant of SLH-DSA, or 1,890 million with SHAKE. (The table is for SHAKE, and SHA-2 adds 25–40 ms to the wallet proof.)

A miner needs the block proof before it can mine. If it remakes the proof every 15 s as payments arrive, then in [a simulation](../../code/systems/flat-ledger-theorems-details/sizing/closers.py) it [does](../../code/systems/flat-ledger-theorems-details/sizing/closers.out) about three times the work of one proof when blocks are full, and eighteen times in blocks of ten.

## What it gives up, and what could return

Several features of Tachyon have no place in these theorems.

- **Merging.** [Nobody can merge proofs](../../goals.md#r26), take them apart, move them to a newer anchor or rerandomize them.
- **The sync service.** In Tachyon [a service can keep old notes spendable](../../goals.md#r23), and the cost of spending a synced note does not grow with age. Here every spend proves its whole history.
- **Light wallets.** There is no [finding payments without a scan](../../goals.md#r28), and there are no fresh addresses or optional memos. With full blocks, trusting miners instead of validating saves a wallet only about 30% of its reading (Section S9). [Stateful wallets](../wallets/file-keeping-wallet.md) would read far less, with weaker guarantees.
- **The layout of a transaction.** Validators no longer check signatures and balance outside the circuit, and [spends and outputs do not look alike](../../goals.md#r14).

Three further features have a way back through a variant of the design, proved for the first and sketched for the other two.

**Signing and proving in either order.** Our wallet proof needs the signature as a witness, whereas Tachyon allows [either order](../../goals.md#r6). Instead of signing, the device could make a proof of its own, which stands beside the wallet proof. Its statement consists of just two hash calls on the device's secret. Neither proof reads the other, so once the transaction identifier is fixed either may come first. This adds about 110 bytes on chain, and an emulated device sends 121 kB after [579 million cycles](../../code/systems/flat-ledger-theorems-details/approval-proof/run.out), or 1,160 million if it proves twice.

Section S5 proves safety and privacy for a ledger that makes this choice at its start and accepts no signatures. It needs a block proof with the same error on pairs of proofs, which Lemma S5.2 gives for the device's proof priced here. Safety then assumes a PRF too, and its bound on theft is for victims fixed in advance, or for devices with secret randomness. The leak also shows whether two of the device's proofs are the same, so such a device shows when a cloned or restored wallet asks it again.

**A faster signer.** ML-DSA signs faster than SLH-DSA. Even its largest set [takes an emulated device](../signing/stock-mldsa-proof.md) only 45 million cycles on average, or 76 million with further checks, once we count expanding and hashing the key (Section S6). It is also cheaper to verify in our circuit. [A program](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.py) lays its constraints out as in Section S6, and for that layout [we compute](../../code/systems/flat-ledger-theorems-details/sizing/signer_prices.py) that the upload falls by 216, 198 or 197 kB with ML-DSA-44, -65 or -87. That section sketches how the bounds on theft and freezing would then rest on ML-DSA. Restoring and privacy are open for this variant.

**Shared accounts.** Here is a sketch of [threshold custody](../../goals.md#r12). So that shared accounts do not stand out, every payment would prove the same padded number of signatures. [We compute](../../code/systems/flat-ledger-theorems-details/sizing/quorum_seats.py) that each further signature adds 230 kB to everyone's upload with SLH-DSA-128f, or 19, 37 or 38 kB with ML-DSA-44, -65 or -87 packed as above. The account would have to be set up honestly, and a seed alone would no longer restore it. Threshold signatures (sketched in Section S6) and approvals posted on chain (Theorem 2.4 of [the page of wallet options](../wallets/wallet-options.md)) are two other routes.

Merging itself needs a larger change. We see two, which exclude each other. Notes, nullifiers and epoch trees do not depend on the proof system, so a flat ledger could step to recursion and keep them all, provided that its first rules prepare for the step and fix its height and proof system ([a sketch](flat-ledger-theorems.md#a-later-step-to-recursion)). From then on its supply rests on assumed extraction, for old notes as well as new. The privacy theorem ends at the step, or earlier if a wallet makes or delegates a recursive proof before it. Stepping back, at a height also fixed in advance, restores the bound on theft for payments mined before the step or from the return on, but none of Theorem A's other bounds, freezing included, and not the privacy theorem. A ledger that chose the proving device above cannot take the step.

The other change is [the logged design](logged-design.md), which adds a device that proves and then a public log of merges, and still keeps every oracle out of its circuits.
