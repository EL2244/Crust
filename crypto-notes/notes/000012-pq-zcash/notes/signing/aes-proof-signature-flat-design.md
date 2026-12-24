# The AES-256 proof signature in a ledger, on a device and inside a circuit

This supplement continues [the main page on our AES-256 proof signature](aes-proof-signature.md). That signature is short and cheap to make, but its security proof needs a random oracle. A shielded ledger would like to check signatures inside a circuit, where the hash is a fixed function and that proof no longer applies. Here we ask what the signature costs in use, and how much of its proof can be kept.

- **Section S9** tries three places to check it in a ledger without recursion. Checking it inside the wallet's proof is cheap, but leaves the protection against theft heuristic. Publishing it under a hidden key keeps the proof against theft, leaves privacy unsettled, and puts 9.1 kB on chain. Relaying a proof about the AES key beside the wallet's adds 180 bytes on chain, and for that we sketch a reduction.
- **Section S10** compares it with other signers. Among them are our SPHINCS+C variants, stateless hash-based signatures tuned to be checked inside a proof, which we call *hash signers*. Where one of these takes 29 kB and 317 million cycles to sign, this one takes 7.8 kB and 62 million.
- **Section S11** measures our firmware, and shows how faults in it give away the key.
- **Section S12** changes the signature so that more of its security holds for a fixed hash. At 10.1 kB, and given a public random string, forgery reduces to games on AES and the hash, together with the plain soundness of the proof, which remains an assumption. That bound is meaningful for up to about $2^{64}$ signatures in all.

**The signature in brief.** A *device* holds the seed and signs what its user approves. An untrusted *host* drives it, receives its *reply* and does the wallet's other proving. Ordinarily the device must *sign first*, since the host's proof takes the signature as a witness. Some variants below allow [signing and proving in either order](../../goals.md#r6).

The secret is an AES-256 key $z$, the public key $pk=F(z)$ is the encryption of two fixed blocks, and a signature proves knowledge of $z$. The device encodes the outputs of all the S-boxes as rows of polynomials of degree at most $d$. Their values at one point form a *column*, and it commits to $N$ columns in a Merkle tree. It then answers a series of challenges, the last of which names a set $J$ of $\ell$ columns to open. The *short* parameter set gives signatures of 7.1 kB, and the *fast* set 7.8 kB.

The rows are blinded from a pseudorandom *tape*, so that $\ell$ columns show nothing, whereas $d+1$ columns from one tape give $z$. The tape is derived from the seed, the request and the name $bid$ of the firmware's build. The *build hypothesis* says that each name belongs to one correct signer, so that no tape is opened in two ways.

**Conventions.** Notation and plain section and theorem numbers are those of the main page. The other supplements treat [hidden keys and quantum proofs](aes-proof-signature-hiding.md) (S0 to S2), [faults](aes-proof-signature-faults.md) (S3 to S5), [quorums](aes-proof-signature-quorums.md) (S6 to S8) and [plain BLAKE3](aes-proof-signature-blake3.md) (S13). Unless we say otherwise, attackers are classical and the signature uses *suite C*, whose hash is one BLAKE3 compression keyed by data. We [assume that this acts as a random oracle](../systems/hash-modes.md). *Suite P* uses plain BLAKE3 instead. A figure such as "120 bits" means that our bound, with ideal oracles, reaches 1/2 at $2^{120}$ work. A *hash call* is one compression or permutation. Device cycles refer to an emulated Cortex-M4, and M stands for a million.

## S9. The flat design

In [the flat design](../systems/flat-ledger-theorems.md), each payment has one hash-based *wallet proof*, and a *block proof* shows that all the wallet proofs of a block verify. No circuit ever computes a challenge. Instead, a digest of each prover message stays on chain, and validators derive the challenges from these digests, which are called the proof's *stub*. The block proof covers only the rest of the verifier, called Check. It also sees the wallet proof's *ports*, public values that stay off chain.

The design checks the spender's signature inside the wallet proof. That suits a hash signer, whose security reduces to games on a fixed function. Our signature is itself a Fiat–Shamir proof, and would bring the challenges back into a circuit. So we try three places for it:

- **Option I:** inside the wallet proof all the same.
- **Option II:** relayed beside the wallet proof, with a stub of its own.
- **Option III:** in the clear on chain, under a hidden key.

### What we use of the design

Write $\mathcal{H}$ for the ledger's fixed hash, which is TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)). Write $\mathcal{G},\mathcal{G}',\mathcal{G}''$ for its random oracles, which no circuit calls. Wallet proofs take their challenges from $\mathcal{G}$, and accounts take their keys from it.

Theorem A of [the flat design](../systems/flat-ledger-theorems.md) is its safety theorem. It covers *supply integrity*, that no value is created, and *spend authority*, that only approved spends pass. A device approves a payment by signing its identifier $m$. The signer enters the bound as one term, $`U\,\mathsf{euf}`$. Here $U$ is the number of accounts, $T$ is the total work of all parties, and $\mathsf{euf}$ is the probability of forging under one key in time $T$. On the same page, Theorem B gives privacy, and Restore says that the seed, the account number and an archive of the chain suffice to recover funds. Theorem E of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions-set.md) is the counterpart of Theorem A for quantum attackers, with supply in its part (a) and theft in its part (b). Theorems 1 to 3 of [the joint parameter set](../systems/flat-parameter-set.md) carry A, E and B to the smaller format that we price, its set A.

Behind Theorem A stands Theorem C, which extracts witnesses by rewinding. It applies to proofs with *column knowledge*, written (CK): unless a challenge falls in a small bad set, any set of columns on which the verifier accepts often enough decodes to a witness. Simulating a proof needs a second property, (Z1), that its messages and opened columns can be sampled exactly without a witness.

Rewinding roughly squares the attacker's work, and the design spares the signer that loss. Clause 4 of the wallet proof's relation says that the signature on $m$ verifies. By clause 5 the proof shows the signature encrypted under a *wrap key* $`k_{\mathrm{w}}`$, and shows $`k_{\mathrm{w}}`$ encrypted under the keys of each *note*, or shielded coin, being spent. A theft names the note that was stolen, so the reduction can decrypt the forgery from a single run.

### Option I: inside the wallet proof

The flat design asks little of its signer, so ours can simply take the hash signer's place. We use the *plain profile* of Section S1 in its format 5, which does no grinding, never refuses and always gives 10,528 bytes. Its hash is $\mathcal{H}$, under a tag that only the signer uses, with one call for each point. Its network name is the ledger's identifier $pid$, and its request digest and noise are zero. Like every signer of the design, it draws its seed from $\mathcal{G}$ under the account's seed. On this hash [the *bare signer*](../../code/signing/aes-proof-signature-flat-design/device/), which computes everything twice as a check against faults, takes 68M cycles.

One thing is new: the signature depends on the device's build. So the reply carries $bid$, and the host absorbs it into the key $ck_1$ from which it derives its wrap key and its own tape.

**Theorem S9.1 (option I).** Assume that:

1. the new constraints hold if and only if the signature's verifier accepts;
2. the new symbols have degree at most 4 and read no entry reserved for masks or keys, each new equation has a weight and monomial of its own within the format's cap on degrees, and the new rows fit in the grid of the proof's type, so that no round's error grows;
3. the block proof has constraints that evaluate the new symbols, and keeps its round error;
4. Check stays within the time limits of the ledger's theorems.

Let $pid$ name this signer in place of those that the joint format lists. Then Theorems A, B and E, Restore, and Theorems 1 to 3 of the joint parameter set carry over to option I, under their own hypotheses and as far as they are proved there, with or without their cap of $2^{64}$ signatures per key. The bounds on supply are unchanged. They need only the last three assumptions and correct constraints for the rest of the relation, since their proofs never read the test of the signature.

Here $\mathsf{euf}$ is that of our signature, with $bid$ chosen among builds that meet the build hypothesis. In the privacy game, the move Plan also names the device's build. The moves Release and Job leak its symbol, a label that can only be compared for equality, and leak its value if the account's key is open to the observer.

*Proof (a sketch for Theorem B).* These theorems use only the following facts about the signer. It is stateless and deterministic. Once its seed is drawn, it calls none of the oracles. Honest signatures verify, which for the plain profile is true with every $\mathcal{H}$. They have a fixed length, so that their encryption shows nothing. And the verifier can be written as constraints of the form that Section 6 of [the flat design](../systems/flat-ledger-theorems.md) requires. The cap appears only in the forgery game, to which the reduction forwards each pair $(bid,m)$ once. A new $bid$ gives the host a new wrap key and tape. So what a host releases depends on the build only through values that repeat exactly when the build's symbol does, and the hops for Theorem B go through with that symbol added to their index.

The wallet proofs of Theorem E and of the joint format keep that form of constraints, and change how the rows are committed and tested. So the form is the one new point, since the verifier multiplies in $`L=\mathbb{F}_{2^{128}}`$. The wallet proof's field also has $2^{128}$ elements. Fix an isomorphism from $L$ to it, and let $`\mathsf{e}_1,\ldots,\mathsf{e}_{128}`$ be the images of the basis in which $L$ is written. Let $\mathsf{a},\mathsf{b}$ be two 128-bit windows of a witness row. The products $`\mathsf{e}_i\mathsf{e}_{i'}`$ expand in the basis with coefficients in $`\mathbb{F}_2`$, so as formal polynomials in the bits,

```math
\Big(\sum_i\mathsf{e}_i\mathsf{a}_i\Big)\Big(\sum_i\mathsf{e}_i\mathsf{b}_i\Big)=\sum_j\mathsf{e}_j\cdot(\text{bit }j\text{ of }\mathsf{ab}).
```

Bit $j$ of $\mathsf{ab}$ is a fixed polynomial of degree 2 in the row, with coefficients in $`\mathbb{F}_2`$, and so it is a symbol in the sense of that section. To say that a third window holds the product takes 128 equations on bits. They share one index under the weights $`\mathsf{e}_j`$, which are independent over $`\mathbb{F}_2`$. That is the required form, and the left side evaluates all 128 symbols with one product. Products in the subfields are special cases, and squares and square roots are linear on bits. The plain profile sends all of $V$, so its verifier never divides. Each value is then a function of earlier ones, and the constraints need no hints and no challenges. ∎

[A model of this circuit](../../code/signing/aes-proof-signature-flat-design/flat/rows.py) runs the verifier on real signatures, laying out most of its arithmetic and counting the rest. It takes 291 hash calls to check the signature, 78 to encrypt it, and 1,176 witness rows of field arithmetic and copies. Four rows take the room of one hash call, so the total is worth 663 calls. That is a third of one block of the wallet proof's grid, which has room for 2,048, and SLH-DSA-128f takes thirteen. Set R13 of our [hash signers for this design](hash-signer-many-keys.md), the cheapest to check, takes 1,321 calls for the check alone.

The price is hidden in $\mathsf{euf}$. It is still a falsifiable game on a fixed function, but it no longer reduces to anything simpler. Theorem 3 reads and programs the signature's hash, which the circuit now computes, so applying it here is the random-oracle heuristic. [Bartusek et al.](https://eprint.iacr.org/2019/997) give contrived counterexamples to that heuristic for proofs built on Merkle trees. Our hash signers, in contrast, reduce to the games of [Hülsing and Kudinov](https://eprint.iacr.org/2022/346) for every $\mathcal{H}$.

If we accept the heuristic, part (b) of the Corollary of Theorem 3 bounds forgery under any of the $U$ keys, while other seeds are stolen adaptively, by $`T\varepsilon+\delta_{\mathrm{col}}+3\delta_{\mathrm{sim}}+U\,\mathrm{Adv}_1^{\mathrm{ow}}`$. The plain profile has $\varepsilon=2^{-125.2}$ (Section S1), so this bound alone [gives](../../code/signing/aes-proof-signature-flat-design/flat/prices.py) 124 bits. As in Lemma 3 of [the hash signer under many keys](hash-signer-many-keys.md), it may replace $`U\,\mathsf{euf}`$ in Theorem A at a further cost of $UT2^{-256}+U^22^{-257}$. Leaving aside failures to decrypt a payment, [we compute](../../code/signing/aes-proof-signature-flat-design/flat/prices.py) 120 bits for the whole ledger at $2^{30}$ keys, the same as with our hash signers.

Given a public random string and a key of its own, the *tag form* of Section S12 would restore a reduction for every $\mathcal{H}$, for up to about $2^{64}$ signatures in all. But one of the things that it reduces to is the soundness of Fiat–Shamir on $\mathcal{H}$, which again has only a heuristic value.

Against quantum attackers, option I keeps the bound on supply and has no figure for theft. Theorem E(b) needs $\mathsf{euf}$ at $T=2^{67.6}$, where a bound for rounds of about 128 bits is vacuous, as are the bounds of the hash signers in the table below. The quantum proofs of Section 8 also leave out this profile and stolen seeds.

### Option II: relayed, with a stub of its own

The flat design already knows how to carry a proof without computing its challenges in a circuit. So we can treat the signature as one more proof. The device makes an *approval proof* with statement $m$, whose stub goes on chain beside the wallet proof's. Validators derive the challenges of both, and the block proof checks both. Section S5 of [the flat design's supplement](../systems/flat-ledger-theorems-details.md) does this for a device that proves knowledge of a hash preimage, and we take over its rules. In particular, the device draws its tape from $\mathcal{G}$, under the seed, $pid$, the account, the proof's type, the name of its build and everything in the request.

Because of the squared work, each digest of a stub has about 60 bytes. The signature's 19 rounds would leave 1,140 bytes on chain, more than the rest of a payment keeps there apart from its memo. [The logged design](../systems/logged-design.md) proves the same kind of statement about AES in three rounds, by letting the messages grow, and we use its approval proof. We compile it like the wallet proof: trees and digests use $\mathcal{H}$, with a 32-byte salt in each leaf, the challenges come from $\mathcal{G}$, and where a round grinds the device takes the least nonce that works. It has 30 kB and a stub of 180 bytes. Theorem S3.2 of [that design's soundness proofs](../systems/logged-ledger-theorems-soundness.md) gives it (CK), (Z1) and completeness, with round errors of $2^{-133.2}$, $2^{-125.4}$ and $2^{-125.8}$.

**Keys and ports.** The account secret $z$ comes from $\mathcal{G}$ and is used for no other purpose. Its public key $\mathsf{Y}=F'(z)$ is the encryption of three fixed blocks with the last byte dropped, and it replaces the approval word of S5. Each of the two proofs computes a commitment to $\mathsf{Y}$ under the wrap key, and there is a separate wrap key for every planned payment:

```math
\mathsf{c}=\mathrm{AES}_{k_{\mathrm{w}}}^{256}(7\text{ blocks})+\mathcal{M}\mathsf{Y}\in L^7.
```

The matrix $\mathcal{M}$ is a Hankel matrix over $L$, read from $\mathcal{G}''$ at one point that names $pid$, drawn first and never programmed. The wallet proof shows that $\mathsf{c}$ commits to the key of the notes being spent, and the approval proof that it commits to $F'(z)$ for some $z$. In each proof $\mathsf{c}$ is a port, so the first digest $`\mathsf{d}_1`$ covers it before any challenge is drawn. Every query for a challenge reads the statement and $`\mathsf{d}_1`$. The block proof tests that the two ports are equal. Neither proof reads the other, so they can be made in either order.

At most one 376-bit string in $2^{120}$ is a key. So a reduction can swap the victim's key for random blocks, which goes unnoticed if AES is a PRP. The commitment binds by counting, and a forged approval becomes a proof of a false statement. Rewinding the forger then has to yield a hash collision. Only the hash faces the squared work, while AES faces a single run.

**Spend authority.** We adapt Theorem A′ of S5. Let $\varepsilon'$ be the bound of Theorem C over the rounds of approval proofs, with collisions of $\mathcal{H}$ on 62 bytes, without the term for the block proof, and with $T/W_1$ added for collisions of $`\mathsf{d}_1`$. Let $\mathsf{prf}$ be the advantage against $\mathcal{H}$ as a PRF under up to $T$ keys, and $\mathrm{prp}$ the advantage against AES-256 as a PRP on three fixed blocks under one key, both in time $T$.

**Theorem S9.2 (option II, sketch).** Take the hypotheses of Theorem A′, among them that the block proof checks pairs of a wallet proof and an approval proof. Let each name of a build belong to one correct approval prover. Let the circuits for $\mathsf{c}$ be correct, and let the wallet proof's meet hypotheses 2 to 4 of Theorem S9.1. For seeds fixed in advance as never revealed, Theorem A holds with $`U\,\mathsf{euf}`$ replaced by

```math
\varepsilon'+3\,\mathsf{prf}+T^22^{2-|\mathsf{d}_1|}+U(\mathrm{prp}+2^{-119})+UT2^{-256}+U^22^{-257},
```

and with no cap on the number of approvals. As in Theorem A′, the term that pays for two nonces of a round giving one digest runs over both kinds of proof. The $2^{-119}$ is paid once for each ledger identifier $pid$ that is tried.

*Proof sketch.* From the stolen note, decrypt the wrap key $`k^{*}`$. Let Forge′ be the event that the run is clean in the sense of Theorem C, that $`\mathsf{c}=\mathrm{AES}_{k^{*}}^{256}+\mathcal{M}\mathsf{Y}_u`$ for a victim $u$, and that $u$ is unrevealed and never approved $m$. As in Theorem A′, the wallet proof's witness holds $`\mathsf{Y}_u`$ and $`k^{*}`$. So it is enough to bound Forge′, which can be decided in time $T$.

Simulate the approval proofs of these accounts, as in hop (3) of the proof of Theorem B. Only $\mathcal{G}$ is programmed, and the unopened leaves become uniform by $\mathsf{prf}$ on their salts. A point to be programmed may have been queried already, and the argument by shadow keys in that proof bounds this by $`2\,\mathsf{prf}+T^22^{2-|\mathsf{d}_1|}`$. Approvals count in $T$, so no cap is needed. Make each $z$ uniform, for the last two terms, as in Lemma 3 of [the hash signer under many keys](hash-signer-many-keys.md). Now $z$ is read only through $\mathsf{Y}$, and we replace each $`\mathsf{Y}_u`$ by distinct uniform blocks, less the last byte, at a cost of $\mathrm{prp}$ in a single run. The simulator needs no witness, and its proofs pass for every $\mathsf{c}$.

By Lemma 2 of [the logged design's theorems](../systems/logged-ledger-theorems.md), except with probability $U2^{-119}$ no commitment to a $`\mathsf{Y}_u`$ is also a commitment to some $F'(z')$, or to another account's key. If the forged approval proof reuses a programmed query, that query reads $m$, and so was made while simulating another account's proof on $m$. Then two first digests collide, since their ports differ. Otherwise we run the extractor on the forged proof. Its statement has no witness, so the extractor gives a collision. ∎

Take $\mathrm{prp}=T2^{-255}$ and a generic value for $\mathsf{prf}$. On set A, [we compute](../../code/signing/aes-proof-signature-flat-design/flat/prices.py) that the sketched bound gives 118 bits for $2^{30}$ keys, or 120 if each round of the approval proof grinds eight bits. That matches option I, but now with no oracle in any circuit. (The logged design charges all its wide collisions at $2^{240}$, and so gets 114 for the same proof.) If the attacker chooses adaptively which seeds to steal, the reduction has to guess the victim. That costs a factor $U$, and leaves 94 bits, or 102 with grinding.

Privacy can be sketched along the lines of the proof of Theorem B′, which accompanies Theorem A′, substituting $\varepsilon'$ and the terms in $U$ for $`U\,\mathsf{euf}`$. A wrap key that remains secret appears only in $\mathsf{c}$. Over $n_P$ planned payments, the distance $\Delta$ therefore grows by $n_P$ times the sum of $21\cdot 2^{-128}$ and the advantage against AES on seven blocks.

**Can the stub shrink further?** One might hope to share challenges across a batch of payments, take them from the ledger or let the host grind them. A device that holds only a seed cannot allow any of these.

**Proposition S9.3 (challenges from the host).** Take a proof that commits to columns which the tape fixes, any $d+1$ of which give $z$, as ours and the approval proof do. Suppose that a device holds only a seed, with no other state or randomness, and that $J$ is derived through the oracle from a string that the host chooses freely and the tape does not read. Then the host can learn $z$ by repeating one request.

*Proof.* Repeat the request with new strings. The tape, the columns and the root stay the same, and each string gives an independent $J$. After a few runs, usually two in the short set, $d+1$ columns are open. ∎

Letting the tape read the string is no way out, since the string is then fixed before the root and is no longer a challenge. Narrower digests do not look promising either. Call a round *critical* if an efficient prover without a witness can always win when it sees that round's challenge before choosing its message. In the model of Proposition 1 of [the ledger theorem](../systems/ledger-theorem-no-oracle.md), a black-box reduction to collisions at the birthday bound needs $2(2\lambda-b)-11$ bits of digest in such a round, for $\lambda$ bits with $b$ bits of grinding. At $\lambda=120$ and $b=8$ that is 57 bytes, against the approval proof's 60, though we have not shown which of its rounds are critical.

### Option III: on chain, under a hidden key

The final option keeps separate Fiat–Shamir challenges for the signature and leaves its verification to validators. Because the signature's hash then never enters a circuit, its standalone security theorem applies, but all 9.1 kB of the signature remain on chain.

To hide who signed, we use the hidden-key signature of Sections 10 and S6. The host commits to $pk$ as a pair $(\mathsf{u},\mathsf{w})$. A 256-bit secret $\mathsf{s}$ opens $\mathsf{u}$ to a mask $\mathsf{g}$, a hash $\mathsf{h}$ of $\mathsf{u}$ chooses a checksum, and $\mathsf{w}$ is $pk$ with its checksum under the mask. The device signs under this commitment, and the wallet proof contains the *link*, which shows that the commitment holds the account's key. The ledger changes as follows.

- *The signature* uses suite C and a single format, and its points are realized as queries to $\mathcal{G}$ under dedicated tags. Its seed is drawn from $\mathcal{G}$ under the account's seed, and its constant $\mathsf{n}$ is $\mathcal{G}$ evaluated at a label identifying $pid$, drawn first so that no rewinding changes it. The generator $\mathsf{pad}$ applies $\mathcal{H}$, under a new tag, to $\mathsf{s}$ and constants.
- *The device* performs Approve's tests, computes $(\mathsf{u},\mathsf{w})$ from $pk$, $m$ and the request's random value, and signs $m$. When a payment has no real input, the host carries this out under a throwaway key.
- *A version* of the payment includes $\mathsf{u}$, $\mathsf{w}$ and the signature in its unsigned data. Validators recompute $\mathsf{h}$ from $\mathsf{u}$ independently, and verify the signature on $(\mathsf{w},\mathsf{h})$ together with that version's $m$. These same $\mathsf{u},\mathsf{h},\mathsf{w}$ appear in the statement of the wallet proof.
- *The relation* replaces clause 4's signature check with the link: the witness contains $\mathsf{s}$, $\mathsf{g}$ and the $pk$ used by clause 1, and these yield $\mathsf{u}$ and, under $\mathsf{h}$, $\mathsf{w}$. Clause 5 contains no signature ciphertext, and wraps $\mathsf{s}$ instead of $`k_{\mathrm{w}}`$.

**Theorem S9.4 (option III).** Assume that the circuits are correct for this relation, with hypotheses 2 to 4 of Theorem S9.1, and the build hypothesis. Let devices answer $q\le T$ distinct requests, each of which runs out of nonces with probability at most $\nu_{\bot}$ on fresh points of $\mathcal{G}$. Let Approve log a request when it passes the tests, whether or not a signature follows. Then Theorem A carries over, under its hypotheses other than those on the signer. For the five events other than freezing, $`U\,\mathsf{euf}`$ is replaced by

```math
S+UT2^{-256}+U^22^{-257},
```

where $S$ is the bound of Theorem S in Section S6 at $Q=T$. For all six events, it is replaced by that sum plus $`q\,\nu_{\bot}+\delta_{\mathrm{col}}+3\delta_{\mathrm{sim}}`$. The term $2^{-129}$ in $S$ is paid once for each $pid$ that is tried.

*Proof.* We follow the proof of Theorem A. Nothing in it programs $\mathcal{G}$, and no circuit calls it, so Theorem C applies with the signature's queries as part of the run. The finders that rewind hold all the seeds, and sign freely. The steps on supply, doubling, deviation and lost outputs read clause 4 only for the plan's word, and stand.

For theft, take the stolen note's opening and the ports. Clause 5 gives a value $`\mathsf{s}^{*}`$, and we let $`\mathsf{g}^{*}`$ be the first five elements of $`\mathsf{u}+\mathsf{pad}(\mathsf{s}^{*})`$. Let Forge be the event that the account is unrevealed, that $`\mathsf{s}^{*}`$, $`\mathsf{g}^{*}`$ and its $pk$ give the version's $\mathsf{u}$, $\mathsf{h}$ and $\mathsf{w}$, and that the account never logged $m$, so that its signer never ran on $m$. This is decided within the run. Barring a collision, the wallet proof's witness has that opening, and so that $pk$ and $`\mathsf{s}=\mathsf{s}^{*}`$. The link then says that these values give $\mathsf{u}$ and $\mathsf{w}$, and $\mathsf{h}$ is the validators' own. So outside Forge the account logged $m$, and theft and freezing follow as in Theorem A.

If Forge holds, then $`(\mathsf{s}^{*},\mathsf{g}^{*})`$ and the signature on chain are a signature on $m$ under $pk$, in the sense of Theorem S. That theorem's attacker runs the whole ledger once, and steals a seed when its account is revealed. Its oracle is independent of $\mathsf{pad}$, since $\mathcal{H}$ is a fixed function. Drawing the signature's seeds from $\mathcal{G}$ costs the next two terms, as in Lemma 3 of [the hash signer under many keys](hash-signer-many-keys.md).

The signer can now refuse. Theorem S counts refused queries like answered ones, and among the six events only freezing asks an honest spend to succeed. So the event Stop enters the argument for freezing alone, and for the other five we apply Theorem C with Stop left out of Short. For freezing, we add to Stop that the device of an unrevealed account runs out of nonces. In the simulated games of Theorem S, which cost $`3\delta_{\mathrm{sim}}`$, a new request has a new root unless digests collide. Its challenge points are then fresh, and it fails with probability at most $\nu_{\bot}$. ∎

If the nonce ranges are used in full, $\nu_{\bot}<2^{-250}$ by part 5 of Section S1, and [our computation](../../code/signing/aes-proof-signature-flat-design/flat/prices.py) yields 120 bits at $2^{30}$ keys. If a device cuts off its long searches at 28 times their mean, each one fails with probability roughly $2^{-40}$. The bound for the five events does not change. The bound that includes freezing then says nothing beyond about $2^{39}$ requests in all, though a host can repeat a refused request with new randomness. The privacy of option III is unsettled.

Restore holds for options II and III as far as Theorem A does, which in option II is for seeds fixed in advance as never revealed. Its proof uses only Scan, the tests of Approve and the bounds on deviation and freezing, and the device still needs only its seed and the request. A device that accepts the request and then runs out of nonces counts toward freezing. The two options share two limits. Theorem E is not carried over to them, even for supply, so quantum attackers are open. And the device's output leaves the wallet unencrypted, so a malicious device could use it as a covert channel.

### What each option costs

The table is for a payment with two inputs, on set A with 60-byte commitments, in the chain's twentieth year and with 910 payments per block. The *upload* is what a wallet sends to the block prover. Uploads and on-chain bytes are [computed](../../code/signing/aes-proof-signature-flat-design/flat/prices.py) from the design's formulas for the sizes of its two proofs. They give each option one block of the wallet proof's grid, and count the block proof by the hash calls that it checks, without the new field arithmetic. Option III's reply is the signature of 8,909 bytes; the host computes the commitment's 240 bytes itself, and both go on chain. On-chain bytes include a share of the block proof, and the payee's ML-KEM ciphertext adds 1,168 more.

| Signer | Reply (kB) | Upload (kB) | On chain (bytes) | Device (M cycles) | RAM (kB) |
|-|-:|-:|-:|-:|-:|
| [SLH-DSA-128f](../../code/shared/slh-signer/run.out) | 17 | 288 | 837 | 1,890, or 327 with SHA-2 | 3 |
| [Our hash signers](hash-signer-many-keys.md) of about 127 bits (S0, R13, P0) | 18–24 | 184–200 | 820–823 | 933–1,008 | 4 |
| **I** | 10.6 | 176 | 819 | 68 | 28 |
| **II** | 30.5 | 196 | 1,003 | 181 | 45 |
| **III** | 8.9 | 175 | 9,966 | 125 | 53 |

Cycles and RAM are emulated, for signers that compute twice. Those of option II are for [the logged design's firmware](../../code/systems/logged-design/chain/run_device.out), which also tests the request, and whose RAM [includes its stack](../../code/signing/shorter-device-replies/run_chain.out). The others are for bare signers. Option III's are for BLAKE3 as the oracle. The hash signers here run on TurboSHAKE, and are not the one that takes 317M cycles in Section S10. [A faster set](hash-signer-many-keys.md#the-flat-design) with 21 layers, F21, takes 419M cycles, with a reply of 28 kB.

Against our hash signers, option I changes the ledger's bytes very little. What it buys is device time, for seven times the RAM and the loss of a reduction. Option II recovers a reduction, in sketch, for about 180 more bytes on chain, and it can sign in either order. So can option III, at twelve times the bytes. A standard signer is competitive in upload: with assumed circuit sizes, ML-DSA [comes to 168–192 kB](../short-proofs/shorter-proofs-priced.md), depending on its parameter set.

To see what the user would feel, take a device at 64 MHz with a 12% margin, and add 7M cycles for the wallet around a bare signer, without the known-answer test (Section S11). We then estimate that the device replies after 1.3 s with option I, 3.2 s with option II and 2.3 s with option III. SLH-DSA-SHA2-128f takes 6 s, and our hash signer S0 would take 16 s. Except in options II and III, the wallet proof can only be finished after the reply.

In all three options, a fault that makes the device open one tape twice can give away the key, by the differential fault attack of Section S11. Our hash signers also lose most of their security to a fault that reuses a one-time key (Section S10).

## S10. Comparing signers

How does this signature compare with other signers in a ledger? We ask that of [the recursive design](../systems/recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge, and which uses [a hash signer](recursive-hash-signer.md). For an account with one device, our signature gives a shorter reply and a quicker device, and little else. In return it needs more RAM, and its security proof does not reach inside the circuit.

We also compare it with two standards, and with three more signers of ours that sign by making a proof:

- [The line signature](aes-line-signatures.md) proves knowledge of a 128-bit AES secret.
- The hidden-key signature of Section 10, called P5 in the tables, signs under a commitment to the key. It allows signing and proving in either order.
- [The key proof](signer-proof-payments.md) does the same from hashes alone, with one hash for its key and another for the commitment.

The design builds its proofs from *recursive steps*, which can verify other proofs. In its 81 kB variant a step has room for 3,903 hash calls. The last two columns give the calls that check one signature, and the number of signatures for which a step that verifies no other proof has room. Ours are those of Section S4, where the signatures of a step share their last rounds, so that each further one takes fewer calls than the first. With two sets of shared rounds, as the design's circuits are laid out there in suite P, the step holds 14 or 12 in place of 17 or 15.

| Signer | Bytes | Bare signer (M cycles) | In firmware (M cycles) | RAM (kB) | Hash calls | Per step |
|-|-:|-:|-:|-:|-:|-:|
| **This signature, short** | 7,146 | 87 | 109 | 24 | 235 | 17 |
| **This signature, fast** | 7,775 | 41 | 62 | 25 | 264 | 15 |
| Hash signer | 29,436 | 301 | 317 | 6 | 1,663 | 2 |
| [Its narrow set](hash-signer-many-keys.md) | 21,684 on average | 235 | – | – | 1,350 | 2 |
| Line signature | 11,055 | 72 | – | 19 | 176 | 22 |
| P5, short | 9,149 | 125 | 162 | 54 | 307 | 13 |
| P5, fast | 9,698 | 88 | 125 | 55 | 323 | 12 |
| Key proof | 11,568 | 103 | 138 | 16 | 330, mean of ten | 10 |
| SLH-DSA-SHA2-128f | 17,088 | 327 | 345 | 3 | its own step | 1 |
| [ML-DSA-87](stock-mldsa-proof.md), with its key | 7,219 | 48 | 66 | 16 | its own proof | 1 |

A bare signer computes everything twice. The firmware adds self-tests and the rest of a wallet, which is the same for all signers. Section S11 has our firmware, and [one table](../../code/systems/recursive-design-specification/firmware.out) has the others. The RAM is what is in use while signing, in the firmware where there is one. The key proof takes 59M alone, or 94M in firmware, if it computes only once, and its field products fill a step before its hash calls do. P5's bytes include the commitment. The line signature's hash calls are the 174 of its own page plus two that tie a signature to the step.

### Against the hash signer

The fast set cuts the reply from 29 kB to 7.8 kB, and the device's work from 317M cycles to 62M. We compute that the device then takes 1.1 to 1.4 s, depending on the speed of its flash, against 1.9 to 2.6 s for the short set and 5.6 to 8.8 s for the hash signer. Sending the reply comes on top of this, and so does [the host's last step](../systems/build-timings.md), which has the same size for all three. Much of this lead would vanish on a device that hashes in hardware (Section S11).

One might expect more from a check that takes a sixth of the hash calls. But a step has a fixed size, so the proof does not shrink. The spare room helps shared accounts instead. By the counts of Sections S4 and S13, a wallet's last step holds seven short or six fast signatures, where it holds one from the hash signer. Sixteen replies that arrive together take three steps instead of sixteen.

The hash signer has the stronger guarantees. With an ideal hash and $2^{30}$ keys that each sign $2^{64}$ messages, [its bound](recursive-hash-signer.md) gives 150.9 bits against classical attackers and 74.4 against quantum ones. The oracle terms of our bounds give 126.7 and, for sequential quantum queries, 62.2. Our estimate of the remaining term, for inverting AES, leaves both as they are, the second for an attacker who does little work between queries, though it limits the bound for parallel queries (Section S2). The hash signer's 24 extra classical bits come from its wide parameters, and its narrow set, at about 127 bits, is the even match.

The deeper difference is that the hash signer's reduction holds for a fixed hash, and so inside a circuit. On assumed values for the games that it reduces to, its bound for $2^{30}$ keys reaches 1 at $2^{121.7}$ work, or at $2^{94.4}$ if each game is credited with only 128 bits. Inside a step, all four signers that make a proof rest on the random-oracle heuristic, and none has a bound on quantum forgers.

Under one fault per run, our signer's refusals leak its key (Section S11), and [the hash signer's](recursive-hash-signer.md#other-faults) leak its seed. Two equal faults can give away our key outright. In our hash signer they can make a one-time key sign twice, as in the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). That still leaves the forger a search, whose median cost [we estimate](hash-signer-many-keys.md#faults) to be at most $2^{63}$ tries.

### Against the others

The line signature needs fewer hash calls and less RAM, and a step checks 5 rounds of its proof against 40 of ours, counting those that the host adds (Section S4). It owes much of that lead to its short key. With Rijndael-256 in place of AES-128, [we estimate](../../code/signing/aes-proof-signature-flat-design/counts/line_signature.py) that it would take 19.7 kB, 154M cycles, 32 kB of RAM and 302 hash calls, all more than ours.

What our longer key buys is room for the reduction, which in both signatures loses a factor of the number of keys. Over $2^{30}$ keys, the line signature's term for finding a key reaches 1 at $2^{96.6}$ work, down from $2^{126.6}$ for one key. Ours reaches 1 at $2^{225}$, so our bound keeps the 126.7 bits of its oracle terms.

Between the two signers that allow either order, the hidden-key signature has fewer bytes and hash calls, and takes similar cycles in 34 to 55 kB of RAM against 16 (Section S11). It also has a security bound for a ledger in which no circuit checks it (Section S6).

On the device, ML-DSA-87 is level with our fast set, in two thirds of the RAM, and it is a standard. Its price falls on the host, which needs a separate proof to check it.

Outside a circuit there are shorter signatures, and they have been run on real Cortex-M4 boards. Those measurements are for signing once, and compare only loosely with our emulated figures, in which one pass takes 43M (short) or 20M (fast). Their RAM also leaves out the buffer for the signature, which ours includes.

- [Aranha et al.](https://eprint.iacr.org/2025/1261) run version 1.1 of FAEST-128 with 43 kB of RAM. Its fast set signs in 187M cycles and its short set in 1,392M. In [version 3](https://faest.info/faest-spec-v3.0.pdf), the two sets have 5,170 and 4,066 bytes.
- [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) sign with MQOM in 38 to 77M cycles and 10 to 12 kB of RAM, or in 116 to 183M and under 6 kB, for signatures of 4.0 to 3.3 kB.
- The same paper lists ML-DSA-44, which has 3.7 kB with its key, at 12M cycles in 5 kB of RAM.

Our signature spends its extra bytes on a verifier that is small in a circuit. It checks 15 or 20 Merkle paths, where FAEST's verifier recomputes thousands of the signer's seeds.

## S11. The device, and faults

Can a small device run a prover? Ours signs in one to three seconds, in about 25 kB of RAM. It is not safe against faults, though. One fault in each of 256 approved runs gives away the key, and so can two equal faults in a single run.

All our figures come from [an emulator](../../code/shared/cortex-emulator/), which charges each instruction by its class, so they are a model's counts and not a board's. To get seconds we assume a 64 MHz clock and add a 12% margin, as [the recursive design](../systems/recursive-design.md) does. Flash has no wait states unless we call it *slow*, which means three wait states for each 8-byte line.

### The tested firmware

Section S3 gives two schedules for a device, both of which compute everything secret in two passes. When the passes disagree, *schedule S⁻* refuses to sign, while *schedule S* runs that stage again. Our *tested firmware* is [a wallet](../../code/shared/device-shell/) that checks a request, shows it and, once it is approved, signs under S⁻ in this order:

1. It hashes its own code to get $bid$.
2. Pass A computes the tape, the tree and the proof's messages. Memory is wiped.
3. Pass B computes the tape and the messages again, and puts the messages in the output buffer. The two passes are compared.
4. It runs self-tests: a second hash of the code, a test of RAM and stack, and a known-answer test.
5. It searches for the nonce that gives $J$, twice, with two separate routines.
6. It computes the tree again, and puts the opened columns and their paths in the buffer. Memory is wiped, along with the copies of the seed.
7. A final check replays the hash chain, the nonces and the paths from the buffer, against pass A's record. Only then are the bytes sent.

Only the searches for nonces vary much in length. So [we emulate](../../code/signing/aes-proof-signature-flat-design/device/whole.out) 16 payments from reset to the last wipe, fit a fixed part and the cost of one try, and apply these to the nonces of 16,000 signatures.

| Firmware | Mean (M cycles) | 99th percentile | Seconds | With slow flash | RAM while signing (kB) | RAM needed (kB) | Flash (kB) |
|-|-:|-:|-:|-:|-:|-:|-:|
| Short set | 109 | 149 | 1.9 | 2.6 | 23.6 | 23.9 | 92 |
| Fast set | 62 | 73 | 1.1 | 1.4 | 24.9 | 25.1 | 92 |
| [Hash signer](../../code/systems/recursive-design-specification/firmware.out) | 317 | – | 5.6 | 8.8 | 6.3 | 15.2 | 74 |

So our lead over the hash signer is a factor of 2.9 for the short set and 5.1 for the fast set. In suite P, the same firmware [takes 110M or 63M](../../code/signing/aes-proof-signature-blake3/device/whole.out). It needs about 22M more than the bare signer. The known-answer test takes 15M of that, and the other 7M go to the hashes of the code, the test of memory and the wallet, whose checks of the request take 3M. The searches give up after a fixed number of tries, which caps a run at about 486M in the short set and 140M in the fast set.

Our firmware for schedule S, which lacks the checks on the searches and some rules of Section S3, takes 114M or 69M. To hide whether a rerun happened, it would also have to wait as long as the longest one takes, and would then reply after about 170M or 87M. Section S3 shortens that wait in the short set by building the tree in three parts.

### Where the cycles and the memory go

The short set pays for its size with a larger tree, of 3,328 columns against 1,024. In [the emulator's profile](../../code/signing/aes-proof-signature-flat-design/device/run.out), a column of the short set costs about 8,100 cycles: four hash calls at 1,005 each, 1,800 for the FFT and 2,230 for a change of the field's basis. In one pass the tree takes 26.9M in the short set and 8.6M in the fast set. The long searches add 6.5M or 1.4M on average (Section S3), and the proof's messages about 9M.

[The bare signers](../../code/signing/aes-proof-signature-flat-design/device/) keep the two passes and the final check, and drop the wallet and the self-tests. They show what the variants cost on average.

| Bare signer | Short (M cycles) | Fast (M cycles) | Short, RAM (kB) | Fast, RAM (kB) |
|-|-:|-:|-:|-:|
| The basic signature | 86.9 | 40.6 | 22.6 | 23.9 |
| The same, under schedule S | 92.4 | 46.2 | 27.0 | 26.0 |
| P5 | 124.6 | 88.1 | 53.3 | 54.2 |
| P5, recomputing its weights to save memory | 139.0 | 102.5 | 33.0 | 34.0 |
| Plain profile (formats 6 and 5 of Section S1) | 90.4 | 36.0 | 23.3 | 27.4 |
| Plain profile, on TurboSHAKE's permutation | 234 | 67.9 | 23.9 | 28.0 |

Recomputing the weights adds 14.4M on the same inputs, and its row adds that to the means of P5. As tested firmware, [the hidden-key signer](../../code/signing/aes-proof-signature-flat-design/device/hidden/) takes 162M or 125M in about 55 kB of RAM, or 182M or 145M in about 35 kB.

None of these comes near the 16 kB or so that suffice for the hash signer and the key proof. The whole reply waits in a buffer for the final check, and that buffer and the 23 committed polynomials alone take 11.4 or 12.9 kB.

All these signers give the same bytes as the reference code on our test inputs. For those that grind, [the same script](../../code/signing/aes-proof-signature-flat-design/device/run.py) compares traces of addresses and branches, with the challenges and one public message held fixed. The traces are equal across the three or four keys tried. Lookup tables are indexed by public challenges, and we assume RAM without a cache.

### Would hardware help?

An AES unit hardly helps, since it hides the S-box outputs that the prover needs, and computing these, along with the keys and the tape, takes under 0.4M cycles per pass anyway.

A hash unit helps the hash signer more than it helps us. Suppose that both signers move to a hash that the unit computes in 200 cycles per call. That allows for the bus and two blocks of SHA-256, which take 64 cycles each in [Saarinen's](https://eprint.iacr.org/2024/367) accelerator. The tested firmware spends 46% (short) or 33% (fast) of its time hashing, so it would fall to 69M or 46M. The hash signer does almost nothing else. It makes [about $2^{17.5}$ calls](recursive-hash-signer.md) in each pass, which would take 74M in all, and we allow up to 20M for the rest. Our lead would shrink to a factor of 1.1 to 1.4 for the short set, and 1.6 to 2.0 for the fast set.

### Faults

A deterministic signer repeats its tape when it is asked to repeat a signature. If a fault changes $J$ in one of the two runs, the replies together show enough columns to interpolate $z$. This is the differential fault attack, which [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) apply to lattice signatures, and we [ran it against our own signer](../../code/signing/aes-proof-signature-flat-design/faults/).

Each trial is one faulted run of the fast set, paired with a clean run on the same inputs. The signer runs in a test frame in place of the wallet, and its known-answer test is off unless the table says otherwise. The *late tests* are the checks of code and memory that follow the passes.

| Fault | Signer | Trials | Altered reply sent | Secret exposed |
|-|-|-:|-:|-:|
| One skipped instruction or flipped bit | S⁻ with its comparisons removed | 100 | 41 | 20 |
| | S⁻ | 400 | 0 | 0 |
| A bit of flash changes and stays changed | S without the late tests | 200 | 20 | 20 |
| | S | 200 | 0 | 0 |
| | S⁻ | 100 | 0 | 0 |
| A bit of the stack is stuck | S without the late tests | 200 | 3 | 3 |
| | S | 200 | 0 | 0 |
| | S⁻ | 100 | 0 | 0 |
| One instruction is skipped every time | S⁻ | 150 | 56 | 49 |
| | S⁻ with the known-answer test | 150 | 0 | 0 |
| The same skip or flip in both passes | S⁻ with the known-answer test | 100 | 27 | 27 |

A trial counts in the last column if linear algebra on the opened columns recovers some of the secret S-box outputs. We try no other method, so these counts are lower bounds on the leaks.

So comparing the passes keeps a transient fault from opening the tape twice. It does not guard the code that sends: in the wallet for suite P, faults aimed at the control code let altered replies out, with no secret in them, and four wrote secret bytes over the screen ([Section S13, part 6](aes-proof-signature-blake3.md#part-6-the-device)). A lasting fault hits both passes alike, and it takes a self-test to catch it. Hashing the firmware into $bid$ matters too, even with no fault: two builds that shared a seed and a name gave the key in 4 of 10 trials, and in none once their names differed. But three attacks on our signer remain.

**The same fault in both passes** gets past both the comparison and the self-tests, as seen in the table's last row. A device with a random generator can hash fresh *noise* into each tape, and then the attack has nothing to replay. We found no leak in 50 such trials run with noise. Noise does nothing, though, against a fault that spoils the blinding itself. If both passes leave the random coefficients of the rows at zero, the opened columns of one reply are linear equations in the wires, more of them than are needed. Without the known-answer test, a lasting skip of [6 of the 246 instructions](../../code/signing/aes-proof-signature-flat-design/faults/sweeps.out) that derive the key and the tape gave the key from one reply.

**A refusal leaks a bit.** The attacker skips an instruction of pass B whose effect depends on one secret bit. The device signs if the skip made no difference, and refuses otherwise. This is an ineffective fault attack, of the kind that [Dobraunig et al.](https://eprint.iacr.org/2018/071) study, and 256 approved runs gave our whole key, despite fresh noise. Schedule S never refused under this attack. But our firmware for it has no timer, and replied about 19M cycles late whenever the bit was one. The times of [256 valid replies](../../code/signing/aes-proof-signature-flat-design/faults/sweeps.out) gave the whole key.

**A lasting skip can pass the known-answer test,** which tries only one input and does not run 1,021 of the signer's 11,810 instructions. It leaves out the last search for a nonce, the opening and the handling of the request. A skip there can change $J$ on the same tape, change the message, or drop $bid$ or the noise from the tape. We skipped [each instruction in turn](../../code/signing/aes-proof-signature-flat-design/faults/sweeps.out), on one request. No skip gave the key, but five gave a valid signature on another message, four dropped the noise and one dropped $bid$. The firmware for suite P also rechecks the message before it sends, and Section S13, part 6, shows one skip there that, in the test frame and under three of the eight network constants tried, passes all its checks and gives the key on replay.

Section S3 describes what a safer device would need, including a timer and memory protection between the passes. Our firmware is also unmasked, so it has no defense against power or electromagnetic analysis.

## S12. What can be proved for a fixed hash

Theorem 3 uses its random oracle twice. It programs the oracle to simulate signatures without the key, and it reads the forger's queries to extract the key from a forgery. Once a circuit computes the hash $H$, it can do neither. How much can we recover?

We can recover simulation. Two changes, a *seal* on the leaves and a second *branch* in the statement, let a reduction sign without the key. They cost 1.2 to 1.6 kB, and need a public random string that nobody chose. With them, under assumptions on AES and the hash, under the build hypothesis and for a device without faults, signatures keep secret a key that signs in no other way and, under a hidden key with fresh randomness from the host, do not show which of two signers with one format and one bound on nonces signed, apart from repeats, to anyone who sees none of the plan, request, reply or link witness. We cannot recover extraction, but a signer that signs first can do without it. In the *tag form*, a one-byte tag turns most forgeries into proofs of false statements, so that plain soundness takes the place of extraction. The rest of its bound rests on the string, and on games on AES and the hash.

We start from the hidden-key signature of Sections 10 and S6. Its statement is $(\mathsf{h},\mathsf{w})$, and its witness is a pair of AES keys $(z,\mathsf{k})$ with

```math
\mathsf{w}=\mathsf{G}(\mathsf{k})+C(F(z))\in L^5.
```

The mask $\mathsf{G}(\mathsf{k})$ is the encryption of five fixed blocks. The map $`C(x)=(x,\mathrm{Hk}_{\mathsf{h}}x)`$ appends a 384-bit checksum, given by the Hankel matrix with entries $\mathsf{h}$. The other half of the commitment, $\mathsf{u}$, commits to the mask, using the constant $\mathsf{n}$ and a pseudorandom generator $\mathsf{pad}$ on the seed $\mathsf{s}$. Replacing $\mathsf{G}$ under a secret key by a uniform value costs $`\epsilon_5=\mathrm{Adv}_5^{\mathrm{prp}}+10/2^{128}`$, where $`\mathrm{Adv}_j^{\mathrm{prp}}`$ is the advantage against AES-256 as a PRP on $j$ fixed queries.

### The seal

By Theorem 2, the proof's messages and opened columns say nothing about the witness. The trouble lies in the Merkle digests of the unopened columns, since a fixed hash might show bits of its input. Adding a salt is not enough, because the hash might ignore it.

So we use the salt to mask the input as well. Let $`\mathsf{leaf}_p\in L^2`$ be the ordinary digest of column $p$. The signer draws a 64-byte salt $`\mathsf{b}_p\in L^4`$, and builds the tree on the *sealed leaves*

```math
h_{(p)}\big(\mathsf{leaf}_p+\mathsf{y}+\Theta\mathsf{b}_p;\ \mathsf{b}_p\big),
```

where $`h_{(p)}(\text{key};\text{block})`$ is one more hash call. The shift $\mathsf{y}$, of 32 bytes, and the Hankel matrix $\Theta$ over $L$, of 80 bytes, are drawn for each signature from their own addresses on the tape. Both are sent, and both are hashed into the first challenge. The salt $`\mathsf{b}_p`$ is sent only for $p\in J$.

Since $\mathsf{y}$ and $\Theta$ are random, any two salts give the hash independent keys, whatever the leaf is. And there are $2^{256}$ times as many salts as digests. As in the leftover hash lemma, the digest then has almost the same distribution for every leaf, even to someone who knows $\mathsf{y}$ and $\Theta$.

**Lemma W (sealed signatures hide the witness).** Take any hash functions, and let the signer use true randomness. Suppose that an attacker asks for $`n_{\sigma}`$ sealed signatures, each time giving a statement and two witnesses for it. Its advantage in telling whether the first witnesses or the second were used is at most

```math
W(n_{\sigma})=\sqrt{2n_{\sigma}N/2^{256}}.
```

*Proof.* This is Theorem 3(b) of [unlinkable re-proofs for any hash](../zero-knowledge/unlinkable-reproofs.md), with the $`\mathsf{leaf}_p`$ as leaves, 512-bit salts, 256-bit digests and one attempt per proof. That theorem needs the messages and openings to have the same distribution for every witness, at each fixed choice of challenges. Our Theorem 2 gives this, with the last polynomial $V$ taken whole and $J$ any set of $\ell$ columns. The searches for nonces, the cap on siblings and the refusal are functions of the transcript and the digests, which that theorem allows. ∎

For the hidden-key signature's short set, with $N=3{,}072$, the bound is $2^{-121.7}$ for one signature and $2^{-89.7}$ for $2^{64}$. A signature would need 204 kB of true randomness. Our device expands its tape from a seed instead, so the theorems below pay for a PRF, and their hiding is computational.

### The branch

Lemma W helps only if the reduction has some witness of its own. We give it a *simulation trapdoor*, by the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). The signer now proves that either it knows the key, or it knows a preimage of a public random string $\mathsf{str}\in L^5$. Nobody generates a secret. The real string is a constant, and only the reduction replaces it by one whose preimage it knows. The Fiat–Shamir transforms of [Lindell](https://eprint.iacr.org/2014/710) and of [Ciampi, Persiano, Siniscalchi and Visconti](https://eprint.iacr.org/2015/770) likewise simulate with a reference string, and need an oracle, never programmed, only for soundness.

The "or" costs a single S-box, for 1,533 in all. In the format of Section S1, an S-box whose input is its own wire $v$ forces $`v\in\{0,\mathtt{0xc5}\}`$. So $\mathsf{e}=v/\mathtt{0xc5}$ is a bit, and the circuit's claim becomes

```math
\mathsf{G}(\mathsf{k})+C(F(z))+\mathsf{w}+\mathsf{e}\,\big(\mathsf{w}+\mathsf{str}+C(F(0))\big)=0.
```

With $\mathsf{e}=0$ this is the old claim. With $\mathsf{e}=1$ the two copies of $\mathsf{w}$ cancel. So if $`\mathsf{str}=\mathsf{G}(\mathsf{k}_0)`$, then $`(z,\mathsf{k},\mathsf{e})=(0,\mathsf{k}_0,1)`$ is a witness for every statement. The factor of $\mathsf{e}$ is public, and every verifier must compute it for itself. A thief who could supply it could make any claim hold.

For a uniform string, the second branch almost never has a witness. It needs $\mathsf{str}+\mathsf{G}(\mathsf{k}')=C(\mathsf{d})$ for some $\mathsf{k}'$ and $\mathsf{d}$. With $\mathsf{d}=0$, that has probability at most $2^{256-640}=2^{-384}$. With $\mathsf{d}\ne 0$, the second part of Lemma 5 (Section S0), taken with $\mathsf{str}$ as the mask, bounds it by $2^{-128}$ over a uniform $\mathsf{h}$, which is paid for each $\mathsf{h}$ that is tried. A witness for one bad $\mathsf{h}$ would serve against all keys.

**The string model.** We take $\mathsf{str}$, $\mathsf{n}$ and, in the tag form, $\mathsf{h}$ to be uniform, and drawn after $H$ and AES are fixed. Our bounds are averages over these constants, and are multiplied by $`n_{\mathrm{try}}`$ if someone may pick among $`n_{\mathrm{try}}`$ draws. The constants are built into the firmware, and are covered by $bid$, the format and the parameter set's name $gid$. They never come from a request, and $\mathsf{pad}$ does not read them.

It matters that nobody chooses $\mathsf{str}$. Whoever knew a witness for the second branch could sign for every key, and so take all funds. In practice the string would come from the digits of a constant, from a beacon or, as in our code, from a hash. That step is a heuristic, just as it is for [the recursive design's own simulation trapdoor](../systems/recursive-machine-checks.md), to which this adds a second.

### Key secrecy and unlinkability

The proofs in this section share three steps.

1. *Plant* the trapdoor: replace $\mathsf{str}$ by $`\mathsf{G}(\mathsf{k}_0)`$, and build the circuits on it. This costs $\epsilon_5$.
2. Replace the tapes by true randomness, at the cost of a PRF advantage.
3. *Swap* the signatures' witnesses for $`(0,\mathsf{k}_0,1)`$. By Lemma W, this costs $W$.

After that the signatures no longer use the key. No step reads or programs $H$, so any circuit may compute it.

For key secrecy and for the tag form, the key must never be used without the seal and the branch:

**Hypothesis (Key).** The key is derived under an identifier of its own, made of the network, the index, the relation and a digest of the string. It signs only in sealed, branched formats, under the build hypothesis, without faults and without the short reply of Section S6.

There are $U$ keys, each with an independent uniform seed of its own, and the attacker sees every $pk_i$. Key $i$ answers $`n_{\sigma,i}`$ distinct requests, counting those that it refuses. Write $\mathrm{prf}$ for the advantage against the map from a seed to its keys, or the map from the tape's key $z'$ and a request to all the signer's randomness. The latter is taken for any $z$, and includes a birthday term $`n_{\sigma,i}^2/2^{257}`$. Each advantage is taken at the attacker's time $t$ plus the time of all signing.

**Theorem KR (key secrecy).** Assume (Key) and the string model, with $H$ fixed. Let the attacker ask for signatures, reset devices and steal seeds. It finds a preimage of some $pk_i$ whose seed it has not stolen with probability at most

```math
\mathrm{KR}=\epsilon_5+\sum_i\big(2\,\mathrm{prf}+W(n_{\sigma,i})+\mathrm{Adv}_1^{\mathrm{ow}}\big),
```

where $`\mathrm{Adv}_1^{\mathrm{ow}}`$ is the probability of inverting $F$ on one key.

*Proof.* A reduction that holds the keys can test whether the attacker has succeeded, so each step changes the probability of success by at most its cost. Plant the trapdoor. Then fix $i$, and bound the event that the attacker inverts $pk_i$ while seed $i$ is unstolen. For this we may stop the game when that seed is stolen, and each reduction holds all the other seeds and answers their thefts. Make the keys of seed $i$ uniform, then key $i$'s tapes, and swap its witnesses. A repeated request gets the stored reply. Now $z_i$ is used only through $pk_i$, from which the statements are computed, so the attacker inverts $F$. Sum over $i$. ∎

With $2^{30}$ keys and $2^{64}$ signatures each, the terms $W$ [sum to](../../code/signing/aes-proof-signature-flat-design/options/costs.py) $2^{-59.7}$. The signing then takes about $2^{109}$ hash calls, which count in the time of each game. If each advantage is $t/2^{256}$ in time $t$, plus the birthday term in $\mathrm{prf}$, the other terms start below $2^{-97}$. If $\mathrm{prf}$ holds only to BLAKE3's target of 128 bits, the bound is vacuous from about $2^{82}$ signatures in all.

The same steps rescue Theorem UL of Section S6, which says that a hidden-key signature does not show who made it. Its game holds a secret bit $b$. For each of $`n_{\mathrm{sh}}`$ commitments, the attacker names $m$ and two signers under one $gid$, with seeds of its choice. The game draws a random value $\mathsf{r}$, and shows the commitment of signer $b$. The attacker then asks for signatures under these commitments, by requests that repeat on both sides or on neither, and signer $b$ answers. All builds share one test for refusing to sign, which is one bound on the search for nonces, and $I$ is the advantage in guessing $b$.

The attacker knows the seeds, so all secrecy comes from $\mathsf{r}$. From it come $\mathsf{s}$, $\mathsf{k}$ and a digest $\mathsf{req}$, which the device hashes into the value $tk$ that seeds its tape. Step 2 now needs more of the hash. The secrets $\mathsf{req}$ and $tk$ enter as data, while the hash's key input is $z'$, which the attacker picked. So we assume that BLAKE3, as used there, is a *dual PRF*, one that may be keyed through either input. Three functions are concerned: $H$ keyed by $\mathsf{r}$, the whole chain of calls that gives $tk$, keyed by $\mathsf{req}$, and the map to the tape, keyed by $tk$. Write $`\mathrm{prf}^{*}`$ for the largest advantage against one of them under one uniform key, with all other inputs chosen by the attacker, and $`\mathrm{prg}_h`$ for the advantage against $\mathsf{pad}$, both at the attacker's time plus that of all signing. The chain reads the build name before $\mathsf{req}$, and two names that collide there give one $tk$ under every key. Such a pair tells the chain from a random function, so $`\mathrm{prf}^{*}`$ includes the probability that the attacker finds one, for which Theorem UL has a term of its own.

**Theorem UL′ (unlinkability for a fixed hash).** Let $H$ be fixed, and take the string model. In the game above, let both signers use one sealed, branched format, under the build hypothesis, without faults and without the short reply, and let there be $`n_{\sigma}`$ distinct requests. Then

```math
I\le 2\big(W(n_{\sigma})+(n_{\mathrm{sh}}+2n_{\sigma})\,\mathrm{prf}^{*}+n_{\mathrm{sh}}\,\mathrm{prg}_h+(n_{\mathrm{sh}}+1)\epsilon_5\big).
```

*Proof.* Fix $b$, and plant the trapdoor. Replace $H$ under each $\mathsf{r}$ by a random function. Then $\mathsf{s}$ and $\mathsf{k}$ are uniform for each commitment, and $\mathsf{req}$ is uniform for each commitment, request digest and refreshing value, which makes at most $`n_{\sigma}`$ of them. Replace the chain under each $\mathsf{req}$ by a random function. Distinct requests with one $\mathsf{req}$ differ in the build name or the noise, which the chain reads, so every distinct request now has its own uniform $tk$. By the build hypothesis, a repeated request gets the same reply, so each tape is opened once. Replace each tape by true randomness, and swap every witness for $`(0,\mathsf{k}_0,1)`$.

Only the commitments still depend on the signer. Now $\mathsf{s}$ is read only by $\mathsf{pad}$, so make $\mathsf{pad}(\mathsf{s})$ uniform, and with it $\mathsf{u}$. Then $\mathsf{k}$ is read only in $\mathsf{w}$, so make $\mathsf{G}(\mathsf{k})$ uniform, and with it $\mathsf{w}$. The last game is the same for both values of $b$, because the format, the bound on nonces and the pattern of repeats are. Each side is within half the bound of it. ∎

In the ledger of Section S6, the commitments stand for the *shut pairs* of a plan and a message. These have fresh randomness from the host, and the attacker sees none of their plan, request, reply or link witness. The game's attacker supplies the rest of each request, so in the ledger none of it may be computed from $\mathsf{r}$, $\mathsf{s}$ or $\mathsf{k}$, except through the commitment and earlier replies. There $I$ is a term in Theorem 2 of [the ledger with one signer's proof per payment](signer-proof-payments.md). That theorem also needs its conditions on devices and hosts, one sealed, branched format for devices and dummies alike, and five more. By (Z), (S), (C) and (D) the link's proof hides its own witness, and (F′) says that it accepts honest inputs and that honest signatures rarely fail. For a fixed $H$, even the last is an assumption. The proof of Theorem UL carries Theorem 2 to mode K of Section S6, and for mode R, where circuits check the signature, that step is a sketch.

With $2^{40}$ pairs and as many signatures, [the largest constant term](../../code/signing/aes-proof-signature-flat-design/options/costs.py) is $`20(n_{\mathrm{sh}}+1)/2^{128}`$, or $2^{-83.7}$. Under one $\mathsf{req}$, the proof queries the chain only at inputs that differ in the build name or the noise. With a few fixed names and each advantage near $t/2^{256}$ in time $t$ on such queries, the terms that grow with $t$ add about $t/2^{212}$. If the attacker may make up names, a colliding pair costs $t^2/2^{257}$ inside $`\mathrm{prf}^{*}`$, and the bound reaches 1/2 at $t=2^{106.7}$. Every reduction can see such a pair, so a game that stops at the first one on either side pays for it only once for each $b$. If $`\mathrm{prf}^{*}`$ and $`\mathrm{prg}_h`$ hold only to BLAKE3's target of 128 bits, the bound reaches 1 at $t=2^{85}$.

The argument never rewinds. So, in sketch, it also covers a quantum attacker with classical requests, provided that every assumption holds against that attacker.

### A secret key is not yet an unforgeable one

To get from key secrecy to spend authority, we would extract a witness from the thief's signature and find the key in it. For the either-order ledger of Section S6 with $n_P$ honestly planned payments, this bounds theft, in sketch, by

```math
X^{+}+B^{+}+\mathrm{Col}+3n_P\,\mathrm{prf}+\mathrm{KR}.
```

As in Theorem T there, $\mathrm{Col}$ pays for a hash collision, and $`3n_P\,\mathrm{prf}`$ for deriving the hosts' secrets. Deriving the keys' seeds from master seeds adds PRF terms in $U$, as it does there. The term $X^{+}$ is the probability of failing to extract the signature's witness from the attacker's view. The term $B^{+}$ is the probability that the witness has $\mathsf{e}=1$ or belongs to a key other than the victim's, even an honest one. For a random $H$ it is about $(2Q+q)/2^{128}+2^{-129}$, with $Q$ queries and $q$ signatures.

But to assume that $X^{+}$ and $B^{+}$ are small is just to assume that there are no forgeries. Nor can we drop them. Imagine an $H$ that is constant at the address of the last challenge, and good everywhere else. The terms $\mathrm{prf}$ and $\mathrm{Col}$ do not change, but a forger knows in advance which columns will be opened, and can prove anything. So when signing and proving run in either order and a circuit checks the signature, unforgeability remains an assumption.

### The tag form

There is an older way to make signatures from proofs, which extracts nothing. [Bellare and Goldwasser](https://doi.org/10.1007/0-387-34805-0_19) ("New paradigms for digital signatures and message authentication based on non-interactive zero knowledge proofs", 1989) take a commitment to a PRF key as the public key. A signature is the PRF's value on the message, which we call the *tag*, with a proof that the tag is right. A forger cannot predict the tag of a new message, so it must prove a false statement. [Belenkiy, Chase, Kohlweiss and Lysyanskaya](https://eprint.iacr.org/2009/107) prove PRF values in the same spirit, to build simulatable verifiable random functions.

One byte of tag is enough for this argument. The forger guesses it once in 256 tries, but cannot tell when it has. So for each forgery with the right tag it makes about 255 with a wrong one, and those are attacks on soundness.

**Keys.** The secret is an AES key $`\mathsf{k}_{\mathrm{t}}`$ that serves nothing else. Split its five blocks as $`\mathsf{G}(\mathsf{k}_{\mathrm{t}})=(\mathsf{z}_{\mathrm{t}},\mathsf{g})`$. The first two, $`\mathsf{z}_{\mathrm{t}}=F(\mathsf{k}_{\mathrm{t}})`$, are the PRF key. The other three hide it in a 48-byte commitment, whose digest under a fixed hash $h$ is the 32-byte public key:

```math
\mathsf{w}=\mathsf{g}+\mathrm{Hk}_{\mathsf{h}}(\mathsf{z}_{\mathrm{t}}),\qquad pk=h(\mathsf{w}).
```

Here $\mathsf{h}$ is a public random constant, which almost surely leaves $\mathsf{w}$ with only one PRF key. Publishing $`F(\mathsf{z}_{\mathrm{t}})`$ would not do that. A contrived PRP could have a second key that agrees on the fixed blocks and gives other tags, and then a wrong tag need not be a false statement.

**The tag.** To sign $m$, derive a randomizer $`\mathsf{r}_{\mathrm{t}}=H_{z'}(m)`$ at an address of its own, which names the format. Hash to two AES blocks, $`\mathsf{x}=(\mathsf{x}_0,\mathsf{x}_1)=h(\mathsf{r}_{\mathrm{t}},pk,m)`$, with one bit set to 0 in $`\mathsf{x}_0`$ and to 1 in $`\mathsf{x}_1`$. The tag is

```math
\mathsf{tg}=\text{byte 0 of }\ \mathrm{AES}_{\mathsf{z}_{\mathrm{t}}}^{256}(\mathsf{x}_0)+\mathrm{AES}_{\mathsf{z}_{\mathrm{t}}}^{256}(\mathsf{x}_1).
```

**The signature** is $\mathsf{w}$, $`\mathsf{r}_{\mathrm{t}}`$, $\mathsf{tg}$ and a sealed proof, all of which pass through the device's final check. The verifier checks that $pk=h(\mathsf{w})$, and recomputes $\mathsf{x}$. The proof has the statement $(\mathsf{w},\mathsf{x},\mathsf{tg})$ and the witness $`(\mathsf{k}_{\mathrm{t}},\mathsf{e})`$. Its circuit computes $`\mathsf{z}_{\mathrm{t}}`$, $\mathsf{g}$ and a tag $`\mathsf{tg}^{*}`$ from the witness. With $\mathsf{str}$ now in $L^3$, it checks that

```math
\mathsf{g}+\mathrm{Hk}_{\mathsf{h}}(\mathsf{z}_{\mathrm{t}})+\mathsf{w}+\mathsf{e}\,(\mathsf{w}+\mathsf{str})=0,\qquad(1+\mathsf{e})(\mathsf{tg}+\mathsf{tg}^{*})=0.
```

So either the witness opens $\mathsf{w}$ and the tag is right, or it opens $\mathsf{str}$ and the tag is free. The circuit has 1,500 gates. The second equation is a gate but not an S-box. Theorems 1 and 2 still apply, since all that they need of a gate $AB=C$ is that $A$ be affine over bytes, and $B$ and $C$ over $`\mathbb{F}_2`$.

The signature shows $\mathsf{w}$, so a private payment must check it inside the wallet's proof, and the device must sign first.

The theorem for this form uses two more games.

- **Soundness.** For key $i$, the attacker is given the string, the other seeds, and uniform keys in place of those from $i$'s seed. It wins if the verifier accepts a proof of a statement $`(\mathsf{w}_i,\mathsf{x},\mathsf{tg})`$ that has no witness. Let $`\mathrm{Snd}_U`$ be the sum of its winning probabilities over the $U$ keys. This attacker holds every secret, so it needs no signing oracle, and nothing is extracted from it.
- **Interleaved target subset resilience (ITSR).** The attacker names $q$ inputs $(pk,m)$, and for each it is given a fresh randomizer, from which it computes $\mathsf{x}$. It wins with a randomizer and an input that are not one of these $q$ pairs, and whose $`\mathsf{x}_0`$ and $`\mathsf{x}_1`$ have both appeared before. Let $\mathrm{itsr}(q)$ be the probability of this. It is the game that [Bernstein et al.](https://eprint.iacr.org/2019/1086) use for SPHINCS+ (their Definition 18), with two sets of size $2^{127}$.

In the soundness game and the forgery game, the verifier is the circuit's: $\mathrm{Ver}^{\circ}$ of Section S5, for this relation. Let $\mathrm{Col}$ be the probability of finding a collision of $h$, and $\mathrm{prp}(n)$ the advantage against AES-256 as a PRP on $n$ queries.

**Theorem G (unforgeability of the tag form).** Assume (Key) and the string model, with $H$ and $h$ fixed. Let key $i$ be asked to sign $`q_i<2^{125}`$ pairs of a format and a message, in $`n_{\sigma,i}`$ distinct requests, counting those that it refuses. Let the attacker choose the requests and the noise, reset devices and steal seeds. The probability that it forges under a key whose seed it has not stolen, on a message that this key was never asked to sign, is

```math
\mathrm{EUF}\le 1.01\Big(\mathrm{Snd}_U+2U2^{-128}+\mathrm{Col}+2\epsilon_5+2\sum_i\big[3\,\mathrm{prf}+\mathrm{itsr}(q_i)+W(n_{\sigma,i})+\epsilon_5+\mathrm{prp}(2q_i+2)\big]\Big).
```

*Proof.* Let the forgery be on $m$ under key $i$, whose values are $`\mathsf{z}_i`$, $`\mathsf{g}_i`$ and $`\mathsf{w}_i`$. Call a block *old* if key $i$ computed it for one of its requests, and *new* otherwise. Refused requests count, because a refusal can depend on the tag. There are four cases, each of which a reduction that holds the keys can recognize. Whenever we fix $i$, we stop the game if its seed is stolen.

(a) *The commitment differs from $`\mathsf{w}_i`$.* This gives a collision of $h$. From now on $`\mathsf{w}=\mathsf{w}_i`$.

(b) *The tag is wrong.* Fix $i$, and replace the keys from its seed by uniform ones, at a cost of $\mathrm{prf}$. They were derived under a digest of the string, and are now independent of $\mathsf{h}$.

Suppose that the forged statement has a witness $`(\mathsf{k}^{*},\mathsf{e})`$, with $`\mathsf{G}(\mathsf{k}^{*})=(\mathsf{z}^{*},\mathsf{g}^{*})`$. If $\mathsf{e}=1$, then the 384-bit $\mathsf{str}$ is the commitment of one of the $2^{256}$ keys, which has probability at most $2^{-128}$. If $\mathsf{e}=0$, then $`\mathsf{z}^{*}\ne\mathsf{z}_i`$, since they give different tags, and

```math
\mathrm{Hk}_{\mathsf{h}}(\mathsf{z}^{*}+\mathsf{z}_i)=\mathsf{g}^{*}+\mathsf{g}_i.
```

This has probability $2^{-384}$ over $\mathsf{h}$ for each $`\mathsf{k}^{*}`$, and so at most $2^{-128}$ in all. Otherwise the statement has no witness, and the forger has won the soundness game.

(c) *Both $`\mathsf{x}_0`$ and $`\mathsf{x}_1`$ are old.* Fix $i$, and replace its keys and then its randomness by uniform values, for $`2\,\mathrm{prf}`$. Each pair of a format and a message now has a fresh randomizer, which the reduction takes from the ITSR game. Since $m$ was never requested, the forger has won that game.

(d) *The tag is right, and some $`\mathsf{x}_j`$ is new.* Plant the trapdoor, by making $\mathsf{str}$ the commitment of a known key $`\mathsf{k}_0`$. Fix $i$, make its keys and its randomness uniform, and swap its witnesses for $`(\mathsf{k}_0,1)`$. Its secret is now used only through $\mathsf{G}$, so make $`(\mathsf{z}_i,\mathsf{g}_i)`$ uniform. Then $`\mathsf{w}_i`$ is independent of $`\mathsf{z}_i`$, and we may replace AES under $`\mathsf{z}_i`$ by a random permutation. Summed over $i$, these steps cost

```math
\delta=\epsilon_5+\sum_i\big[2\,\mathrm{prf}+W(n_{\sigma,i})+\epsilon_5+\mathrm{prp}(2q_i+2)\big].
```

In the last game, the permutation's value at the new block is uniform among all but $2q_i+1$ values. So given a forgery under key $i$ with a new block, the tag is right with probability at most $`\epsilon_{\mathrm{t}}`$, where $`\epsilon_{\mathrm{t}}<2^{-7.5}`$. The same steps change the total probability of a forgery by at most $\delta$, because forgeries can be recognized. Hence this case has probability at most $`\delta+\epsilon_{\mathrm{t}}(\mathrm{EUF}+\delta)`$.

Add the four cases and solve for $\mathrm{EUF}$, using $`1/(1-\epsilon_{\mathrm{t}})<1.01`$. ∎

### What Theorem G is worth

The bound is meaningful for up to about $2^{64}$ signatures in all. The limit arises because the reductions run the honest signers, so the games count the signers' work as the attacker's. One signature takes nearly $2^{15}$ hash calls, so $2^{64}$ of them amount to about $2^{79}$ queries before the attacker has made any.

Take $2^{30}$ keys with $2^{64}$ signatures among them, and [give each game its generic value](../../code/signing/aes-proof-signature-flat-design/options/costs.py). Then $`\mathrm{Snd}_U`$ starts at $2^{-49}$ if the sum over keys behaves like a single game, as it would for an ideal hash, and at $2^{-19}$ if we must guess the key. The ITSR term is largest when one key makes all the signatures, and then starts at about $2^{-46}$. The others start below $2^{-73}$, with $\mathrm{prf}$ at $t/2^{256}$ in time $t$. If the PRFs hold only to BLAKE3's target of 128 bits, their terms start at about $2^{-16}$ and reach 1 at about $t=2^{95}$. At the main page's $2^{94}$ signatures, the bound is vacuous.

What about the attacker's own work? For random hashes we expect soundness to have the 126.7 bits of Theorem 3. In sketch, that theorem and the lemmas of Section S4 carry over to sealed signatures, once the root is read together with $\mathsf{y}$ and $\Theta$, without which it binds no column.

In the ITSR game for one key, each of $Q$ queries succeeds with probability about $(q/2^{127})^2$. The square is why the tag has two blocks, since with one the probability would be $q/2^{127}$. So $\mathrm{itsr}(q)$ reaches 1 at $Q=2^{126}$ for $q=2^{64}$ signatures, and at $Q=2^{94}$ for $2^{80}$. Theorem G's term is twice the sum over the keys. With $2^{64}$ signatures in all, it reaches 1 no sooner than $Q=2^{125}$. With $2^{30}$ keys and $2^{64}$ signatures each, it reaches 1 at $Q=2^{95}$, which is less than the signers' own work.

The proof never rewinds, so it also applies to a quantum forger whose signing requests are classical, with every advantage taken against a quantum attacker. Then the ITSR term reaches 1 at about $2^{63}$ quantum queries when one key makes all $2^{64}$ signatures, counting the signers' $2^{79}$ calls as classical. If they count as quantum queries too, they enter squared, and the term is vacuous from about $2^{56}$ signatures under one key. The value of $`\mathrm{Snd}_U`$ is open.

In the recursive design, Theorem G would replace Assumption (Sg°) of Section S5, which simply says that signatures cannot be forged inside a step. In its place come the string model, games on AES and the hash, and soundness. The design would still assume that witnesses can be extracted from its recursive proofs, in the stronger form that Section S5 needs.

Soundness is itself a heuristic, since it is Fiat–Shamir on a real hash. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that this can fail for a natural proof system. So the hash signer keeps its advantage, needing neither that assumption nor a random string.

### With a shown key

The seal and the branch also fit the basic signature, which shows its key. With a 32-byte string $\mathsf{str}'$, the claim is

```math
F(z)+pk+\mathsf{e}\,(pk+\mathsf{str}')=0,
```

and takes 474 S-boxes. Theorem KR carries over, with $`\mathrm{Adv}_2^{\mathrm{prp}}+2^{-128}`$ in place of $\epsilon_5$.

A witness with $\mathsf{e}=1$ now inverts $F$ at a uniform point, which is hard by Lemma 4. But this time a trapdoor is likely to exist. For an ideal cipher, $\mathsf{str}'$ has a preimage with probability 63%, and whoever found one could sign for every key. With a 48-byte public key and string, and 671 S-boxes, there is none except with probability $2^{-128}$.

### What these forms cost

We [implemented all three](../../code/signing/aes-proof-signature-flat-design/options/), including the simulator's branch, and the sizes below are theirs. The hash calls in a recursive step and the bare signer's cycles are [computed](../../code/signing/aes-proof-signature-flat-design/options/costs.py) from those of the unsealed signature, which are in parentheses (Section S10). The tag form has the parameter sets of P5 and a slightly smaller circuit.

| Signature | Bytes | Hash calls | Device (M cycles) |
|-|-:|-:|-:|
| P5 sealed, short | 10,349 (9,149) | 326 (307) | 166 (125) |
| P5 sealed, fast | 11,090 (9,698) | 345 (323) | 109 (88) |
| Shown key sealed, short | 8,338 (7,146) | 252 (235) | 132 (87) |
| Shown key sealed, fast | 9,327 (7,775) | 286 (264) | 54 (41) |
| Tag form, short | 10,054 | 317 | 166 |
| Tag form, fast | 10,771 | 336 | 109 |

Most of the extra bytes are the salts of the opened columns. Even with them, the hidden-key signature is 11% or 4% shorter than the key proof. For each leaf the device pays two more hash calls, for the salt and the seal, and six products in $L$ for $`\Theta\mathsf{b}_p`$. On the emulator these take 6,800 cycles. The circuit makes one more hash call for each opened leaf and two for $\mathsf{y}$ and $\Theta$, and gains $6\ell$ products in $L$.

The code for this page is in [its own folder](../../code/signing/aes-proof-signature-flat-design).
