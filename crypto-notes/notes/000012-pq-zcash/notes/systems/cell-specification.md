# The cell design's specification: rules, games and theorems

In Zcash, curves tie the parts of a transaction together. Value commitments add up, so a validator can check that hidden amounts balance. Keys can be rerandomized, so a signature can appear on chain without naming its signer. This page specifies a shielded pool that does both jobs with hashes alone, and uses a lattice KEM only to deliver payments.

The cell design has a single circuit. Every transaction is a row of identical *cells*, each with its own proof, and a hidden state passes from one cell to the next. The state carries the running balance and the number of signatures still owed, and the signatures are checked inside the proofs. The same circuit then serves a plain payment, a payment to many people, a multisignature account and several people paying together.

This page gives the rules, the security games and the theorems. [The cell design](cell-design.md) discusses the choices and writes the same rules out at length, and a reference such as "Appendix A.9" points there. Appendix A.1 lists the symbols that differ between the two pages.

The main results are *supply integrity* (no value is created), *spend authority* (only approved spends pass) and *delivery* (a mined payment is found by its payee, and can be spent). We prove them *given witnesses*, that is, taking each accepted proof's witness as handed over. To carry the first two to the recursive proofs that validators see, we assume correct circuits and the *recursion heuristic*, which treats a hash as a random oracle even though a circuit computes it. Under these and the further hypotheses of Section 9, our ideal-model bounds on both give 122 bits against classical attackers (125 if a long hash input is charged per block) and 62.8 against quantum ones, read where the bound reaches 1.

For privacy, Theorem 5 bounds what an attacker learns beyond a listed leakage, when the keys revealed to it are fixed in advance. Section 9 gives its hypotheses, and [its proof](../zero-knowledge/cell-privacy-theorem.md) has a page of its own.

## 0. The design in outline

An *action* spends one note, creates one note and checks one signature. A cell is two actions, and a transaction has $m$ cells. Each note belongs to an account, whose *policy* says that $t$ of its $n$ members must sign. A member's *device* holds the seed and signs what its user approves. The *host* is the computer that builds and proves the transaction, and it is not trusted with funds.

Suppose that a 3-of-5 account pays 9 out of two notes worth 7 and 5. Three signatures need three actions, so it takes two cells.

| Cell | Action | Spends | Creates | Signature checked | Balance so far | Signatures owed |
|-|-|-|-|-|-|-|
| 0 | 0 | 7 | 3, as change | first signer's | 4 | 2 |
| 0 | 1 | dummy | 9, to the payee | second signer's | −5 | 1 |
| 1 | 2 | 5 | 0 | third signer's | 0 | 0 |
| 1 | 3 | dummy | 0 | public filler | 0 | 0 |

A *dummy* is a note of value zero. Cell 0 ends five short and owing a signature, and commits to that state in a 32-byte *link*. Cell 1 must open the link and carry on from there. Being last, it must end in balance with nothing owed. The chain sees the link, but none of the amounts or signers.

A signature covers the transaction and a hidden *scope*, which names a *range* of actions. Here the range is all four, while people paying together each sign their own. The state forces the ranges to tile the transaction, so that every action lies in exactly one.

**The fee is outside the balance.** A proof refers to the note tree at a recent height, its *anchor*. The fee follows from a public price at that height, and validators deduct it from output 0 as they add that note to the tree. Above, the change is really worth 3 less the fee. So the price can move without changing anything that was signed. A proved transaction expires 64 blocks after its anchor, and the host can prove it again at a newer one, within a fee cap and a deadline that the scope also holds.

**Nullifiers are static.** A note has one nullifier, the value that is published when it is spent. Once it is broadcast, anyone with the history can prove in the clear that it has not appeared before. Validators can therefore prune old nullifiers, and wallets never have to ask a server about one.

**Wallets keep almost nothing.** Output 0 of a cell is always the builder's own, and output 1 carries a KEM ciphertext, so a wallet finds its notes by scanning the chain. Addresses are self-contained, reusable and unlimited in number, and with our own KEM they are unlinkable. Every wallet algorithm is a function of keys, settings, the chain, the request, fresh randomness and a short-lived log of approvals. Losing the log can link a retry to an earlier attempt, or make the wallet *pay twice*, settling one debt with two valid payments.

**What shows.** The chain shows $m$, the anchor, any transparent items (inputs and outputs in Zcash's public pool) and how *aggregators*, who merge proofs, grouped transactions. It does not show a note's age, change, the use of a memo, whether payer and payee have met before, the cap or the deadline, except that a builder whose transparent keys come from outside its seed publishes the deadline as an expiry height. The numbers of payees, accounts, co-payers and signers show only as a lower bound on $m$, and slow co-payers also show by an older anchor. A retry can raise $m$, and the positions of its repeated nullifiers can tell the mempool that several accounts are involved.

**What it costs.** Each cell has 1.5 kB of ciphertext, which is archived forever and which wallets must scan. The device signs before the host proves. Fees cannot be bid up inside the pool, so shielding and unshielding can be crowded out of a full block. Once pruning starts, every spend needs someone online who holds the pruned nullifiers.

The design owes much to Zcash's own. Static nullifiers come from Zerocash, key chains and diversified addresses from Sapling and Orchard, the action and its binding of a new note to the nullifier beside it from Orchard, and mergeable stamps from [Tachyon](../../01-tachyon.md). [The sealed-cell design](sealed-cell-design.md) is a variant that splits the cell's proof into one for value and one for spend authority.

## 1. Interfaces

The protocol is generic over four slots: a proof system, a signature scheme, a KEM and a way to exclude repeated nullifiers. One instance of each is live in a *branch*, the stretch of chain between two upgrades. Below, $\mathrm{H2}$ and $G$ are hashes computed outside the circuits, and $F$ is $\mathrm{H2}$ used as a PRF.

### PS, the proof system

A *stamp* is a proof with a tree of the statement digests that it covers. There are four operations.

- **Rel** (release) takes a statement $x$, a witness and randomness, and gives $`d=H_{\mathrm{stmt}}(x)`$ with a *cell proof*. This is the design's wallet proof, the only proof that a wallet makes.
- **And** merges stamps over a tagged tree of digests, and may check public facts on the way (Section 5).
- **Cut** drops a subtree and leaves its digest, with no proving.
- **Seal** makes the block proof.

A merge takes in only public data, so it needs no hiding. We ask for two properties.

- **KS.** Straight-line knowledge soundness, with one item extracted per cell, fact or update, in the presence of a signing oracle that never hashes under the proof system's own keys. These *proof tags* are the proof, fold and aggregation keys of Appendix A.2.
- **WI.** Witness indistinguishability of cell proofs.

WI gives us a simulator by the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): the circuit also accepts a hash preimage of a fixed digest, the *simulation trapdoor*. The digest is a public constant, so nobody generates a secret, but whoever found a preimage could forge proofs. Simulation extraction is needed only for Theorem V2 of [the analysis of extraction from cell proofs](../recursion/cell-leaf-extraction.md), on proving a transaction again without its signatures, and through it for the last clause of Lemma Y(b).

The prover's randomness is a PRF, keyed by 32 fresh bytes, of the *registry* (the table of allowed circuits), the prover's build, the proof shape, the statement, the witness and the attempt number. The prover takes the least nonces that work, ends an attempt whose challenges fail its tests for degenerate values, and verifies its proof before releasing it.

Our instance adapts the *tower* of Sections 7 and 9 of [the registry design](registry-specification.md), without its pruning proofs. It is a fixed stack of hash-based proofs: cell proofs at level 0, merge proofs of arity up to 64 at levels 1 to 10, and two wrapping proofs, of which level 12 is the block proof. It uses [the pinned prover](../recursion/pinned-folding-level.md) for cells and [the wide prover](../short-proofs/wide-aggregation-level.md) for merges, and hashes as in Section 3 of [the standard BLAKE3 mode](cell-standard-blake3-mode.md).

### SIG, the signature

A scheme has a number `alg`, a binding 32-byte key digest `ak` and a fixed verifier circuit $\mathrm{Vf}$. A branch has one cell circuit, which may accept several values of `alg`. The duties are those of Section 6 of the registry design.

- The signer holds only its seed, and never uses a proof tag. The seed enters only $\mathrm{H2}$ and one call that derives the transparent keys.
- The scheme is multi-user EUF-CMA, with no limit on signatures below $2^{64}$.
- Keys hash the derivation path and the defining text of the account version `ver`, never the firmware build. Signing randomness also hashes the build's digest, the message and 256 bits drawn by the device.
- On a branch, `alg` fixes the parameter set. A replacement for $\mathrm{Vf}$ keeps the key text and key function, and puts an unused parameter-set id in every proof key and in the randomness.

The default instance, AP\*, is [the preimage-proof signature](../signing/one-call-device-signatures.md), in which the device proves that it knows a BLAKE3 preimage. It follows rules A1 to A8 of [its analysis](../signing/preimage-proof-signature.md), at that page's *tighter set*: 24 queries, and grinding of 10, 5, 7 or 4 bits by kind of round and 8 in the last, for a round error of $2^{-132}$. Every build must also meet the five conditions on builds in Section 1 there. The build digest covers the whole firmware, and the scheme has hash keys of its own for each parameter set, tree height and step. Another instance is [ML-DSA-87 checked inside the proof](../keys/stock-signer-authorization.md), whose key digest is defined only in the keyed-data hash mode of Section 2.

### DK, the diversified labeled KEM

A wallet should be able to hand out any number of addresses without a trial decryption for each. So one secret `sd` serves them all, and decryption reveals which was paid. An address is named by a 16-byte *diversifier* $d$ and a tag `sg`, a keyed function of $d$. A *label* `ad` binds each ciphertext to its action.

- $\mathrm{Addr}(\mathtt{sd},d,\mathtt{sg})=\mathtt{ek}$ is the address's encapsulation key.
- $\mathrm{Enc}(d,\mathtt{sg},\mathtt{ek},\mu_s,\mathtt{ad})=c$ is deterministic in the sender's seed $\mu_s$, which is refused unless canonically encoded. The length of $c$ is fixed.
- $\mathrm{Dec}(\mathtt{sd},d\mapsto\mathtt{sg},c,\mathtt{ad})$ returns $(d,\mu_s)$ or rejects, checking by re-encryption.
- $\mathrm{Lab}(\mu_s,c,\mathtt{ad})=d$ lets the sender recover $d$ without `ek`.
- Fill makes a filler ciphertext from randomness, for a cell with no payee.

The *note key*, which opens the note, is $k=G(\mathrm{note};\mu_s,\mathtt{ad},d,\mathtt{pk})$, where `pk` is the address key of Section 2. We need the following.

- **DK1.** Decryption fails with probability $\delta$ on average over keys. Each instance has its own terms for failures that an attacker searches for.
- **DK2.** Addresses show only which of them share `ek`, and $(c,k)$ is indistinguishable from a filler with a uniform key. The adversary chooses the labels, and has an oracle for the wallet's test In (Section 6), merged over all wallets, which answers a challenge $(\mathtt{ad},c)$ under its $k$.
- **DK2′.** The same holds beside an oracle for Dec that answers a challenge $(\mathtt{ad},c)$ with a token, and only for its owner. At most one address accepts. This form serves Theorem 5 and the *detection key*, which yields `sd` and can be given to a server.
- **DK3.** Beside one note commitment, a pair $(c,\mathtt{ad})$ has only one name $(d,\mathtt{sg},\mathtt{ek})$.
- **DK4.** Dec does constant work with no early exit, and zeroes $(d,\mu_s)$ when it rejects. No branch, index, loop bound, division or variable-time instruction depends on a secret or decoded value. The sampling of ML-KEM's matrix is exempt.
- **DK5.** There is no counter or limit on use. Failure and collision terms are read with the *counts* of wallets, addresses and payments all at $2^{64}$. Diversifiers may then repeat, but two equal ones tell only "same address" or "other account".

The exact games are in [the proofs for the labeled KEM](../delivery/cell-labeled-kem.md). We have three instances.

**L34** is a parameter set of [our diversified KEM on Module-LWE](../delivery/lwe-diversified-addresses.md), and the one behind the sizes on this page. Each address is a fresh batch of LWE samples under one secret $s$, and decoding a ciphertext needs $s$ but not the matrix. The ring is $`R_q=\mathbb{Z}_q[X]/(X^{256}+1)`$ with $q=65537$. The secret $s\in R_q^3$ comes from `sd`, the matrix $A\in R_q^{4\times3}$ from $(d,\mathtt{sg})$, and the error $e\in R_q^4$ from all three. Both $s$ and $e$ are rounded Gaussians of standard deviation 23, sampled in constant work to within $2^{-193}$. The key `ek` is $As+e$, rounded to 11 bits.

The sender derives centered binomial noise of parameter 2 from $(\mu_s,\mathtt{ad},d,\mathtt{sg},H(\mathtt{ek}))$. It encodes the 247-bit seed in the Reed–Muller code RM(6,8), encrypts that as $(u,v)$, rounded to 14 and 4 bits, and appends $x=d\oplus G(\mathrm{mask};\mu_s,\mathtt{ad})$. Dec decodes the seed, unmasks $d$, and recomputes `ek` and $c$. Every string of the right length parses, so Fill is uniform bytes.

Recipient anonymity and the secrecy of notes then rest on two Module-LWE instances at our parameters. The key's is Definition 4.6 of [Langlois and Stehlé](https://eprint.iacr.org/2012/090), at rank 3, with errors of standard deviation 23 per coefficient ($\alpha q=23\sqrt{2\pi}/\sqrt{256}=3.60$ in their notation, which measures errors against the dual ring in the canonical embedding) and any number of samples. One instance covers all uncorrupted wallets if they are marked as such at creation, and adaptive corruption is an open problem. The sender's is the game $`\mathrm{Adv}^{\mathrm{mlwe}}_{4,4,2}`$ of [Bos et al.](https://eprint.iacr.org/2017/634), at our modulus in place of their 7681. Its reduction loses $`1.09\,Dn_1`$ for $D$ addresses with up to $n_1$ payments each, and is paid twice, once under a square root against quantum queries. The core-SVP estimate gives [block sizes](../../code/delivery/lwe-diversified-addresses/sizes.py) of 937 for the key and 624 for the sender, against 624 for ML-DSA-65 and 863 for ML-DSA-87.

**D87** is the same KEM's eight-sample set, which reduces to ML-DSA-87's own Module-LWE instance. The reduction loses about 30 times the number of addresses for the key and $`2Dn_1`$ for the sender, which is $2^{69}$ and $2^{129}$ at counts of $2^{64}$.

**MK** wraps standard ML-KEM-1024, calling only FIPS 203's `KeyGen_internal`, `Encaps_internal` and `Decaps`. An account has $g=8$ key pairs, the $`j`$th generated from $F(\mathtt{sd};\mathrm{key},j)$. An address uses the pair $j=F(\mathtt{sd};\mathrm{scope},d)\bmod g$, its *class*. Addresses of one class share `ek`, so two random addresses of an account link with probability 1/8, and some two of four with probability 59%. A request can name the class instead, and the wallet redraws $d$ to match.

Enc encapsulates with the randomness $m'=G(\mathrm{coin};\mu_s,\mathtt{ad},d,\mathtt{sg})$ to get $(K,\mathtt{ct})$, and outputs $c=(\mathtt{ct},w,x)$ with $w=\mu_s\oplus G(\mathrm{wrap};K,\mathtt{ad})$ and $x$ as in L34. Lab unmasks $x$. Dec decapsulates under every $j$, recovers $\mu_s$, $d$, `sg` and $m'$, and accepts the least $j$ that is the class of $d$ and under which $m'$ gives $(K,\mathtt{ct})$ again. It can skip the re-encapsulations by testing that $K$ is the first half of SHA3-512 of $`m'\Vert H(\mathtt{ek}_j)`$, at the price of a collision term. Theorem QK of [the quantum proofs](../delivery/delivery-kem-quantum.md) bounds that term, which [reaches 1](../../code/delivery/delivery-kem-quantum/bounds.py) at $2^{84.5}$ quantum queries. Fill encapsulates to a throwaway key and draws $w$ and $x$ uniformly. A payer runs FIPS 203's check of `ek`.

Against classical queries, and with ML-KEM's own hashes as random oracles, DK2′ reduces to ML-KEM-1024's Module-LWE instance, of block size 877. The reduction [loses](../../code/delivery/cell-labeled-kem/terms.out) $`24\,gn_Wn_1`$ for $n_W$ wallets with up to $n_1$ payments to each key, which is $2^{135.6}$ at counts of $2^{64}$ (Theorem A and Lemma M′ of the proofs for the labeled KEM).

| | L34 | D87 | MK |
|-|-|-|-|
| Ciphertext $c$, bytes | 1,488 | 2,384 | 1,616 |
| Key `ek`, bytes | 1,408 | 2,464 | 1,568 |
| Failure rate $\delta$, with exact sampling | $2^{-278}$ | $2^{-227}$, plus $2^{-128.2}$ per wallet | $2^{-174.8}$ |
| Limit for a holder of one wallet's detection key | $2^{139}$ | $2^{114}$ | $2^{171}$ |
| Limit for a member who picks the KEM's secret | $2^{93}$ | $2^{76}$ | $2^{86}$ |

A decryption failure strands a payment or makes a false proof of delivery, and someone who knows the KEM's secret can search for one. The last two rows give the number of classical queries at which our bound's term in $\delta$ reaches 1. They are limits of the proofs, and where one passes $2^{128}$ the bound's hash terms give out first (near $2^{124}$ for MK). At $Q$ queries and $n_W$ wallets, the terms for L34 and D87 are $n_WQ^2\delta/2$ and $Q^3\delta/3$ (Theorem 2 of [the page on diversified addresses](../delivery/lwe-diversified-addresses.md)). For MK they are about $Qgn_W\delta$ and $gQ^2\delta/2$ (Theorems A and C of the proofs for the labeled KEM), which we evaluate at FIPS 203's heuristic rate. Over $2^{64}$ wallets the first limit falls to $2^{107}$ for both L34 and MK, and to $2^{82}$ for D87. We [compute](../../code/delivery/lwe-diversified-addresses/failure_gaussian.c) L34's $\delta$ in floating point, as a mean over keys and over the public constants that dither the rounding. For one draw of those constants it is at most $2^a\delta$, except with probability $2^{-a}$.

D87's extra term is the share of keys that its proof sets aside as bad (Lemma 13 of the same page). The rates for L34 and D87 take their Gaussians to be exact, and counting the sampler's error (Lemma 4 there) raises them to $2^{-192}$ and $2^{-170}$. The limits in the table depend on $\delta$ because the theorems pay it for every seed that an attacker tries. They pay the sampler's error only once for each key or address.

The proofs treat hashes as random oracles. They cover classical queries for all three instances, and [quantum queries](../delivery/delivery-kem-quantum.md) for L34 and MK. For D87 the quantum form of DK2′ is open. Against quantum queries, L34's [two limits](../../code/delivery/delivery-kem-quantum/bounds.py) are $2^{68.1}$ and, by a sketch, $2^{44}$. Over $2^{30}$ wallets the first falls to $2^{60.6}$, and over $2^{64}$ its bound is void, since it has a term $n_W^2\,2^{-128}$.

With all counts at $2^{64}$, and leaving out Module-LWE, the terms of our quantum bound for DK2′ that are present before any query come to about $2^{-57}$ for L34, and to $2^{-25}$ for MK at $2^{128}$ trial decryptions. For hiding a payment's contents from a server that holds the detection key and lacks `pk`, a sketch gives $2^{-28}$. The Module-LWE terms can give out sooner. Model an advantage as the reduction's time over the core-SVP cost. Then L34's sender term exceeds 1 at these counts, against classical queries too. The quantum reduction takes time quadratic in the queries, and at the quantum cost the term with the square root [reaches 1](../../code/delivery/lwe-diversified-addresses/bounds.out) near $2^{54}$ sequential queries, even for one address, one payment and no more trial decryptions than queries (Sections D and H of the page on diversified addresses).

Two implementations that differ will strand payments. An address carries a one-byte KEM id, and inside hashes `DKid` means $\mathrm{H2}$ of that byte, the KEM's defining text and its tables. This binds the text but not the code, so an implementation of L34 refuses key generation and Enc until it passes a self-test. Appendix A.3 has the text, the vectors and the test, which can catch a difference but cannot rule one out.

### XB, the exclusion backend

To *file* a nullifier is to record it as spent. The backend has a state, a probe on a nullifier, and public facts. No value may be filed twice, whatever provers, miners and the holders of old data do. An unfiled value must have short evidence, given one honest copy of its shard of that data. The first branch uses the plain set of all nullifiers, and Section 5 gives an instance that prunes.

## 2. Objects

Heights count from genesis, and an epoch is 4,096 blocks. Square brackets list little-endian 64-bit words. A few letters do double duty: $t$ is a threshold in a policy and a height in consensus, and $d$ is a statement digest, a diversifier or a tree depth. In Section 5, $c$ is a number of digits, $F$ a pointer and $Z$ the empty root, not a ciphertext, the PRF or a descriptor. In Section 1, $D$ counts addresses rather than naming a deadline.

**Hashes.** Outside the circuits we use the hashes of Section 2 of the registry design: $\mathrm{B2}$ is personalized BLAKE2b-256, and $\mathrm{H2}$ and $G$ are cSHAKE256. The PRF $F(k;\mathrm{tag},x)$ is cut or stretched to the length needed. Inputs are encoded injectively, and every use has its own tag, which names the network (the two uses of the tag bl share one). The values `ad`, `acc`, `vs`, `uw`, `nk`, `rcm`, $k$, `sg`, `fp`, `vr`, `hk`, the fresh bytes $z$ and $z'$ of Section 6 and request ids have 32 bytes.

Circuits use BLAKE3. In the *standard mode*, which this page specifies, $`H_{\mathrm{dom}}`$ is `keyed_hash` under a public key for the domain. The domain plf shares pl's key, empty shares leaf's, and sn (a node of a stamp's tree), U, cl and stmt share one. Domains with the same key differ in input length. The cheaper *keyed-data mode* of Appendix A.12 also puts data in BLAKE3's key input. Several long proofs are written for that mode, and [the standard mode's page](cell-standard-blake3-mode.md) carries most of them over.

A commitment to a 32-byte value $w$ hides it behind a 96-byte mask $s$:

```math
\mathrm{Com}_{\mathrm{dom}}(w;s)=H_{\mathrm{dom}}\big((w\oplus Ts)\,\Vert\,s\big),
```

where $T$ is a fixed linear map with a Hankel matrix. The expander $\mathrm{Ex}(x)=(x',s_x)$ uses $\mathrm{H2}$ to stretch a 32-byte secret into a key and such a mask. [The standard mode's own page](cell-standard-blake3-mode.md) analyzes both, and writes X for Ex.

**Policy.** The members' keys sit in a binary Merkle tree of depth 4 with root `kr`, hashed under pn0 to pn3 by level. For $`i<n\le15`$, leaf $i$ is $`H_{\mathrm{pl}}(\mathtt{ak}_i\Vert\mathtt{uw}_i)`$, with the $`\mathtt{ak}_i`$ strictly increasing. The [*upgrade word*](../../conventions.md#terms) $`\mathtt{uw}_i=\mathrm{H2}(\mathrm{seed};\mathrm{uw},\mathrm{path})`$ is a commitment, reserved so that a later rule could admit a key of another signature scheme to an existing account. The other leaves come from the account's view seed `vs`: leaf 15 is $`H_{\mathrm{plf}}(\mathrm{H2}(\mathtt{vs}))`$, and the rest are fillers $`H_{\mathrm{plf}}(F(\mathtt{vs};\mathrm{fill},i))`$. The policy is $`\mathtt{pol}=H_{\mathrm{pol}}([\mathtt{alg},t]\Vert\mathtt{kr})`$.

**Note.** Three commitments nest. The *owner* `ow` hides the policy and the account's nullifier key `nk`. An *address key* `pk` hides the owner under a blind `bl`. A note $(v,\rho,\mathtt{rcm},\mathtt{pk})$ has a value, a unique string, randomness and an address key, and `cm` commits to all four.

```math
\begin{aligned}\mathtt{ow}&=\mathrm{Com}_{\mathrm{ow}}\big(H_{\mathrm{ow}}(\mathtt{nk}'\Vert\mathtt{pol});\,s_{\mathtt{nk}}\big)\\ \mathtt{pk}&=\mathrm{Com}_{\mathrm{pk}}\big(H_{\mathrm{pk}}(\mathtt{ow}\Vert\mathtt{bl}');\,s_{\mathtt{bl}}\big)\\ \mathtt{cm}&=\mathrm{Com}_{\mathrm{cm}}\big(H_{\mathrm{cm}}([0,v]\Vert\rho\Vert\mathtt{rcm}'\Vert\mathtt{pk});\,s_{\mathtt{rcm}}\big)\end{aligned}
```

The constant 0 names the note format.

**Leaf.** Validators cannot subtract a fee from a hashed value, so they write it beside the commitment. The leaf that they add to the note tree is $`\lambda=H_{\mathrm{leaf}}(\mathtt{cm}\Vert[\mathtt{mode},\mathtt{amt},w_2,w_3])`$, of one of two kinds.

- An action's output has mode 0 and $w_2=w_3=0$. Its `amt` is the fee $\phi$ at action 0 of a transaction, and 0 elsewhere. It is worth $v-\mathtt{amt}$.
- A *mint* is a shielded coinbase output of public value $\mu$. It has mode 1, $v=0$ and $\mathtt{amt}=\mu$, and $(w_2,w_3)$ is its height and its rank among the coinbase's mints. It is worth $\mu$.

**Nullifier.** Let `kn` be the XOR of `keyed_hash` of $\lambda\Vert0$, $\lambda\Vert1$ and $\lambda\Vert2$ under the keys $\mathtt{nk}'$, $\mathtt{rcm}'$ and $\mathtt{bl}'$ respectively, each suffix being one byte. With XOF for BLAKE3's extended output,

```math
\mathtt{nf}=\mathrm{Com}_{\mathrm{nf}}\big(\lambda;\,\mathrm{XOF}_{\mathtt{kn}}(\lambda\Vert3)\big).
```

The nullifier commits to the leaf, and the leaf commits to all three keys, so each fixes the other unless a hash collides.

**Scope.** A scope is $`\mathtt{sc}=[\mathtt{lo}+2^{12}\mathtt{hi}+2^{24}D,\ \mathtt{cap}]`$. It holds the range of actions, with $`\mathtt{lo},\mathtt{hi}<2^{12}`$, the deadline $`D<2^{32}`$, a height, and the fee cap, below $2^{51}$. A device signs $`\mathtt{msg}=H_{\mathrm{msg}}(\mathtt{sh}\Vert\mathtt{sc})`$, where the *sighash* `sh` is the transaction's digest for signing.

**Link.** A link commits to the state of Section 3 under a 32-byte salt:

```math
\mathtt{lk}=\mathrm{Com}_{\mathrm{lk}}\big(H_{\mathrm{lk}}([u,\ \mathtt{sc},\ \mathtt{open}+2^8\mathtt{need}+2^{16}\mathtt{last}]\Vert\mathtt{pol});\,s_{\mathtt{salt}}\big).
```

**Wire format.** Action $a=2i+j$ is action $j$ of cell $i$. The *effecting* sections say what the transaction does, and are signed. The *mutable* section holds what changes when it is proved again at another anchor $h$.

| Section | Fields | Bytes |
|-|-|-|
| Effecting: core | $m$ (a compact-size integer, $0\le m\le2{,}048$); per cell, $`\mathtt{nf}_0,\mathtt{nf}_1,\mathtt{cm}_0,\mathtt{cm}_1`$ | $1+128m$ (2 more if $m\ge253$) |
| Effecting: compact | Per cell, a nonce $N$ (24), masked values $`\mathtt{hdr}_0,\mathtt{hdr}_1`$ (8 each) and $c$ | $(40+\vert c\vert)m$ |
| Effecting: rest | Per cell, the sender's record `out` (48) and the memo `mem` (528) | $576m$ |
| Mutable (absent if $m=0$) | $(h/8)\bmod256$; a salt $s$ (16); $m-1$ links | $17+32(m-1)$ |

With L34, one cell comes to 2,250 bytes. Validators hash the compact and rest sections, but check only their lengths.

Each effecting section has the digest $`\mathrm{B2}(\text{section tag};m,e_0,\ldots,e_{m-1})`$, where $e_i$ is $\mathrm{B2}$, under a cell tag, of that section's fields of cell $i$. The ciphertext enters by its own digest. As in ZIP 244, the txid and `sh` are hash trees. They cover the format version, branch id, lock time, expiry height, these three digests, the mints and the transparent items $X$, and `sh` also covers the amounts and scripts of the coins that $X$ spends (its *prevouts*). Every signature digest covers the three digests, for any $m$. If $m>0$, only the hash type that signs all inputs and outputs verifies, and lock time and expiry height are 0 unless $X$ has a prevout.

A *version*, one proved instance of a transaction, is a txid with its mutable section. The authorization digest covers that section and the authorizing data of $X$. Stamps and exclusion evidence are in no identifier. A coinbase has $m=0$ and at most 16 mints $(\mu,\mathtt{cm},N,c,\mathtt{out},\mathtt{mem})$, inside its txid.

**Fee.** Validators derive three values in exact integers, all 0 if $m=0$. The first, `pub`, is the transparent outputs less the transparent inputs. The second, $n_X$, is the larger of the weighted count of transparent inputs and $\lceil l/l_X\rceil$. An input weighs 1 if its prevout has the single-key script, and $w_X\ge1$ otherwise. The length $l$ is that of all transparent outputs, without the count prefix, and $l_X$ is that of one single-key output. The third is the fee,

```math
\phi=2m\,b(h)+n_Xb_X,
```

where $b(h)$ is the price per action at the anchor. Both $w_X$ and $`b_X<2^{36}`$ are constants of the branch.

**The transparent layer** is a parameter of the design, and we fix no instance. Appendix A.6 states what we need of its coins, scripts, digests, fees and limits as Assumption (transparent layer), and derives from it, with Theorem 4, that a prevout is spent only once. Its signature scheme must be post-quantum, stateless and multi-user EUF-CMA up to $2^{64}$ signatures per key. Every statement here that involves $X$ is conditional on that assumption.

**What no upgrade may change.** Old notes must stay spendable, and only once, so the following are fixed from genesis.

- The hash mode, which the text of `ver` names, and the domains pl, plf, pn, pol, ow, pk, cm, leaf, nf and empty and the note tree's block tier, with their keys.
- $\mathrm{H2}$, Com with $T$, Ex with its tags, `kn` with its XOF, and the 60-byte block hashed to make `ak` (Appendix A.4).
- The layouts of leaf 15, `rcm`, `bl` and `nk`, the layout and derivation of the upgrade word, and the rule that `alg` selects one verifier.
- In Section 3, the value rule of S1, the choice of $\rho$ in O and the bound $t\ge1$. The set of filed nullifiers carries over too.

A later circuit may replace the verifier of an `alg`. It must keep every note of a Section 6 account spendable by its `alg`, at the same value, under the same nullifier and no other.

## 3. The cell relation

The circuit runs two steps of a small state machine. Within each signed range, the actions fall into *runs* whose inputs share a policy, and a run must collect its policy's $t$ signatures before it ends. The state has six fields.

| Field | Meaning |
|-|-|
| $u$ | The running balance, offset by $2^{62}$ so that it can dip as in the example |
| `open`, `sc` | Whether a range is open, and its scope |
| `pol` | The policy of the current run |
| `need` | The signatures that this run still owes |
| `last` | One more than the last signer's index. It must rise, so no leaf of the key tree counts twice in a run |

The statement of cell $i$ is

```math
x_i=\big([\mathrm{kind},i,m,h],\ \phi,\ \mathtt{pub},\ \mathrm{root}(h),\ \mathtt{sh},\ \mathtt{nf}_0,\mathtt{nf}_1,\ \mathtt{cm}_0,\mathtt{cm}_1,\ \mathtt{lk}_{\mathrm{in}},\mathtt{lk}_{\mathrm{out}},\ s\big),
```

where kind is a constant and $\mathrm{root}(h)$ is the root of the note tree at the anchor. The only public input is $`d_i=H_{\mathrm{stmt}}(x_i)`$. The circuit accepts a witnessed statement that has this digest and meets the rules below, or else the simulation trapdoor (Section 6 of the registry design).

**Bounds.** We require $`i<m\le2^{11}`$, $`h<2^{32}-64`$, $`\phi<2^{51}`$, and $`\vert\mathtt{pub}\vert<2^{51}`$ in two's complement. The values `mode`, `open`, `sw` and `act` are bits. Every packed word is decomposed, and its unused bits are 0.

**Start.** If $i=0$, then $`\mathtt{lk}_{\mathrm{in}}=0`$, $u=2^{62}-\mathtt{pub}$ and the rest of the state is 0. Otherwise $`\mathtt{lk}_{\mathrm{in}}`$ opens to the state, with every field range-checked ($`u<2^{63}`$, and `need` and `last` below $2^8$). The rules then run for $a=2i$ and for $a=2i+1$.

- **S1 (open the input).** From a witnessed $`(t_a,\mathtt{kr}_a,\mathtt{nk},\mathtt{bl},v,\rho,\mathtt{rcm},\mathtt{mode},\mathtt{amt},w_2,w_3)`$, recompute the input's policy $`\mathtt{pol}_a`$, with an `alg` that the circuit lists and $1\le t_a\le15$. Recompute its owner, address key, commitment, leaf $\lambda$ and nullifier, which must equal $`\mathtt{nf}_a`$. Require $`v,\mathtt{amt}<2^{51}`$. In mode 0, require $\mathtt{amt}\le v$ and set $\mathtt{val}=v-\mathtt{amt}$. In mode 1, require $v=0$ and set $\mathtt{val}=\mathtt{amt}$.
- **S2 (source).** Either $\mathtt{val}=0$, or $\lambda$ is in the note tree under $\mathrm{root}(h)$. A dummy is a zero note of the same policy, so its nullifier needs approval like any other.
- **O (output).** $`\mathtt{cm}_a`$ commits to a note with value $`v'<2^{51}`$ and $`\rho=\mathtt{nf}_a`$. Its randomness and address key are free.
- **A1 (scope).** If $\mathtt{open}=0$, a range begins: `sc` is witnessed as fields of 12, 12, 32 and 51 bits, $\mathtt{lo}=a$ and $\mathtt{sw}=1$. Always, $a\le\mathtt{hi}$ and $h+64\le D\le h+64+1{,}152$. If $a=0$, then $\phi\le\mathtt{cap}\le v'$.
- **A2 (run).** If $\mathtt{sw}=1$, a run begins: require $\mathtt{need}=0$, and set $`(\mathtt{pol},\mathtt{need},\mathtt{last}):=(\mathtt{pol}_a,t_a,0)`$. Otherwise require $`\mathtt{pol}_a=\mathtt{pol}`$.
- **A3 (signature).** $\mathrm{Vf}$ accepts a witnessed signature under a witnessed key $\mathtt{ak}'$ and message. If $\mathtt{act}=0$ these are free, and a public filler signature serves. If $\mathtt{act}=1$ the signature counts, so $\mathrm{Vf}$ is the verifier of $`\mathtt{pol}_a`$'s `alg`, $\mathtt{need}>0$, and the message is $`H_{\mathrm{msg}}(\mathtt{sh}\Vert\mathtt{sc})`$. Also, for a witnessed $\mathtt{uw}'$, $`H_{\mathrm{pl}}(\mathtt{ak}'\Vert\mathtt{uw}')`$ is a leaf of $`\mathtt{kr}_a`$ whose four path bits `idx` satisfy $\mathtt{idx}+1>\mathtt{last}$. Then $\mathtt{last}:=\mathtt{idx}+1$, and `need` falls by 1.
- **A4 (close).** If $a=\mathtt{hi}$, require $\mathtt{need}=0$, and set `open`, `sc`, `pol` and `last` to 0. Otherwise $\mathtt{open}:=1$.
- **B (balance).** $u:=u+\mathtt{val}-v'$ over the integers, with $`0\le u<2^{63}`$.

**End.** If $i=m-1$, then $u=2^{62}$, $\mathtt{open}=0$ and $`\mathtt{lk}_{\mathrm{out}}=0`$. Otherwise $`\mathtt{lk}_{\mathrm{out}}`$ commits to the state.

The circuit never computes Ex. It takes `nk`, `bl`, `rcm` and link salts as free pairs $(x',s_x)$. Devices, Open (Section 6), provers, joint peers and verifiers of disclosures apply Ex themselves.

We size the note tree for two scales, 100 and 50,000 transactions per second. At the smaller, an action takes 19 hash calls (BLAKE3 compressions) to open its input, 48 for the path, 5 for the key path, 1 for the message and 4 for the output. The links take 6, the statement 5 and the trapdoor 1. That is 166 calls per cell, beside two signature checks of 330 calls each with AP\*. At the larger scale a path takes 57, and the total is 184.

## 4. Consensus

Validators do what a cell cannot do for itself. They join each link to the next, file the nullifiers, write the fee into a leaf and keep the pool's total. In this section and the next, $t$ is the height of the block being checked. Of the registry design's consensus rules, only the clauses named here apply.

Branches start at multiples of 64. A branch fixes the registry, the depth $d$, the length of $c$, the prices $`b_{\min}`$ and $b_X$, the transparent layer and all caps, and these change nowhere else. The note tree is binary under $`H_{\mathrm{nt}}`$, in tiers of $d$, 12 and 21 levels indexed by a leaf's rank in its block, $t\bmod4{,}096$ and the epoch. Positions enter no hash, so an upgrade may rebuild the tree from block roots, padding older ones to depth $d$ with empty subtrees. The root at $h$ uses the tree of $h$'s branch. An anchor's *context* is $\mathrm{ctx}(h)=(\mathrm{root}(h),b(h),y(h))$, where the price $b$ and the load counter $y$ take 8 little-endian bytes each. The finality depth is $\mathtt{fin}=128$ blocks.

A stamp comes with a *map*, which gives the shape of its tree of digests, the subtrees that were cut, and the *active* leaves that remain.

- **C0 (header).** The header commits separately to the txids, the wtxids (txids with their authorization digests), the *evidence* (stamps and the raw paths of Section 5), the *durable section* (one map per stamp, in order, and the update items of Section 5), $\mathrm{ctx}(t-1)$ and the scan digest `cs`, with the count rules of Appendix A.9. Evidence and the durable section are canonically encoded. The scan digest is the $\mathrm{B2}$ list, over transactions, of ($m$, $n_X$ in 4 bytes, $h$ or 0, core digest, compact digest), and over whole mints. The state starts empty, with $`\mathrm{ctx}(-1)=(\text{empty root},b_{\min},0)`$.
- **C1 (transactions).** Encodings are canonical, and the branch id is that of $t$.
  - For every $m$, the transparent layer's rules hold on $X$, lock time and expiry height (0 sets no limit, and no block above a nonzero expiry height holds the transaction). The exception is that transparent outputs may exceed inputs when $m>0$. For the rule against empty transactions, cells count as inputs and outputs, and mints as outputs.
  - If $m>0$, then $`\vert\mathtt{pub}\vert,\phi<2^{51}`$ and the fee is exactly $\phi$. The miner gets $`mb_{\min}+n_Xb_X`$, and the rest is burned for good. An input's authorizing data has a byte cap, which is lower for a single key.
  - Mints occur only in the coinbase, with $`0<\mu<2^{51}`$. Together with its transparent outputs they equal the issuance plus fees, less the burn.
  - A block has at most $B_c\le\lfloor(2^d-16)/2\rfloor$ cells. The depth $d$ starts at 15 and may only rise (our larger scale takes 24). Maps take at most 2,048 bytes plus 40 per cell or item. The size limits on blocks and transactions count only the header, transactions with $m=0$ less their mints, and any nonempty serialized $X$ of the others, counts included.
- **C2 (anchors).** A version has one anchor and one salt. The anchor is a multiple of 8 with $t-64\le h\le t-11$, and is at least the first height $A$ of $t$'s branch. So cells pause for 11 blocks at an upgrade.
- **C3 (stamps).** Each stamp verifies under the registry of $t$, with its circuit id and level in the table, its accumulator (a deferred claim about the circuits' matrices) checked, and its root computed from its map.
  - A map's leaf is a cell, a *cleared* cell or an update. The last two belong to Section 5: a cleared cell has the digest $d'$ of rule N2 and two bits, which say for which of its nullifiers a merge proof has checked absence. An active leaf indexes a cell or item of the block, and every update item is active.
  - Every cell is active under its recomputed statement digest, or under its $d'$. The outgoing link of cell $i$ and the incoming link of cell $i+1$ are read from one wire field, and both ends are zero.
  - Every stamp has an active leaf whose digest no earlier stamp makes active. A block has at most two stamps, of at most 131,072 serialized bytes in all, counting length prefixes but not maps. Raw paths take at most 65,536 serialized bytes, and appear only where N2 needs them.
- **C4 (filing).** In order, each nullifier is checked to be nonzero and new, and is then filed. Leaves are appended in order, mints last. Equal commitments are no error.
- **C5 (pool).** The pool's balance starts at 0, changes by $\sum\mu-(\mathtt{pub}+\phi)$ per transaction, mints last, and stays non-negative.

**Price.** The price aims at half-full blocks, and moves slowly enough that a signer can cap it. A counter $y$ accumulates the excess load, and the price doubles each time the counter gains $W=64B_c$, which takes 64 full blocks. Let $`8\le b_{\min}<2^{36}`$ and $`1\le B_c<2^{32}`$, and let block $t$ have $M$ cells. In exact signed integers (products pass 64 bits), and under the constants of $t$'s branch,

```math
b[qW+r]=\lfloor b_{\min}2^q(W+r)/W\rfloor\quad(0\le r<W),\qquad y(t)=\min\big(y_{\max},\max(0,\ y(t-1)+2M-B_c)\big),
```

and $b(t)=b[y(t)]$. Here $`y_{\max}=qW`$ for the greatest $q$ with $`b_{\min}2^q<2^{36}`$. At the first height $A$ of any branch, $y(A)$ is instead the least $y\ge0$ with $b[y]\ge b(A-1)$, or $`y_{\max}`$ if that is smaller. So $`b_{\min}\le b<2^{36}`$. On one chain and within a branch, a price $b$ moves by at most $\lfloor b/8\rfloor+1$ in 8 blocks and stays at most $2b$ for 48, and 64 blocks without cells halve it, down to $`b_{\min}`$. Appendix A.9 proves these bounds, and [a simulation](../../code/systems/cell-design/README.md) shows the rule under load.

**Mempool.** The first version seen wins, with no replacement. It must have $2m+n_X\le128$ and a standard $X$ whose prevouts are mined. At first sight its anchor must be one of the two newest allowed, and any expiry height at least $h+64$. A relay checks the size, C1 with the authorization of $X$, C2, the window and paths of Section 5 and all $m$ proofs, in that order. Only then does it record conflicts, so that an invalid copy cannot block an honest one. The record lasts to $h+64$, or until the branch or $\mathrm{ctx}(h)$ is gone. A new version of a txid is relayed when the old one has under 16 blocks left or its context is gone. Eviction is random, weighted by $2m+n_X$, and a block chooses uniformly among versions within the limits of C1 and C3.

Wallets release their cell proofs unmerged, and relays keep them to $h+64$. A relayed aggregate holds whole versions of one anchor. If it covers $n$ distinct live cells that a relay has seen, the relay passes it on when its level is at most $1+\lfloor\log_8(\max(n,8)/8)\rfloor$ and it doubles, at that level, the coverage of cells that pass N2 with no raw path. Receivers cut the leaves that they have not seen. Appendix A.10 has the rest of the relay policy: transactions with $m=0$, cached failures, evicted txids, and versions rescued from a side block, which are an exception to the rules on first sight.

**Roles.** An aggregator merges stamps with one proof. Removing part of a merge, such as a conflicting transaction, takes only a cut, at 32 to 44 bytes. A proof cannot be moved to a newer anchor, so the wallet must prove again. A validator keeps the note tree's frontier, block roots, contexts, the exclusion state, and bodies and undo data for `fin` blocks. *Archives* keep every section, and wallet recovery, a joining node and deeper reorganizations all need one.

Sealing is optional, since an unsealed stamp from high in the tower (68 kB in our prototype, Appendix A.10) carries any number of cells. But the cap in C3 admits only two unmerged cell proofs, so a miner that does not merge depends on aggregators, who choose for it and can censor. Our relay rule leaves this open. It passes only aggregates of low level, almost all of which are too large for a block (Appendix A.10). The leaves that a miner must cut can also overflow the map cap of C1.

## 5. The exclusion backend QT (queued tries)

A validator would like to forget old nullifiers. We split them into shards, and queue each shard's nullifiers in chain order. The front of the queue is hashed into a trie, of which validators keep only the root. They keep the tail, called the *window*, in full. A spend must be absent from both. If a shard has 1,000 nullifiers and its trie held the first 768 at the anchor, a Merkle path rules out those 768, and the other 232 are in the window for the validator to search.

Nothing here is secret. So any *holder* of a shard's history can supply the path, an aggregator can check it inside a merge proof, and anyone can prove an *update* that moves a batch from the window into the trie. By Theorem 4, no nullifier is filed twice whatever these parties do, given collision resistance and knowledge-sound proofs. That is more than a plain set of nullifiers has to assume. [The page on static nullifiers](../sets/static-nullifier-exclusion.md) develops the construction.

**Shards and tries.** Read a nullifier as a little-endian integer, and split its 256 bits from the top into 85 octal digits and a last digit of one bit. Its shard $s$ is its first $c$ digits, and $`\mathrm{Log}_s`$ lists the shard's nullifiers in chain order. The constant $c\le68$ is fixed when N3 is enabled and stays in every later registry. Appendix A.11 takes 5 and 8 at the two scales.

For a list $L$ of at most three keys at level $i$, the root is $`R_i(L)=H_{\mathrm{qt}}(k_1\Vert k_2\Vert k_3)`$, in list order and padded with zeros. A longer list is split eight ways by digit $i$, and $R_i(L)$ is the root of the binary $`H_{\mathrm{qt}}`$ tree over the eight values of $`R_{i+1}`$. No level is skipped. In this section $Z$ is the root of the empty list.

**State.** Each shard has a pointer $F$ and the root $R_c(\mathrm{Log}[0,F))$. Validators keep this pair as it is now, and as it was after each of the last 8 heights below $t$ that are divisible by 8. The window is the log from the least pointer kept. They also keep the log's lengths for the last 192 blocks.

**Facts.** Two public facts can be proved.

- $\mathrm{X}(\mathtt{rt},\mathtt{nf})$ shows absence. It is a path along digits $c,c+1,\ldots$ of `nf`, from a leaf with no key equal to `nf` up to the root `rt`. It takes 3 hash calls per level and 2 for the leaf.
- $\mathrm{U}(\mathtt{rt},\mathtt{rt}',\mathtt{kd},n)$ shows that inserting, in order, the $n$ keys with digest $`\mathtt{kd}=H_{\mathrm{kd}}(\text{keys})`$ turns `rt` into $\mathtt{rt}'$. Each step shows X on the running root, and then writes the first free slot or splits the leaf.

A proof of U is a non-hiding stamp of level 1 over its $`H_{\mathrm{U}}`$ values, with idle slots repeating slot 0. Its accumulator is the constant $(0,M(0))$, for $M$ the registry's matrices, and its own claims are checked like any stamp's. There are circuits for $n=256$ at depths 9 and 17, and for $n=16$ at depth $85-c$, which is enough for any trie. The depth bounds the old path and the level of a split. At about 0.4 MB, such a proof enters a block only under further levels.

- **N1 (window).** The nullifier is not in its window, and is appended to it.
- **N2 (trie).** Let $`\mathtt{rt}_j`$ be the root of $`\mathtt{nf}_j`$'s shard after the anchor block $h$. For a cell with statement digest $d$, a *cleared leaf* with bits $(e_0,e_1)$ is $`d'=H_{\mathrm{cl}}([c]\Vert d\Vert\mathtt{nf}_0\Vert e_0\mathtt{rt}_0\Vert\mathtt{nf}_1\Vert e_1\mathtt{rt}_1)`$, which the validator computes. The merge proof that verifies the cell proof checks X, at depth at most 17, for each nonzero root, and puts $d'$ in its tree. Then $`\mathtt{nf}_j`$ passes if $`\mathtt{rt}_j=Z`$, or an active leaf of the cell has $e_j=1$, or the block carries a valid *raw path* for $`\mathrm{X}(\mathtt{rt}_j,\mathtt{nf}_j)`$ of at most $85-c$ levels.
- **N3 (update).** An update item is $(s,n,\mathtt{rt}')$ with $`n\in\{16,256\}`$ and $\mathtt{rt}'\ne0$. For either $n$, the 256 keys from $F$ on must have been filed at heights at most $t-128$, or $t-192$ if $n=16$. So the small item is a fallback, valid 64 blocks after the same 256 keys are old enough for the large one. The validator computes `kd` over $\mathrm{Log}[F,F+n)$, and $`H_{\mathrm{U}}([n+2^{32}c],\text{root},\mathtt{rt}',\mathtt{kd})`$ must be active. The root then becomes $\mathtt{rt}'$, and $F$ grows by $n$. Items apply in order after the block's transactions, and number at most $\lceil B_c/64\rceil+1{,}024$.
- **N4 (reorganization).** A reorganization rewinds the state.

N3 is disabled on the first branch, where cleared leaves, items and raw paths are invalid. Every root is then $Z$, and the window is the whole set, kept in order. Before it is enabled it needs a rule that pays for updates, since windows only grow unless someone proves them and miners carry them. We leave that rule open. One idea is to bind a payee into $`H_{\mathrm{U}}`$ and pay from the block's burn.

**Relay.** A wallet hands the whole transaction to an entry node, and never sends a nullifier alone. The entry node checks the proofs, and then gets paths under the roots at $h$ from any holder. A path takes [0.6 to 0.75 kB](../../code/shared/cell-prototype/counts.out) on average, since its encoding omits empty siblings. At worst it has $85-c$ levels of three 32-byte siblings and a 96-byte leaf, or 7.8 kB at $c=5$. An answer of "spent" needs a membership path. A version is relayed with its paths, which last as long as it does, and a bad path is dropped without condemning the transaction. A wallet's own node never fetches paths. It passes versions without them along a stem of nodes, whose policy we leave open.

## 6. Keys, delivery and the wallet

A wallet gets restored from its seed, copied to a second machine and rolled back to an old backup. So nothing below relies on a counter or on remembering which address was issued. Keys are static, and a payment's nonces come from a hash of fresh bytes, a secret key and the whole request. The one thing that the chain cannot tell a wallet is what it has approved and not yet seen mined, and that is what the log is for.

### Accounts and keys

A *member* is a triple $(\mathtt{ak},\mathtt{uw},\mathtt{vb})$ derived from a seed. Here `vb` is the member's secret *view bytes*, a hash of the seed, the path and, in a shared account, the threshold and every member's keys. An account is its descriptor $Z=(\mathtt{net},\mathtt{ver},\mathtt{kind},\mathtt{idx},t,\text{members})$ in fixed widths, with $1\le t\le n\le15$ and all member values distinct. Every test or hash of a member list includes the upgrade words. The account's name `acc` and view seed `vs` are hashes of $Z$ (Appendices B.2 and B.3). A device identifies an account on screen by its *banner*, which includes the path, $t$, $n$ and `acc`.

The index `idx` has 16 bytes, and for a *single* account it is below 64. A restore scans 8 single indices of every `ver` in one pass and more on request, and hosts warn above that. A *shared* account ($n\ge2$) gets its index from a hash, so that nobody keeps count:

```math
\mathtt{idx}=\mathrm{H2}(\mathrm{enrol};\ t,\ n,\ \text{text naming the members},\ n\text{ sorted 32-byte nonces}).
```

A device computes this in one session, ENROL. It draws its own nonce and releases it first, and the nonce must be among the $n$. It shows the network, `ver`, $t$, $n$, the text and "view all", and on approval releases its `ak` and `uw`. It then reads the list of the members' keys, as such pairs, and on a second approval releases its view bytes. An abort or a change starts the session again.

The view bytes depend on the text that the user saw only through the index, which is why the index is long. If two of our enrollments have the same index, an attacker who relays between them can collect view bytes for a third account (Appendix B.2). Making the indices of two open sessions agree is a birthday search, of $2^{64}$ hashes or $2^{43}$ quantum queries. The attacker can run it over its own nonces, which it picks after the devices release theirs, so the texts on screen can be any that it likes. A match gives the attacker the view of the new account that results.

Outside ENROL, a shared member that is not in the host's $Z$ leaves the device only by an EXPORT marked "rebuild: view all", to a host in the user's hands, which checks `acc`. All $n$ seeds with their banners rebuild $Z$, but seeds alone do not.

The keys form a one-way chain. The seed gives `fvk`, which gives `pak` and `vk`. From `vk` come `ovk`, (`chg`, `ow`) and `ivk`, and from `ivk` come `dtk` and addresses.

| Key | Definition |
|-|-|
| Full viewing key `fvk` | $Z$ |
| Nullifier key `nk` | $\mathrm{H2}(F(\mathtt{vs};\mathrm{nk}),\mathtt{pol})$ |
| Proving key `pak` | (`nk`, $t$, key tree) |
| Viewing key `vk` | (`net`, `ver`, `pol`, `nk`, `vr`), with $\mathtt{vr}=F(\mathtt{vs};\mathrm{vr})$ |
| Change key `chg`, outgoing key `ovk`, and `iv` | $F(\mathtt{vr};\mathrm{tag})$, each with its own tag |
| Incoming key `ivk` | (`net`, `ver`, `ow`, `iv`) |
| Diversifier key `dk`, detection key `dtk` = `dt` | $F(\mathtt{iv};\mathrm{tag},\mathtt{ow})$, each with its own tag |
| KEM secret `sd` | $F(\mathtt{dt};\mathrm{kem},\mathtt{DKid})$ |
| Hedge key `hk` | $\mathrm{H2}(\mathrm{seed};\mathrm{hedge},\mathtt{acc})$ |

The viewing key is 96 bytes and two names for any $n$. It scans and issues addresses as `fvk` does, but cannot prove, and any address fingerprint of the account checks it whole. A host mixes the hedge key into its randomness. That key lies outside `fvk` and is never needed for recovery, and a host without it uses $F(\mathtt{vs};\mathrm{hedge})$.

### Addresses

An address comes from `ivk` and any 16-byte $d$, with no date, index limit or directory. A wallet takes $d$ as $F(\mathtt{dk};\mathrm{rnd},\mathtt{DKid},\text{fresh bytes})$, as the default $F(\mathtt{dk};\mathrm{dflt},\mathtt{DKid})$, or as $F(\mathtt{dk};\mathrm{num},\mathtt{DKid},\text{index})$. The request gives that 8-byte index, which is never read from disk. Then

```math
\begin{aligned}\mathtt{bl}&=F(F(\mathtt{dk};\mathrm{bk},\mathtt{DKid},d);\mathrm{bl},\mathtt{ow}),&\mathtt{sg}&=F(\mathtt{dt};\mathrm{sg},\mathtt{DKid},d),\\ \mathtt{body}&=(\mathtt{ver},\mathtt{net},\text{KEM id},d,\mathtt{sg},\mathrm{Addr}(\mathtt{sd},d,\mathtt{sg})),&\mathtt{fp}&=G(\mathrm{au};\mathtt{pk},\mathtt{body}).\end{aligned}
```

Screens show the *fingerprint* `fp` in full. With `au` for its first 16 bytes, the address is (`pk`, `body`, `au`), which takes 1.5 kB with L34, and its short form is $\mathtt{adr}=\mathtt{pk}\Vert\mathtt{au}$. It is *payable* if `au` checks, the network is ours, and `ver` and the KEM id are listed for the branch. So an address can be reused freely until a change of KEM or payable `ver` voids it. A network's tables never list two values of `DKid` under one byte (Appendix B.5).

### Outputs

Action $a$ has the label $`\mathtt{ad}=\mathrm{B2}(0,\mathtt{nf}_a,N,j)`$, which occurs at most once on a chain because its nullifier does. A mint has $\mathtt{ad}=\rho=\mathrm{B2}(1,\text{height},\text{previous block hash},\text{rank},\mu,N)$.

$\mathrm{Note}(k,\mathtt{pk},v,\rho)$ makes an output from a note key $k$. It takes $\mathtt{rcm}=F(k;\mathrm{rcm},\mathtt{pk},v,\rho)$ and computes `cm`. The header `hdr` is the 51 bits of $v$ and 13 zero bits, XORed with $F(k;\mathrm{pad},\mathtt{cm})$. The memo `mem` is the text, padded injectively to 512 bytes and encrypted with SIV under $F(k;\mathrm{mem})$, with (`ad`, `cm`) as associated data.

Open reverses this. It unmasks `hdr`, requires the zero bits (a mint takes $v=0$), recomputes `cm`, requires $\mathtt{amt}\le v$ in mode 0, and credits the leaf's value. Credit ignores `out` and `mem`.

There are two kinds of output, and each uses `chg` or `ovk` of the account that owns $`\mathtt{nf}_a`$.

- An *own* output has $k=F(\mathtt{chg};\mathrm{note},\mathtt{ad})$ and $\mathtt{bl}=F(k;\mathrm{bl},\mathtt{ow})$, so it needs no ciphertext. At $j=1$ its memo is empty, `out` is filler, and $c=\mathrm{Fill}(F(r;\mathrm{fill},a))$ for the build's randomness $r$.
- A *pay* output, at $j=1$ or a mint, takes $c$ and $k$ from the KEM on the seed $\mu_s=F(\mathtt{ovk};\mathrm{seed},\mathtt{DKid},\mathtt{ad},\mathtt{adr},\mathtt{fs})$, cut to canonical form. Its record is $\mathtt{out}=\mathtt{adr}\oplus F(\mathtt{ovk};\mathrm{out},\mathtt{ad},\mathtt{cm},\mathtt{fs})$. With $\mathtt{fs}=0$ the sender can read the payment back from the chain. With 32 secret fresh bytes it keeps no record.

A dummy input has mode 0, $v=\mathtt{amt}=w_2=w_3=0$ and $(\rho,\mathtt{rcm},\mathtt{bl})=F(\mathtt{chg};\mathrm{dum},\mathtt{ow},N,j)$.

### Build

Build turns a request into a *plan*, a payment laid out for approval. It takes the descriptors `Zs`, their hedge keys, the chain $C$, the request, the log and fresh bytes $z$. The chain is read without gaps from the account's *birthday*, the height at which its scan begins. The accounts must fit one APPROVE command (Section 7), and a payment is named in the range that funds it. Rules Y1 to Y4 below take precedence, and any later change of effecting data or scopes means a new Build.

1. **Anchor.** The branch is that of the block after the tip, and $h$ is the greatest multiple of 8 that is at least 10 below the tip. Build waits if C2 bars it.
2. **Inputs.** Take the fewest notes under $\mathrm{root}(h)$, breaking ties by position. Skip notes worth at most $b(h)$, and the inputs of the log's pending entries (defined below). The inputs of a seen entry are skipped only until 64 above the greatest anchor read for it.
3. **Size.** Take the least $m$ that fits the inputs, the payees (one per cell, all payable), the change, at least $t$ actions in each policy's run, and whole cells for co-payers.
4. **Scope.** By default $D=h+112$, and `cap` is $\phi$ with $b$ doubled, or 0 if $\mathtt{lo}>0$. This deadline allows anchors up to $h+48$, over which the price at most doubles. A request may set $D$ up to $h+1{,}216$, which leaves the default cap as it is, and may set any cap with $`\phi\le\mathtt{cap}<2^{51}`$. Lock time and expiry height default to 0.
5. **Change.** Output `lo` takes the change, which is at least `cap`. With several accounts it takes only up to `cap` plus its own account's input. The rest fills the first own output of each other account, in action order, each up to that account's input, or else the layout does not fit. An own output has value only if its account has a real or transparent input here. The user's other accounts are paid by address.
6. **Transparent inputs** are built under the single account of their seed and index, which holds action 0. Every builder has an account. The device that signs for action 0 refuses transparent inputs whose keys come from another seed (rule D4 of Section 7). So a builder with such inputs does all its signing on its host, outside Theorem 2, and sets the expiry height to $D$.
7. **Randomness.** Set $r=G(\mathrm{hedge};z,\text{every }\mathtt{hk},V)$. The nonces $N$, filler, `fs` and the order of actions come from $F(r;\mathrm{tag},a)$. The order is uniform among the layouts that fit, and the inputs of a single account need not be contiguous.

The *intent* $V$ makes different payments get different randomness even when $z$ repeats (Lemma H). It is $\mathrm{H2}$ of the branch id, the *parameter text* (the fixed texts of `ver`, the KEM and this section's derivations), the text of Build, the hash of block $h$, all descriptors, the inputs, any request id named, the cancel and Y3 bits, the scopes, each payment's address, value, text and record bit, the total change, $m$, $X$, lock time and expiry height. A joint session adds the layout and all parties' nonces. A miner builds mints under its own account, with $V$ the hash of the branch id, the parameter text, $Z$, the height, the parent block and the mints.

### Retries

A payment was approved and broadcast, but has not appeared. If the wallet simply builds it again from other notes, both attempts may be mined. The cure is to make them conflict: the retry spends an input of the first attempt, so no chain can hold both. If those inputs have since been spent elsewhere, it spends change that descends from them, which exists only on chains where the first attempt has lost. Failing both, it waits until the first attempt is dead. Lemma Y says what these rules guarantee.

**Entries.** The log has an *entry* for each approval. It holds a request id ($F(r;\mathrm{rq})$ of the request's first build), five bits (cancel, seen, sent, no record, unread output), the accounts, the payees, the real inputs by nullifier in action order, the transparent inputs, the *pairs* $`(\mathtt{nf}_a,\mathtt{cm}_a)`$ of the signed range, the branch, $h$ and its block hash, $D$, and the greatest anchor proved or read. It is *empty* if it was built with no input.

Every signer's host logs the entry before APPROVE, on its user's act, with $D$ and the inputs shown. It first runs device rules D1 to D3 of Section 7 on the plan itself, and requires that block $h$ is in $C$ at least 10 below the tip, that $h+64\le D\le h+1{,}216$, and that $D$ is above the tip. In one step with the write, it checks that the inputs are unspent and reruns Y1 to Y4 on the plan (which carries the id), its log and $C$, naming entries afresh. A failure means a new Build. Each APPROVE writes its own copy of the entry. Appendix B.7 gives the conditions under which a copy may be removed early, after the device refuses.

A host may also read a version of its own that it has no memory of. A verified version with an own action under any of the host's accounts, and with no logged pair, becomes a *seen* entry, whose pairs are those of its own actions. Its scope is hidden, so the host assumes the worst: if $h'$ is the least anchor read for it, then $h:=h'-1{,}152$ and $D:=h'+1{,}216$. It is never empty. Its id is $F(\mathtt{vr};\mathrm{sid},\text{txid})$, under the host's account at the first action whose nullifier one of them opens. A request that names it takes that id, and all the entries that it names join one id.

**What the rules see.** The accounts in view, `Acc`, are `Zs` and those of named entries. They include the single accounts set as their owner's, unless `Zs` is shared, the session is joint or the plan was received from another host. An action is *own* if, under `Acc`, a nullifier of its cell is logged, belongs to a held note, or belongs to the dummy for $(N,j)$. The rules read only the entries of `Acc`, and the scan's results at own actions (by Own and Out) and own transparent inputs.

A retry is a request in which the user *names* an entry. It names all entries of that request apart from cancels, as does every new Build of it, and the id follows the request whatever its layout. A received plan names only entries whose accounts are in `Zs`. If its id is already logged, it is refused unless the user, shown the payees that differ, confirms it. At Build's anchor $h$:

- An entry is *executed* if $C$ holds an action with one of its pairs. Otherwise it is *dead* if $D\le h$, its branch ends at or below $h$, or one of its nullifiers is filed at or below $h$. Otherwise it is *pending*.
- An *heir* of an entry is a held note whose leaf is worth more than 0, made by an own action of a transaction that spent an input or heir of the entry.
- An entry is *tied* if the build spends one of its inputs or heirs.

**Y1 (already paid).** Refuse if a named entry is executed. Refuse too unless its accounts have been read from its $D-1{,}216$ (for a seen entry, its $h$) or from their birthday.

**Y2 (conflict).** Spend all unspent inputs of the named entries that $C$ holds in `Zs` (for notes, under $\mathrm{root}(h)$), pending or not. If they do not fit, spend the first of each entry, in action order and then in the order of $X$. For an entry with none, spend its first unspent heir in `Zs` by position, pending or not, waiting until that lies under $\mathrm{root}(h)$. Wait also, unless this is waived, while such a note is an input of a live version of an entry that is not named. Once an entry's $D\le h$ the user may skip all this, which counts as a waiver unless this host built the entry on single accounts. Then add notes as needed. Wait while any named entry is pending, not tied and not empty.

**Y3 (no delegation).** If a named entry is not tied, not empty and not dead at $h-\mathtt{fin}$, a reorganization could revive it. Then no host hands a signature or witness to a delegated prover. The plan and sessions hold this bit and the hash of block $h$, and a rerun of the rules that sets the bit fails.

**Y4 (likely repeats).** This runs on every payment request, and on entries alone if the wallet does not read whole bodies. It looks at pending entries that are not tied, at spenders of named inputs, and at transactions with an own action or own transparent input above the smaller of $h-1{,}216$ and the least named $h$. Refuse in any of these cases.

- One of them pays an `adr` or transparent script of the request or of a named entry.
- On a retry, such an entry or spender, or such a transaction above the least named $h$, holds an output that is neither read nor in $X$.
- On a retry, a spender is not an entry, or is a seen one.
- A seen entry is pending and not tied.
- A cancel that is not dead has the request's id, or spends a named input or heir.

Every hit is shown, and the user may waive those shown. An unattended host may waive a class of hits by a setting, though never a hit on a spender of a named input, and it then skips no seen input.

A *cancel* pays nobody. It has its request's id and names all of that request's pending entries and no other, also when built again. It spends what Y2 finds, never waits, and shows the entries that are not tied and any that are executed. A prover can hold it off until $D$.

### Prove and joint payments

Prove takes the *session* (one Build's openings, signatures and bytes), the chain and fresh bytes $z'$. Except for the shadow cells below, it stops if $C$ holds one of its nullifiers or spends one of its transparent inputs. It also stops if the log holds an entry of its id that is not a seen one, has other pairs and is later than its own newest copy. It tests and writes the log in one step. Logging an entry drops the other sessions that it names, and logging a cancel also drops, and shows, those that it is tied to.

Prove uses the newest anchor $h$ of $C$, and waits while that is below Build's, C2 bars it or $\phi>\mathtt{cap}$. A new Build is needed, by every party, if Build's block has left $C$, the next block is not in the branch of `sh`, or $h+64>D$. Its randomness $e$ is $G$, under the tag prove, of $z'$, every `hk`, `sh`, its own nonces $N$, $h$, the root, $\phi$, all states, all signatures received, and any carry and $s$ received from a joint peer. Whoever changes the anchor draws $e$ afresh. Then $s=F(e;\mathrm{s})$, link $i$ has the salt $F(e;\mathrm{lk},i)$, and the prover's 32 fresh bytes are $\mathrm{H2}$ of $F(e;\mathrm{coin},i)$ and bytes of its own.

A session lives in RAM or a throwaway file, and losing it means a new Build. The values $z$, $z'$, $r$ and $e$, a prover's randomness and any session with an unrecorded payment live only in RAM. A delegated prover gets witnesses, salts and `sh` as 32 opaque bytes, and never `hk`, $N$, $c$ or `mem`. On its own it therefore cannot release the transaction before the host does. Afterwards it can prove it at new anchors, within $D$ and `cap`.

**Joint.** On a user's act, the parties agree on the layout, $X$, lock time, expiry height and each party's net contribution. Each pays its own payees by address, so the default net is just the fee, $2b(h)$ per cell at one agreed $h$, with cell 0 bearing any rise. They send fresh nonces (separate from $z$), run Build and exchange cell digests. Each checks that `sh` holds its own draft and the agreed $m$, $X$, lock time and expiry height, and signs its own range of whole cells.

They then prove in order, passing on the *carry* ($u$ and the link's salt) between ranges, and never a signature. The party of cell 0 picks $h$ and $s$. A party proves only if $u$ is the agreed running sum, `sh` holds its draft, $h$ is one of its two newest anchors and no older than its Build's, and the root, $\phi$ and `pub` come from its own chain. Peers learn the agreed nets, and see the nullifiers before broadcast.

### Scan

Scan runs four tests on each cell, and can take the cells in any order.

| Test | Key | Steps |
|-|-|-|
| In | `ivk` | Run Dec, derive `pk` from $d$, and Open. Credit needs both to accept |
| Own | `chg`, `ow` | Open both outputs as own outputs |
| Out | `ovk` | Unmask `adr`, derive $\mu_s$, get $d$ from Lab, derive $k$, and Open |
| Spent | `nk` | Look for the nullifier of a held note |

In runs under the KEM and payable account versions of the block's branch. The others run under every account version, Out with that branch's KEM id, and a wallet never forgets either. Out does not show that a payment was delivered. Its record is the account's own only if one of the cell's nullifiers belongs to a held note or to the account's dummy for $(N,j)$, and never at a mint.

Scan reads validated blocks, which for a light wallet means checking the work, on checked headers, and `cs`. Mempool versions are only advisory, and count only after C1, C2 for the next block, the links and all $m$ proofs (or a cut stamp) check on the wallet's own chain. Note paths come from the cells read, the frontier at the start of the range, and the block and epoch roots.

**What a wallet reads must not depend on what it finds.** It reads ranges of blocks, with every context from 64 below their start, and checks them against headers, `cs` and txids. The *read level* is whole bodies by default, or the *stream* (without `out` and `mem`), or the stream with digests in place of ciphertexts. Range, time and level depend only on the birthday, the cache's height, the tip and a fixed setting. Another setting reads either none of the mempool or all its versions with their proofs. Trials do constant work. Neither they nor any work on a hit triggers traffic or delays a read, and no cap counts hits. No read names a nullifier, position or txid, with one allowed leak: fetching a memo after a hit.

The birthday is genesis unless the user enters one that was written down with the seed or banner, `fin` below the tip at seed generation or ENROL. It is only ever a setting, which applies to a seed's single accounts or to a banner's account. A late one hides notes until a full scan, and the height first comes from a host, so the user should check it elsewhere. It is shown with the balance, which lists separately the notes worth at most the current price.

**Detection server.** A wallet that cannot afford the scan may give `dtk` to its own or a trusted server, also called an *accelerator*, over a secret, authenticated link with messages of fixed length. This is stateless and invisible on chain. A request names a range and its last block hash, and the server refuses if it is on another chain. The client reads 200 bytes per cell. The server runs the whole of Dec and adds, for every cell, $\mu_s$ or 0, the ciphertext's field $x$ and `out`, so that the answer has one size, 96 bytes per cell. The client credits a note if Enc on that seed matches the digest of $c$ and Open accepts. It tries 0 like any seed and reads mints whole, and this work sets the time of no read or release.

The server can omit receipts, so the balance is a lower bound, and the $x$, `out` and memos that it supplies are not verified. It learns when payments arrive, links addresses, and reads notes to any `pk` that it knows. A passive server sees no spends, but one that serves a restored wallet a single receipt picks the note to be spent, and a retry reveals its nullifier. [The page on light clients](../sets/cell-light-clients.md) analyzes this and adds an optional read level, P-Loc, with private lookups by nullifier. Such lookups need failures that do not depend on the index (Part II, Section 3 of [the barriers for stateless sync](../sets/memoryless-sync-barriers.md)).

### Disclosure

With `ovk` or `ivk` and the chain, a user can open one output to a third party by handing over $(\mathtt{pk},k)$. The address with $\mu_s$ also proves delivery, at $j=1$ or a mint. The verifier checks that the address is payable in the block's branch, that its whole `fp` is one that the payee showed or attested, that $c$ and $k$ recompute, and that Open accepts.

"I made this payment" and "this is my address" need no new circuit. Each is proved by $m'$ *shadow cells*, with $h=\phi=0$ and a digest $\mathtt{sh}'$ from the device's ATTEST command in place of the sighash, so that they can never be mined. Build and Prove make them with $V=\mathrm{H2}(\text{parameter text},Z,\mathtt{sh}',\text{root})$, fresh nonces, own outputs, and dummies for the other inputs. Their number bounds the threshold, as $m$ does.

- **PAYER** spends the input of the mined action $a$ once more, whether it was real or a dummy, with $`\mathtt{nf}_0=\mathtt{nf}_a`$ and $\mathtt{pub}=0$. The root is that of Build's anchor $h'$ on the host's own chain, which holds the txid. That anchor is not in the attested subject, and the verifier does not test it. The proof shows that a quorum of action $a$'s policy attests, for output $a$ only. It proves no value.
- **ADDR** has $\mathtt{pub}=1$ and the root of a tree with a single leaf, a note to the address with mode 1, $\mathtt{amt}=1$, $w_2=w_3=2^{64}-1$ and $(\rho,\mathtt{rcm})=G(\mathtt{sh}')$. The only way to balance is to spend that note. The proof shows no hold on $d$ or `ek`.

The verifier supplies a 32-byte nonce $\nu$, and computes $\mathtt{sh}'$ and ADDR's root. It checks all $m'$ cells under the branch and registry of its tip, with the link rule of C3. For PAYER it checks that $`(\mathtt{nf}_a,\mathtt{cm}_a)`$ is action $a$ of the mined txid, and that $`\mathtt{nf}_a`$ is the first nullifier of the shadow cells. It reads nothing else from the shadow cells.

### Cache and log

A host's disk holds a cache and the log, and either may be lost, copied or rolled back. This does the cache no harm, because a record states something timeless: a block hash, and the result $f$ of scanning the chain up to that block with the given keys (Lemma ML). With a detection server, $f$ also depends on the answers, and the record names their hash.

There is one checksummed record for each account, key level, birthday, read level, server, and parameter text of every branch up to its block. Transparent inputs need whole bodies, and add their account-level key and a set count of indices to the record's name. A record is written at the end of every range, for its last block, once the frontier and context have been checked against headers. It has hashes and undo data for the last `fin` blocks. Its $f$ keeps forever the paths of spent notes and every transaction with an input, output or transparent item that the keys alone show to be the account's (txid, height, $X$, pairs and what the tests read). It keeps block roots from 64 below its oldest hash.

A record is rewound to its newest block in $C$, and counts as absent if it is damaged or has no such block. A sound record is not overwritten from a chain of less work. One range serves all of a host's accounts, starting from the lowest usable record.

The log, which the games call *advice*, holds only entries, and any subset of them may be lost. A request's entries and sessions leave together when the tip reaches their greatest $D+\mathtt{fin}$, before any other use of the log. Entries for unrecorded payments drop their payees when the anchor reaches $D$. The log steers no read.

## 7. The device

The device stores the seed, 256 uniform bits, and remembers nothing else. It cannot see the chain, and hears of a payment only from a host that may be lying. Yet it can tell its user the most that an approval can cost. A nullifier fixes the value of the note that it spends, and a commitment fixes the value of the note that it creates. So the host hands over the openings, and the device recomputes every nullifier and output in the range that it signs, and adds them up.

In the example of Section 0, with a fee cap of 1, the screen says that 12 goes *in*, 2 is *kept* (the change less the cap), 9 is *named* to the payee, and the fee is up to 1. That leaves a *rest* of 0. A malicious host might lower the change from 3 to 1, and add a third cell, outside the range, to collect the difference. The device never opens that cell, but its screen now shows nothing kept and a rest of 2. Value that the device cannot place is shown as gone.

The firmware reads a request once, cell by cell, and pages no memory out to the host. It reads nothing after a gesture that releases anything, apart from ENROL's first approval. Fifteen members and eight cells must always fit. A table in the firmware lists, for each branch, the payable account versions, the KEM id and a fixed *dust floor*. Commands name an account by a *reference*, which is its path and, for a shared account, its descriptor. Appendices B.2 and B.10 give these general rules in full, with what later branches must preserve.

Spend keys sign only in APPROVE and ATTEST. Transparent keys sign elsewhere only when $m=0$, where the signing code computes the three empty section digests itself.

### APPROVE

APPROVE takes references, a transaction, a scope and the openings. The references are one shared account, or up to four single accounts of this seed. The device follows six rules, D1 to D6.

- **D1 (frame).** The references share a network, the branch id is in the table for it, and all key paths and tags are that network's. The range is made of whole cells: `lo` is even, `hi` is odd and $`\mathtt{lo}<\mathtt{hi}<2m\le4{,}096`$. Also $`D<2^{32}`$ and $`\mathtt{cap}<2^{51}`$, and $\mathtt{cap}=0$ unless $\mathtt{lo}=0$. Recompute `sh`, reading each cell of the range whole and at its index, the other cells as digests, and $X$ in full.
- **D2 (inputs).** For each action $a$ in the range, recompute $`\mathtt{nf}_a`$ as in S1, under the `nk` and `pol` of a reference $`\mathtt{ref}_a`$ whose `alg` the circuit lists. Add `val` to that reference's `in`. A value of 0 is accepted only for that reference's dummy for $(N,j)$. Every reference must be some $`\mathtt{ref}_a`$.
- **D3 (outputs).** Under the keys of $`\mathtt{ref}_a`$, output $a$ is either an own output, with `cm` and `hdr` recomputed, or a pay output at $j=1$ to a payable address, with $\mu_s$, $c$, $k$, `cm`, `hdr`, `out` and `mem` all recomputed. Refuse anything else. If $\mathtt{lo}=0$, output 0 is an own output with $v\ge\mathtt{cap}$, and counts as $v-\mathtt{cap}$. An own output adds to the `kept` of $`\mathtt{ref}_a`$ if it counts for at least the dust floor. With several references, $\mathtt{kept}\le\mathtt{in}$ for each.
- **D4 (transparent items).** If $\mathtt{lo}>0$, then $X$ is ignored, and none of its inputs is signed. If $\mathtt{lo}=0$, every transparent output has an address script and is named on screen. Transparent inputs are allowed only if $`\mathtt{ref}_0`$ is a single account, and each is a single-key input at a path under that account's network and index, the host giving the remainder of the path. They add to the `in` of $`\mathtt{ref}_0`$, and are shown separately. Refuse anything else.
- **D5 (screen).** For each reference, show the banner, `in`, `kept` with its number of notes, and a line for each named payment. The line has the fingerprint or the whole transparent address, the value, the text (marked as such, on the same page) and, if $\mathtt{fs}\ne0$, "no sent record". Then show "fee up to" `cap`, the total $\mathtt{rest}=\mathtt{in}-\mathtt{kept}-\mathtt{named}-\mathtt{cap}$, the branch id, "valid to height $D$" with an estimated date, and `msg` as an id.
- **D6 (consent).** A host could stall so that an impatient second press confirms a page that the user never saw. So the device runs one session at a time, from idle and with its RAM cleared. A press or gesture counts only if it begins after the page that it answers has been shown whole, in this session, for a fixed time with all buttons up. The same holds in ATTEST, EXPORT, ENROL and SHOW. An approval has four steps.
  1. Read the references, the scope, $m$, the branch id and the number $K$ of named lines, and show the banners. Transparent outputs count in $K$, which is checked at the end.
  2. Read the cells. Named lines may be paged as they stream by, marked "$`k`$ of $K$, not signed". Each page is drawn whole, and replaced only after a press that counts. Reads and pauses follow only the types that the host declared. A failed check blanks the later pages, and is reported once, at the end, after a press.
  3. Show the closing pages, which repeat the banners and hold the other lines of D5, with the sum and number of the named payments. Signing takes a further gesture.
  4. Draw the randomness and fix it, and read no more from the host. Sign twice from the seed, with the checks in rule A8 of [the signature's analysis](../signing/preimage-proof-signature.md). If the two runs agree, release a signature on `msg` for each reference, and a signature for each transparent input.

Because D3 recomputes the ciphertext, the device checks delivery too. A host cannot pay the right address with a garbled ciphertext.

### The other commands

**ATTEST** signs for the shadow cells of Section 6. It takes a reference, the kind (PAYER or ADDR), a subject, a number of cells $1\le m'\le8$, the verifier's nonce $\nu$ and a text. With fixed widths and the text last, it computes

```math
\mathtt{sh}'=\mathrm{B2}(\mathrm{attest};\ \text{branch id},\ \text{kind},\ \text{subject},\ m',\ \nu,\ \text{text}).
```

For PAYER the subject is $`(\text{txid},a,\mathtt{nf}_a,\mathtt{cm}_a)`$, with the nullifier recomputed under the reference and the commitment as read. For ADDR it is `fp`, recomputed from $d$ and a branch id. The screen shows "not a payment", the banner, the kind, the subject and the text. For PAYER the device also reads the cell, and shows output $a$ as Out reads it, or "no record". It then signs $`H_{\mathrm{msg}}(\mathtt{sh}'\Vert\mathtt{sc})`$ as in D6, with $\mathtt{lo}=0$, $\mathtt{hi}=2m'-1$, $D=64$ and $\mathtt{cap}=0$.

**SHOW** takes a reference, a branch id and any diversifier, and shows the banner and `fp` if the address is payable. The device can also draw the diversifier itself, in which case it marks it as new and releases it on approval. Given a reference alone, it shows the banner and the descriptor.

**EXPORT** takes a reference and a key level, shows the banner and the level, and on approval releases that key: `fvk` with or without `hk`, `vk`, `ivk`, `ovk`, (`chg`, `ow`), `dtk` or `pak`. A second form rebuilds a shared account from $(\mathtt{net},\mathtt{ver},\mathtt{idx},t,n)$, with $n\ge2$ and $\mathtt{idx}\ge64$. It shows these values, $\mathrm{H2}$ of any member list, and "rebuild: view all". On approval it releases `ak` and the upgrade word, or the view bytes for a list that it has already read. Here and in ENROL, a list must be well formed, have $n$ members and hold the device's own keys.

### What is left to the user

Appendix B.10 lists the user's duties, U0 to U4. Beyond comparing banners and fingerprints, these matter most.

- The cap may be spent whole, at any height up to $D$, so an approval may still pay until $D$ lies `fin` blocks deep. The device has no clock, so refuse a $D$ more than 1,216 blocks (about a day) above a tip read somewhere other than the host.
- As a payee, attribute a payment by a diversifier marked as new, or by a memo from a body checked against its txid, and never by a memo from a server.
- Take an ATTEST's subject and text from the verifier. The text names the verifier, what is obtained and for whom.
- Keep the seed, the banner (which holds `idx`) and a shared account's descriptor. Approve a rebuild only if the network, `ver`, kind, `idx`, $t$ and $n$ match in full the banner that this seed's own SHOW gave for the account. Count a seed that ran outside a conforming device as leaked.

The theorems assume a device without faults, and our signature needs that. By simulating a precisely placed fault in each of 256 approvals, [we recover its key](../signing/one-call-device-signatures.md) just from whether the code signs or stops, as in the ineffective-fault attacks of [Dobraunig et al.](https://eprint.iacr.org/2018/071) The rules on randomness in Section 1 are needed too. Two builds that behave differently but share a digest can reveal the key when they sign one message with the same randomness (Appendix A.4).

## 8. Games

There are two kinds of question. For *integrity* we give the host to the adversary, and ask whether the chain can do anything that the devices did not approve. For *privacy* the host must be honest, since it sees everything, but the adversary may still restore it, copy it and roll it back.

### Hosts and their disks

A host is its keys, its sessions and a *disk*, which holds the cache and the log. Every algorithm is a function of explicit inputs. Scan takes a key and the chain, and issuing an address or making a disclosure also takes a request and randomness. Build takes keys, the chain, a request, the log and randomness. APPROVE takes the seed, a request and randomness. Prove and the joint steps take a session, messages, the chain, the log and randomness.

**The real game $G^+$.** The adversary runs the miners, servers, holders, aggregators, provers and all corrupted parties. It may create accounts, make any of those calls on any host or device, and do the following.

- **Feed** a host any valid chain, including a stale or reorganized one.
- **Restore** a host with an empty disk, **Clone** it, **Rollback** its disk or **Crash** it.
- **Release** a version, which always goes to the adversary, who may **Drop** it.
- **Reuse** any address, and **Replay** randomness, or a session from an earlier step.
- **Reveal** an address, `dtk`, `ivk`, `ovk`, `chg`, `pak`, `vk`, `fvk`, `hk` or a member's seed.

**The amnesiac game $G^0$** is the same with no cache. For each call the adversary supplies the settings, a chain, any server's answers, the block hashes that each cache record would have had, and the numbers of three earlier *steps*. Each call has a fixed list of places at which it may write, atomically, and a step is such a place, numbered whether or not it writes. The challenger supplies the sessions, the RAM and the log as those steps left them, or empty, less the log's entries made at any step or for any version that the adversary names. The call computes each record afresh, from the keys, the chain up to the block named and the answers supplied for it. Lemma ML will show that this game is enough.

That removes the cache, but not the log. Five conditions describe a log that only helps to choose a plan.

- **M1.** Every host call is a deterministic selection $\mathrm{Sel}(\text{keys},\text{chain},\text{request},\text{disk})$, which gives a plan, followed by a randomized $\mathrm{Core}(\text{keys},\text{chain},\text{plan})$.
- **M2.** The games' bounds hold when the adversary picks every plan.
- **M3.** An empty disk yields a plan.
- **M4.** Without a detection server, a request's entries have no effect, even on writes, from $1{,}216+\mathtt{fin}-10=1{,}334$ blocks after its last user act or new seen entry.
- **M5.** The log changes a plan only by skipped inputs, Y2, the request's id and bits, waits and refusals.

We also assume **SYM** (the branching assumption of Appendix C.2): devices and hosts, including Sel and the log's writes, branch only on the tests listed in [the privacy proof](../zero-knowledge/cell-privacy-theorem.md). We read that list off the written rules, and an implementation must keep to it.

For integrity, M2 holds because the game below gives the hosts to the adversary, and Proposition L(a) carries the bounds to hosts that keep a log. Parts (b) and (c) bound how long entries last, which gives the figure in M4. They also show that the waits and refusals caused by the log can be waived after an entry's deadline, if it is not executed and its accounts have been read as Y1 asks (a plan whose Y3 bit would newly be set is built again), and that on a host whose accounts, counted as in (c), are all honest, with transparent keys from their seeds, they end by themselves once no more payments are logged or approved for those accounts, apart from a hit of Y4 on a transaction with $m=0$. For privacy, M2 is part (d) of Theorem 5 in the privacy proof, and the leakage is read on the plans that Sel gives. Bounding what Sel itself shows takes M1 and M5 in an exact form, and is an open problem. [The privacy proof for the standard mode](../zero-knowledge/cell-privacy-standard-mode.md) treats M1 to M5 for a variant of the wallet that signs its anchor (Appendix B.7).

### Integrity

Here the challenger runs only the devices. Hosts, `fvk`, `hk` and sessions all belong to the adversary. The challenger records each approval, with its message, openings, key and every page of its screen, and records transparent signatures likewise. The adversary outputs a chain that meets every consensus rule, except that its stamps need not verify. With it come openings of notes, and evidence for each cell concerned, which here means a witness or an accepted stamp. Appendix C.3 has the formal games.

A policy is *honest* if it comes from a well-formed descriptor in which fewer than $t$ members are leaked or made by the adversary. Its *quorum* is $t$ members, less those. An account is honest if its policy is, and an address is honest if an honest account derives it as Section 6 says. Let $W$ be a set of honest accounts. If $W$ holds a transparent key, it must also hold the single accounts of that seed and index.

A transaction is properly approved for $W$ if it has a *cover*, a set of messages on its sighash with three properties.

- The ranges are disjoint. Each holds an action whose nullifier opens under $W$, and together they hold all such actions.
- Each message was approved by a quorum of every policy of $W$ that is opened in its range.
- Each has $h+64\le D\le h+1{,}216$, and a message with $\mathtt{lo}=0$ has $\phi\le\mathtt{cap}$.

| Event | The adversary wins if |
|-|-|
| I1, inflation | It opens leaves with unfiled nullifiers that are together worth more than the pool |
| I2, double spend | A value is filed twice, or one leaf has two openings with different nullifiers |
| I3, theft | An accepted or fully verified version shows a nullifier that opens under $W$, and has no cover |
| I4, loss | A transaction has $m>0$ and, for every cover, $W$ loses more than $\mathtt{in}-\mathtt{kept}$ of its references on the cover's screens, or a named output is not made. Transparent inputs are left out of `in` if $W$ has no transparent key |
| I5, burn or roadblock | A version has evidence for its $m$ cells and distinct nullifiers, all under $W$, and no covered transaction shares one of them. Yet it fails C4 or C5, whatever the exclusion evidence, on a chain of its branch that holds its anchor and at a height that C2 allows |
| I5′, freeze | The seeds of $t$ members, the descriptor, the chain and an unspent note that the account's scan credits, worth at least the fee of $\lceil t/2\rceil$ cells and under $\mathrm{root}(h)$, with $h$ an anchor that C2 allows for the next block, do not yield an approved, provable version |
| I6, faerie gold | Two credited leaves share a nullifier, or a credited leaf cannot be opened under S1 |
| I7, stranding | A mined output fails a test that should accept it: Own for a kept output, In for one named to an honest address, and also Out if that payment was recorded. "Kept" and "named" are read on the cover of the mined sighash |
| I8, false disclosure | Two readings (`pk`, value, text) of one output verify. Or a proof of delivery to an honest address verifies, and In rejects. Or shadow cells for an honest nullifier or `pk` verify without a quorum's ATTEST on $\mathtt{sh}'$ under that account's banner |

I5′ and I6 concern accounts whose `alg` the circuit lists. No event looks inside a witness. Each is read off the chain, the adversary's openings and the record of approvals, and so means the same whether cells come with witnesses or with stamps. That is what lets Section 9 carry bounds through the tower.

I5 sets aside C3's cap on raw paths, because our design has a weakness there. If a nullifier shares its first $c+17$ digits with four pruned ones, its path is too deep for a merge proof and must be carried raw. Someone who learns an account's nullifiers in advance, say from its full viewing key or a dropped version, can search for other nullifiers to file that make such five-way matches. With no empty siblings such a path has 18 levels and 1,824 bytes, so 36 of them overflow the cap, and a transaction of 18 or more cells may have to be split, as a new request after $D$. In the keyed-data mode the paths have 2,400 bytes and 28 are enough, which is the count that we price. For an attacker who can also compute and vary the account's nullifiers, [we estimate](cell-transfer-bounds.md) that finding 28 matches takes about $2^{55}$ hashes with $c=5$ shard digits, and $2^{62}$ with $c=8$. A quantum search finds one such match in about $2^{32}$ or $2^{36}$ queries. But a match alone leaves the siblings on its new levels empty, and the encoding omits those. To make the paths long as well as deep, the attacker must also file a few near misses at each level. A search aimed at 28 given nullifiers finds both matches and near misses in about $2^{69}$ classical trials with $c=5$ (Section 10 of [the page on static nullifiers](../sets/static-nullifier-exclusion.md)). A jam files none of the account's nullifiers, so each keeps a path by Theorem 4, and for $c\ge2$ even the longest paths of four cells (three in the keyed-data mode) fit under the cap.

### Privacy

The adversary submits pairs of requests with equal leakage. The challenger runs either all the left ones or all the right ones, and the adversary guesses which. Corruption is *static*: each key is marked as shown or hidden when it is made. The adversary makes $T_1$ queries *online*, before the wallets stop, and $T$ in all, since it can go on studying the chain long afterwards.

The devices of uncorrupted accounts take requests, EXPORT and SHOW included, only from honest hosts, which log no outside plan for those accounts. ENROL's nonces are fresh, and the connections among hosts, devices and peers are private.

The leakage $L$ is what we do not try to hide.

- **Of each version:** $m$, $X$, lock time, expiry height, anchor and time. For an own transparent item, which seed and index it belongs to, and so the account of action 0. The values of mints.
- **Across versions:** which txids are equal, which nullifiers repeat and in what positions, and repeats of `sh` at APPROVE. Equal intents with equal randomness give equal bytes. If a $z'$ is repeated, the leakage also includes which salts $s$, links and proofs repeat. Since $e$ hashes the signatures, these can show whether the same members signed (Lemma L+ of the privacy proof).
- **Of the wallet's reads:** the block ranges, the read level, the mempool setting and the txids of fetched memos.
- **Of addresses:** which were issued, with their `ver` and, under MK, which share a class.
- **Of disclosures:** the disclosed outputs with their `pk`, and the positions of opened outputs. For shadow cells, the kind, subject, $m'$, $\nu$, text, and the anchor $h'$ with its block.
- **To others involved:** a payee gets its output, and a prover its cells' witnesses. A joint peer gets the running balance and the nullifiers, and can learn $D$ and `cap` by delaying. A co-signer, or anyone else who receives a plan, gets all of it, including unrecorded payees, $D$, `cap`, ids and bits.

All this is read on the plans that Sel gives, with the orders of actions that Build drew. It includes whether Sel waits or refuses, whether the layout fits, and whether APPROVE, Prove and the joint steps succeed. Short of theft, outsiders can move those bits only by paying, by choosing the chain and versions, by a server's answers, by a plan that the user loads, or through public transparent data. Since the orders count, a position can show the layout: with two cells, a payee tells a lone payment from a joint one of given layout by which cell pays it, with advantage one half (Appendix G). The leakage also includes whatever a revealed key opens.

| Revealed | What it opens |
|-|-|
| Any addresses, paid before or not | Nothing, except that under MK they show which share a class |
| `dtk` | Which outputs pay the account, with their diversifiers, and their contents for every `pk` that the holder learns. It links addresses |
| `ivk` | Incoming outputs and memos, how each diversifier was drawn, and `ow`, which identifies a disclosed own output. It shows no spends or change, and can issue addresses |
| `ovk` | The `adr`, diversifier, value and memo of recorded payments. It can forge records |
| `chg` | Own outputs, including those of shadow cells, and so which cells the account built. It can forge outputs that look like own ones |
| `hk`, with known randomness | That build and its witnesses, given its view. A past prover also gets the randomness of later proofs. On a host with no hedge key, `fvk` acts as one |
| `pak` | Spends of notes whose `rcm` and `bl` are known, and `ow`, but no addresses or contents. With `ivk` it shows spends of receipts, and with `chg` spends of change and dummies |
| A prover's witness | As `pak`, with the `pk` of its payees and the (`pk`, `bl`) of its inputs. With `dtk`, or a payer's help, the prover can follow those addresses |
| `vk` | As `fvk`, but not `idx`, $n$ or the members. These, the threshold and the kind show only through runs, $m$, $m'$, reads, delays and, if a $z$ or $z'$ is repeated, which builds, salts, links and proofs repeat (Lemma VK of the privacy proof, with `pak` and `idx` hidden and no own transparent item). With `pak` it can build and prove |
| `fvk`, or a seed | Everything except unrecorded payments, made with fresh randomness, to unrevealed payees. Their sum, number and cells show |

Someone who sees only the final chain should learn less, if the relays, holders, aggregators, provers and miners are honest. By a sketch in the privacy proof, such a *chain-only* observer gets $L$ for mined versions, the shapes of merge trees with their circuit ids and levels, the number, level and anchor of cuts, and which leaves and proofs repeat across stamps, whether cut or mined. It can test a guess at the statement of a cut leaf whose salt it knows, as when a mined version has the same salt. Aggregates do not hide, so under QT it gets at worst the nullifiers and roots of cut cells too.

## 9. Theorems

Given witnesses, integrity comes down to two facts. A nullifier names everything about its note (Lemma N), and the links force approvals to tile the transaction (Lemma T). We prove those first, then turn to the wallet, its disk and privacy, and end with what survives the tower.

The assumptions are those of Appendix C.2.

| Name | Assumption |
|-|-|
| CR | Each $`H_{\mathrm{dom}}`$ is collision resistant |
| CR3 | So are the hashes outside the circuits |
| TD | Nobody finds the simulation trapdoor, or a preimage of the zero nullifier |
| TD′ | The trapdoor's constant digest has a preimage, for the simulator to use |
| PRF | BLAKE3 under a secret key is a multi-user PRF, also against non-uniform attackers |
| Mass | On a uniform input no value of Com has probability much above $2^{-256}$, where CR alone gives $2^{-128}$. The same holds for a dummy's nullifier as its blind varies |
| EUF | The signature scheme is multi-user unforgeable, under adaptive corruption and with signing randomness that the attacker learns or chooses |
| FC | The circuits are correct, meaning that their constraints express the stated relations |
| FOLD | Nobody can fold a false claim about the circuits' matrices into a true accumulator |

These are the standard mode's assumptions. In the keyed-data mode, CR also covers free-start collisions of BLAKE3's compression function and collisions across keys and tweaks, and PRF also covers secrets placed in the message block. All three ask more of BLAKE3 than ordinary collision resistance, preimage resistance and a PRF under its key (Appendix A.12).

Below, "equal" means equal unless the proof exhibits a collision, and "$`x`$ fixes $y$" is read the same way. The position or length of an input tells its kind, so each collision is within one hash, apart from two personalizations of $\mathrm{B2}$, which CR3 covers. Every statement holds up to such a collision, and up to a break of TD or EUF where it assumes them.

Lemmas N and T, Theorems 1, 2 and 4 and Proposition L are direct reductions with no rewinding, so they cover quantum attackers if the assumptions do. Bounding a forgery by EUF takes one more step, given after Theorem 2. Lemmas H, U and Y and Theorem 3 treat the hashes outside the circuits as random oracles, and we argue them here for classical queries. All of these take witnesses as given. A witness here meets the circuit rules, since one that held the trapdoor would break TD.

### Names, tiling and supply

**Lemma N (names).** (a) A nullifier fixes its leaf $\lambda$, and with it `cm`, $(v,\rho,\mathtt{rcm},\mathtt{pk})$, (`ow`, `bl`), (`nk`, `pol`), $(\mathtt{alg},t,\mathtt{kr})$ and `val`, where `rcm`, `bl` and `nk` are read as pairs of key and mask. Conversely, $\lambda$ fixes the nullifier. (b) Distinct leaves of a valid chain have distinct $\lambda$.

*Proof.* (a) The nullifier is a commitment to $\lambda$, and each hash in S1 fixes its inputs in turn. In particular $\lambda$ fixes $\mathtt{rcm}'$, $\mathtt{bl}'$ and $\mathtt{nk}'$, and hence `kn`, the mask and the nullifier. (b) By rule O, an action's output has as its $\rho$ the nullifier filed beside it, and no nullifier is filed twice (Theorem 4, whose proof does not use this lemma). Mints differ from those outputs by mode, and from each other by height and rank. ∎

**Lemma T (tiling).** In an accepted or fully verified version, the actions split into consecutive ranges $[\mathtt{lo},\mathtt{hi}]$, each under one scope with $h+64\le D\le h+1{,}216$, and each range splits into runs. All inputs of a run have one `pol`, and the keys at $t$ distinct leaves of its `kr` have valid signatures on $`H_{\mathrm{msg}}(\mathtt{sh}\Vert\mathtt{sc})`$ under its `alg`. These keys are distinct if the descriptor is well formed. The range that holds action 0 has $`\phi\le\mathtt{cap}\le v'_0`$.

*Proof.* C3 makes every cell active, with one $h$, $\phi$ and `sh`, and adjacent cells open the link between them to one state. So the cells form a single execution of the state machine, which starts and ends with no range open.

A range opens only when none is open, at $a=\mathtt{lo}$. It keeps its scope, and closes only at $a=\mathtt{hi}$. A run starts with $\mathtt{need}=t\ge1$, and both the next run and the close of the range require $\mathtt{need}=0$. Each decrement uses a leaf of the key tree that `pol` fixes, at a rising index. A filler cannot pass as a key leaf, because its input has another length. Rule A1 gives the bounds on $D$ and `cap`. ∎

**Theorem 1 (supply integrity: I1, I2).** After each transaction, the pool's balance equals the total value of the leaves whose nullifiers are unfiled, and none of those values is negative. Coinbases claim at most the issuance and fees.

*Proof.* Value an action's leaf at $v'-\mathtt{amt}$, taking $v'$ from the witness that created it. This is non-negative by Lemma T. Value a mint at $\mu$, and count a leaf that nobody can open as unspent.

An input with $\mathtt{val}>0$ is a leaf under $\mathrm{root}(h)$, since the tree's depth is fixed and empty slots have no opening. By Lemma N it has the value that it was created with, and it files that leaf's only nullifier, which can happen once and belongs to no other leaf. An input with $\mathtt{val}=0$ files the nullifier of a leaf worth zero, or of no leaf.

Rule B telescopes along the links, over the integers, to $\sum\mathtt{val}-\sum v'=\mathtt{pub}$. Output 0 also loses the fee, so the unspent value falls by $\mathtt{pub}+\phi$, exactly as the pool does in C5. Finally, C2 puts the anchor in the block's own branch, so $`b(h)\ge b_{\min}`$ and the burn is non-negative. ∎

### Spend authority

**Theorem 2 (spend authority: I3, I4, I5, I5′).** Assume TD and the assumption on the transparent layer, whose clause on unforgeability serves any transparent keys that $W$ holds. For I5′, let honest signatures verify, and let the firmware's table list the current branch. Given witnesses, none of these events occurs short of a *forgery*, a valid signature under an honest spend key on a message that no device approved or attested under that key.

EUF is about independent keys, while a device derives its keys and many other values from one seed. Lemma V of [the transfer theorem's page](cell-transfer-bounds.md) reduces a forgery to EUF at the cost of guessing a seed, under that page's hypotheses on the device and its firmware, and with $\mathrm{H2}$ and the call that derives transparent keys as random oracles. Results that take the hypotheses of Theorem 2 hold short of a forgery too.

*Proof.* *Theft.* If a nullifier opens under an honest policy, the witness has that policy, by Lemma N. By Lemma T, $t$ distinct enrolled keys have signatures on the range's message, so the honest ones among them signed it. They do that only in APPROVE, since ATTEST's digest has another personalization. Each of them opened every nullifier of the range, and so approved under this policy. The ranges of the tiling that meet $W$ are therefore a cover, and the transaction is mined at a height of at most $h+64\le D$.

*Loss.* The message fixes the scope and the sighash, which fixes every nullifier, commitment, ciphertext and transparent item. The device opened every action of its range, and by Lemma N its values are those of the witness. The ranges are disjoint, so each input and each kept or named output is counted once. Output 0 loses $\phi\le\mathtt{cap}$, and the device had already deducted `cap`. When $m>0$, a transparent input of $W$ is signed only in a call with $\mathtt{lo}=0$, which opened $`\mathtt{nf}_0`$ under the single account of that seed and index. So the executed range with $\mathtt{lo}=0$ comes from a call with the same $`\mathtt{ref}_0`$, and that call counted all such inputs. A txid includes $`\mathtt{nf}_0`$, so it executes only once.

*Burn.* Transactions conflict only through nullifiers and transparent inputs. Every nullifier of the version, dummies included, opens under $W$, so a rival that files one needs a cover. An unfiled nullifier has evidence by Theorem 4, a zero one would break TD, and C5 holds by Theorem 1.

*Freeze.* Build with $m=\lceil t/2\rceil$ and $\mathtt{cap}=\phi$. By inspection, the result meets the device rules and the circuit rules. ∎

The theorem is about this cell circuit, rather than one that a later branch might adopt, and its bound on loss covers only transparent keys that come from the seed. It needs no simulation extraction. Every input, even a dummy, has $t\ge1$, so a txid cannot be altered without new signatures. Nor can a stranger's cell carry an honest output's commitment, since rule O would make it spend the honest nullifier too.

**Remark (proving again).** Whoever has seen a version at anchor $h$ knows that the transaction is dead after $h+1{,}216$, unless its signers give another approval. The signers know $D$ itself. Could an outsider keep it alive until then, by turning its proofs into proofs at a newer anchor? [The analysis of extraction from cell proofs](../recursion/cell-leaf-extraction.md) has two answers, both for the keyed-data mode, with static corruption, with any other secret handed over only when it is made, and with $z'$ fresh or `hk` hidden. Both take the model and hypotheses of Theorem 5 below, and fresh bytes for every run of the prover. The prover of Section 1 keeps its 32 bytes when a run aborts and it tries again, so each bound gains the probability of any abort, about $2^{-24}$ over $2^{40}$ runs. A party *holds* a signature if it made or obtained the key, made the device's call, or was handed the signature, or the witness or the prover's randomness of its cell. The signatures of one call are held together. Both answers concern a party that holds the signatures of $t$ keys on no message whose range has an action of the honest account.

- **V1.** It makes no version above the greatest anchor that the hosts proved, provided that every account that spends in the range has $t$ device-made keys and no link salt inside the range is shown. Handing over a cell's witness, or its prover's randomness, counts as showing the salts of its links. V1 follows from WI, TD′, PRF and the tower's bound on theft.
- **V2.** Every version that it makes has the same anchor $h$, root, fee and salt $s$ as a cell that the hosts proved, released or not. So even at the same height, it cannot move to the root of another fork. This takes simulation extraction. For unmerged cell proofs, with the proof's hash calls and the expansion of its prover's seed as random oracles, it follows from FC, CR, TD, EUF and that page's Theorem T1′. On the tower V2 is heuristic.

V1 also holds in the standard mode (Appendix C of [that mode's page](cell-standard-blake3-mode.md)), where V2 is open. V2 cannot be extended to a version's links, since the prover of cells that need no signature can change the salt of a link between them. What V1 and V2 deny to outsiders is only what a delegated prover can do anyway. It can keep the txid alive until $D$, pick a more expensive anchor within the cap, or hold off a cancel.

### Delivery

The wallet keeps no counter, so we first need its randomness and labels not to repeat.

**Lemma H (randomness).** Let `hk` be hidden, or $z$ be uniform and hidden. Then builds with different $(\mathtt{hk},z,V)$ have independent $r$, and builds with equal ones give equal bytes. Likewise, with $z'$ in place of $z$, runs of Prove with different inputs to $e$ have independent $e$, and runs with equal ones have the same $s$ and link salts.

*Proof.* Different triples, or inputs to $e$, are distinct points of the oracle, each with a hidden 256-bit field. ∎

**Lemma U (labels).** Under the hypothesis of Lemma H, honest builds with different $(\mathtt{hk},z,V)$ have distinct labels, except with probability $u^2/2^{193}$ for each account that builds $u$ cells, short of a collision or a guess of the hidden value. Assume also the hypotheses of Theorem 2, that the account's hosts and members are uncorrupted, and that its devices approve only builds of its own hosts. Then an accepted or verified action with the label of one of its builds is approved, and carries that build's `cm`, `hdr` and $c$.

*Proof.* By Lemma H the 192-bit nonces $N$ are uniform, so $N$ names the build. The label also fixes the nullifier, so Theorem 2 gives an approval, and that followed an honest build. That build shows the same label, so it is the build that $N$ names. ∎

A mint has no approval, so a rival block can copy its $N$ and $c$ beside another commitment. The copy registers as a hit for `dtk`, but In rejects it (Lemma S of [the proofs for the labeled KEM](../delivery/cell-labeled-kem.md)).

**Theorem 3 (delivery: I6, I7, I8).** Assume DK1, DK3 and the hypotheses of Theorem 2, and let wallets scan whole bodies themselves, with no late birthday. Let all parties compute the same KEM and hold the same tables (Sections 1 and 6). Given witnesses, the probability of these events is at most the terms of DK1 and DK3, where DK1's is that of Section 1 for the strongest party in play.

*Proof.* *Faerie gold.* If In or Own accepts, the wallet holds $(\mathtt{nk},\mathtt{pol},\mathtt{bl},\mathtt{rcm},v,\rho)$, and Open has made S1's checks on the value. So it has an opening of the leaf under S1. Open takes $\rho$ to be the nullifier filed beside the output, and nullifiers do not repeat (Theorem 4). So credited outputs of actions have distinct commitments, which we see with no witness, and mints differ by mode, height and rank. By Lemma N(a), distinct leaves then have distinct nullifiers. The test reads one cell, so order, repeats and reorganizations make no difference.

*Stranding.* Rule D3 recomputes every field of the transaction that the tests read, and the sighash fixes them. Own and Out repeat its computations. For In, the fingerprint on the screen binds the address, so the ciphertext is an honest encryption to it, and by DK1 it decodes. C1 makes the block's branch the signed one, so the tests run the KEM that D3 ran. At action 0, Lemma T gives $`\phi\le v'_0`$, so Open's check of `amt` passes.

*False disclosure.* The commitment binds $(v,\mathtt{rcm},\mathtt{pk})$, and by CR3, through Ex, `rcm` binds $k$. So all readings agree. A proof of delivery recomputes the ciphertext, under a name that is unique by DK3, so In accepts unless decoding fails. For shadow cells, Lemmas N and T give a quorum's signatures on $\mathtt{sh}'$. In PAYER the first nullifier is the subject's, and in ADDR rule B with $\mathtt{pub}=1$ forces the one leaf to be spent. A key may also sign under another descriptor at its path, but ATTEST recomputes the nullifier or `fp` under its reference, and each fixes the policy and so the descriptor. ∎

I7 is about the tests. Counting a record as the account's own takes the further check of Section 6, which fails if a lying host spent only notes that the account's scan never credited.

### Pruning

**Theorem 4 (queued tries).** Assume CR. Given witnesses, no value is filed twice, and an unfiled nonzero value has a path of at most $85-c$ levels under every root of its shard.

*Proof.* Fact X on the root $R(L)$ of a list shows that the value is not in $L$, and fact U leads from $R(L)$ to the root of $L$ with the new keys appended. Indeed, the highest level at which a witness leaves the honest trie gives a collision, since leaves hash 96 bytes and nodes 64, and inside the honest trie the rule is deterministic. By induction, each shard's root is $R(\mathrm{Log}[0,F))$.

Now let a nullifier sit at index $i$ of its shard, and appear again with anchor $h$, when the pointer was $F'$. If $`i<F'`$, it is in that trie, and N2 fails. (Nullifiers and roots are nonzero, so the root is $Z$ only if $F'=0$, and a cleared leaf cannot skip the check.) Otherwise it is in the window, because $h$ is one of the heights whose pointers are kept, and N1 fails.

At most two keys share their first 85 digits, since the last digit has one bit. So a list at level 85 is a leaf, and the path along an absent value's digits ends within $85-c$ levels. The argument assumes nobody's honesty, and the rules are functions of the chain's prefix, so it survives reorganizations. ∎

### Retries

**Lemma Y (retries).** Assume the hypotheses of Theorem 2 and Lemma U, valid chains, hosts that read whole bodies and no late birthday. Assume also that no version has two approved ranges on accounts of one host or seed. Let $B$, which is not a cancel, be built under Y1 to Y3 with no waiver, at block $h$ of the chain $C$, and let it name a nonempty entry $A\ne B$.

- (a) If $A$ is tied, no chain executes both $A$ and $B$.
- (b) Otherwise, no chain that holds block $h$ of $C$ executes both. If a delegated prover got $B$'s signatures, no chain that holds block $h-\mathtt{fin}$ does. If the signatures stay with hosts that run Prove, and we assume V2, no chain at all does.
- (c) Two distinct builds that name $A$ exclude each other if both spend all the inputs of $A$ that they hold, and some one input is listed, held and unspent in both their views.

*Proof.* Let a chain hold one pair of a build. That action is approved, by Theorem 2, and rule D3 recomputes its `cm`, which fixes `rcm`, $k$ and `ad` (CR3). So the action has the build's label, and by Lemma U the chain holds the build's whole range. (a) If they share a nullifier or prevout, it is used only once. Suppose instead that $B$ spends an heir. An heir has value, so it is a leaf of the chain, and its $\rho$ is the nullifier filed beside it (rule O and Lemma N). That action was approved, by Theorem 2, and rule D3 derives its commitment from the label. By Lemmas H and U the chain therefore executed the very build that made the heir, with its whole range and transparent items. By the hypothesis on two ranges, that range also holds the spend that made this note an heir. Repeating the argument leads back to the spender of an input of $A$, and by Y1 that spender is not $A$.

(b) Y2 waits until $A$ is dead at $h$, and Y3 allows a delegate only if it is dead at $h-\mathtt{fin}$. There are two ways to be dead. One is that its deadline $D$ has passed, reading $D$ as the end of its branch if that is earlier. Then $A$ cannot run any later, by Theorem 2, since the intent holds the scopes (for a seen entry, by the remark on proving again). The other is that one of its nullifiers was filed beside another commitment. Either way, no chain through that block executes it.

For the last clause, Prove and V2 give every version of $B$ an anchor $h'\ge h$ and the root of a chain $C'$ through block $h$. A chain that accepts the version has the same root, which binds all leaves up to $h'$. If $D\le h$ and that chain executed $A$, then $A$'s leaf would lie under the root. Its pair would then be in $C'$ at a height of at most $D$, and so in $C$, contrary to Y1. In the other case the leaf of the other commitment lies under the root, and by rule O this chain too filed the nullifier beside it.

(c) By Y2, both spend the common input. ∎

The hypothesis on two ranges is needed. A peer can relay two joint sessions of one host into a single transaction, and if randomness is replayed, (a) then fails.

The lemma protects only a retry that names its predecessor. Our wallet can still pay twice after a request that names nothing, an entry that was lost or is on another host, sibling builds outside (c), an empty entry, a transaction with $m=0$, a waiver, or reading less than whole bodies. Indeed Build skips the inputs of pending entries, so a repeat that is waived or goes unnoticed will not conflict with the original. In these cases Y4 recognizes the same payment only by an equal recorded `adr` or script within `Acc`. Its other clauses may still refuse the request, as when a seen entry is pending and not tied. The exposure lasts until the first approval's deadline, by default 112 blocks above its anchor (step 4 of Build), though a restored host must assume a day, and a seen version does not show its deadline.

### Cache and log

**Lemma ML (statelessness).** An adversary's advantage in $G^+$ is at most that of one in $G^0$, plus the probability of a collision (CR, CR3).

*Proof.* Consider the invariant that each cache record is $f$ of the settings in its name, the keys, the chain up to its block hash, the list of block hashes that it holds and the server answers that it names. It holds for the empty disk, and every write preserves it. Since it names no time, it holds for every disk that Restore, Clone, Rollback or Crash can install.

A record is used at its newest block in $C$, and undo data obey the invariant too. So each call sends and logs just what a call with no cache would, on the same randomness, log and starting height for its reads. The adversary of $G^0$ needs no keys to supply these. Records are written at the end of every range, so it knows their block hashes. Each step writes at most once, atomically, so step numbers name sessions, a RAM and a log whose contents it cannot read. Settings are inputs to the calls, and devices have no disk. ∎

The log does affect what a host builds. But it leaves the bounds on integrity as they are, and a user can get past an entry that was not executed once its deadline has passed.

**Proposition L (hosts with a log).** Count a seed that a host holds as leaked.

- (a) Read I1 to I8 on a run of $G^+$ in which devices draw their own randomness, with their approvals as the record. For I6 to I8, let the hosts' scans decide what is credited or found, and let hosts scan as Theorem 3 asks. Each event has at most its probability in the integrity game with the same form of evidence, against an adversary that also does the hosts' work, plus the probability of a collision.
- (b) An entry written at tip $\tau$ has $D\le\tau+1{,}206$. Take one run of Y1 to Y4, at Build or before an entry is logged, with anchor $h$. Suppose that the entries it names are not executed, have $D\le h$ and have had their accounts read as Y1 asks. Then the user may waive or skip every wait or refusal, except that a plan whose Y3 bit the run would newly set must be built again.
- (c) Let $W$ hold every account for which a given host has keys or a transparent key, and all single accounts of the same seeds as its single accounts. Let them be honest, with transparent keys that come from those seeds. Let $`D^*`$ be the greatest deadline so far in an entry that any host logged for accounts of $W$ on its user's act, or in a message that a quorum of a policy of $W$ approved. Unless I3 occurs, a signature under a transparent key of $W$ is forged or a hash collides, the following holds while the tip is $`D^*+1{,}280`$ or more. Every use of this host's log finds it empty. A request that the host builds meets no wait or refusal of Y1 to Y4, at Build or, if $`D^*`$ has not changed since, when its entry is logged, apart from a hit of Y4 on a transaction with $m=0$.

If all those entries were written at tips of at most $\tau$, and each of those messages has such an entry, then $`D^*+1{,}280\le\tau+2{,}486`$.

*Proof.* (a) The reduction runs the adversary and plays every host, with its disk and sessions. The integrity game hands it the hosts' keys, and it passes on all calls to devices, so the record of approvals is the same. It adds the evidence for the cells that hosts proved. The events read only the chain, the openings, the record and the results of Scan. Scan does not read the log, and with no server the invariant of Lemma ML makes it a function of the keys and the chain. I5′ does not depend on the run.

(b) An entry logged before APPROVE has an anchor of at most $\tau-10$, and $D$ at most 1,216 above it. A seen entry has $D=h'+1{,}216$ for an anchor $h'$ that C2 allowed at a height of at most $\tau+1$, so $h'\le\tau-10$ again. The named entries are dead, so Y1 passes, the last wait of Y2 is void, and the user may skip the rest of Y2. Every hit of Y4 may be waived.

(c) A version with a nullifier that opens under $W$ has a cover, so its anchor $h'$ has $`h'+64\le D^*`$, and it is mined at a height of at most $`D^*`$. Every nullifier in the host's log opens under $W$, by induction on the writes. For an entry logged before APPROVE, a host ran D2 under accounts of $W$, whose keys a copy of its disk comes with. A seen entry takes the pairs of actions in a cell with a nullifier that is logged, held or a dummy's, and so opens under $W$ (for a held note, by the first step of Theorem 3's proof). An honest device approved the message of the cover whose range holds that nullifier. The range is made of whole cells (D1), and the device opened both nullifiers of the cell under its references (D2). By Lemma N one reference has the policy of an account of $W$, and the policy fixes the descriptor through leaf 15. The references are therefore that shared account, or single accounts of its seed, all in $W$.

So a seen entry has $`D=h'+1{,}216\le D^*+1{,}152`$, and every entry leaves by the tip $`D^*+1{,}152+\mathtt{fin}=D^*+1{,}280`$, before any other use of the log. With an empty log nothing is named or skipped, and Y1 to Y3 are void. Y4 reads only transactions above $h-1{,}216$, where Build's anchor $h$, which both runs use, is at most 17 below the tip at Build. So they lie above $`D^*`$. A transaction with an own action lies at or below $`D^*`$. So does one with $m>0$ and an own transparent input, which a device signs only with $\mathtt{lo}=0$, having opened $`\mathtt{nf}_0`$ under the single account of that seed and index (D4). The last claim follows from the bound on $D$ in (b). ∎

So an entry is pending, and Build skips its inputs, for about a day at most. After that a user who is present can get past it, at the risk of paying twice. A host whose accounts, counted as in (c), are all honest, so that it holds none of their seeds, needs no waiver about two days after the last payment logged or approved for them, apart from a hit of Y4 on a transaction with $m=0$. For other hosts only (b) applies. Co-signers who keep approving raise $`D^*`$, and so does a deadline beyond the first duty of Section 7.

### Privacy

The exact privacy game and the long proof, for the keyed-data mode, are in [the privacy proof](../zero-knowledge/cell-privacy-theorem.md). Beside SYM it assumes **DF** (data flow): its account of the rules describes every value that a wallet sends, and every place where a hidden value is read. Like SYM, it is read off the written rules. An omission could leave a pair of requests that wins the game outright.

**Theorem 5 (privacy).** Take either hash mode and static corruption, and model the hashes outside the circuits as random oracles. Assume SYM, DF, TD′, and the hypotheses EC and S0 of the privacy proof: one valid cell is public with its witness, the seed is used, and keys and signatures are derived from it, only as Section 1 says, and honest signatures verify. Then the advantage in the privacy game is at most

```math
2\,\big(2\varepsilon_{\mathrm{col}}+\varepsilon_{\mathrm{key}}+\varepsilon_{\mathrm{coin}}+\varepsilon_{\mathrm{WI}}+\varepsilon_{\mathrm{DK}}+\varepsilon_{\mathrm{hide}}+\varepsilon_{\mathrm{enr}}+\varepsilon_{\mathrm{small}}\big).
```

In order, the terms pay for collisions, guessing a hidden key, the prover's seeded randomness, WI, DK2′, the hiding of commitments and nullifiers, matching a known enrollment index, and accidental repeats and false accepts. The last term counts the greatest probability of any one value of a note commitment or a dummy's nullifier. Where the game hides an address key or discloses an own output's note key, $`\varepsilon_{\mathrm{hide}}`$ also pays for guessing the value of an address key. If hosts drop invalid data, add the probability of theft (I3) or a collision within $T_1$ queries.

*Proof sketch.* We cannot replace a commitment by a random string while an honest proof attests to it. So we start outside the circuit, then free the proofs from their witnesses, and only then replace what the circuit computes.

1. By Lemma ML, play $G^0$.
2. Replace $r$, $e$ and the accounts' unrevealed keys by uniform values (Lemma H). The nonces, the salts and the prover's 32 fresh bytes are then uniform too.
3. Labels are distinct, by the first part of Lemma U, so own note keys, KEM seeds and pads are uniform.
4. Replace the prover's seeded randomness by true randomness, which WI needs. Then, by TD′ and WI, make every honest proof with the simulation trapdoor. Scopes, thresholds, signatures, paths and the difference between real and dummy inputs now occur in no witness. They remain in the input of $e$, where they decide only what repeats.
5. By DK2′, replace each hidden payment's $(c,k)$ by a filler and a uniform key, and answer the wallets' trials on those from a table. Where `dtk` is revealed, a hidden `pk` hides $k$ instead.
6. Replace links, `cm`, `pk`, `ow` and nullifiers by values that do not depend on their contents. For a nullifier it is enough that one of `rcm`, `bl` and `nk` is hidden. A sighash that is sent before its cells is uniform as long as one record `out` is unsent.
7. What remains is leakage. Lengths, $\phi$ and `pub` depend only on $(m,X,h)$, and the facts of Section 5 only on released data. This gives the displayed bound.
8. If hosts drop invalid data, the game differs only when valid data shows a nullifier of an account whose `fvk` is hidden, anywhere but in the cell and transaction that its devices approved. That takes theft or a collision. ∎

Soundness enters only at that last step, while the wallets run. No extraction or signature term faces the $T$ queries of an attacker who studies the chain later.

The theorem covers classical queries. In the keyed-data mode it covers [quantum ones](../delivery/delivery-kem-quantum.md) if the game leaves out Y1 to Y4, enrollment, plans chosen by the adversary and the revealing of `vk`. There $`\varepsilon_{\mathrm{DK}}`$ has a bound for L34 and MK, and is open for D87 (Section 1). Both forms treat transparent keys as revealed. They exclude own transparent inputs under keys from outside the seed, requests that name a class under MK when `dtk` is revealed, and the keyed id of a seen entry. The game models neither timing, which is the duty of DK4 and Scan, nor the fetch of a memo, nor a change of branch. If a wallet scans through a detection server of its own, the classical bound gains a guess of its key and the failure term of DK1.

The privacy proof computes the leakage by a symbolic run. With only addresses revealed and hosts that validate, this agrees with the list $L$ of Section 8 and the predicates that the adversary is told (Lemma L+ there), given agreement on three items that the proof does not treat: the seed and index of transparent items, the read level and mempool setting, and the anchor of PAYER. The game allows helpers to see more than Section 8 lists. A joint peer sees whole cells, and a prover sees $N$, `hdr` and its payees' whole addresses.

In the keyed-data mode, $`\varepsilon_{\mathrm{hide}}`$ stands for the terms $e_P$ and circ of the privacy proof. The first is a sum of PRF advantages, and the second adds to that sum the cost of guessing an address key. [The standard mode's page](cell-standard-blake3-mode.md) proves the classical form for that mode. There step 6 uses its Lemma C, by which Com hides statistically, with PRF for the nullifier's key and mask, and the greatest probability of any one value of Com, which Mass bounds, takes the place of $2^{-256}$ wherever such a value is guessed. The quantum form in that mode is open. Even the standard mode assumes PRFs keyed through the message block in two places. Revealing `vk` needs this of the six hashes from leaf 15 to `pol`. The sketch for chain-only observers needs it of the 16-byte salt $s$, which hides the digests of cut cells, and adds a term for guessing that salt.

The PRF terms have no numerical value for BLAKE3 itself. The figures below are estimates in model M of the privacy proof (its Section 7), which takes the compression function as a random oracle and the proofs as ideal, and in which the bound is a sketch. For the keyed-data mode, $2^{40}$ cells and $2^{30}$ accounts, we [compute](../../code/zero-knowledge/cell-privacy-theorem/bits.py) the $\log_2$ of the number of queries at which each term reaches 1. The Module-LWE advantages, and the KEM's other hash and sampling terms, come on top.

| Term | Queries | Classical | Quantum |
|-|-|-|-|
| Guessing hidden keys | $T$ | 211 | 103 |
| Guessing the salt, for a chain-only observer | $T$ | 127 | 62 |
| Theft and collisions, from the transfer theorem below (at 1/2) | $T_1$ | 125 | 62 |
| Enrollment with `idx` known, one shared account per seed | $T_1$ | 123 | 60 |
| The same, in the worst case | $T_1$ | 97 | 47 |
| Decryption failures, L34 | $T_1$ | 207 | 102 |
| Decryption failures, MK at FIPS 203's rate | $T_1$ | 139 | 69 |
| Two openings of one ciphertext, MK | $T_1$ | 123 | 82 |

In the standard mode the row for theft has [121.8 classical bits](../../code/systems/cell-standard-blake3-mode/figures.out). The last row, and the quantum figures for enrollment, rest on sketches. The failure rows are limits of our proofs, which use only the average failure rate. The salt's row is for at most one cut version of a transaction at each anchor, since one guess can be tested against them all. Each doubling of that number costs one classical bit and half a quantum bit, down to 87 and 42 at $2^{40}$.

The first row counts only what grows with $T$. Its online part, together with collisions and a repeated diversifier, comes to about $2^{-45}$ at $T_1=2^{64}$ quantum queries, a count at which the theft term is already vacuous. That figure takes fresh bytes for every run of the prover. Keeping them after an abort, as in Section 1, [adds](../recursion/cell-leaf-extraction.md) twice the probability of any abort, or $2^{-23}$, to the bound.

The sketch in model M has no term circ. Where that term arises, as against a detection server that lacks `pk` or after an own output's note key is disclosed, the quantum bound that keeps it is weaker. It [reaches 1](../../code/delivery/delivery-kem-quantum/bounds.py) at $2^{50.5}$ queries with the PRF terms at their values for a random function, and at $2^{69.2}$ with an ideal compression function.

### From witnesses to stamps

A validator sees no witnesses, only a stamp. [The transfer theorem](cell-transfer-bounds.md) (Theorem 0 of Appendix C.5) walks down the tower from there. It treats the hash of one level's proofs as a random oracle, extracts the proofs of the level below, and returns to the real hash before the next step. That swap is the recursion heuristic, and we assume it at each level. The circuits compute the hash, which takes them outside the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)). Taken at all levels the assumption is close to the conclusion. What the theorem adds is that each level, taken alone, is a statement about a random oracle, and that the errors add over the 13 levels and do not multiply with the arity.

It carries I1 to I5 and the first clause of I6 through the tower, cleared cells and updates included, if all branches use this cell circuit with one signature verifier and $W$ has no transparent key. It carries the clause of I8 on shadow cells through level 0, the only level on which their verifier relies. It does not carry I5′, the second clause of I6, I7 or the other clauses of I8. Besides the heuristic it assumes FC and FOLD, and needs every proof shape to have a round error of at most $2^{-132}$. By Lemma (round errors) there, that error depends only on the shape, for the shapes that meet its conditions. For the shapes of our prototype, which prove clearing and updates in the shapes of merges, [we compute](../../code/systems/cell-design/certificates.py) errors between $2^{-132.04}$ and $2^{-132.78}$ (Appendix A.8).

Theft, loss, burn and unattested shadow cells also need the signature. With AP\* this takes one more heuristic step, since the signature is itself a proof that a circuit verifies, and the one-wayness of BLAKE3 at its generic strength, above the 128 bits that its designers claim. Joining the signature's theorem to the device takes Assumption (firmware) of the transfer theorem's page, and we assume that two enrollments with the same 16-byte `idx` (Section 6) do not help toward these events. For ML-DSA-87 we have a sketch in the keyed-data mode (Theorem E(c) there), which loses a factor of $2^{30}$ for the number of keys, and treats $\mathrm{H2}$ as an oracle although the circuit then computes Keccak.

The transfer theorem's page proves all this for the keyed-data mode, and Theorems E and S of [the standard mode's page](cell-standard-blake3-mode.md) prove it for the standard mode, given distinct hash keys for each shape and level, and shapes that keep to the layout and limits of Section 3 there. The table gives the $\log_2$ of the work at which the standard mode's bounds reach 1, for $2^{40}$ cells and our prototype's proof shapes, with [keyed BLAKE3 as a random oracle](hash-modes.md) and no loss in the heuristic steps (Appendix C.11, and [a script](../../code/systems/cell-standard-blake3-mode/figures.py)). Reaching 1/2 takes about 0.5 to 1 bit less. A *monitor* sees every cell proof and checks exclusion outside the circuits, so it relies on level 0 alone. The last two columns limit a quantum attacker's sequential depth, and all quantum figures are for the class of attackers in Appendix C.11.

| Event | Classical | Classical, by blocks | Quantum | Depth $2^{40}$ | Depth $2^{62}$ |
|-|-|-|-|-|-|
| Inflation, for any validator | 122.3 | 125.9 | 62.8 | 82.3 | 63.6 |
| Filing twice, for any validator | 122.3 | 125.9 | 62.8 | 85.6 | 63.7 |
| Theft or loss, for any validator | 122.3 | 125.8 | 62.8 | 85.5 | 63.6 |
| Burn, for any validator | 122.3 | 125.8 | 62.7 | 82.3 | 63.5 |
| Inflation, for a monitor | 125.3 | 127.6 | 64.7 | 89.1 | 67.4 |
| Theft or loss, for a monitor | 125.0 | 127.2 | 64.4 | 88.9 | 66.9 |

A long hash input counts as one query, although it can name hundreds of digests. The second column charges it per 64-byte block instead, which asks more of the heuristic. That charge also raises a validator's figure for inflation and burn at depth $2^{40}$ to 84.8. Either way, with no limit on depth, the levels above the cell proofs cost at most about three bits. While N3 is off, nothing is filed twice whatever the proofs do. Once it is on, a false fact is visible to anyone who holds the shard's history.

The bounds count honest work and the work of extraction, which for inflation and burn covers every cell. So a validator's quantum bounds are never below about $2^{-46}$ for inflation and burn, or $2^{-56}$ for the other events, and its classical ones never below about $2^{-50}$ and $2^{-60}$. Well below 1, that work can also cancel the gain from a limit on depth: a validator's quantum bound on inflation [reaches $2^{-20}$](../../code/systems/cell-standard-blake3-mode/figures.out) at $2^{42.7}$ in all three quantum columns, or near $2^{50}$ by blocks. The quantum bounds also weaken as the chain grows. At 50,000 cells per second it passes $2^{40}$ cells in 255 days, and at $2^{48}$ cells the figure for burn at depth $2^{40}$ is 66.7, or 74.1 by blocks.

The table allows $2^{28}$ units of honest work per cell, where a unit is one hash call or its price in gates. That leaves out scanning, although Proposition L(a) charges the hosts' work to the adversary. If $2^{30}$ wallets scan every cell, at $2^{14.5}$ [units](../../code/systems/cell-transfer-bounds/work.out) each, a validator has 62.3 quantum bits for every event, or 68.9 at depth $2^{40}$ (76.2 by blocks), and its quantum bounds are never below about $2^{-39}$. The classical columns do not move, but the classical bounds start near $2^{-43}$.

Reaching 128 quantum bits would take a different genesis. The keyed-data mode's bound on burn gives 128.6 bits when it is evaluated at a round error of $2^{-264}$, digests of 392 to 400 bits, a 320-bit field, 304-bit signature keys and a 296-bit seed. That is an estimate, which takes proofs and signatures with such errors as given (Section 4 of [the transfer theorem's page](cell-transfer-bounds.md)). This design fixes 32-byte digests in its notes, so its collision term reaches 1 at $2^{84}$ to $2^{85}$ quantum queries whatever the prover.

### What each property rests on

The table collects the assumptions for the standard mode, within the limits given above.

| Property | Rests on |
|-|-|
| Supply integrity | CR, CR3, TD, FC, FOLD, the round errors, distinct hash keys for each shape and level, and the recursion heuristic |
| Spend authority | All of those, EUF, $\mathrm{H2}$ and the derivation of transparent keys as random oracles (keys come from one seed), firmware without faults, and the assumption on the transparent layer |
| Hiding which note is spent, and change (Theorem 5 with every `dtk` revealed) | PRF, the hiding of Com, Mass, TD′, EC, S0, WI, SYM, DF, and random oracles outside the circuits. Change at output 1 also needs DK2′, to hide the filler. Against an online attacker, also spend authority |
| Hiding a payment's contents | The previous row and the KEM. Against a detection server, the secrecy of `pk` takes the KEM's place (Theorem 5 with every `dtk` revealed, or Theorem KE of the proofs for the labeled KEM in the keyed-data mode) |
| Hiding who is paid | The row on which note is spent, and the KEM's assumptions for both key and sender |
| Finding funds (Theorem 3) | CR, CR3, DK1, DK3, spend authority, one archive, and every implementation computing the same KEM (Assumption (one function) of Appendix A.3) |
| Liveness | One archive and one aggregator. Under QT, also one holder per shard, and someone to prove updates unpaid |

The last row is where the design leans on other people. Without an archive of bodies, a wallet cannot recover. Without an aggregator a block holds two cells, so a policy with $t>4$ cannot spend. Under QT, the cells of a shard with no holder stall, although blocks go on. The lattice KEM has a narrow job by comparison. With AP\*, supply integrity, spend authority over notes and the secrecy of which note is spent need no lattice assumption.
