# A standard ML-DSA signature inside the recursive proof, for 24 bytes

A shielded payment must be signed without showing whose key signed it. With curves, [a rerandomized key](../../03-keys.md) does that job. Our [recursive design](../systems/recursive-design.md) hides the key and the signature altogether, by checking them inside hash-based proofs that anyone can merge. Its *hash signer* is [a SPHINCS+C variant of our own](recursive-hash-signer.md), which suits a proof system built for hashing. It is less kind to the *device* that holds the seed and approves payments. For each payment the device works for several seconds, and then sends a 29 kB *reply* to its *host*, the untrusted computer that drives it and proves.

Could the device use a standard lattice signature instead? It can. The host verifies an ML-DSA-87 signature (FIPS 204) in a separate proof, which it keeps private, and the recursion verifies that proof where it used to verify a hash-based signature. The *mergeable proof* that the host releases has 81 kB, and grows by just 24 bytes. The final proof that goes into a block, the 60 kB *block proof*, grows by the same.

The reply shrinks from 29 kB to 7.3 kB, and the device does about a fifth of the work. In exchange, the host's proving after approval rises from 0.29 s to 0.57 s. Counting both machines, at the device's mean work, we compute 1.1–1.3 s from approval to finished proof, against 5.0 s.

The awkward part is the public key, which a verifier must expand into a large matrix. We built two answers. *Form X*, whose figures are above, proves the expansion. *Form Y* merely hashes the matrix, without checking where it came from. That turns out to be safe, and brings proving down to 0.41 s.

In both forms a theft gives an ML-DSA forgery or breaks a hash or a PRF. The proof is for classical attackers, and for devices that suffer no faults and are not timed. With ideal hashes its level is at most about 128 bits, and not that of ML-DSA-87's category 5. It assumes extraction from recursive proofs, several properties of our circuits, and that the design's ledger theorems carry over to a new signature test.

Changing the signer leaves two limits of the design in place. Proving still has to follow approval, whereas Tachyon can [sign and prove in either order](../../goals.md#r6), and a shared account still needs a signature from each member who approves.

## 1. Construction

### What we start from

Our *base* is the 81 kB variant of the recursive design, as given in Appendix A of [its specification](../systems/recursive-design-specification.md). Names in brackets, such as [58], are checks in that appendix. A *word* has 32 bytes, and $`H_{\mathrm{tag}}`$ is the base's hash $H$, which is BLAKE3, under the tag shown.

An account has up to 16 *seats*, the positions in its list of keys, and any $t$ of them can spend. A *single* account has one seat and $t=1$, and the others are *shared*. Each seat is a leaf in a Merkle tree, and the account key $\mathsf{avk}$ commits to the root and to $t$.

A payment consists of actions, its spends and outputs, in *groups* of four. For each group the host proves two statements. Statement V covers the notes and their values. Statement S says that $t$ seats signed $\mathsf{msg}$, a hash of the transaction's identifier and of the range of groups approved. Three circuits, named `null`, `sgx` and `rl`, collect the signatures (Appendix G of the specification). The first checks two, the second adds one more, and `rl` checks the last and completes S. Each signature check [58] verifies a signature on $\mathsf{msg}$ under a leaf of the account's tree, and that check is the part we replace.

### Keys

A leaf of the base holds two words, of which the hash signer uses only the first. We keep the format and put a salted digest of the ML-DSA key in the second, the *leaf word* $\mathsf{lw}$. The first word, $\mathsf{key}$, is now hashed by the circuits and never tested. A seat with $\mathsf{lw}=0$ can never sign. The device derives everything from its seed:

```math
\begin{aligned} \mathsf{sm} &= \text{SHA-256}(\langle 308\rangle \Vert \langle\mathsf{network}\rangle \Vert \mathsf{seed}), \\ \xi &= \mathrm{KMAC256}(\mathsf{sm};\ 0, \mathsf{chainid}, \mathsf{kind}, \mathsf{alg}, \mathsf{label}), \\ \mathsf{ck} &= \mathrm{KMAC256}(\mathsf{sm};\ 1, \mathsf{chainid}, \mathsf{kind}, \mathsf{alg}, \mathsf{label}), \\ (\mathsf{pk}, \mathsf{sk}) &= \mathrm{KeyGen}_{\mathrm{internal}}(\xi), \\ \mathsf{kd} &= H_{\mathrm{kx}}(\mathsf{tr}) \text{ in form X}, \quad H_{\mathrm{ky}}(\mathsf{tr}, \mathrm{Exp}(\mathsf{pk})) \text{ in form Y}, \\ \mathsf{lw} &= H_{\mathrm{kz}}(\mathsf{salt}, \mathsf{kd}), \\ \mathsf{leaf} &= H_{\mathrm{keyleaf}}(\mathsf{key}, \mathsf{lw}). \end{aligned}
```

The first line is the base's way of deriving a *child* of the seed, by SHA-256 under a numbered tag (§15.1 of its specification). The secrets of the transparent keys, which tag 300 derives from the seed and a key label, count as children too. Each tag fixes the length of its input, so no input extends another. Here $\mathsf{chainid}$ is the digest of the base's fixed parameters (§16 of its specification), $\mathsf{kind}$ is 0 for a single account and 1 for a shared one, $\mathsf{alg}$ numbers the algorithm, and $\mathsf{label}$ names the account. Each of these inputs has a fixed width, and $\xi$ and $\mathsf{ck}$ have 32 bytes. A label keeps one public key for life. The secret $\mathsf{ck}$ will key the signer's randomness.

The *key digest* $\mathsf{kd}$ is where the two forms differ. Both hash $\mathsf{tr}$, the standard's own 64-byte hash of $\mathsf{pk}$. Form Y also hashes $\mathrm{Exp}(\mathsf{pk})$, the expanded key, in the encoding of Appendix E.1 of [the standard-parts design](../systems/standard-parts-design.md).

The salt keeps someone who knows $\mathsf{pk}$ from recognizing $\mathsf{lw}$. It is derived just as the base derives its own second word. Another child of the seed, $\mathsf{se}$, with tag 307, keys KMAC256 on $\mathsf{chainid}$, $\mathsf{kind}$, $\mathsf{alg}$ and $\mathsf{label}$, and one call of $H$ turns the 64-byte result into the salt.

### The signature circuit

We add one circuit, `ml`, which verifies one signature and no other proof. Its witness holds a salt, a key, a signature and a message word $y$. It runs the check $\mathrm{Vf}(\mathsf{kd}, y)$ of Appendix E.2 of the standard-parts design, with $\mathsf{kd}$ as above. That is ML-DSA verification in pure mode, where our context $\mathsf{ctx}$ is the string "pq-ml" followed by the byte 4. In form X the circuit also computes $\mathsf{tr}$ and the expanded key from $\mathsf{pk}$. ([Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/proving-mldsa.md) builds a circuit of the same kind for batches of signatures under registered public keys, and [the page on hidden signatures](hidden-stock-signatures.md#i-related-work) lists other provers.) Its output is the single word

```math
H_{1033}(\mathsf{lw}, y),
```

which says that the key behind $\mathsf{lw}$ has signed $y$.

Each signature check in `null`, `sgx` and `rl` now verifies a proof of `ml`, and compares its output with the hash of the seat's $\mathsf{lw}$ and the message. No other place in any circuit accepts such a proof. A check is *active* if it counts toward $t$, and otherwise takes a public filler proof with $\xi=\mathsf{salt}=y=0$.

### Where the 24 bytes come from

In [the base's proof system](../recursion/self-verifying-proof-format.md), a recursive step never reads the constraint matrices of the proofs that it verifies. It is left holding claims about them, and *folds* those claims into one by a sumcheck. The result is its *accumulator*: a point $p$, and the claimed value $v$ at $p$ of a multilinear polynomial. That polynomial extends the *master table*, which lists the circuits' matrices. The next step folds this claim along with its own. At the end the validator's algorithm, Check, evaluates the polynomial once, outside any circuit.

ML-DSA needs Keccak and arithmetic in a polynomial ring, so `ml` has a part with constraints of its own, the *signature region*. [A companion page](stock-signer-row-lemmas.md) describes those constraints and gives the lemmas that we use about them. The region's matrices make a second table. We fold the claims on both tables in the same sumcheck, so that they end at the same point, and the accumulator becomes $(p, v, v')$. The second value is one element of $`\mathbb{F}_{2^{192}}`$, or 24 bytes. Nothing else of the signature's proof is carried along.

### The device

As in the base, the device recomputes the payment from the host's request, and tests that the range is *whole*, meaning that it covers exactly the payment's groups [80]. It remakes its own leaf from the seed [72], and shows the payment to the user. This takes dedicated firmware. An off-the-shelf signer that accepts any message or digest $\mu$ from its host would be no safer than a hot wallet.

When the user approves, the device draws 32 random bytes and sets the signer's randomness to

```math
\mathsf{rnd} = \mathrm{KMAC256}(\mathsf{ck};\ \mathsf{msg}, \text{firmware digest}, \text{drawn bytes}).
```

The device then signs, verifies the signature, recomputes the accepted signing attempt and compares the two results. It replies with the salt, the public key and the signature, 7,251 bytes in all. Whatever else the device exports, such as a viewing key or its leaf for a shared account, carries $\mathsf{lw}$ and never the salt or $\mathsf{kd}$. Spends from the transparent pool keep their hash-based signature.

The device still holds only a seed, and keeps no state. Unlike the base's device, it needs a random generator, as in the hedged mode of FIPS 204.

### What is standard, and what the device cannot test

"Standard" describes the algorithms. The device runs those of FIPS 204, and in our tests its keys and signatures [equal OpenSSL's](../../code/shared/mldsa-signer/) byte for byte. What the circuit accepts under an honest key is a signature that the standard's verifier accepts. The converse has a rare exception, and in form X a second, because the circuit caps rejection sampling more tightly than the standard allows (Theorem (e) below).

The device tests a newly derived key by signing the word 0 and verifying the result. This test has a blind spot. Verification reads the matrix, the NTT and the hashes through the same code as signing, so an error in that code can cancel. It also says nothing of how the secret was drawn: a key whose $s_1$ and $s_2$ are zero signs and verifies like any other, and anyone can sign under it. So in both forms a bug or a repeated fault in key derivation can leave a seat unable to sign, or let others sign for it, and still pass the test. A known-answer test narrows the gap without closing it. Of 1,095 instructions in form X's firmware, each [skipped at every execution](../../code/signing/stock-mldsa-proof/device/faults_run.out), 125 gave a wrong leaf word that passed all checks, and 9 of these gave a key that does not depend on the seed.

The theorems below do not cover faults, which [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) show to be dangerous for lattice signers that repeat their randomness. [Kosuge and Xagawa](https://eprint.iacr.org/2025/904) prove hedged ML-DSA secure, with the hash as a random oracle, against one class of faults, at the inputs and outputs of its internal functions. They also survey key recovery from faults at other points. With the checks above, 74 of 10,351 [single skipped instructions](../../code/signing/stock-mldsa-proof/device/faults_run.out) made the device send a different valid signature. With two whole passes no single skip did, though a stuck bit still can. At every level of checks, 7 or 8 skips in the code that makes the salt and sends the reply sent out bytes of the seed or of the secrets derived from it.

### The host

The host must check the reply against $\mathsf{lw}$ and verify the signature. It then proves `ml`, followed by `rl`. Two further duties protect privacy. The proof of `ml` is not zero knowledge and shows the key and the signature, so it must stay with whoever proves S. The matrix must also be expanded with a fixed amount of work, because the public key is a secret here. [Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399) meet the same timing problem with ML-KEM's matrix. [Our prover](../../code/signing/stock-mldsa-proof/cycle/) leaves the check and the first duty to its caller. It hashes a fixed number of blocks for the matrix, but is not constant-time.

### A sketch of the choice at genesis

Accounts commit to $\mathsf{lw}$, so a chain must fix its form at genesis. We write ST for our set of circuits, and for a consensus branch that uses it. The base's table of branches would need a new kind of entry for ST, and a shared account's enrollment record would need a new field. The base's theorems on devices and wallets cover neither addition, nor the map from a key to $\mathsf{lw}$.

## 2. Where the matrix goes

An ML-DSA-87 public key has 2,592 bytes: a seed $\rho$ and a vector $t_1$. The verifier expands $\rho$ with SHAKE128 into a matrix $\mathbf{A}$ of 56 polynomials, which it multiplies by the signature's vector $z$. Together with the transform of $t_1$, the expanded key has 47 kB. Each key has its own matrix, which would identify the signer, so all of it must be in the witness. What stops a prover from supplying a more convenient one?

**Form X proves the expansion.** The circuit hashes $\mathsf{pk}$ to $\mathsf{tr}$, runs ExpandA with five blocks of SHAKE128 for each polynomial, and computes the NTT of $t_1$. That takes it from 11 Keccak-f permutations to 311, and gives the region 14 times as many constraints on bits. Every validator must evaluate the larger table. In return the key digest reads only the standard's $\mathsf{tr}$.

**Form Y lets the device vouch for it.** The device expands its own key and streams the result into $\mathsf{kd}$. The circuit hashes whatever matrix it is given, and never asks whether a seed produced it. For an honest seat it has no need to ask: any other matrix with the same digest is a hash collision. A malicious member can enroll nonsense, such as an all-zero expanded key, under which anyone can sign. But that only gives away the member's own seat, as publishing its secret key would. Lemma M, in Section 5 of [the companion page](stock-signer-row-lemmas.md), makes this precise.

We measure a witness in *blocks*, each with room for one hash call. In form Y, `ml` [fills 1,002 blocks](../../code/signing/stock-signer-row-lemmas/counts.out), of which 783 compute $\mathsf{kd}$. In form X it fills 1,315. It then takes about twice as long to prove (Section 5).

Form Y's price is that our encoding $\mathrm{Exp}$ becomes part of every account. It is fixed at genesis, and any wallet that recovers an account from its seed must reproduce it bit for bit.

## 3. Security

The argument against theft is short. From an accepted proof we extract a witness, follow it down to a proof of `ml`, and find there a signature that no device made.

The base's strongest results are about its own circuits, and do not cover ours. These are its Lean theorem from block bytes (`rec_chainP`, Theorem 5(c) in Appendix D of [the specification](../systems/recursive-design-specification.md)), its [extraction theorem](../recursion/proof-cycle-twins.md) and its [hiding theorem](../zero-knowledge/proof-cycle-node-hiding.md). So we state what we need of the proof system and the ledger as assumptions. The results hold for both forms and for classical attackers, and Theorem (f) also for quantum ones.

### Assumptions

**Extraction (Ex).** A circuit that computes its own challenge hash leaves the random-oracle model, so we [assume extraction](../../07-recursion.md), as is usual. An extractor recovers a satisfying witness for each proof along one adaptively chosen path down from an accepted proof. The attacker may ask for signatures, but the extractor asks for none. It is a feasible machine that has the attacker's view, replies included, and no other secret of a device. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction fails beside some signing oracles, so this is an assumption about these devices. We write $\mathrm{Ex}$ for the probability that the extractor fails on a path, or that a fold there meets a *bad challenge*, one that lets a false claim pass. On a path that ends in a proof of `ml`, it also fails if that witness breaks one of the constraints named in Assumption P below.

The paths that we use *follow a word*. A proof about payments or signatures outputs the hash of an anchor and the root of a tree of words ([the relations](../recursion/self-verifying-proof-relations.md), Section 1). We carry a nonzero word along with the openings that lead from it up to the current proof's root, which may be the word itself. The witness of that proof has openings of its own. Unless $\mathrm{Bad}$, defined below, occurs, they show either that this proof made the word, or that the word lies below the root of a child, again with the openings that lead to it. In the second case we descend into the first such child. The *path to V* of a group follows its digest $D$. The *path through the signing circuits* follows its digest $f$ down to the proof of `rl` that made it. From there it follows the count of signatures that this proof continued, if any, down to the proof of `sgx` or `null` that made it, and so on.

**The event Bad.** The base lets a simulator prove anything from a hash preimage of a constant. This *simulation trapdoor* is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates a secret, since the constant is public, but whoever found a preimage could forge proofs. Consider the hash calls of the extracted paths, the validators, the devices and the wallet that views the account. $\mathrm{Bad}$ is the event that they contain a collision, or a preimage of 0 or of that constant. In form X it also includes a second public key with an honest key's $\mathsf{tr}$.

As in the base's ledger theorems, a *chain* in this section is accepted block by block from the empty state, and no identifier from the transparent pool recurs on it. The next assumption says that those theorems do not care what the signature test is.

**Assumption SG (any signature test).** Let $\mathsf{sg}$ be any predicate on two words. In [58], replace the signature test of an active check by $\mathsf{sg}(w,\mathsf{msg})$, where $w$ is the word of the leaf that the check reads, and drop the test of an unused check. For any $\mathsf{sg}$, and any hash whose nullifier hash splits as in §13 of the specification, unless $\mathrm{Bad}$ occurs:

- (i) Theorem 1(a)–(f) in Appendix D of the specification holds on every chain whose proved statements have derivations with a witness at each step. What establishes $\mathsf{sg}$, here a proof of `ml`, is not a step. In particular, the shielded pool conserves value and no note is spent twice.
- (ii) Let a payment on a chain spend a note at an address of $\mathsf{avk}$, with a witness at each step on the paths to its group's V and through its signing circuits. Then, as in Theorem 3(a) there, the active checks on the second path are at $\max(1,t)$ or more distinct seats of $\mathsf{avk}$, each with $\mathsf{sg}(w,\mathsf{msg})$ true. Here $\mathsf{msg}$ is the message that S opens on that path. It is made from the payment's identifier and a range that includes the note's group.

Half of this is proved. For witnesses of the statements V and S, the base's Lean theorems take the signature test as a parameter (`Fam.Ok.ledger`, `Fam.authority_seats` and `true_quorum`, in [the ledger's rules](../../lean/shared/recursive-ledger/LedgerRules/)). What we assume is the other half: that the step from the circuits' relations to those witnesses, which Theorem 5(c) takes for the hash signer, holds with any test.

Two more assumptions are stated in Section 3 of [the companion page](stock-signer-row-lemmas.md). **Assumption P** says that the witness extracted for `ml` satisfies all its constraints. It is separate because the region checks its products by two layers of sumcheck whose intermediate values are never committed. **Assumption FR** says that the recursive circuits express the verifier, the fold and their relations (clause F′), and that Check evaluates the tables hashed into the *registry key*, a digest of all the circuits (clause Ev).

We also assume *correct circuits*: the circuit `ml` in the registry consists of the constraints described on that page. Its Lemma KF for form Y, or KX for form X, then turns a witness into a signature that FIPS 204 accepts. Finally, validators compute every public word of a statement from the transaction themselves.

### The fold with two values

The *two-value fold* is the sumcheck of Section 1, run on the master table, which includes `ml`, and on the region's table. Section 3 of the companion page shows that it is sound. As in Section 5 of [the proof format](../recursion/self-verifying-proof-format.md), a *masked* step, one that hides its witness, shifts each sumcheck challenge by a secret *pad*. The pad hides the point, and since it is fixed beforehand, it only permutes the field. A proof's *header* is the hash that binds its output and its accumulator, and its *children* are the proofs that it verifies.

Four of the base's circuits cache a note's history, and verify only each other. They keep the one-value fold of Theorem 2 of the proof format. Call the base's other twelve circuits, which include that of the block proof, the *main* circuits.

**Assumption F (the main circuits run the two-value fold).**

- (Fa) In each main circuit that has children, an extracted witness runs the two-value fold on all claims of all children, and ends in the step's accumulator. A child's claims are each value of its accumulator, its two claims on the master table and, for `ml`, its two claims on the region's table. An accumulator's value has the weights $\mathrm{eq}(p,\cdot)$ on its own index ranges, extended by zero, as in the proof of Theorem 2 of the proof format.
- (Fb) Headers hash the point and both values. Weights, values and pads are fixed by what is hashed before the batching challenge. Bad challenges are left to $\mathrm{Ex}$, since Section 6 of the proof format bounds no fold inside a circuit.
- (Fc) Check evaluates both tables exactly, for every proof of a main circuit. This excludes the base's optional shorter block proofs, which do not read the region's table and so cannot be used with this signer.

Add conditions (B1) and (B2) from Section 7 of the proof format, which say that a step hashes its header and verifies its children. Then Lemma 3 there, with our fold in place of its Theorem 2, gives *descent*. Unless headers collide or a fold challenge is bad, a true accumulator makes each child's claims and accumulator true. So a false claim anywhere on a path leaves a false accumulator at the top, which Check refuses. The companion page derives descent from FR.

The fold has a pitfall. It ends in a single equation that involves both $v$ and $v'$. A prover with a false claim on the *master* table can send the true $v$ and push the whole error into $v'$. So every main circuit must fold both values and Check must test both, however little a proof has to do with signatures. [A test](../../code/signing/stock-mldsa-proof/cycle/faults.out) runs this prover, which wins if Check leaves out the region's table.

### Spend authority

The attacker $\mathcal{A}$ runs all hosts. It holds every public key, every reply and each seed's children other than $\mathsf{sm}$. It can clone devices, fix their random draws and take their seeds. There are $N$ keys, one for each seed, kind and label, and each signs on at most $q$ distinct triples of message, firmware digest and draw, tests included.

Seeds are uniform 256-bit strings, read only to derive their children, and $\mathsf{sm}$ and $\mathsf{ck}$ are read only as in Section 1. Devices follow that section and suffer no faults. Their running time is unseen, although a real host could use it to count signing attempts. Shared accounts are founded as the base prescribes, with its test for distinct keys [66] applied to the words $\mathsf{lw}$. When a device signs, the game *logs* the pair $(\mathsf{avk},\mathsf{msg})$ for its seat.

A seat is *honest* if its device made the leaf from its own seed and enrolled as Lemma M requires, and $\mathcal{A}$ has not yet taken that seed. Other seats are *malicious*. We count seats and not keys: one key can fill two seats, since a malicious member can enroll an honest member's key under a salt of its own, which [66] does not catch. The game excludes seats whose key is on a host, keys shared by a threshold signature scheme, and the one-time key $\mathsf{avk}'$ under which the base lets a host sign a payment that spends no notes.

**Theorem (a) (spend authority).** Assume Ex, SG, F, FR, P and correct circuits. Call it a *theft* if a nullifier of a note that the account's viewing key credits is mined on a chain under ST, while fewer than $t$ seats are malicious or have logged $(\mathsf{avk},\mathsf{msg})$. Here $\mathsf{msg}$ is the message for that transaction's identifier and its whole range. Then

```math
\Pr[\text{theft}] \le 2\,\mathrm{Ex} + \Pr[\mathrm{Bad}] + N\,\big(\mathrm{EUF}(q) + \mathrm{prg} + 2\,\mathrm{prf}\big).
```

$\mathrm{EUF}(q)$ is the EUF-CMA advantage against hedged ML-DSA-87, with $q$ queries. It and the next two terms refer to programs that run the game, the extractor and the tests for $\mathrm{Bad}$ once. The term $\mathrm{prg}$ is the advantage in telling a seed's children from jointly uniform values, and $\mathrm{prf}$ is the advantage against KMAC256.

*Proof.* Run $\mathcal{A}$ with the honest devices and their logs, and stop it at the block that mines the first theft. Extract along two paths for the stolen note's group, one to V and one through the signing circuits. Suppose that both extractions succeed and $\mathrm{Bad}$ does not occur.

First, S is about the right account. V opens the nullifier to the note's authorization key $\mathsf{ak}$, a blinded hash of $\mathsf{avk}$. It also opens the group's public digest $A_j$ to $\mathsf{rk}$, a commitment to the group's authorization keys. S opens the same $A_j$ on a single account key, which must therefore be this $\mathsf{avk}$.

The range is part of the witness of S. By [sLo] and [sHi] it includes the note's group, but no circuit tests that it is whole. So write $\mathsf{msg}'$ for the message made from the transaction's identifier and that range.

Next we let the second path find a signature. It meets proofs of `rl`, `sgx` and `null`. By FR, the witness of each shows its active seats, and ties each of them to a proof of `ml` with output $`H_{1033}(\mathsf{lw},\mathsf{msg}')`$. At the first active seat that is honest and has not logged $(\mathsf{avk},\mathsf{msg}')$, the path turns into that proof.

There is such a seat. Otherwise the walk yields the witnesses of all the signing circuits. We apply SG to the hash that swaps the two words of a leaf, which has the same nullifier hash, collisions and zeros, so that the checks read $\mathsf{lw}$. Let $\mathsf{sg}(\mathsf{lw},y)$ mean that these witnesses hold a proof of `ml` with output $`H_{1033}(\mathsf{lw},y)`$. Then SG(ii) says that the active checks on the path are at $t$ or more distinct seats, and each of these is malicious or has logged $(\mathsf{avk},\mathsf{msg}')$. If all are malicious, there is no theft. If one is honest, its device signed $\mathsf{msg}'$, and devices sign only whole ranges [80]. The identifier fixes the number of groups, so $\mathsf{msg}'=\mathsf{msg}$, and again there is no theft.

So we extract one witness of `ml`. As in Lemma S of the companion page, it opens that output to the seat's $\mathsf{lw}$ and to $\mathsf{msg}'$. Lemma M's argument for an honest seat, in either form, then gives a string that the standard's verifier accepts on $\mathsf{msg}'$ under that seat's key.

This string is a forgery. A key signs the word 0 in tests, either inside the device or with $\mathsf{rnd}$ derived from $\mathsf{ck}$, but $\mathsf{msg}'\ne 0$. Otherwise it signs only messages whose groups its device has opened [dCell]. A device that signed $\mathsf{msg}'$ would have opened $A_j$ on $\mathsf{avk}$, and logged the pair.

Last, guess which of the $N$ keys is forged. Its seat is honest when the run stops, so if $\mathcal{A}$ asks for that key's seed, the guess was wrong and the reductions halt. Make $\mathsf{sm}$ uniform ($\mathrm{prg}$), then $\xi$ and $\mathsf{ck}$ ($\mathrm{prf}$), and then $\mathsf{rnd}$ ($\mathrm{prf}$). Each new triple of message, firmware digest and draw is now one query to a hedged signing oracle, and repeats are answered from a cache. The reduction computes $\mathsf{kd}$ and $\mathsf{lw}$ from the public key and the salt. ∎

So cloned devices and stuck generators cost no funds, as long as there are no faults. But a stuck generator repeats the signer's randomness on a repeated message, which is the case that fault attacks exploit (Section 1).

The bound has no numerical value, since we give none to $\mathrm{Ex}$ or to the extractor's time, which enters the other terms. For scale, take ideal hashes and let $T$ count all hash calls. Then $\Pr[\mathrm{Bad}]$ is about $T^2/2^{257}$, for collisions of 256-bit digests, and the proofs are sized for 132 bits a round. So the level is at most about 128 bits, the aim of [profile P1](../../conventions.md#profiles-p1-and-p2), and not that of ML-DSA-87's category 5. The terms $\mathrm{prg}$ and $\mathrm{prf}$ are about $T/2^{256}$ each, and $\mathrm{EUF}(q)$ includes such a term for $\xi$. For that term the factor $N$ is real, since one guess of $\xi$ can be tested against all the public keys at once.

**Remark (b) (real SHAKE).** The circuit runs Keccak-f as code, and the proof of (a) programs no oracle. We therefore assume that ML-DSA-87 is unforgeable with the real SHAKE, for up to $2^{64}$ signatures per key. Proofs in the random-oracle model, such as that of [Barbosa et al.](https://eprint.iacr.org/2023/246) and that of [note 000007](../../../000007-verified-ml-dsa/README.md), support this assumption but do not compose with Ex. Both end at Module-LWE and a form of SelfTargetMSIS, a problem that itself involves the hash. [Devevey et al.](https://eprint.iacr.org/2023/245) independently found and repaired the gap in earlier proofs that Barbosa et al. close. For one ML-DSA-87 key out of $2^{10}$, with $2^{64}$ hash queries and $2^{64}$ further calls, the other terms of note 000007's classical bound are at most $2^{-171}$, and SelfTargetMSIS must hold for about $2^{83}$ queries.

In the game of note 000007 the attacker also chooses $\mathsf{rnd}$ and sees each signing attempt. If a device's running time is a function of its request and of the values shown in that game, the proof of (a) goes through with the time visible. The advantage in that game replaces $\mathrm{EUF}(q)$, and Ex is assumed for attackers who see the time. The other reductions run the signer themselves, and can compute it. We do not show that our firmware meets the condition.

### Supply integrity

Creating value should stay hard even for someone who can forge signatures. Assumption SG already says so, given witnesses. What remains is to reach those witnesses through the new fold, without ever looking inside `ml`.

One path is not enough here, since supply concerns every payment. We take extraction in the form of Section 7 of the proof format, cut off at `ml`. For each accepted proof, the extractor outputs a finite acyclic graph of proofs, with one satisfying witness for each proof other than those of `ml`, whose slots hold that proof's children, and with no bad challenge in its fold. As in that section, there is also a log of hash calls on which the [history and service proofs](../short-proofs/recursive-inner-proofs.md) can be extracted. For this theorem, $\mathrm{Bad}$ takes the hash calls of these graphs in place of those of the paths. As in the cache lemma of [the relations](../recursion/self-verifying-proof-relations.md), these include the calls of the witnesses of the history and service proofs, and the eight that define the empty tree of a cache.

**Theorem (c) (supply integrity).** Assume SG, F and FR, and extraction in this form. Unless extraction fails or $\mathrm{Bad}$ occurs, Theorem 1(a)–(f) of the specification holds on chains under ST. In particular, no value is created in the shielded pool.

*Proof.* Go down each graph from its root, which Check accepted with both values. By descent, every proof in it is accepted with true claims, and with a true accumulator if it has one. So the graph is a derivation with a witness at each step other than `ml`. Children are typed: only the signature checks of `null`, `sgx` and `rl` accept `ml`, and they read its output as a hash under its own tag, so it cannot stand in for a proof of V. Now apply SG(i) with $\mathsf{sg}$ always true, which asks nothing of `ml`. ∎

Supply thus does not depend on what the region's constraints say. But everyone's supply now depends on three new mechanisms: the typing of children, the two-value fold, and Check's evaluation of the region's table. [A split fold](../systems/recursive-lattice-authority.md) removes the dependence on the last, and on the folding of the region's claims.

### Hiding

The proof of `ml` has no masking of its own. Its contents are protected only by the masked step that verifies it, so that step's extra 24 bytes must leak nothing.

We rely on Theorems 9 and 11 of [the base's analysis of hiding](../zero-knowledge/proof-cycle-node-hiding.md). Their hypotheses (Z), (S), (C) and (D) concern the circuits, the provers and the seeded randomness of the provers. Two readings change. In (S), read the fold as the two-value fold. The only assertion in it that can fail is its last equation (F2′ of the companion page), taken with both weight tables computed correctly. For a child of id `ml`, *passing Check* means that its verifier accepts it with all four claims true. For a child from a main circuit, Check tests both values, in line with (Fc), and for one from the four circuits that cache a note's history it tests the one value.

**Theorem (d) (hiding).** Suppose that (Z), (S), (C) and (D), so read, hold for our circuits and provers. Then the bytes of a masked step, such as the released mergeable proof, are computationally witness indistinguishable in the sense of those theorems, whatever distribution the signers draw their signatures from. The masked steps keep the base's shape, so the bounds carry over: $`\varepsilon<2^{-118.2}\sqrt{Q}`$ over $Q$ attempts with true randomness, and $\varepsilon+2(\mathsf{prf}+\mathsf{col})$, in the terms of Theorem 11, with seeded randomness and the same pattern of repeated requests on both sides.

*Proof.* Those theorems allow children that were made in any way, provided that they pass Check. Here `ml` is such a child, and none of its words is public. With true claims, the honest sumcheck ends at the left side of F2′ for the true $v$ and $v'$, whatever the point, which gives Lemma 8(a) there. All 54 challenges are padded and the pads are committed as before, so Lemma 8(b) is unchanged. The one new public value is $v'$. In the ideal distribution of Theorem 9(a), compute it from the uniform point, as is done for $v$. The rest of both proofs reads nothing of the fold. ∎

For our circuits and provers these hypotheses are assumed, and not proved. The theorem is about bytes, and a malicious device can still signal by aborting or delaying. It also compares only witnesses for the same statement. To conclude that nothing of the key shows, one passes through a proof made with the simulation trapdoor, and that step is heuristic.

### Completeness

A circuit has a fixed size, so it must cap the two places where verification samples by rejection. Our caps are tighter than Appendix C of FIPS 204 allows.

**Theorem (e) (completeness).** With correct circuits, every signature that the standard's verifier accepts, on a 32-byte message under our context string, has a witness, with two exceptions. Their probabilities are for honest keys and signatures, and treat SHAKE's output as uniform.

- In both forms, SampleInBall may need more than 136 bytes. This has probability $2^{-87.7}$ per signature.
- In form X, some polynomial of the matrix may need more than 840 bytes. This has probability $2^{-126.6}$ per key.

*Proof.* This is Lemma KC of the companion page, and Lemma KXC for form X. The rest of `ml` only hashes, so computing its calls completes the witness. [A script](../../code/signing/stock-mldsa-proof/figures.py) computes the probabilities. ∎

In the first case the user approves again, or the host lays out the payment afresh. In the second, the seat cannot sign under ST.

### The leaf word does not name a key

Self-tests can miss a bug in key derivation. A better test would have a second program check the device's public keys, their digests and their signatures on the word 0. Call these the *test values*. That program sees every key, and members and viewers of an account see its leaf words. If $\mathsf{lw}$ were a function of $\mathsf{pk}$ alone, anyone with both lists could match keys to seats. The salt prevents this, until a reply reveals it.

In the game for this claim, devices and seeds are as for (a), and $\mathsf{avk}'$ is again excluded. The secret $\mathsf{se}$, the 64-byte value that KMAC256 gives under it, and the salt are read only by the derivations of Section 1 and by the reply. The attacker $\mathcal{A}$ runs all hosts, fixes random draws and clones devices. It gets the test values of any key that it asks for, and holds each seed's children other than $\mathsf{sm}$ and $\mathsf{se}$.

Before it sees any value derived from a key of a seed that it has not taken, $\mathcal{A}$ declares the key *open* or *closed*. No approval under a closed key sends its reply, and a seed with a closed key cannot be taken. All other requests are served. In the ideal game, each closed key's $\mathsf{lw}$ is a uniform word, drawn once, which devices and their clones use wherever they would compute $\mathsf{lw}$.

**Theorem (f) (leaf words hide keys).** With $u$ seeds and at most $m$ closed keys per seed, $\mathcal{A}$ tells the real game from the ideal one with advantage at most

```math
2u\,(\mathrm{prg} + \mathrm{prf} + m\,\mathrm{prf}_H).
```

Here $\mathrm{prf}$ is for KMAC256 under $\mathsf{se}$, and $`\mathrm{prf}_H`$ is for $H$ under one secret word, which the base already assumes to be a PRF.

*Proof.* Change one seed at a time. If $\mathcal{A}$ takes that seed, then the seed has no closed key, and the two neighboring games agree on such runs. So it is enough to compare the probabilities that $\mathcal{A}$ outputs 1 without taking it. The reductions output 0 and halt if it does.

Make the seed's children uniform ($\mathrm{prg}$), and then make KMAC256 under $\mathsf{se}$ a random function ($\mathrm{prf}$). Each key now has two uniform words of its own. Take the closed keys in the order in which they are declared. Only one call reads a key's two words, so its salt becomes uniform ($`\mathrm{prf}_H`$, under the first word). With no reply, only $`H_{\mathrm{kz}}(\mathsf{salt},\mathsf{kd})`$ reads the salt, at one point, so $\mathsf{lw}$ becomes uniform ($`\mathrm{prf}_H`$). The reductions hold $\mathsf{sm}$ and the other children, so they can run key generation, signing and the devices' checks. Finally, undo the first two steps. ∎

The proof uses neither extraction nor the hiding of proofs. Its reductions run $\mathcal{A}$ once and call their oracles classically. So it also holds for a quantum attacker whose requests are classical, with the three terms taken against quantum programs. With ideal hashes each term is about $T/2^{256}$ for $T$ classical queries, and of order $T^2/2^{256}$ for quantum ones.

The protection ends with a key's first reply, which shows the salt and the public key together. The game excludes a salt that the host stores (Section 5), and a seed that other firmware or another signature format reads on the same $\mathsf{chainid}$. The base's firmware, for one, exports the very word that we use as the salt.

## 4. Shared accounts

There are two ways to get [threshold custody](../../goals.md#r12) of an account.

**A signature from each member.** The construction above already serves $t$ of $n\le 16$ members, and Theorem (a) tolerates $t-1$ malicious seats. Each device receives one request and sends one reply of 7.3 kB. There is no signing session, so members approve in any order and need never be online together. The host pays for one proof of `ml` per signature. It also takes the base's extra recursive steps: 2 for $t=2$, and $t-1$ for larger $t$. The host that gathers the replies sees the keys and signatures of $t$ seats, and so do its stored files and whoever proves S.

Such accounts inherit a weak point of the base. Founding one rests on duties of its members that nothing enforces. If one is skipped, a malicious member can, for example, replace the only copy of the member list, or pass off an account of its own as the shared one (Appendix I of [the specification](../systems/recursive-design-specification.md)).

**One threshold signature.** [Celi et al.](https://eprint.iacr.org/2026/013) give Mithril, a threshold scheme whose output is an ordinary ML-DSA signature, and [note 000001](../../../000001-threshold-ml-dsa/README.md) surveys such schemes. Under our context string, such a signature would fill a single seat, with $t=1$. Inside a proof, though, the usual reasons to want one signature fall away. The released proof has the same size either way, and both ways hide the threshold. One signature saves only steps on the host, and costs more rounds among the devices. It would also need a security game of its own in place of Theorem (a), with unforgeability for the real SHAKE as in (b), and a format for such accounts, which the base lacks.

## 5. Costs

### On the host

These figures are for a payment of one group, with [both forms in the recursion](../../code/signing/stock-mldsa-proof/cycle/). Times are [the fastest runs](../../code/signing/stock-mldsa-proof/cycle/times.out) on one core of a Xeon 8488C, and ratios are to the base with its hash signer, timed in the same way. [The page on timings](../systems/build-timings.md) gives medians for the base's steps, which are 10 to 20% longer.

| | Hash signer | Form Y | Form X |
|-|-|-|-|
| Mergeable proof, bytes | 80,864 | 80,888 | 80,888 |
| Block proof, bytes | 59,840 | 59,864 | 59,864 |
| Proving `ml` | | 0.10 s | 0.21 s |
| Proving after approval | 0.29 s | 0.41 s (×1.4) | 0.57 s (×2.0) |
| All proving for the payment | 0.57 s | ×1.2 | ×1.5 |
| Checking a proof | 8 ms | ×1.2 | ×1.75 |
| Merging two proofs | 0.63 s | ×1.0 | ×1.2 |
| Merging 75 to 128 proofs into a block proof | 3.6–4.1 s | ×1.15 | ×1.4–1.5 |

For validators and mergers (the last three rows), form Y adds about 20% at most, and form X 75%. The new fold and the verifier of `ml` [just fit](../../code/signing/stock-mldsa-proof/cycle/chain.out) the base's tables: `mv` fills all of its 3,903 blocks, and in form X `rl` leaves three.

### On the device

These are millions of cycles on an emulated Cortex-M4, for [our firmware](../../code/signing/stock-mldsa-proof/device/) inside the same wallet shell as [the hash signer's](../../code/signing/recursive-hash-signer/device_wallet.out), in 16 kB of RAM. The figures are [means, with the 99th percentile in parentheses](../../code/signing/stock-mldsa-proof/device/run.out). The firmware has three levels of checks. The first is that of Section 1. The hash signer instead makes two whole passes from the seed and runs a known-answer test, so the second row is the fair comparison. The third level adds verification to those.

| | Hash signer | Form Y | Form X |
|-|-|-|-|
| One approval, with the checks of Section 1 | | 45 (96) | 40 (90) |
| With the hash signer's checks | 317 | 71 (172) | 66 (166) |
| With all checks | | 76 (176) | 70 (171) |
| Of the second row, the part before the screen is drawn | 16 | 27 | 22 |
| Serving a host that has just started | 199 | 487 | 353 |

ML-DSA loses in the last two rows. A host asks the device for its viewing keys each time it starts, and that takes 1.8 times [the hash signer's work](../../code/systems/recursive-design-specification/firmware.out) in form X and 2.4 times in form Y. Its time also has a long tail, since the number of signing attempts varies. The firmware's replies [satisfy the circuit](../../code/signing/stock-mldsa-proof/device/circuit_run.out) in both forms.

Only the work after the screen follows approval. At an assumed 64 MHz and the device's mean work, the hash signer's remaining cycles and its 0.29 s of proving come to 5.0 s. Form X's come to 1.1–1.3 s, according to its checks ([script](../../code/signing/stock-mldsa-proof/figures.py)). At the 99th percentile, form X comes to 1.9–2.9 s, against 5.6 s for the slowest of the hash signer's 128 runs. All these figures omit the time to carry the reply to the host, the host's check of it, and the 12% margin that Appendix F of the specification adds to device times. The gain is small beside the 45–105 s for which the base's wallet delays a payment to mask its timing.

### Other parameter sets

The circuit is for ML-DSA-87, while the firmware runs all three sets. For the smaller ones [we compute](../../code/signing/stock-mldsa-proof/figures.py) the circuit's permutations with the same caps on sampling.

| | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|-|-|-|-|
| Reply (salt, key and signature), bytes | 3,764 | 5,293 | 7,251 |
| Reply if the host stores salt and key | 2,420 | 3,309 | 4,627 |
| Device in form X, with the hash signer's checks, millions of cycles | 28 | 47 | 66 |
| Keccak-f permutations in form Y | 9 | 9 | 11 |
| Keccak-f permutations in form X | 99 | 174 | 311 |

Our lemmas on ranges, the sampler and hints already cover ML-DSA-65 (Part A of [the lemmas on sampling](../recursion/sampling-folding-encoding-lemmas.md), and Lemmas 3 to 5 of [hidden standard signatures](hidden-stock-signatures.md)). ML-DSA-44 needs other constraints for its hints.

### What the figures depend on

The last level of Reed–Solomon testing in `ml` is sized by the polynomial-multiplier test, Theorem 1 of [testing with polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md). The times are for a processor with AVX-512 and GFNI.

The key digest is an unkeyed BLAKE3 hash. In form Y it reads 47,168 bytes after a constant prefix, so its 783 calls are 737 for the data and 46 for BLAKE3's tree. The proofs are timed in [BLAKE3's keyed modes](../systems/hash-modes.md), and as in the base we assume that such calls act as a random oracle.
