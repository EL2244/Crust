# The standard-parts design: a shielded pool on ML-DSA-87 and ML-KEM-1024

How much of a post-quantum shielded pool can be made from standards? In the [sealed-cell design](sealed-cell-design.md), which proves a payment's value and its authorization separately, the signature is a hash-based proof of our own, and unlinkable addresses take a KEM of our own. Here we rebuild that design on ML-DSA-87 (FIPS 204) and ML-KEM-1024 (FIPS 203), and see what it costs.

The obstacle is that a standard signature verifies under a long-lived public key, and showing that key would link all of an account's spends. So neither key nor signature goes on chain. The *device*, which holds the seed, makes an ordinary signature and proves nothing. The *host*, the untrusted computer that drives it, then proves in zero knowledge that it holds valid signatures under the account's keys. That proof always checks three signatures, whether the account needs one, two or three.

What we gain is a short argument for *spend authority*, the guarantee that only approved spends pass. Given a witness for each accepted proof, correct circuits and fault-free devices, it reduces to the unforgeability of ML-DSA, to collision resistance and to PRF assumptions on our key derivation. The proof system is still ours, and obtaining witnesses from its proofs takes the random-oracle heuristic.

What we pay is about 0.5 s of proving after the user approves, against 0.2 s for one signer in the sealed-cell design, and 143 kB of proofs per payment, against 114 kB. Over half of the gap in size is our choice to do without a coding theorem, and with it the proofs take 127 kB. Quorums stop at three, and two addresses of one account can be linked one time in four.

## The starting point

We call the sealed-cell design the *base design*, and cite its sections as in "base A.6". A transaction there is made of identical *cells* of two *actions*, and each action spends one note, or a dummy, and creates one. A note is controlled by a *policy*, which commits to the keys of $n$ members and a threshold $t$. Each cell publishes $\mathrm{rk}$, a fresh commitment to the policies of its two inputs, which does the job of Zcash's rerandomized key.

Two proofs open that commitment. The *value proof* P, one per cell, shows that the spent notes exist and have those policies, that their nullifiers are right, and that value is conserved. The *authority proof*, one per transaction, shows that $t$ members of each policy signed. The first reads no signature and the second reads no note. So P can be made while the user is still reading the screen, and we can change the signature scheme without changing what P proves.

## Hiding a standard signature

### Three checks, always

The base design hides the size of a quorum by recursion: its authority proof checks one signature and one hidden child proof, which holds any others. Our authority proof, called A, is *flat*, meaning that it verifies no other proof. It runs a fixed number $r=3$ of signature checks, and a wallet with fewer signatures repeats one.

A repeated signature must not count twice. So the prover divides the checks into *runs*, each under one policy. Within a run the signers' *seats*, their positions in the policy's list of keys, must strictly rise, and the circuit counts the checks as it goes. Here is a 2-of-3 account whose members 0 and 2 have signed.

| Check | Seat | Starts a run | Count |
|-|-|-|-|
| First | 0 | yes | 1 |
| Second | 2 | no | 2 |
| Third | 2 again | yes | 1 |

Each input then points, in secret, at a check that has its policy and whose count equals the threshold. Here that is the second. The repeat had to start a run of its own, and adds nothing. A single signer makes three runs from one signature, and a payment from three single-signer accounts makes one from each, so the same circuit serves them all (A.3).

Everyone pays for all three checks, which take about twice as long to prove as one (E.8). The cap could rise to four for new versions of the keys. It can never fall below a threshold that was once allowed, or notes would be stranded.

### ML-DSA in a binary field

Our proof system (Appendix G) works over binary fields. These suit SHAKE and BLAKE3, which need multiplications only for their ANDs and carries. They do not suit arithmetic modulo ML-DSA's prime. So A has a special *region* of constraints, checked in two *lanes*. The *bit lane* takes the bitwise work: SHAKE, the range checks and the sampling of the challenge. The *product lane* takes the ring equation, by moving it into the exponent. If $\gamma$ generates the field's multiplicative group, then $a+b=c$ for small integers exactly when $\gamma^a\gamma^b=\gamma^c$, and products are something that the field does well. The pages on [hidden standard signatures](../signing/hidden-stock-signatures.md) and on [the product lane](../signing/product-lane-signature-proof.md) develop these checks.

One step of verification stays out of the circuit altogether. An ML-DSA public key holds a seed, which the verifier expands into a matrix by rejection sampling. We let the device expand it, and put a hash of the whole expanded key, 47 kB, into the policy. The circuit opens this *key digest* and uses whatever matrix it finds. An honest device hashed its true matrix, so a witness for its seat yields a signature that FIPS 204 accepts (E.4). A member who hashes something else weakens only their own seat. Even so, hashing the three keys fills three quarters of the circuit.

A hash-based standard at the same NIST category is far larger in a circuit. We compute that one check of SLH-DSA-SHAKE-256s or -256f takes the space of about 14,800 BLAKE3 compressions or more, against about 1,000 for ML-DSA-87. Three exceed the largest circuit that A's family of parameters can prove in zero knowledge. For SLH-DSA-SHA2-256s we estimate 10,800, and three would about fill it (E.11).

### What else we can drop

Since no wallet proof verifies another, its zero knowledge can be shown by programming one call to a random oracle (Theorem Z of C.2). So we drop the base design's *simulation trapdoor*, a branch that accepts any statement given a hash preimage of a public constant. (This is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates a secret, but whoever found such a preimage could forge proofs.)

We also do without the *seeded pin*, which shortens the base design's proofs by [a coding theorem of ours](../short-proofs/seeded-polynomial-pin.md). A *pin* is an early answer that singles out one codeword from a list of candidates. Leaving it out makes the upload 13% larger.

## Delivering with whole ML-KEM calls

Every cell carries one ciphertext, and payees find their notes by trying to decrypt them all. Before it signs, the device must check that the payee will be able to find the note, so it recomputes the ciphertext from a seed. Our wrapper, KS, derives both ML-KEM's randomness and the note's secret from that seed. It then uses the shared key to mask the secret and to make a 16-byte tag, as in an ordinary KEM-DEM, so ML-KEM's algorithms run whole (Appendix D). For 120 more bytes, it recodes the ciphertext to look like a uniform string, so that a cell with no payee can carry random bytes (A.6).

What we do not get from the standard is many unlinkable addresses for one trial decryption. An address contains a public key, so addresses that share a key are linked, and every further key costs another decapsulation for every cell on the chain. We give each account $g=4$ keys, its *scopes*. Two addresses then share a scope with probability 1/4, and among five addresses some pair always does. More keys link fewer addresses and scan more slowly, and no number of them makes addresses unlinkable.

Both standards are called through their internal functions, on randomness that we derive. We do not know whether a FIPS validation would accept that.

## Three ways into a block

Validators need evidence that every transaction has its proofs. We specify three *validity forms* and leave the choice open, since each gives up something.

**Form 0: bare proofs.** The block carries P and A as they are. This needs the fewest assumptions, but a block allows bare proofs only 80 units of *weight*, the measure by which fees are charged. A cell weighs 2, and we give A the weight 4, by its size. So a block holds 13 payments, or 0.17 per second (B.6).

**Form 1: a one-layer seal.** A block prover, the *sealer*, makes one non-recursive proof, the *seal*, that all the wallet proofs on a list verify (Appendix F). Its challenges come from SHA-256, which no circuit computes. A seal takes 137–226 kB for 1 to 1,536 payments, using pins that rest on coding lemmas of ours. It cannot be merged or trimmed, so if a rival block takes one of its payments, it must be made again. At 100 payments per second it takes about 210 core-seconds to redo a block's seals, and blocks found meanwhile carry only bare proofs (Appendix I). Whether such a chain stays live is open.

**Form T: the tower.** The base design's fixed stack of recursive proofs, carried over to our wallet proofs, merges payments in stages and ends in a seal of 71 kB. Its soundness has to pass through 19 layers of proof.

In every form, full nodes keep every transaction's body by default, since a wallet restored from its seed has to scan them. That is 8 TB per year at 100 payments per second, and nobody is paid or forced to keep it.

## Costs

The tables are for a payment of one cell: two inputs, a payee and change. Times are medians on one core, from benchmarks of the parts. The ledger prototype's are within a tenth of them (Appendix I). The sealed-cell design runs with its seeded pin and with our [diversified KEM](../delivery/lwe-diversified-addresses.md), whose addresses are unlinkable.

| One payment | Standard-parts | Sealed-cell |
|-|-|-|
| Proving P | 0.04 s | 0.04 s |
| Proving after approval, one signer | 0.47 s | 0.17 s |
| The same, 2-of-3 | 0.47 s | 0.35 s |
| Proofs uploaded | 143 kB | 114 kB |
| Body on chain | 2,543 bytes | 2,279 bytes |
| The device's reply | 7.2 kB | 16 kB |
| The device's cycles, emulated | 44–106 million | 70 million |
| A relay's check of the proofs | 3.8 ms | 2.5 ms |
| Scanning the cell, for one account | 0.05–0.14 ms | 0.07 ms |

The device's range covers three layouts of memory, for one account and at the mean number of signing attempts. At the 99th percentile it is 76–204 million. It leaves out the digest of the firmware, the known-answer tests, the padding to deadlines and masking (Appendix I). Neither column counts the KEM's self-test. For the diversified KEM, B.10 of [the cell design](cell-design.md) estimates its prototype's form of that test at over 5 billion cycles. We [compute](../../code/systems/standard-parts-design/device_cycles.py) that, at the mean, 26–75 million of the cycles come after approval, or 0.5–1.3 s at 64 MHz with [a margin of 12%](../../conventions.md#timings). Proving A can start only when they are done.

A block of 512 payments is about 7 per second. At that size the two seals take equally long to make, but the tower can do most of its work while payments are still arriving. The tower's seal is larger than the base design's only because it has no seeded pin (F.7).

| A block of 512 payments | One-layer seal | Tower | Sealed-cell |
|-|-|-|-|
| Aggregation, per payment | 34 ms | 34 ms | 24 ms |
| Of which after the list closes | 28 ms | 5.6 ms | 4.6 ms |
| Seal | 206 kB | 71 kB | 60 kB |
| Validating the block | 21 ms | 24 ms | 20 ms |

[The prototype](../../code/shared/sealed-cells/) makes real proofs and mines payments under all three forms. Its device is a software model, it has no fork choice, and the *transparent pool* of public coins is a stub (A.11, Appendix J).

## What it rests on

Appendix B first takes a witness for each accepted proof as handed over. On a chain validated from genesis, creating value then takes a hash collision or a preimage of zero, which gives *supply integrity*. For spend authority, barring also a forged signature, a spend from an honestly enrolled account was approved by $t$ members, less any whose keys have leaked (Theorem A of B.1). Each device must compute the standard's functions without faults, from a 256-bit seed made on it. The device may be cloned or rolled back, and its random source may stick when it signs, but its timing is outside the model.

| Assumption | Needed for |
|-|-|
| ML-DSA-87 is unforgeable with SHAKE as it is. Published analyses model SHAKE as an oracle, while our circuit computes it | Spend authority |
| ML-KEM-1024 is pseudorandom under chosen-ciphertext attack, in the senses of [Xagawa](https://eprint.iacr.org/2021/1323), whose oracle proofs we apply by Lemma X of Appendix D. It is correct even on randomness that a host chooses | Delivery, privacy |
| KMAC256 is a PRF, even beside the seed's other uses (Assumption PRF+). The hashes resist collisions and preimages of zero, BLAKE3 under public keys too. Keyed BLAKE3 is a PRF, and BLAKE2b a random oracle | Keys, ledger, privacy |
| The circuits are correct | All proofs |
| The seal's compiled verifiers equal the true ones (Assumption H2 of F.2), which we test but do not prove | Form 1 |
| Transparent signatures and the signature on firmware are unforgeable, and proof of work is honest | Transparent inputs, device keys, finality |

### From proofs to witnesses

Each round of our proof system errs with probability at most $2^{-132}$, by Theorem I of Appendix G, which rests on a proximity bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). *Grinding*, a small proof of work, supplies 14 to 21 of those 132 bits in the rounds that open columns. With a random oracle for the hash, an extractor then finds the witnesses (Theorem C of Appendix H). Carrying that result to a real hash is a *use of the random-oracle heuristic*, and the forms differ in how many uses they need.

Form 0 needs one: we assume that [keyed BLAKE3 acts as a random oracle](hash-modes.md) under the proof system's public keys, although the circuits compute it under other keys. Form 1 needs a second, for SHA-256, and we have no single model that covers both. Form T needs the base design's *recursion heuristic*, by which an attack on the real system gives an attack against an oracle, one layer at a time. That is close to assuming the conclusion, and what the theorem adds is an account of the loss over 19 layers.

On this page, a count of bits marks the number of queries at which a bound reaches 1. With ideal oracles, and ML-DSA and KMAC256 at their nominal strength, our bounds on supply integrity and spend authority in the shielded pool give 125 bits against classical attackers and 64 against quantum ones in forms 0 and 1 (B.3, rounded down). Summing over the tower's layers costs about two bits. That leaves 62 quantum bits, and 121 classical ones by a coarser count, on which forms 0 and 1 have just under 124.

Form 0's quantum figure lets the reduction simulate the oracle in quantum RAM. Forms 1 and T extract more than once, and their figures are for machines that record a query at the price of a call (class X, H.9). Form 1's takes further assumptions, since its theorem is classical. At the scale of a chain the quantum figures also lean on lemmas of ours. The extraction bound that we get from [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) alone counts honest provers' hashing as quantum queries, and is already $2^{-4.7}$ after $2^{40}$ honest proofs.

The product lane makes the heuristic a stronger one for spend authority. It is a two-layer GKR protocol whose middle layer is never committed, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can fail for a GKR-based argument. Adder circuits can replace the lane, for a fifth more proving time and twice the verification time (E.10). We prove that circuit correct as described (E.4). It changes the key digest, so a chain would have to choose at genesis.

### Privacy

We prove privacy for bytes and not for timing, against classical and quantum attackers (Theorem P of C.4). With ideal links between honest parties and corruptions fixed in advance, what wallets send shows only a stated list of things, shared scopes among them. C.4 also collects the further leaks that we know of, from retries, timing and delegation among others. The theorem is for the rules as C.3 and C.8 model them, and real proofs enter it by the random-oracle heuristic. What the tower hides from those who see only the chain is a sketch.

The bound is loose at the scale of a chain. Take $2^{40}$ cells, and credit BLAKE3 with the strength of an ideal hash. However little the attacker works, the bound then starts at $2^{-7}$ through the published KEM bounds, or at $2^{-46}$ by our own argument with SHA3-512 as a random oracle, which is for classical attackers (Theorem A′ of Appendix D). Against quantum queries only the published KEM bounds apply, and they give at most 25 bits. ML-KEM's Module-LWE and failure terms come on top, and we have no count of bits for privacy as a whole (C.7).

## What is gained and lost

Against the base design, we gain [a device that never proves](../../goals.md#r5). We lose [threshold custody](../../goals.md#r12) above three signers, payments from more than three accounts, [joint payments](../../goals.md#r47) and remote enrollment. We lose the [unlinkable addresses](../../goals.md#z4) of its diversified KEM, the option of letting a server detect payments, and the payee's ability to prove delivery. The one-layer seal also loses [merging by anyone](../../goals.md#r26) and [aggregates that hide their parts](../../goals.md#r18), and with its liveness open we cannot say that [nobody can block a spend](../../goals.md#z14).

Some limits are inherited. Both designs sign a height, so a spend cannot be [proved again in a later epoch without signing again](../../goals.md#r7). Their nullifiers are static rather than [evolving](../../goals.md#r16), payees cannot [find payments without a scan](../../goals.md#r28), and validators [rebuild roots over the whole block](../../goals.md#r33). A host's files are not purely a cache, and seeds alone do not restore a shared account.

[Chapter 11](../../11-designs.md) places this design among the twelve. Two other pages put standard signers into the [recursive design](recursive-design.md), whose proofs any party can merge. One [checks ML-DSA-87 inside its proof](../signing/stock-mldsa-proof.md), and the other [checks SLH-DSA there](recursive-design-exchanged-parts.md#a-standard-signature).

## The same flat proof on a hash-based signature

How much of the cost comes from ML-DSA, and how much from giving up recursion? To see, we put the base design's hash-based signature into a flat authority proof (Appendix K). With 4, 8 or 16 signature checks, the host's proving after approval takes 0.12, 0.26 or 0.37 s, and the upload is 127, 135 or 153 kB. So the slower proof is ML-DSA's: sixteen hash-based checks, on the fastest of their shapes, take less time than three standard ones. The device's time comes on top, and can outweigh this. The base design's signer takes 70 million cycles, or 1.2 s at the clock and margin above, against 0.5–1.3 s after approval for ML-DSA.

In that variant the device proves again, and spend authority is a proof inside a proof, which takes one more use of the random-oracle heuristic. The theorems of this page do not cover it, and its security argument is a sketch. Its signature also gives up the key if the same randomness ever meets two challenges.

## Appendix A. The specification, as changes to the base design

Sections A.1 to A.9 match those of the [base design](sealed-cell-design.md), and whatever they do not mention stands as it is there. We write $\mathrm{vk}$ for an ML-DSA public key, since $\mathrm{pk}$ is a note's key, and $\mathrm{wa}$ for the weight of A in fees and block limits. The relation of A comes from the page on [flat authority proofs](../signing/flat-authority-proof.md), and the one-layer seal from those on its [theorems](seal-oracle-steps.md) and its [ledger rules](seal-ledger-rules.md). These are the base design's terms that we use most.

| Term | Meaning |
|-|-|
| $\mathrm{B2}$, $\mathrm{H2}$, $G$; $F$ | Hashes, and a PRF, computed outside circuits |
| $`\mathrm{KH}_g`$; $`\mathrm{Com}_g`$ | BLAKE3 under the public key named $g$; a commitment built on it |
| $c$; $m$; $X$; $Z$ | The number of cells; the signature hash; the transparent items; the zero digest |
| $m_k$, for *class* $k=0,1,2$ | A hash of $m$ with an earlier, *pinned* block $p_k$, which makes approvals expire. Slow accounts may use the higher classes |
| $M$; $R$ | Digests of the three $m_k$, and of all the $`\mathrm{rk}_i`$ |
| $d_i$; $b$; $\mathrm{sn}$ | The *facts*, or digests, that P proves of cell $i$ and that A proves of the transaction; a tree node over facts |
| object; root; $\mathrm{St}$; Check | A proof with its circuit's id and its *rank* in the recursion; the digest that it exports; its statement; its verifier |
| shape | The proof system's parameters for one circuit |
| registry; $\mathrm{reg}$ | The table of circuits and its digest, fixed for each *branch* of the consensus rules |
| $\mathrm{ver}$; $\mathrm{tv}$ | A version of the keys; the hash of the text that defines it |
| $\mathrm{ZA}$; $\mathrm{vs}$; $\mathrm{vb}$ | An account's description; the view secret hashed from it; one member's contribution to that secret |
| DK | The KEM that delivers notes |

### A.0 The changes in brief

There is one flat value proof P per cell and one flat authority proof A per transaction. The latter runs $r$ checks of ML-DSA-87, all of them always, so a threshold above $r$, or more than $r$ accounts, is unsupported. One request to the device opens every cell, so there are no masks of cells and no joint transactions. Validity comes from bare objects or from a seal of the branch's form, and full nodes keep blocks. The base design's preimage-proof signature (AP), its parameter sets and the simulation trapdoor are not used.

Besides the costs in the main text, the price has some smaller parts. A [script](../../code/systems/standard-parts-design/capacity.py) computes the figures for capacity and storage.

- Form 0 keeps its proofs forever, and whoever pays 80 fee units fills a block.
- Form 1 keeps its seals forever: about 80 GB per year at one payment per second, against 30 GB in form T. At 100 per second they take 0.7–1.1 MB per block, and the capacity rule of A.4 needs a cap of at least 10 seals.
- The *bare allowance* is 80 units of weight per block. A transaction of 32 cells weighs 68, so one higher bidder of weight above 12 keeps it out.
- Slow shared accounts need a majority to sign, so they have at most five members.

### A.1 Hashes, proofs and signatures

**Hashes outside circuits** (replacing the base design's). $\mathrm{B2}$ is unchanged. The functions $\mathrm{H2}$, $G$ and $F$, the expansion $\mathrm{Ex}$ and the commitment's constants $\alpha$ are made of outputs $i=0,1,\ldots$ of BLAKE2b-512, concatenated and cut to length.

- The key is $F$'s key, and the others have none. The salt is $i$ followed by the output length in bytes, each as 8 little-endian bytes.
- The personalization is a letter (H, G, F, or X for $\mathrm{Ex}$ and $\alpha$), the tag padded with zeros to 14 bytes, and the network byte $\mathrm{net}$.
- The hash mode and the length of a commitment's mask $s$ are fixed by the text of $\mathrm{ver}$ and by the output length.
- Inputs are encoded injectively. Each use has its own tag, except the address blind $\mathrm{bl}$, and none is shared with $\mathrm{B2}$ or the proof of work.

The seed is read through KMAC256:

```math
\mathrm{Ks}(\mathrm{key};\mathrm{tag},x)=\mathrm{KMAC256}(\mathrm{key},\ \mathrm{tag}\Vert\mathrm{net}\Vert x,\ L,\ S).
```

Here $S$ is one fixed customization string, the tag is padded with zeros to 8 bytes, and the tag fixes the output length $L$. (For AP's randomness in Appendix K, the parameter set fixes it.) Again $x$ is encoded injectively, and each use has its own tag. The only keys of $\mathrm{Ks}$ are the seed and the key $\mathrm{ck}$ below, and where the base design applies $\mathrm{H2}$ or $F$ to the seed, we apply $\mathrm{Ks}$. Otherwise Keccak runs only in the signature checks and inside FIPS 203 to 205, firmware being signed with a SHAKE set of the last.

**Hashes inside circuits.** The base design's rules for BLAKE3 and for commitments stand. The key mlk is added, the trapdoor's key td is deleted, and AP's keys are unused. This is *hash form B*, and A.10 has an alternative. No relation computes BLAKE2b or SHA-2, and set-up asserts this.

**The registry** is the base design's, with P and A as the only wallet circuits. Each has rank 0, no child, no accumulator and a shape of its own. Both shapes are *hiding*, which here means only that they are zero-knowledge: no circuit has a trapdoor branch. The shape of A fixes one region, with its bit and product lanes, whose digest is in $\mathrm{reg}$. For P and A the statement is $`\mathrm{St}=\mathrm{KH}_{\mathrm{agg}}([\mathrm{id},0],\mathrm{reg},\mathrm{root})`$. Recursive steps, folds and padded folds occur only in the tower. Its $\mathrm{St}$ and Check are the base design's, with the accumulator $\mathrm{acc}=(\mathrm{point},y_1,y_2)$ hashed whole.

- The proof system is that of Appendix G, on the circuits and shapes that $\mathrm{reg}$ binds (A.11). The proof key and the id fix the circuit and the shape. The bound of $2^{-132}$ on a round's error covers the lanes' rounds too.
- No shape has a seeded pin. Shapes with one are an option, and save 12.8% of P (E.8) and 15.5% of the tower's seal (F.7).
- For P and A, Check tests the object's form, its id and its rank 0, verifies the proof, and evaluates every claim that the verifier leaves about the constraint matrices or the region. In every validity form it also runs, outside any circuit, the compiled programs that verify wallet proofs (F.1). These programs are hashed into $\mathrm{reg}$, and read $\mathrm{reg}$ and the keys as inputs.
- The prover's seed $\mathrm{pc}$ is 64 bytes of $\mathrm{H2}$ on the base design's arguments. Masks, salts and leaf keys are $F(\mathrm{pc};\mathrm{tag})$, indexed by the block counter.

**Set-up and start-up.** Proof keys, start-up tests and the circuit builder's duties are the base design's, and test hooks and switches for randomness change $\mathrm{reg}$. Set-up asserts $\mathrm{alg}$, the 32 slots and $r$. For privacy (C.8), it also asserts the lanes' pad counts, that there is one sealed tree, and that the step which sends the closing mask values has its own key, does no grinding and reads no XOF block.

The digest $\mathrm{reg}$ binds the constraints but not the code that evaluates them, and a fault in that code can admit forgeries (E.6). So start-up tests *every* evaluation path, of the region and of each circuit, flat ones included. It compares each with a sum taken term by term over the digested constraints of both lanes, at a point drawn from $\mathrm{reg}$. It also compares the region's digest and one pair $(\mathrm{vk},\mathrm{kd})$ with stored values, and runs vectors that must be accepted and vectors that must be refused.

**The signature** (replacing the base design's). A member's keys come from the seed, the account's path and $\mathrm{tv}$:

```math
\xi=\mathrm{Ks}(\mathrm{seed};\mathrm{xi},\mathrm{path},\mathrm{tv}),\qquad \mathrm{ck}=\mathrm{Ks}(\mathrm{seed};\mathrm{ck},\mathrm{path},\mathrm{tv}),\qquad \mathrm{uw}=\mathrm{Ks}(\mathrm{seed};\mathrm{uw},\mathrm{path},\mathrm{tv}).
```

- *The key pair* $(\mathrm{vk},\mathrm{sk})$ is ML-DSA-87's `KeyGen_internal` on $\xi$. Its digest is $`\mathrm{kd}=\mathrm{KH}_{\mathrm{mlk}}([\mathrm{alg}],\mathrm{text},\mathrm{tr},\mathrm{Exp}(\mathrm{vk}))`$. Here $\mathrm{alg}$ is this design's algorithm number, $\mathrm{text}$ is a 32-byte constant fixed with it, $\mathrm{tr}$ is FIPS 204's hash of the key, and $\mathrm{Exp}$ is our encoding of the expanded key (E.1).
- *The upgrade word* $\mathrm{uw}$ is 32 bytes reserved, as in the base design, for a later change of signature scheme. It is hashed into the member's leaf, into $\mathrm{vb}$ and into the account's description, and the tests on lists of members (base A.6 and A.8) cover it.
- *Sign* is the standard's hedged algorithm in pure mode, on the message $\mathrm{msg}$ with a fixed 6-byte context $\mathrm{ctx}$. It never takes $\mu$, a prehash or randomness from a host.
- *Its randomness* $\mathrm{rnd}$ is $\mathrm{Ks}$ under $\mathrm{ck}$, with tag rnd, of five things: $\mathrm{kd}$, the $\mathrm{B2}$ digest of the firmware and its table, $\mathrm{msg}$, 256 bits drawn after approval, and the number of the attempt. If the random source sticks, signing becomes deterministic, which Lemma MU of B.1 allows for. The values $\xi$, $\mathrm{sk}$, $\mathrm{ck}$ and $\mathrm{rnd}$ serve nothing else.
- *The set* $\mathrm{Out}$ holds the signatures for which `SampleInBall` reads past 136 bytes, the one block of SHAKE256 output that the circuit computes for it. This happens with probability $2^{-87.7}$ for a random SHAKE. The device then makes another attempt, up to 8 in all.
- *The seed* enters only $\mathrm{Ks}$ and $\mathrm{XK}$, the fixed list of the calls that derive transparent keys and of any other calls on the seed. No other application reads it. We leave the list unspecified, and B.1 takes it as a parameter, under Assumption PRF+. Transparent signatures are unchanged.
- *The signature check* $\mathrm{Vf}(\mathrm{kd},\mathrm{msg})$ opens $\mathrm{kd}$, has $\mathrm{alg}$, $\mathrm{text}$ and $\mathrm{ctx}$ wired in, computes $\mu$, and checks the equations of FIPS 204's Verify (E.2). It calls no proof or fold key, and neither of the keys fb and agg. Any circuit that replaces it must keep the map from $\mathrm{vk}$ to $\mathrm{kd}$, and under a true expansion must accept nothing that Verify refuses.

### A.2 Values

The text of $\mathrm{ver}$ also fixes $\mathrm{ctx}$, $\mathrm{Exp}$ and the largest threshold $\mathrm{rv}$ of that version. A policy is as in the base design, with $1\le t\le\min(n,\mathrm{rv})$ and $n\le 15$, and every leaf of its key tree from $n$ on is a filler. A member is $(\mathrm{kd},\mathrm{uw},\mathrm{vb})$, where $\mathrm{vb}$ hashes $t$ and all members' keys, in single accounts too. The nullifier key is still $\mathrm{nk}=\mathrm{H2}(F(\mathrm{vs};\mathrm{nk}),\mathrm{pol})$. A transaction's weight is $w=2c+\mathrm{wa}+n_X\le 80$, where $n_X$ is that of its transparent items.

### A.3 The authority proof and the tower

A device signs $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{cov}])`$, where the bits of $\mathrm{cov}$ mark the cells covered. The root of A is $\mathrm{sn}(\mathrm{PART}(\mathrm{cov},M,R),Z)$, and validators ask for the fact $b=\mathrm{PART}(2^c-1,M,R)$, which covers every cell. The base design's OK, Signer, Au, Au0, J, Arr and NULL go, and P is unchanged. The relation of A has four parts.

1. *The message.* The circuit computes $R$ and $M$ from free values $`\mathrm{rk}_0,\ldots,\mathrm{rk}_{31}`$ and $m_0,m_1,m_2$. Bits $x,y$ pick $m_k$: it is $m_2$ if $y=1$, else $m_1$ if $x=1$, else $m_0$. Bits $b_i$ give $\mathrm{cov}=\sum_ib_i2^i$, and $\mathrm{msg}$ is computed once.
2. *The signature checks.* For every $`j<r`$, where $r\le 4$, the predicate $`\mathrm{Vf}(\mathrm{kd}_j,\mathrm{msg})`$ holds, with no way to switch it off. The leaf $`\mathrm{KH}_{\mathrm{pl}}(\mathrm{kd}_j,\mathrm{uw}_j)`$ climbs the four levels pn0 to pn3 of a key tree, by the bits of its seat $`\mathrm{idx}_j`$, to a root $`\mathrm{kr}_j`$. The check's policy is $`\mathrm{pol}_j=\mathrm{Com}_{\mathrm{pol}}(\mathrm{KH}_{\mathrm{pol}}([\mathrm{alg},t_j],\mathrm{kr}_j))`$, with $\mathrm{alg}$ a constant.
3. *The chain.* A bit $`\mathrm{nw}_j`$ says that check $j$ starts a run, and $`\mathrm{nw}_0=1`$. If $`\mathrm{nw}_j=0`$, then $`\mathrm{pol}_j=\mathrm{pol}_{j-1}`$ and $`\mathrm{idx}_{j-1}<\mathrm{idx}_j`$. The count is $`n_j=1+(1-\mathrm{nw}_j)\,n_{j-1}`$, over the integers.
4. *The slots.* Action $`a\in\{0,1\}`$ of cell $`i<32`$ points at a check by bits $`e_{iaj}`$, $`j<r`$, of which at most one is set and $`\sum_je_{iaj}=b_i`$. If $`e_{iaj}=1`$, then $n_j=t_j$ as whole 64-bit words. If $b_i=1$, then $`\mathrm{rk}_i=\mathrm{Com}_{\mathrm{rk}}(\mathrm{KH}_{\mathrm{rk}}(y_0,y_1))`$, where $y_a$ is the $`\mathrm{pol}_j`$ that action $a$ points at.

To *prove*, the host keeps a key and signature only if $\mathrm{vk}$ gives the digest in its leaf, Verify passes on the session's $\mathrm{msg}$, and the signature is outside $\mathrm{Out}$. For each policy it takes the $t$ least distinct seats. It lists these by policy and then by seat, and fills any remaining checks by repeating the last with $\mathrm{nw}=1$.

What leaves a wallet is P, and A with root $\mathrm{sn}(b,Z)$. Each first passes Check and a direct run of the in-circuit verifier. The duties of those who make towers and seals are unchanged.

**The tower** (form T) is the base design's, with A at rank 0 in place of Au at rank 21. Its ranks run from 1 to 18: the releasable aggregate `rel` has the ranks 5 to 9 and is released at 5 or 9, the last hiding step `top` at 17, and the seal at 18 (F.7). Slots for P and for A are both tested by id and rank 0. On every slot for A, the fold's extra hash, called Bind, takes in all the elements that define its matrix claims *and* its region claims. Check decides both values of $\mathrm{acc}$ on every tower object. With no trapdoor, `rel` and `top` hide only as far as witness indistinguishability goes.

### A.4 Consensus

Wherever base A.4 has Au at rank 21, read A at rank 0. A branch id now also fixes the validity form, $\mathrm{wa}\le 16$, and $r$, which must be at least the $\mathrm{rv}$ of every version that was ever payable. Throughout this page $r=\mathrm{rv}=3$ and $\mathrm{wa}=4$. The forms are variants of the base design's rule C3, which says what evidence a block carries.

- *Form 0* admits only bare objects. It has no seals and no *range seals*, which in the other forms may later stand in for the bare objects of 64 blocks.
- *Form 1* is C3 with the one-layer seal in place of the tower's.
- *Form T* is C3 itself.

No rule proves a sealed block again, so a chain rests on the assumptions of every form that it has ever admitted.

**The one-layer seal** is that of Appendix F under SHA-256, with its region claims, and it meets rules y1 to y5 of the [seal theorems](seal-oracle-steps.md). The following rules fix how a block uses it.

- *Lists.* The checker builds two lists in C3's order. Seal lane 0 holds the facts $d_i$, each to be proved by a P, and seal lane 1 holds the roots $\mathrm{sn}(b,Z)$, each to be proved by an A. No entry may be $Z$.
- *Formats.* The branch fixes a cap of $K\le 255$ seals per block, in place of rule C1's two, and an ordered list of formats. Each format has round error at most $2^{-132}$, and an integer weight $W\le 256$ that counts toward the block's weight cap $B_w$. That cap is at least 80 plus the least weight.
- *Capacity.* One format holds a full range, which is 2,304 and 832 slots at $\mathrm{wa}=4$. The last format has the largest lanes, of $N_0$ and $N_1$ slots, and at every height $K\min(2(N_0-32),(2+\mathrm{wa})N_1)\ge B_w$. A seal with no room for another transaction holds at least that minimum in weight, so $K$ seals hold any block.
- *Padding.* A seal takes the *first* format that fits. The checker pads both lists: in a list of $n$ entries, slot $i\ge n$ repeats slot $i\bmod n$. Every slot is live, that is, must hold a valid proof.
- *Tags.* The programs, matrices and region are hashed into the seal's tag, and tags are tested to be distinct. The network, $\mathrm{reg}$, the validity form and the hash of the head of each format's tag come from the branch table alone. An unlisted branch has no rule, and never takes another branch's. Otherwise a chain that had tightened from form T to form 0 would admit seals again under an unlisted id.
- *Checking.* Before anything else, the checker refuses a seal of more than $1024W$ bytes. It also refuses $Z$, other counts and other formats. Check is the format's verifier on the tag and both lists, which together are the seal's $\mathrm{St}$. It starts no prover, or a junk seal could cost a node gigabytes of memory. If it runs in a helper process, the node trusts nothing that the helper reports about itself, and compares the program with a stored digest, since a substitute could echo $\mathrm{reg}$ and accept any seal. A helper that gives no answer is no verdict on the block.
- *Tests.* Set-up asserts that each compiled verifier has the same numbers of hash calls and products as the verifier from which it is recorded. Every release and every start-up runs the program test of F.6, which compares the stored programs with a second verifier on junk proofs.
- *Range seals* are one-layer seals made from the bare objects that the blocks commit to. We do not adopt the *covers* by which the [ledger rules for seals](seal-ledger-rules.md) replace old seals too, nor their rules on ripeness and skipping.

**Fixed for the life of the chain** are the following, which replace the matching items of the base design's list: the hashes of A.1, with $\mathrm{Ks}$ and its tags; $\mathrm{alg}$, meaning ML-DSA-87, $\mathrm{ctx}$, $\mathrm{Exp}$, $\mathrm{text}$ and the key mlk; the derivations of $\xi$, $\mathrm{uw}$, $\mathrm{vb}$ and $\mathrm{nk}$; the list $\mathrm{XK}$; the formula for $w$, apart from $\mathrm{wa}$; and that leaf 15 is a filler.

A later circuit must keep every note spendable, at its value and only under its nullifier, and must not spend without $t$ signatures on $\mathrm{msg}$. Every branch lists every version that was ever payable, and the chain has one $\mathrm{alg}$. A rule that used the upgrade word to admit another signer would lie outside this appendix and the theorems. The clauses on what a new branch invalidates, and on soft forks, are unchanged.

### A.5 Nodes

The default node is a *full node*, which is an archive. It holds every nullifier and replays from genesis. It keeps every body forever, keeps evidence until a range seal replaces it, and serves both. Bodies come to 80 GB per year at one payment per second, 8 TB at 100, and about 17.5 TB if blocks are filled to rule C1's cap on cells at depth $d=15$, with seals on top (A.0). Joining without replay, pruning and dropping data remain local options under the base design's rules.

### A.6 Keys and delivery

To prove A, a host needs $\mathrm{aak}$: the threshold, the policy's mask, and the signers' leaves, paths and $\mathrm{vk}$. Since $\mathrm{vk}$ identifies an account, several rules keep it from spreading.

- A device releases $\mathrm{vk}$ only beside a signature. Hosts hold both in RAM, and keep neither after the session. They warn that delegating A shows $\mathrm{vk}$.
- In a post-dated session they stay on disk until A is proved, which has to wait for block $p_0$. If a pinned block changes after that, the signers are needed again.
- All traffic with a device, and the data of ENROL, rebuild and EXPORT, travel over private channels: a cable, a screen or a carried medium.
- Between members, plans, $\mathrm{msg}$, the root, the seat, $\mathrm{vk}$ and signatures travel in the same way, or else over a *link*. A link uses the base design's SIV encryption at a fixed length. Its key is $F$ under $\mathrm{vs}$, with tag link, of the parameter text, two nonces sent first, a throwaway KEM secret and the sender's seat. That secret's randomness is $G$, with tag link, of fresh bytes, the hedge key, the parameter text and the nonces. An active attacker with a copy of $\mathrm{ZA}$ can read a link while it runs.

An address's fingerprint is still $\mathrm{fp}=G(\mathrm{au};\mathrm{pk},\mathrm{tv},\text{DK id},\mathrm{body})$, with the full 32-byte DK id. The enrollment parameters $\mathrm{pe}$ and the description $\mathrm{ZA}$ must have $t\le\mathrm{rv}$. Wallets and devices list $r$ and $\mathrm{wa}$ for each branch id, and never drop them. The *shadow* cells of disclosure proofs use A at rank 0, with root $\mathrm{sn}(\mathrm{PART}(1,M',R'),Z)$.

**Delivery.** DK is the wrapper KS with $g=4$, whose normative text and id are in Appendix D. It is padded, with a ciphertext of 1,752 bytes, and the plain form of 1,632 bytes is an option. A changed text is a new instance with a new id byte, and wallets keep the old one, or they could not restore the payments made under it. Its Enc, Dec and Lab replace the base design's. Dec returns a list of diversifiers $d$ with note seeds $n$, and the note key is $k=F(n;\text{ks.k},\mathrm{ad},d,\mathrm{pk})$. The incoming scan tries the whole list, while the outgoing scan and Disclosure compute $n$. Scan level D, Credit and the export of the detection key go. No request names a scope, and only the payer can prove delivery.

**The padding code.** Even if the residues modulo $q=3329$ inside an ML-KEM ciphertext are uniform, its bytes are not. Compression maps those 3,329 residues onto 2,048 values, so 1,281 *heavy* values occur twice as often as the rest. The code undoes this by choosing a random preimage of each value, and then packs the result by arithmetic coding. The Kemeleon encoding of [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086) also samples preimages, and is a little shorter because it rejects some ciphertexts. Ours accepts them all, as does an encoding in their Internet-Draft, *Kemeleon Encodings* (base Appendix J).

Letters are local here, and integers are little-endian. A ciphertext $\mathrm{ct}$ is $`u_0,\ldots,u_{1023}`$ of 11 bits and $`v_0,\ldots,v_{255}`$ of 5 bits, as FIPS 203 packs them. Compression to 11 bits is $`\mathrm{Cp}(l)=\lfloor(4096\,l+q)/2q\rfloor`$. Let $\mathrm{lo}(u)$ be the least $l$ with $\mathrm{Cp}(l)=u$, so that $u$ is heavy if $\mathrm{Cp}(\mathrm{lo}(u)+1)=u$. Each value $v$ is given an interval of $f(v)$ residues that starts at $s(v)$, where $f(0)=105$ and $s(0)=0$, and otherwise $f(v)=104$ and $s(v)=104v+1$.

- $\mathrm{Unc}(X)$ decodes a string $X$ of 1,688 bytes. Its first 24 bytes are a state $z$, and the rest are fields $`t_0,\ldots,t_{255}`$ of 52 bits. For $i=0$ to 255, divide $2^{52}z+t_i$ by $q^5$, with quotient $a$ and remainder $e$. The base-$`q`$ digits of $e$, least first, are $`y,l_{4i},\ldots,l_{4i+3}`$. Take the $v_i$ with $`s(v_i)\le y<s(v_i)+f(v_i)`$, and set $`z:=f(v_i)\,a+y-s(v_i)`$. The output is $(l,v,z)$.
- $\mathrm{Lift}(\mathrm{ct},\beta,\tau)$ chooses such a triple $(l,v,z)$, using 1,024 random bits $\beta$ and 448 random bits $\tau$. It sets $l_i=\mathrm{lo}(u_i)$, plus bit $i$ of $\beta$ if $u_i$ is heavy. Starting from $B=2^{192}$, for $i=0$ to 255 it sets $B:=f(v_i)\lfloor 2^{52}B/q^5\rfloor$. Then $z=\lfloor\tau B/2^{448}\rfloor$.

The payer sends the preimage of that triple under $\mathrm{Unc}$, and the payee recovers $\mathrm{ct}$ as $(\mathrm{Cp}(l),v)$. By Lemma 1 of base D.2, the preimage exists and is unique, and for a ciphertext compressed from uniform residues it is within $2^{-182.5}$ of uniform.

### A.7 Wallet

Joint transactions go, with their clauses in rule W2, in $V$ and in the list of what is not claimed, and so does "own mask". Read "the mask" as all cells, with bit 0 set. The parameter text and the text of Build are the base design's, followed by our A.6 and A.7. Rule W2 runs once per host and session, and opens every $\mathrm{rk}$ and $\mathrm{lk}$. In rule W1, a set of inputs "fits" only if the thresholds of its distinct policies add up to at most $r$. A delegate who proves A gets $\mathrm{aak}$, the openings of the $`\mathrm{rk}_i`$, the signatures and $m_0,m_1,m_2$.

### A.8 Device

The base design's rules on what a device stores and trusts stand, with these changes. As there, a *ref* names an account to the device.

- Firmware may *strike* all entries of its table, and later firmware may undo that. A strike bars Sign, and never KeyGen.
- The device computes $\mathrm{kd}$ and $\mathrm{uw}$ at every ref, and computes them twice whenever they or anything derived from them are shown or released. Keys sign only in APPROVE and ATTEST.
- The work for each ref, like each KeyGen (ML-KEM's too) and each Encaps, ends at a fixed deadline. A run overruns it with probability under $2^{-64}$, and then goes on. Here even public keys must stay hidden, and the time to expand a public key's matrix depends on the key, as [Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399) point out for ML-KEM. The time of Sign's loop still shows (C.4).
- From the seed's first use, boot code authenticates firmware by a FIPS 205 signature. Node releases are signed in the same way.
- Known-answer tests gate first use in a session. At a fixed firmware digest and a fixed draw, they take one non-constant seed and $\mathrm{tv}$ to $\mathrm{kd}$, $\mathrm{uw}$, $\mathrm{vb}$, $\mathrm{fp}$, $\mathrm{ovk}$, $\mathrm{chg}$, $\mathrm{hk}$, an ENROL nonce, $\mathrm{rnd}$ and the signature's bytes. They run through the code that serves requests, so that a call which passes a constant in place of a key fails them. Hosts do likewise for Build's seed, link keys and the prover's randomness.
- Drawn bytes must pass a test for repeats. The pairs $(\mathrm{ver},\mathrm{tv})$ and (id byte, DK id) are compared with stored values.

**APPROVE** takes refs, the transaction, the class $k$, the pinned block's hash and the openings. The refs are one shared account or up to $\min(4,r)$ single accounts. Device rules A1 to A5 stand with the mask $2^c-1$, which the device computes rather than reads. No cell arrives as a mere digest, and A5's bound on unnamed outflow is the whole fee $\varphi$. The last item of A6 becomes:

> The device then draws and fixes its random bits, and reads no more from the host. It runs KeyGen, Sign and the transparent signatures twice from the seed, and compares the results. It runs Verify, and tests that $\mathrm{vk}$ gives the ref's digest. If the runs agree and these tests pass, it releases $\mathrm{vk}$ and a signature for each ref, and a signature for each transparent input.

ATTEST is unchanged, except that its screen says that $\mathrm{vk}$ is released. The user's duties U0 to U4 stand. Beyond the base design's exclusions, we promise nothing against side channels, or against faults that repeat in both runs.

### A.9 Relay

Read A for Au. Relay rule R7 stands, and form 0 uses only its walk over bare transactions. In form 1 the list, sorted by txid, is split wherever the next member would overflow a lane of the largest format. Objects are checked before sealing, and if a member is lost, the seal is made again from fresh randomness. Size caps and budgets follow $\mathrm{wa}$.

### A.10 Where the base design's guards went, and some options

Removing machinery can silently remove a check that something else relied on. This table follows the guards of the base design that moved or went.

| Guard in the base design | Here |
|-|-|
| $t\ge 1$ | $n_j\ge 1$, and $n_j=t_j$ on whole words |
| No chosen policy is zero | There is no empty list of policies, since every check computes one |
| Signers are distinct, and none is a filler | Seats rise; a member's leaf hashes 64 bytes and a filler's 32 |
| Masks tile the cells; a signer's unnamed outflow is at most its share of the fee | There is one mask, computed; the bound is $\varphi$ |
| Rules on two masks for one txid, and on foreign cells | Not needed |
| Bind; no shape has a region | Bind is widened; the one region is in $\mathrm{reg}$, and every Check decides its claims |
| The au wrap keeps authority facts apart from value facts | Kept in form T; in form 1 each has its own seal lane |
| The accumulator is in $\mathrm{St}$ | So are both of its values |
| AP's rules SR1 to SR8, and the binding of its parameter set and firmware into its randomness | Not needed, as Sign is one function of key, message and $\mathrm{rnd}$. The firmware still enters $\mathrm{rnd}$ |
| Leaf 15 binds $\mathrm{vs}$ into the policy | The policy's mask does |
| The simulation trapdoor of `rel` and `top` | Deleted, leaving only witness indistinguishability |
| Passes of Check are cached by $\mathrm{St}$ | Kept, with a one-layer seal's $\mathrm{St}$ as in A.4 |

The other guards of the circuits, the device and consensus are kept as they are. Among them are the slots' tests of id and rank, distinct shapes and keys under one $\mathrm{reg}$, the fold's test $s_6\ne 0$, and the test for an unstruck entry before signing.

The following options are not normative.

- *Hash form K*, from [the three-hash ladder](../quantum-proofs/three-hash-ladder.md), puts the wallet's relations on SHAKE256, leaving BLAKE3 only as the proof system's oracle. It is chosen at genesis, and has its own $\mathrm{alg}$ and key digest. We take it for bare proofs only, where it gains most (Appendix J).
- *Form M* runs forms T and 1 together on the P's, with their covers (profile I of the [ledger rules for seals](seal-ledger-rules.md)).
- Shapes may have a seeded pin, KS may be plain, and the adder ring may replace the product lane (E.10).
- The calls of $\mathrm{XK}$ may run on $\mathrm{Ks}(\mathrm{seed};\mathrm{xk})$ instead of the seed. This removes Assumption PRF+, by part (c) of the lemma on its readings in B.1.

### A.11 The prototype's byte layout

This section gives the bytes of [the prototype](../../code/shared/sealed-cells/), up to constants, as changes to base A.11. A number in parentheses is a field's length in bytes. The values $\mathrm{net}$, $\mathrm{ver}$ and $\mathrm{alg}$ are constants of the test network, and DK is padded KS, with id byte 0x64.

**Registry.** Set-up computes $\mathrm{reg}$ as in the base design, over the ids and ranks below, $\alpha$, and the further inputs that A.1 names. Appendix G has the shapes.

- The ids are 8 for P, 9 for A, 10 to 19 for the tower (19 is `rel`), 32 for `top` and 64 for the seal. Ranks are as in A.3.
- P has 49,171 bytes, A 93,883, `rel` 85,323 and the tower's seal 71,067.
- A one-layer seal is a salt (32) followed by the proof, in a format of Appendix F. The *format head* is SHA-256, under a tag of its own, of the formats' tags in order, each for an absorb and with a zero salt. Its first 8 bytes seed the program test of F.6.
- On real proofs, the ledger starts only if [the start-up tests](../../code/systems/standard-parts-design/ledger/start.out) pass. They compare $\mathrm{reg}$, the region's digest, the digest of one key and the format head with stored values, test that keys are distinct and that shapes meet their bounds, compare the evaluators with the constraints (E.6), and in form 1 run the program test. They also check that stored objects are accepted, and refused with another root or an altered word.

**Hash framing.** The keys $K_g$ and the functions $\mathrm{B2}$, $L$ and $\mathrm{Bl}$ are as in base A.11, with the key names of A.1, which frames the other hashes. $\mathrm{Ex}$ gives 128 bytes. The constants $\alpha$ are 120 bytes under the letter X and the tag `al`, on empty input. $\mathrm{Ks}$ gives 256 bits unless we say otherwise.

**Keys.**

- We take $\mathrm{tv}=\mathrm{H2}(\mathrm{ver};\text{the version's text})$, and $\xi$, $\mathrm{vk}$, $\mathrm{kd}$, $\mathrm{uw}$ and $\mathrm{ck}$ follow A.1 and E.1.
- Attempt $j=0,\ldots,7$ signs with `rnd = Ks(ck; rnd, kd, im, msg, draw, j (1))`. The firmware digest is `im = B2(image; code, B2(table; table), model)`, where `code` is $\mathrm{B2}$ of the program's file. The reply is $\mathrm{vk}$ (2,592) and the signature (4,627).
- The `table` is `net, alg`, each version with its $\mathrm{tv}$, each branch with its fee unit, $\mathrm{wa}$, $r$, payable versions and DK id, and then the entries (branch, version, set, struck).
- The `roster` is $t$ (1) and then each member's $(\mathrm{kd},\mathrm{uw})$, and `vb = Ks(seed; vb, path, tv, roster)`. The description $\mathrm{ZA}$ is `path, alg, t, n, kmax` and then each member's $(\mathrm{kd},\mathrm{uw},\mathrm{vb})$. Leaves $n$ to 15 are `KH_pl(F(vs; fill, i (1)))`.
- Further, `nk = H2(nk; F(vs; nk), pol)`, `hk = Ks(seed; hk, acc)` and `fp = G(au; pk, tv, DK id (32), body)`. The ENROL nonce is `Ks(seed; en, tv, z, coin, pe)`.
- A link has the key `k = F(vs; link, H2(link.text; text), n0, n1, secret (32), seat (1))`, where `n0` and `n1` are the nonces and the secret comes from a throwaway key of ML-KEM-1024. It pads a message with 0x80 and zeros to a string `p` of 262,144 bytes, and sends `tag = F(k; link.mac, p) (16)` followed by `p xor F(k; link.pad, tag)`.
- Transparent keys are a stub, `F(k; x.key, net, account, change, index)`, where `k` is $\mathrm{B2}$ of the seed under a tag of its own.

**The prover's randomness.** Each call here has its own tag. First, $s_0$ is $\mathrm{H2}$ of 32 bytes from the operating system, the hedge, $\mathrm{reg}$, $\mathrm{H2}$ of the running program, a digest of the prover's source, the root, the id and rank, and $\mathrm{H2}$ of the witness so far. Next, $z=F(s_0;\mathrm{tag},\mathrm{attempt})$ supplies the fold's pads. Then $\mathrm{pc}$ is 64 bytes of $\mathrm{H2}$ of the following: $\mathrm{H2}$ of 32 more system bytes, $s_0$, the first 32 bytes of $z$, the circuit's digest, the witness and the statement. The tags under $\mathrm{pc}$ are `salt`, `zone`, `mask` and `lkey`, with no further field.

**The wire.** A body of one cell has 2,543 bytes, or 2,423 with plain KS. In the list of bare objects, each transaction ends with its A. In form 1, $K=2$ and every format weighs 256, so a seal has at most 262,144 bytes. The form, $K$, $r$ and $\mathrm{wa}$ are listed for each branch id.

**Where the prototype departs from the text,** the text prevails.

1. Check on a bare P or A does not run the compiled programs of F.1, which are hashed into the formats' tags and not into $\mathrm{reg}$. A one-layer seal is checked in the node's own process. The sealer tests a wallet proof with the verifier from which the programs are recorded, not with the stored programs.
2. The runs are on builds with the hooks by which tests delete a check or force a proof, and a build without them has another $\mathrm{reg}$. In both, the prover's caller can replace its system bytes or the generator of its masks, which leaves $\mathrm{reg}$ as it is.
3. The values $V$ and the link hash the DK id, the values $\mathrm{tv}$ and `code` in place of the parameter text and the text of Build. The wallet waits no delays.
4. The two runs of the device share one computation of $\mathrm{msg}$, the firmware digest and the draw. That digest is of the program's file and not of the bytes loaded, which is harmless for ML-DSA, by remark (b) to Lemma MU, but not for the signature of Appendix K. The device has no deadlines, known-answer tests or signed firmware, and its test for repeats compares a draw only with the one before. It stops reading a request at the first check that fails, and returns that check's name. The host's start-up tests take one fixed seed to $\mathrm{kd}$, and have no known answers for Build's seed, link keys or the prover's randomness.
5. Keys in memory are not erased after use.
6. Headers, transparent items and the roots of identifiers are the stubs of base A.11, and transparent signatures are ideal. There is no proof of work, fork choice, network or disk. A run has one DK. The departures listed there on tags, caps, mints, hedges, random sources, the start-up test of keys (one registry at a time), PAYER and the stub's fields hold here too.
7. Of the set-up's assertion on the wires that Bind hashes (F.7), the prototype has the part on the points of the region's claims.

## Appendix B. Integrity theorems

Can anyone create value, or spend without approval? We answer in two stages. First we suppose that every accepted proof comes with its witness, and reduce cheating to finding a collision or forging a signature. The main step is to show that our devices, which keep no state, derive many keys from one seed and may have a stuck random source, are covered by the ordinary unforgeability of ML-DSA. Then we obtain the witnesses from the proofs, and that is where the three validity forms differ.

### B.0 What carries over from the base design

The value proof's relation and most of the ledger are those of the [base design](sealed-cell-design.md), so much of its Appendix B carries over. We use these results of its sections B.1 to B.3, under their labels there.

| Result | What it says, in outline |
|-|-|
| Theorem F | If the accepted proofs have witnesses, the facts $d_i$ and $b$ hold of the values that the validator used |
| Lemmas N and L | A nullifier fixes its note and that note's policy. A transaction's values balance over the integers |
| Theorem S | The pool's balance is the value of its unspent notes, and notes and nullifiers match one to one |
| Theorem H, Corollary P | An approval expires within a bounded number of blocks. A suitably made retry cannot be mined beside the payment that it replaces |
| Theorem M | An approved transaction cannot be altered, except by choosing among its fee bumps |
| Theorem R | Nobody can burn an honest account's note by publishing its nullifier (a), and its owners can spend notes that each exceed the fee unit and together cover the fee (b, c) |
| Theorem T | A disclosure proof needs its own approval, which cannot serve for a payment |

The *event form* of a result is the event that the adversary $\mathcal{A}$ exhibits a counterexample, with openings of the nullifiers that it names. That of Theorem S is called S′. The name of an event or a game also stands for its probability.

The event Col is that two inputs hashed in a run collide, or that one is a forbidden preimage of $Z$. It is as in base B.1, without the fact OK and with the keys mlk and agg. A policy is *honest* if it is that of an enrolled account in which fewer than $t$ members have leaked or were made by $\mathcal{A}$. As in base B.3, we assume that enrollment, device rule A6 and the user's duties U0 to U4 are followed. We also keep the base design's *exclusion* hypothesis XB: no nullifier is recorded twice, and an unrecorded one has evidence of its absence.

### B.1 Given witnesses

**From a witness to signatures.** We say that a policy is *Met* on $\mathrm{msg}$ if it opens to $(\mathrm{alg},t,\mathrm{kr})$ with $t\ge 1$, and the signature check holds on $\mathrm{msg}$ at $t$ distinct 64-byte leaves of the key tree $\mathrm{kr}$. Two assumptions tie that check to the standard.

- **Assumption KF (the check is correct).** If $\mathrm{Vf}(\mathrm{kd},\mathrm{msg})$ holds, and opens $\mathrm{kd}$ to the $\mathrm{tr}$ and $\mathrm{Exp}$ of a string $\mathrm{vk}$, then the witness gives in linear time a signature that Verify accepts on $(\mathrm{vk},\mathrm{ctx},\mathrm{msg})$.
- **Assumption KC (the check is complete).** Every valid signature outside $\mathrm{Out}$ has a witness. For a random SHAKE, an attempt falls in $\mathrm{Out}$ with probability $2^{-87.7}$, which bears only on liveness.

Section E.4 proves both for the constraints as described, from [our lemmas on the signature check](../signing/stock-signer-row-lemmas.md). They remain assumptions about the compiled circuit, where a fault can silently admit forgeries (E.6).

**Lemma I′ (what A proves).** Unless Col occurs, a witness of A gives the class $k$ and, for each cell $i$ in $\mathrm{cov}$, an opening of $`\mathrm{rk}_i`$ to two policies that are Met on $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{cov}])`$. Conversely, assume KC, and take openings of those $`\mathrm{rk}_i`$ and of their policies. Let the distinct policies among them have this design's $\mathrm{alg}$ and thresholds $t\ge 1$ that add up to between 1 and $r$. For each such policy take $t$ distinct seats, with their leaves and paths, and for each seat a valid signature on $\mathrm{msg}$ outside $\mathrm{Out}$, under a key whose digest $\mathrm{kd}$ is in that leaf. Then A has a witness.

*Proof.* Cut the signature checks into runs wherever $`\mathrm{nw}_j=1`$. Within a run $\mathrm{pol}$ has one value, so barring Col there is one pair $(t,\mathrm{kr})$. The seats rise, so the leaves are distinct, and each hashes 64 bytes, so none is a filler. Every check holds on the one $\mathrm{msg}$, and $n_j\le r$ counts the run up to check $j$ without wrapping. For $i$ in $\mathrm{cov}$ we have $b_i=1$, so each action $a$ has exactly one $`e_{iaj}`$ set. For that $j$ we get $`y_a=\mathrm{pol}_j`$ and $t_j=n_j\ge 1$.

For the converse, give each pair of a policy and a chosen seat its own check, even where one signature serves two pairs. There are between 1 and $r$ pairs. List them as the prover of A.3 does, by policy and then by rising seat, with $\mathrm{nw}=1$ at the first check of each policy, and repeat the last to fill the rest. By KC every check has a witness. Point each action of a covered cell at the last check in its policy's run, where $n_j=t_j$. The repeats have $\mathrm{nw}=1$, and nothing points at them. ∎

Theorems F and S and Lemmas N and L now hold as in the base design. Theorem S reads only the facts $d_i$, so supply integrity rests on Col and XB, and not on A or on any signature. The fact $b$ is a value of $`\mathrm{KH}_{\mathrm{st}}`$, so it fixes $\mathrm{cov}$, $M$ and $R$, and through them each $m_k$ and $`\mathrm{rk}_i`$.

**From a device to the standard's signer.** Unforgeability concerns one key, made from a uniform seed, and a signer with fresh randomness. Our devices derive many keys from one seed, may be cloned, and may draw the same bits every time. What closes the gap is that the signing randomness $\mathrm{rnd}$ is a PRF of the message and the draw, among other things, under a secret key (A.1). So a request either repeats an earlier one exactly and gets the same signature, or is new and gets randomness that looks fresh. We can then afford to let the adversary choose the draw. For one key this is Theorem 5.1 of [Bellare and Tackmann](https://eprint.iacr.org/2016/290), who derive the randomness from the message and a nonce under a separate secret key. [Aranha et al.](https://eprint.iacr.org/2019/956) likewise let the adversary choose the nonce. What we add is many keys from one seed, which has other uses too.

**Game MU (forging against many devices).** There are $N$ signing keys $u=(\mathrm{seed},\mathrm{path},\mathrm{tv})$. Seeds are uniform, and are used only in $\mathrm{Ks}$ and $\mathrm{XK}$. Devices are *conforming*, which means that they compute the standard's functions without faults.

- The adversary gets $\mathrm{XK}(\mathrm{seed})$, every $\mathrm{vk}$, and every value of $\mathrm{Ks}(\mathrm{seed};\cdot)$ except $\xi$ and $\mathrm{ck}$.
- It calls Sign for any $u$, choosing the firmware digest, $\mathrm{msg}$ and the draw. Each key sees at most $q$ distinct *points* (firmware, $\mathrm{msg}$, draw, attempt). Sign is a function of its arguments, so clones, replays and rollbacks are just repeated calls.
- It may take any seed, or the pair $(\xi,\mathrm{ck})$ of any key.

It wins if Verify accepts its signature under some $u$, on a $\mathrm{msg}$ that $u$ never signed, and it has taken neither $u$ nor its seed.

The seed also derives transparent keys, by calls that we do not specify. So we treat $\mathrm{XK}$ as a parameter: any fixed, efficient function from a seed to a finite list of strings. In a theorem with an oracle, it must not call that oracle, and runs its hashes as code. We need KMAC256 to remain a PRF for someone who has seen that list.

**Assumption PRF+ (for a given $\mathrm{XK}$).** Draw a uniform 256-bit $k$. A distinguisher gets $\mathrm{XK}(k)$, and makes classical queries either to $\mathrm{Ks}(k;\cdot)$ or to an independent random function with the same output lengths. Its advantage $\mathrm{PRF}^{+}$, the difference between its probabilities of outputting 1, is small for classical and quantum distinguishers of the running time in use. The form for $U$ independent keys has $U$ lists and $U$ oracles.

This is false for an $\mathrm{XK}$ that shows the seed. With an empty list, it is the ordinary advantage $\mathrm{PRF}$ against KMAC256, as a function of its input and output length at one customization string.

**Lemma MU (many devices).** Let $\mathrm{EUF}(q)$ be the advantage in forging against hedged ML-DSA-87, with the real SHAKE, after $q$ signing queries. For every $\mathrm{XK}$,

```math
\mathrm{MU}\le N\,\big(\mathrm{EUF}(q)+\mathrm{PRF}^{+}+\mathrm{PRF}\big).
```

The reduction is straight-line and makes classical queries, so the bound also holds for a quantum $\mathcal{A}$.

*Proof.* Guess $u$, make all other seeds oneself, and stop if $u$ or its seed is taken. First replace $\mathrm{Ks}(\mathrm{seed};\cdot)$ by a random function. Tags and paths differ, so the $\xi$ and $\mathrm{ck}$ of $u$ are now uniform and independent of all that $\mathcal{A}$ may get, the seed's other keys included. On a uniform $\xi$, `KeyGen_internal` is the standard's KeyGen.

Next replace $\mathrm{Ks}(\mathrm{ck};\cdot)$ by a random function. Each new point then has a uniform $\mathrm{rnd}$ that only `Sign_internal` reads, and that is the hedged signing oracle. So we forward $\mathrm{msg}$ and store the answer under the point. The test for $\mathrm{Out}$, Verify, the key digest and the device's second run are public functions of $\mathrm{vk}$ and the answer. A win is a forgery on a fresh message $M'=(0,6,\mathrm{ctx},\mathrm{msg})$. ∎

*Remarks.*

- (a) There is no term in $q^2$. Two uniform values of $\xi$ coincide with probability at most $`N^2\,2^{-256}`$, which is $2^{-194}$ at $N=2^{31}$ and is already inside $N\cdot\mathrm{EUF}$.
- (b) The proof does not use the firmware digest, since two conforming builds give the same bytes on the same key, message and $\mathrm{rnd}$. A build that does not conform counts as a fault.
- (c) Simpler choices of $\mathrm{rnd}$ give other bounds. With $\mathrm{rnd}=0$ it is $`N(\mathrm{EUF}_{\mathrm{det}}+\mathrm{PRF}^{+})`$, for the deterministic scheme, and a signature in $\mathrm{Out}$ cannot be redrawn. With the raw draw, Lemma L1 on [authorization from a standard signer](../keys/stock-signer-authorization.md) adds, per key, $q^2/2^{257}$ and two PRF terms about the standard's internals. A stuck source is then neither of the standard's modes.
- (d) We take $q=2^{64}$, summed over clones, as in NIST's call for these standards. Nothing counts signatures, but each needs an approval.
- (e) The lemma uses the standard's internal functions unchanged, on values that we derive.
- (f) Forging a transparent signature is a separate game, $`\mathrm{EUF}_X`$. It mirrors this one: $\mathrm{XK}(\mathrm{seed})$ is hidden, while values of $\mathrm{Ks}$ are shown. The transparent scheme is a parameter (base A.2). If it rests on elliptic curves, a quantum attacker wins this game, and our quantum bounds then hold only for events without transparent inputs.

The next lemma gives evidence for Assumption PRF+, shows that it also serves that mirrored game, and offers a way to do without it.

**Lemma (readings of PRF+).** (a) Let $\mathrm{Ks}$ be a random function $\Phi_1$ of $(\mathrm{key},\mathrm{tag},x)$, and let $\mathrm{XK}(k)=(\Phi_2(k,1),\ldots,\Phi_2(k,\ell))$ for an independent random function $\Phi_2$. With $U$ keys and $T$ queries in all to $\Phi_1$ and $\Phi_2$, the advantage $\mathrm{PRF}^{+}$ is at most $TU2^{-256}+U^22^{-257}$ for classical queries, and $4T\sqrt{U2^{-256}}+U^22^{-257}$ for quantum ones. The last term is absent at $U=1$.

(b) For one seed that is not taken, $`\mathrm{EUF}_X`$ exceeds by at most $\mathrm{PRF}^{+}$ its value when $\mathrm{Ks}(\mathrm{seed};\cdot)$ is a random function. For many seeds, guessing the one attacked multiplies this bound by their number.

(c) If the calls of $\mathrm{XK}$ run on $\mathrm{Ks}(\mathrm{seed};\mathrm{xk})$, under a tag of its own (A.10), then $`\mathrm{MU}\le N(\mathrm{EUF}(q)+2\,\mathrm{PRF})`$.

*Proof.* (a) Condition on distinct keys, at the cost of the last term. Hand the distinguisher the rows $\Phi_1(k,\cdot)$ and $\Phi_2(k,\cdot)$ of all the keys, without the keys, and let $`\Phi'_1,\Phi'_2`$ have these rows redrawn. The real game is the run with oracles $(\Phi_1,\Phi_2)$, and the ideal game is the run with $`(\Phi'_1,\Phi_2)`$. In a third run, with $`(\Phi'_1,\Phi'_2)`$, the input and the oracles are independent of the keys, so a query lies in a key's row with probability at most $U2^{-256}$. Classically, the three runs agree until such a query. With quantum queries, each of the first two is within $2T\sqrt{U2^{-256}}$ of the third, by the one-way to hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3).

(b) The device reads the seed only through $\mathrm{Ks}$ and $\mathrm{XK}$. So a distinguisher with $\mathrm{XK}(k)$ and its oracle can run the whole game, and output whether it was won.

(c) The seed now enters only $\mathrm{Ks}$, so the first replacement in the proof of Lemma MU costs $\mathrm{PRF}$. The list $\mathrm{XK}$ is a public function of a value that $\mathcal{A}$ gets. ∎

**Spend authority.** We can now follow a spend all the way from its nullifier to a screen that someone approved.

**Theorem A (spend authority).** Let every accepted P and A come with a witness. Assume KF, that Col does not occur, and that game MU is not won. Suppose that a nullifier $`\mathrm{nf}_a`$ of an accepted transaction opens under an honest policy. Then $t$ members, less the leaked ones, approved under that account. They approved this $m$ and $c$, a class $k$ no higher than the account's limit $\mathrm{kmax}$, and this chain's block $p_k$. Each of their devices opened every action of the transaction under its refs.

*Proof.* By Lemma N, the witness of $d_i$ has this policy $\mathrm{pol}$. The facts $d_i$ and $b$ open $`\mathrm{rk}_i`$ alike, so $\mathrm{pol}$ is Met, by Lemma I′. The hashes under pol, pn and pl fix $t$ and the leaves. An honest leaf's $\mathrm{kd}$ was hashed by its device, so the signature check opens it to its true $\mathrm{tr}$ and $\mathrm{Exp}$. Then KF gives a signature that Verify accepts, and since MU is not won, the key did sign $\mathrm{msg}$.

It remains to see what that signature approved. A device signs only values of $`\mathrm{KH}_{\mathrm{msg}}`$, and $\mathrm{msg}$ fixes $m_k$ and $\mathrm{cov}$. Through $\mathrm{B2}$, the digest $m_k$ fixes its tag, $k$, $m$ and the block's hash. The tag is pin and not attest, so the request was APPROVE (base E6). In turn $m$ fixes $c$ and all the cells, which the device opened under its rules A1 and A2. By rule A2 and Lemma N, it recomputed $`\mathrm{nf}_a`$ under a ref whose policy is $\mathrm{pol}$. The mask of $\mathrm{pol}$ fixes $\mathrm{vs}$, and hence that ref's $\mathrm{ZA}$ and $\mathrm{kmax}$, and rule A1 tested $k\le\mathrm{kmax}$ for every ref. ∎

A member counts as leaked if its key or seed is taken at any time in the run, even after the spend, since game MU then excludes it. To count only the leaks up to a given block, apply the theorem to the run that ends there, with the openings shown by then.

The digest $\mathrm{kd}$ binds all that the verifier reads of a key, and signatures enter no identifier. So we need neither strong unforgeability nor the properties beyond unforgeability of [Cremers et al.](https://eprint.iacr.org/2020/1525) We prove nothing about a dishonest member's digest, since the circuit does not tie our encoding $\mathrm{Exp}$ to a real key. Such a member could enroll $\mathrm{Exp}=0$, for which anyone can sign, or one of the roughly $2^{16}$ other encodings of a key, or a copy of an honest key. Whichever they choose sits in their own seat, which the theorem counts as leaked. It does mean that distinct digests need not belong to distinct keys.

The screen shows the total $\mathrm{named}$ of the payments, the remainder $\mathrm{rest}$ that goes to the fee, and the largest fee bump $\mathrm{cap}$. Let $`\mathrm{rung}_j`$ be the bump with which the transaction is mined.

**Theorem B (loss).** Under the hypotheses of Theorem A, and barring a win in $`\mathrm{EUF}_X`$, take any one of its approvals. The refs of that approval together pay out exactly $`\mathrm{named}+\varphi+\mathrm{rung}_j`$, where $`\mathrm{rung}_j\le\mathrm{cap}`$ and $\mathrm{rest}=\varphi$. They lose at most that, since a named payment may go to one of them.

*Proof.* The device opened all inputs and outputs with the witness's values, by Lemma N and P's clause on outputs. Lemma L sums them to the transaction's outflow, device rule A4 counts the transparent items, and the commitment $`\mathrm{lk}_0`$ bounds the bump as in base B.3. ∎

Since one approval covers every cell, the base design's Corollary G and its limits on several masks fall away. The other limits of its Theorem B stand.

The proofs of Theorems H, M, R(a) and T and of Corollary P use only what the fact $b$ means, so each carries over under its hypotheses there, with KF and no win in game MU in place of the base design's "no Forge". Parts M(c) and M(d) model BLAKE2b as a random oracle, and no circuit computes it. Part H(c) models the header's hash as one. As in Theorem T4 of base B.11, the age of headers is then bounded in a game of its own, which reads no proof or seal. In form 1 that game is separate from the seal's, even if both hashes are made from SHA-256. Parts R(b) and R(c) hold for spends whose distinct policies have thresholds that add up to at most $r$, given their other hypotheses, KC, complete provers, and $\mathrm{vk}$ from the devices. All eight attempts fall in $\mathrm{Out}$ with probability under $2^{-700}$.

**Faults** and side channels, the time of Sign's loop among them, lie outside game MU. The device's two runs catch faults that do not repeat. If its random source is stuck, signing is deterministic, which is the setting of the fault attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355). [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) and [Kosuge and Xagawa](https://eprint.iacr.org/2025/904) analyze which faults hedged signing withstands. [Krahmer, Pessl, Land and Güneysu](https://eprint.iacr.org/2024/138), [Jendral](https://eprint.iacr.org/2024/238) and [Wang et al.](https://eprint.iacr.org/2024/1522) give further fault attacks, and [Coron et al.](https://eprint.iacr.org/2024/1149) treat masking.

### B.2 Through bare proofs

This section covers form 0, and any node that has itself checked every wallet proof. The base design calls this *level 0*. We model the proof system's hash as a random oracle $O$, and read the witnesses out of the record of its queries.

In hash form B the circuits compute BLAKE3 too, so we cannot idealize all of it. We take $O$ to be a *slice*: keyed BLAKE3 under the proof keys that $\mathrm{reg}$ gives to P and A, on inputs of whole 64-bit words. Every other call is the real function. In hash form K the circuits use SHAKE256, and $O$ is BLAKE3's whole compression function.

The *end events* $W$ are S′ and the event forms of Theorems A, B, H(a, b), M(a, b, e), R(a) and T and of Corollary P. Their *items* are the facts whose witnesses they need. For supply integrity (S′) these are all the $d_i$ on the chain. For the other events they are the at most 66 facts of two transactions, and burning, which is R(a), takes both sets. We use three more hypotheses.

- **RBR (round-by-round soundness).** Each round, those of the lanes included, errs with probability $\varepsilon\le 2^{-132}$. This is Theorem I of Appendix G. The notion is our own, and H.6 relates it to that of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166).
- **FC (correct circuits).** Valid tables decode to witnesses, and the evaluators equal the digested constraints, in Check and in seals. Where a circuit verifies proofs, we also use the clauses FC0 to FC7 of base B.11. Of these, FC4 says that the in-circuit verifier $V_0$, given true matrix values, accepts only what the real one does.
- **EX (extraction).** Except with probability $\kappa$, one reading of the record of $O$, at the end, gives a valid table for every accepted object.

**Theorem L0 (bare proofs).** Assume EX, RBR, FC, KF and XB. In hash form B, model the slice as the oracle, and assume that no wallet circuit calls it. If objects may be accepted by $V_0$, assume FC4 too. Let $T$ be the time of $\mathcal{A}$ together with the wallets, provers and nodes of the run, and let $T_B$ be that time with $O$ simulated and one extraction added. Then

```math
\Pr[W]\le\kappa(T)+\mathrm{Col}(T_B)+\mathrm{MU}(T_B)+\mathrm{CR}(T_B)+\mathrm{EUF}_X(T_B),
```

where $\kappa(T)$ counts the run's calls to $O$ as the extractor below does, and $\mathrm{CR}$ covers collisions in the hashes of headers, of the txid tree and of other txids. The term $\mathrm{MU}$ is not needed for S′, and $`\mathrm{EUF}_X`$ is needed only for transparent inputs.

For A, the mechanical check of the hash keys in E.6 confirms that it does not call the slice. The calls of P use named keys, or inputs that are not whole words.

*Proof.* Neither the devices nor the challenger call $O$. In hash form B they use named keys, which the start-up test shows to differ from the proof keys, or else inputs that are not whole words. That inner chaining values do not meet across keys is part of what the slice assumes. For hash form K, where the nullifier trie's calls become entries of the record, see Theorems 2 and 4 of [the three-hash ladder](../quantum-proofs/three-hash-ladder.md).

So $\mathcal{A}$, together with the wallets, provers and nodes, is one oracle algorithm. (Towers that merely transport proofs are deleted from the game, since validity ignores them.) Signing is one of its steps that makes no query, so the extractor has no trouble with a signing oracle. Check evaluates all matrix and region claims itself, so there is no fold. Read the record once and apply FC. Barring Col, each $\mathrm{St}$ opens to the object's id, $\mathrm{reg}$ and root, and we apply Theorems F and S and the results of B.1. The reduction runs $\mathcal{A}$ once, so the $q$ of game MU is that of $\mathcal{A}$. For objects that $V_0$ accepts with true matrix values, FC4 gives the same argument. ∎

**The extractor.** Theorem C of Appendix H supplies EX in hash form B, and Theorem 1 of the ladder does so in hash form K. Theorem C applies because no wallet circuit verifies a proof under a key of $O$. It treats the proof keys as independent oracles, and takes Theorem I and the hypotheses of H.1, among them that $\mathcal{A}$ has no advice about $O$. Let $p=2^{-256}$, and let $w$ be twice the largest number of positions opened at one level of a proof. For all $n$ items at once, after $Q$ classical calls or $T$ quantum ones,

```math
\kappa\le Q\varepsilon+(w/4+1/3)\,Q^2p,\qquad \kappa\le cT^2\varepsilon+(c/2)\,wT^3p+2nk_Vp.
```

Here the verifier makes $k_V$ calls per item. Both counts include its calls and those of honest provers, and $T$ counts the verifier's twice. The constant is $c=10$ for sequential calls, by Theorem 2.4 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270), or $c=6$ by [our own oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). Several registries give the same $\kappa$ if all their keys are distinct.

We need a theorem of our own because the proof's bytes depart in 13 ways (H.7) from the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), which [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) analyze against quantum attackers. Our extractor reads honest provers' calls too, so it does not give simulation extractability.

### B.3 Through seals

**The one-layer seal.** A seal proves that wallet proofs verify, and its challenges come from SHA-256, which no circuit computes. So we can model SHA-256 as an oracle, extract the wallet proofs from the seal, and be left with an attack on bare proofs. Theorem 1 of the [seal theorems](seal-oracle-steps.md) does this, with an extraction error $\mathrm{Er}$. What remains is their game FLAT. It is the game of B.2 with the real BLAKE3, against an adversary that holds one *bank*, a private random function with which it simulates the oracle.

**Theorem L1 (form 1).** Take a classical adversary, a chain whose branches all have form 0 or 1, and a node that has checked all evidence, or a range seal in place of bare objects. Assume the following.

1. The seal meets rules y1 to y5 of the seal theorems (A.4).
2. Assumption H1 of the seal theorems holds, for A's region claims too. Its clause (a) says that each round of the seal errs with probability at most $\varepsilon$. Its clause (b), that the seal's constraints equal $V_0$, is Assumption H2 of F.2.
3. The random-oracle heuristic holds for SHA-256: an exhibited attack has a counterpart, with the same budget, when the compression function is an oracle.

Let $C$ be the time of the adversary together with the wallets, sealers, miners and nodes of the run. Let the game cap the number of seals in all. Let $C_g$ be $C$ plus the calls to the compression function that are made first and those of checking that many seals of the costliest format. Let $t$ be the time to check these and extract from them. Then, for the end events without transparent inputs,

```math
\Pr[W]\le\mathrm{CR}+\mathrm{Er}(0,C_g)+\mathrm{FLAT}(C+t),
```

where $\mathrm{CR}$ is as in Theorem L0, for the real hashes.

*Proof.* We apply Lemma 0 and Theorem 1 of the seal theorems, which hold for every verifier of wallet proofs and every end event. Their games run on a *core ledger*, a chain without headers, work or scripts. We take it with the rules C2, C4 and C5, the exclusion of repeated nullifiers, the limits of A.2, which Lemma L uses, and the cap on seals. The cap holds for the counterpart too, since it is part of the game, and the rest are among the rules of A.4. The counterpart may spend its whole time on the compression function, which $C_g$ allows for. Three conditions remain.

*Every fact has evidence of its kind and branch.* Rule C3 gives each transaction with cells one stamp. If it is bare, the node has run Check on a P for each $d_i$ and on an A for $\mathrm{sn}(b,Z)$, under the block's $\mathrm{reg}$. If it names a seal, the checker has built both lists from the bodies, with the $d_i$ in seal lane 0 and the roots $\mathrm{sn}(b,Z)$ in seal lane 1. It has taken the format from the table of the block's branch, and every slot is live (A.4). A range seal is checked in the same way, on the bare transactions of its range. Ranges are aligned to 64 blocks and branches start at multiples of 64 (base A.4), so the range lies in one branch.

*No fact is $Z$,* since the checker refuses that entry.

*The challenger, which runs the devices, never calls the oracle.* Our relations, shielded rules and shielded paths in the device use only the two standards, KMAC, BLAKE2b and BLAKE3, and no request shows a device a proof. The hashes of pinned blocks enter as opaque names. Transparent tests and signatures may call SHA-2, so we hand them to $\mathcal{A}$. It gets $\mathrm{XK}(\mathrm{seed})$, which runs its hashes as code (B.1). It runs the tests itself and forwards only what passes, and transparent outputs are shown as scripts. ∎

The first condition is clause 1(e) of the [ledger rules for seals](seal-ledger-rules.md), and is why the checker builds the lists and picks the format itself. For clause (a) of hypothesis 2, the round errors are those of Theorem S of F.2. The region claims add the rounds of Lemma ACC2 of F.3, and the size of A's program adds one round that Theorem B10 of [our sampling and folding lemmas](../recursion/sampling-folding-encoding-lemmas.md) covers. By F.3, soundness of seal lane 0 needs Lemma Z there for both lanes, Lemma O and rule y5, but no assumption on A's region or constraints.

A second use of the heuristic, for $O$, bounds FLAT as in Theorem L0, with FC4, against adversaries with a bank. The two uses are in different models, since the seal's constraints compute the very calls that $O$ idealizes, and we do not compose them into one. ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments in the random-oracle model cannot in general prove statements about their own oracle.)

Supply integrity in form 1 rests on Assumption H2, which we test (F.6) but do not prove. If a compiled verifier lacks one check, false wallet proofs can be sealed, and they are not on chain to contradict the seal. A node that reads a range seal relies on the seal even for blocks that carried bare proofs, as base B.1 explains after its Variant F′.

Against quantum attackers, Theorem 1 of the seal theorems holds only for the class of bank-holding machines defined there, with the compression function modeled as a random function. Its error also grows with the number of classical calls. Beside $2^{64}$ quantum queries, it is vacuous from about $2^{93}$ classical ones.

**The tower.** For form T we use Theorem T2 of base B.5, which is for one registry. Theorems T3 and T4 of base B.11 extend it to events on all cells of a transaction and to Theorem H, and Theorem TQ there is the quantum form of T2, of T3 and of parts (a) and (b) of T4. It assumes the recursion heuristic (IH), and adds up one error for each layer. Counting bits also takes a like heuristic (IM) for the game that is left once every proof has been replaced by its witness, and an oracle model for the fold. Here every fact, whether $d_i$ or $b$, is reached through 18 ranks of the tower and one wallet proof. That makes 19 layers, or 13 in a tower planned without the releasable aggregate `rel`, whose seal has rank 12 (F.7), for supply integrity and spend authority alike. The base design needs 40 for spend authority, and one more step for its signature.

One thing is new. A recursive step does not evaluate its children's constraint matrices. It takes the values as hints, and *folds* the claims that they are right into one claim, the accumulator, which the final verifier decides. The proof A also leaves claims about its region, which is a second table. So the accumulator carries two values, and we must see that a false claim cannot vanish between them.

Base B.11 has three lemmas for the case of one table. Lemma F0 says that a false claim makes the accumulator false, barring a bad challenge. Lemma Fo says the same with challenges from an oracle, and Lemma X says that extraction descends one layer. We extend all three.

Letters are local to the next two lemmas. Let $M$ and $M_2$ be the tables of the matrices and of the region, on $n_1$ and $n_2$ variables, and let a tilde mark the multilinear extension. Call $\mathrm{acc}=(\rho,y_1,y_2)$ *true* if $y_1=\tilde{M}(\rho)$ and $`y_2=\tilde{M}_2(\rho)`$, each on a prefix of the point $\rho$.

The fold and its verifier FV are those of base B.11, with four changes. A slot for A takes the place of a slot for Au, at rank 0 and with no accumulator. It brings the claims of the hints $v_1,\ldots,v_4$, and the fold absorbs $v_3$ and $v_4$ after the values $v_2$. A tower child brings $v_1$, $v_2$ and both values of its accumulator. And the last test is that of Lemma 2V in Section BM.3 of the [hash-node design](hash-node-design.md), with two values $y_1$ and $y_2$.

At $r=3$ the list $\bar e$ that Bind hashes has 184 field elements. The first 150 are the base design's for a shape with $\mathrm{nb}=12$. In the letters of Appendix G, they include $\alpha$, $\alpha^2$, $z$, $s_6(z)$, $\mathrm{rl}$, the 64 values $s'$, and the row coordinates of its two claims, $\mathrm{xz}[..8]$ for $v_1$ and $\mathrm{xz}[6..20]$ for $v_2$, which hold coordinates 6 and 7 twice. The other 34 are the 20 coordinates of $\mathrm{xq}$, the 4 of $p$ and the 10 of $\mathrm{rs}[..s]$, since A has $e=16$, and its region ends below block 1,024, so that $s=10$. FV takes each of the 184 as a free word. It forms the weights of $v_1$ and $v_2$ as the base design does, and those of $v_3$ and $v_4$ by the formulas for $u_3$ and $u_4$ in F.3, reading $\mathrm{xz}[..8]$ from the first list of coordinates and $\mathrm{xz}[8..18]$ from the second.

**Lemma (Bind with a region).** Any values of $\bar e$ and $v_1,\ldots,v_4$ in which the word for $s_6(z)$ is nonzero determine the four claims of a slot for A, and each weight is multilinear.

*Proof.* For $v_1$ and $v_2$ this is Lemma Bd of base B.11, whose proof reads only the first 150 elements. The weights $u_3$ and $u_4$ are tensor products of tables on disjoint sets of variables, which together cover the $n_2=50$ variables of $M_2$. Each table is $s'$, or $(\alpha,\alpha^2,1,0)$, or a constant, or $\mathrm{eq}(a,\cdot)$ for a point $a$ made of elements of $\bar e$ and zeros, or the 64 Lagrange coefficients. The last are the hints of Lemma Bd, which the words for $z$ and $s_6(z)$ determine. A tensor product of tables is one table, and the product of their extensions is its extension. ∎

**Lemma F1 (folding with a region).** Take $r=3$ and the base design's tower steps, with A in the slots for Au. Assume FC0 to FC7 for the two tables and for this FV, that there is one region, that $\mathrm{acc}$ is hashed whole into $\mathrm{St}$, and that Check and the acceptance predicate Acc of base B.11 test both values and all four hints of an A. Then Lemmas F0, Fo and X of base B.11 hold, each under its own hypotheses, with $N\le 192$ claims in a fold, $e_f=191/2^{192}$ and, on the shapes of G.7, $m\le 444$ at price 1 in Lemma X.

*Proof.* A step folds at most 32 P's and 32 A's, or 64 P's, or 8 tower objects, so $N\le 32\cdot 2+32\cdot 4$. Let $U$ and $U'$ be the batched weights of the claims on the two tables, and put

```math
G=U\,M\,\mathrm{eq}(0,x_{>n_1})+U'\,M_2\,\mathrm{eq}(0,x_{>n_2}).
```

This has degree at most 2 in each variable, and sums to the batch of the true values, which is all that the first two steps of Lemma F0 use. So if a claim is false, then barring a bad challenge the running claim ends different from $G(\rho)$. But true $y_1,y_2$ make the tested sum equal $G(\rho)$, as in Lemma 2V. So one of them is false.

For Lemma Fo, a complete reading must fix all the claims before the batching challenge. For a slot for A, it holds the entry of fb and the four hints, and the last lemma applies. The claims do not depend on $\mathrm{St}$, so that entry names nothing, and a complete reading need not hold the call of agg in this slot, as in a slot for P. For a tower child, the input of agg holds both values of the accumulator, and its shape has no region. The new words $v_3,v_4$ name nothing and follow all the slots' digests, and they occur only in steps whose children have rank 0. So the positions of the digests, the count of 88 words and $m=16$ are those of the base design.

In Lemma X, step (5) now evaluates all four claims of a kept A or tower child. If one is false, the witness holds a run of FV whose output is the object's accumulator. Both of its values are true, since the object is in Acc, and so the run is an event FOLD. If the false claim is in a slot for P or for a tower object, it is $`\mathrm{FOLD}_S`$, whichever value is false. An A has no child, so at rank 0 its witness ends the descent as that of a P does, and its path is that of Au's root in the base design. A root names two digests for each position opened, and no level of these shapes opens more than 222. ∎

So Bind has to cover the 34 further elements. Otherwise a verifier for A that failed to bind one of them to its transcript would let a prover choose it after the batching challenge, and cancel a false claim of a P (F.8).

Supply integrity does not need A's bit and product lanes to be sound. But because any false claim can move into $y_2$, it does need the code that decides $y_2$, the region's evaluator included (FC5 and FC6). If $y_2$ were left out of $\mathrm{St}$, a prover could create value.

Giving the P's a tower and a seal of their own, with no region, would remove that dependence, for a second seal of 71 kB. Supply integrity would then be Lemma X of base B.11 with no Bind and no second value.

*Form M* (A.10) runs forms T and 1 together on the P's, and a node drops a bare P only under both a range seal and a cover. A further validity test cannot help an attacker (Theorem E of the seal theorems). If no format is withdrawn, clause 1(e) of the ledger rules, with their requirement 5, gives every $d_i$ its evidence, as Theorem L1 needs. So nodes that check all evidence get form 1's bound on supply integrity, and form T's on spend authority. Pairing the tower with bare proofs would not do this, since range seals could leave a joining node with only form T's bound.

**The bounds in bits.** The table gives $\log_2$ of the number of queries at which our bounds reach 1, and at which they reach $2^{-20}$, rounded down. It is for ideal oracles, heuristics that lose nothing, $\varepsilon=2^{-132}$, $2^{40}$ cells and no transparent inputs. Supply integrity is up to issuance, and burning goes with it. A [script](../../code/systems/standard-parts-design/integrity_bits.py) evaluates the bounds.

| Form | Classical, to 1 | Classical, to $2^{-20}$ | Quantum, to 1 | Quantum, to $2^{-20}$: spend authority | The same: supply integrity |
|-|-|-|-|-|-|
| 0 | 125.7–125.8 | 111.9 | 64.7 | 54.6 | 54.4 |
| 1 | 125.6–125.8 | 110.9 | 64.2 | 54.1 | 53.7 |
| T | 121.8 | 107.7 | 62.5 | 52.1 | 40.1 |

A range runs from the shape of A, which spend authority needs, to the shape of P. Form 0 sums $\kappa$ and Col, and form 1 adds $\mathrm{Er}$. Form T's line is a sum over 19 layers. It uses the coarser count of Lemma X, with $m$ rounded up to 512, on which forms 0 and 1 have 123.9, and the *plus* form of the recursion heuristic, without which it would lose under 0.1 classical bits on this count, or 0.4 by blocks (base B.5). Form 1's quantum figures need the further assumptions given above, and take a second copy of $\kappa$ in place of $\mathrm{Er}$, which is smaller at these budgets.

The table leaves out $\mathrm{CR}$, and leaves out Col in the quantum columns and in form T's line. For ideal hashes this changes no figure. Classically, both are negligible in form T, and in forms 0 and 1 a query to a hash of $\mathrm{CR}$ gains no more than a query that the sum already charges. Against quantum queries we bound each by the lemma on two budgets cited below, at $m=1$. That gives $2^{-32}$ after $2^{54}$ quantum and $2^{68}$ classical calls, and $2^{-28.8}$ after $2^{40}$ and $2^{78.2}$. On a single budget, $T^32^{-256}$ would already be $2^{-52}$ and $2^{-21.5}$ from the classical calls alone.

The table counts *by calls*, so a long hash input costs the attacker only one query. Charging for its blocks instead is a further heuristic (H.5). That gives 127.6, 127.2 and 125.6 classical bits for the three forms, where the base design has 125.6 for supply integrity and 125.0 for spend authority. Hash form K gives 127.3 and 127.2 for these two, and 65.5 quantum bits, in the model of [the three-hash ladder](../quantum-proofs/three-hash-ladder.md) and apart from $\mathrm{EUF}$. No count reaches [128 classical bits](../../goals.md#r10).

The quantum columns use our constant $c=6$, and count classical calls apart from quantum ones. They come from the lemma on two budgets in base B.11, which is the form by calls of Theorem C(d), and like it rests on Lemma 3 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). The published constant $c=10$ gives 64.3 in form 0, and 62.2 for one item in form T. But that bound counts honest provers' calls as quantum queries. After $2^{40}$ honest proofs it is already $2^{-4.7}$ in form 0, or $2^{-3.6}$ at $r=4$ with grinding counted (H.8).

Honest work enters our bounds too. We estimate it at $2^{68}$ classical calls. Supply integrity also needs every cell extracted, which raises the estimate to about $2^{71}$, $2^{72}$ and $2^{78}$ in the three forms. So against an attacker who makes just one query, the bounds are already about $2^{-64}$ to $2^{-50}$ if it is classical, and $2^{-55}$ to $2^{-40}$ if it is quantum. The weak end is supply integrity in form T, which is why its last figure is only 40.1. (Section H.8 charges classical calls by blocks, so its quantum bound at $2^{68}$ starts at $2^{-57}$ rather than $2^{-55}$.)

The estimate leaves out mining, for which the quantum tower theorem allows $2^{83}$ calls. In form 0 the term $\kappa$ counts only calls to $O$, and in form T the challenger's core mines (base B.11). So in these two forms the miners' calls could move the table only through $\mathrm{CR}$ and Col, and Lemma 3C of the quantum tower theorem bounds each by $2^{-62}$ after $2^{54}$ quantum queries beside those calls. In form 1 the miners' time is part of $C$ (Theorem L1), and it would bring the quantum figures to 64.1, 39.4 and 39.4.

At their nominal strength, the signatures are not what limits these figures. Take $N=2^{31}$ keys in Lemma MU. If we price a forgery against ML-DSA-87, at NIST category 5, as a search for a 256-bit key, the term $N\cdot\mathrm{EUF}$ gives about 111 quantum bits. The two PRF terms, bounded by part (a) of the lemma on readings in B.1, give 94. Classically, the three together give 223.

These counts charge only the attacker's own queries to KMAC256, although Theorem L0 takes $\mathrm{MU}$ at the time $T_B$, which includes the honest work and the extraction. In the model of part (a) that is enough. The extraction does not call KMAC256, and honest parties call it only under the seeds and the values $\mathrm{ck}$, at most $2N$ keys besides the hidden one. So the proof of part (a) can hand over their rows with the input, taken from the redrawn functions. This changes the real or the ideal game only if one of these keys equals the hidden one, which adds at most $8N^22^{-256}=2^{-191}$ in all. Outside that model, with all of $T_B$ priced as quantum queries, the bound on the PRF terms would start at $2^{-26}$ for $2^{68}$ steps, and at $2^{-16}$ for the $2^{78}$ of burning in form T.

All of this counts queries, and we have no count of gates. Our quantum reductions also have to simulate the oracle, for which we allow them quantum RAM. That is enough for form 0's figure at 1. At $2^{15}$ gates a call, the simulator of Lemma 6 of the quantum tower theorem turns the $2^{68}$ honest calls into $2^{75}$ to $2^{78}$ calls' worth of quantum gates, depending on the length of inputs and answers. It also adds an error of $2^{-10}$, or less for a few more gates. With its gates priced as queries, the PRF terms start at about $2^{-19}$ to $2^{-16}$, so with this simulator the bound on spend authority stays above $2^{-20}$. Forms 1 and T extract more than once, and their figures are for class X (H.9).

Without quantum RAM, the simulation of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) takes time quadratic in the number of queries, which halves what our reduction guarantees from each computational assumption. Apart from honest work, we estimate that it would keep about 56 bits from the forgery term, 47 from the PRF terms and 43–64 from collisions. But on the $2^{68}$ honest calls alone it takes about $2^{136}$ steps, which leaves nothing. A simulation of order $T(T+C)$ for $T$ quantum queries and $C$ classical calls, as in F.2, would keep roughly 43, 26 and 17–60.

### B.4 Upgrades

Branches and firmware change while keys stay, so we check that no such change makes a conforming device give a signing key away.

**Theorem U (upgrades).** For the one $\mathrm{alg}$ of A.4, and any sequence of branches, firmware tables and struck entries, all that conforming devices release is available to the adversary of game MU. So an old or canceled branch id, a replaced signature check or a fault in the hiding of A gives no signing key.

*Proof.* The branch and the table enter a signature only through $\mathrm{msg}$ and the firmware digest, which that adversary chooses. Striking only halts honest devices. ∎

Spend authority still needs A to be sound under each branch's $\mathrm{reg}$. The secrecy of $\mathrm{aak}$ and of the openings of the $`\mathrm{rk}_i`$ still needs A to hide.

### B.5 What the literature gives, and what we add

The main text lists our assumptions. Here is how far each is from what has been published.

*ML-DSA.* [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) prove its design secure against quantum attackers, with the step for signing queries as repaired by [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246), and [Jackson, Miller and Wang](https://eprint.iacr.org/2023/1968) analyze it further. At the standard's parameters the quantum proof rests on Module-LWE and on SelfTargetMSIS, an assumption that joins the lattice problem to the hash. The first and the last of these works do without it, for larger parameters. For Dilithium at category 5 with uniform masks, Barbosa et al. bound the added loss from $2^{64}$ signing queries by $2^{-538}$, which the factor $N$ of Lemma MU leaves negligible. These works model SHAKE as an oracle, while our circuit computes it, a tension that [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) describe. So we assume unforgeability with the real SHAKE, and use it as a black box.

*KMAC256.* It is specified in SP 800-185, and [Mennink](https://eprint.iacr.org/2018/449) analyzes keyed sponges against classical attackers. We add its quantum strength and Assumption PRF+. Our evidence for the latter holds in an ideal model, which treats KMAC as an oracle beside the real SHAKE.

*BLAKE2b, BLAKE3 and SHAKE256.* Their designers and FIPS 202 claim 128 bits against collisions at our output length, and we ask that of BLAKE3 under public keys too. BLAKE2b is by [Aumasson, Neves, Wilcox-O'Hearn and Winnerlein](https://eprint.iacr.org/2013/322), and [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) analyze its modes against classical attackers. Our framing with a counter and its quantum strength are our additions. Integrity needs it as an oracle only for M(c) and M(d), but delivery, links, randomness and privacy use it as a PRF or an oracle too.

*The slice, and SHA-256.* [Bellare, Davis and Günther](https://eprint.iacr.org/2020/241) treat making several oracles from one. Idealizing some keys of a hash while a circuit computes it under others is our own heuristic. So is the use of SHA-256 in Theorem L1, where the analysis of the seal is also ours.

*The proof system.* Its folds rest on the proximity bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and [Jo](https://eprint.iacr.org/2026/891) shows that interleaving does not weaken such bounds. For list sizes and interleaving, we use Lemmas 1 and 2 of [our hiding proof over binary fields](../zero-knowledge/hiding-binary-iop.md). We follow patterns from the zerocheck of [Gruen](https://eprint.iacr.org/2024/108), from WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586), and from Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). The round-by-round analysis and the extractor are ours (Appendices G and H). We compute that the lanes' rounds err with probability below $2^{-162}$ (E.5).

*The rest.* That an approved payment is credited to its payee rests on ML-KEM-1024 (Theorem F′ of Appendix D). As in the base design, we assume honest proof of work, and a good random source in the device when it makes its seed and when it enrolls. We add that the FIPS 205 signature on firmware is unforgeable.

### B.6 Limits

The theorems need a conforming device, and a 256-bit seed that was made on it. They say nothing about shorter seeds, or seeds drawn by other firmware. Such a device keeps nothing but its seed, although a shared account also needs its description $\mathrm{ZA}$, or its members' written *banners* to rebuild it. Signed firmware that leaks stays loadable, and can undo a strike, until the devices are replaced. As in the base design, a host's files are not purely a cache, and its stored sessions now hold $\mathrm{vk}$ as well.

Form 0 has the simplest theorem and the least room. At $\mathrm{wa}=4$, a block carries $\lfloor 80/(2+\mathrm{wa})\rfloor$ payments: 13 of them, or 0.17 per second. That weight prices A's 94 kB at about the base design's 23 kB per unit (base F.5). Priced by the time to check it, at the rate of Au, which weighs 3, A would weigh 5 or 6, and a block would carry 11 or 10.

The theorems take the list $\mathrm{XK}$ and the text of $\mathrm{ver}$ as parameters. The bit counts use an estimate of the extractor's running time. The figures for hash form K are for the relations of the ladder's page, which [run outside the ledger](../../code/quantum-proofs/three-hash-ladder/). Theorem L1 leaves out transparent inputs, and the liveness of form 1 is open.

### B.7 The constraint checker

Hypothesis FC says that the circuits express the stated relations. Part of it is checked by [programs in Lean](../../lean/systems/sealed-cell-design/CircuitCheck/Soundness.lean), kept with the base design's, which read the matrices that the prototype exports. A checker looks up each *glue* constraint, of the kind that connects the blocks, and Lean proves what its acceptance implies for every assignment that meets the constraints. Those inside a block enter as Lean's copy of them. The theorems are in the namespace `SealedCell.Check`.

- `value_sound`: the public words are $\mathrm{St}$ of the root, with the circuit's id and rank, and the root is the fact of a cell that meets the relation of P. The theorem also serves the base design, and allows another root only if the circuit's entry in the registry has a trapdoor branch, which no entry here has.
- `region_sound`: the same for A with $1\le r\le 4$, whose root comes from a witness of the relation of [the flat authority proof](../signing/flat-authority-proof.md), with the chain, seats, slots and thresholds of E.3. For each check, the words of one of the region's checks hash to its $\mathrm{kd}$, and hold $\mathrm{msg}$, the context word $\mathrm{cx}$ of E.2 and the constant word.
- `tower_sound`: a step of the tower tests its children's ids and ranks, the facts under its root have witnesses in the model's sense (`Tw`, which gives true ones barring Col, by `Tw.sound`) if those under theirs do, and a program for their verifiers and the fold accepts. Its model, shared with the base design, also counts a preimage of $Z$ under that design's key td as a witness, and no circuit here calls td.

[The checkers accept](../../code/systems/standard-parts-design/circuit-checks/) P, A at $r=3$ and the tower's twelve circuits, in runs that read every glue constraint. These are compiled runs, which trust the compiler and the exporter. For P, [the kernel runs the checker](../../lean/systems/sealed-cell-design/README.md#checks-run-in-the-kernel) on the exported circuit (`value_built`). The checkers reject all 66 versions of P and A with one check deleted. The hypotheses of `value_sound` hold together on a toy circuit (base B.9), and no satisfying assignment is shown for A or for a step of the tower with children. The three are soundness theorems, and leave the following to other arguments.

- *The signatures.* The region's own constraints, 644 of A's 3,140 blocks, are those of Lemma KF and the tests of E.7. The prototype names the region's words that are the key, the context and the message.
- *The step from a proof's public words to its root,* which needs collision resistance under the key agg.
- *That this program is the verifier of Appendix G and the fold of B.3,* the deciding of accumulators, the evaluators, the one-layer seal, and the code that exports the matrices.

The Lean model of the ledger in base B.9 is for the base design's rules.

## Appendix C. Privacy

What can an observer learn from the bytes that honest wallets send? We replace the secret-dependent fields, one kind at a time, by values drawn from fixed distributions, and the leak is whatever remains. The proofs have to be simulated on the way, because no wallet has a witness once its commitments and nullifiers are random. The base design simulates them with a trapdoor. Our wallet proofs verify no other proofs, and we can simulate each by programming one call to a random oracle.

The rest follows Appendix C of the [base design](sealed-cell-design.md), which defines any symbol that we do not, and which builds on the cell design's [privacy theorem](../zero-knowledge/cell-privacy-theorem.md). The results are for hash form B and for the rules as C.8 reads them.

### C.1 Results

Theorem P of C.4 says that honest wallets' bytes show an observer, who may hold their addresses, only a stated list of things. This holds under restores, clones, rollbacks, reorganizations and reuse. The list includes which addresses share a scope. It covers bytes only, so when and whether a host acts is either the adversary's choice or a listed leak, and C.4 collects 13 further groups of leaks. There are four claims.

- (a) Wallets take on trust whatever chain data they are fed. Such a light wallet can be probed for whether it holds a nullifier that the adversary knows.
- (b) Wallets validate their data. This closes that leak, barring I3, the event that Theorem A of B.1 fails.
- (c) The observer sees only the chain (C.6).
- (d) This is (a) with every payment's plan chosen by the adversary.

Seals and towers are computed from the proofs that wallets send, so they are only post-processing (Lemma S of C.4). Claim (c) says more, because there only mined transactions count as sent. We prove it for bare proofs, and for one-layer seals and range seals from which no member was removed after sealing. For the tower, which hides its history only by witness indistinguishability, it is a sketch, and needs the folds to be complete. Claims (a) and (d) also hold for an adversary who queries the oracles in superposition, with larger terms (part (e) of Theorem P).

The theorem assumes the following, beside our lemmas on the proof system.

- *Two random oracles:* BLAKE2b, which no circuit computes, and one BLAKE3 call in each wallet proof. Keccak is the real function.
- *PRFs and hashes.* Keyed BLAKE3 is a PRF, and so is KMAC256, even beside the seed's other uses. No collision is found, and no output of BLAKE3 is much likelier than the average.
- *The KEM.* ML-KEM-1024 is correct, and pseudorandom under chosen-ciphertext attack. Appendix D carries this through our wrapper and its padding.
- *The setting.* Provers are complete, links between honest parties are ideal, corruptions are fixed in advance, and the game of C.3 captures all that wallets send or branch on (Assumption SYM).

No claim needs key privacy of ML-DSA, and only (b) and the list of leaks in (c) need its unforgeability. Unlike the base design, we need no trapdoor and no non-uniform advice, so the PRF and KEM assumptions are against uniform attackers. Nor do we need its term $`e_{\mathrm{coin}}`$ for seeded randomness, since our provers draw theirs from the BLAKE2b oracle.

The price is that one key of BLAKE3 for each shape is ideal, beside related keys that are not. So every claim of Theorem P reaches the real BLAKE3 only by a use of the random-oracle heuristic (Heuristic LZ of C.4). Theorem L of C.6 avoids this one, for a different heuristic. We have no count of bits for the whole bound. Its PRF term alone, over about $2^{43}$ keys, leaves 84 bits if BLAKE3 is credited with just its 128-bit target (C.7).

### C.2 Model and zero knowledge

Throughout, $p=2^{-256}$. The adversary makes $T_1$ queries before the challenger's last step and $T$ in all, at depth $D$, and the challenger makes $l$ calls, those of its two symbolic runs (C.3) included. There are two oracles.

- $B$ is BLAKE2b under the specification's parameter blocks: those of $\mathrm{H2}$, $G$, $F$, $\mathrm{Ex}$, $\alpha$, $\mathrm{B2}$ and the prover's randomness. No relation evaluates it.
- $O$ is keyed BLAKE3 on 80 bytes under $K_z$, the key of one step in the transcript of P or of A. The key is fixed by the shape, the rank 0, the registry and the step. Neither P nor A evaluates $O$ (condition E1 of C.8), though the relations of seals and towers do.

All other calls of BLAKE3 are real, as are Keccak and SHA-2. We write $\mathrm{X0}$ for $\mathrm{XK}(\mathrm{seed})$, the whole list of outputs of the other calls on the seed (A.1). These call neither oracle. A game marked [h] has the real BLAKE3 in place of $O$.

**Why one call is enough.** Our proofs end much as a Schnorr proof does. The protocol (Appendix G) is that of Appendix F of the page on [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), with the two lanes added and eight rounds in its linear check. Its challenges and claims lie in $\mathrm{GF}(2^{192})$, so adding is the same as subtracting.

The prover lays out its witness as a table, in which every row begins with a *zone* of random words, and it draws a uniform mask. It encodes the rows and the mask with a Reed–Solomon code, and commits to them in one *sealed tree*, each of whose $N$ salted leaves holds one position of all the encodings. Masked sumchecks then merge all the constraints into a single linear claim,

```math
\langle f_W,\Omega'\rangle+\langle G,\Xi\rangle=\theta.
```

Here $f_W$ is a random combination of the rows, $G$ is the mask, and the verifier knows $\Omega'$, $\Xi$ and $\theta$. The prover sends the two cross terms, $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$. It gets a challenge $\lambda$, and blends table and mask into $f_1=f_W+\lambda G$. With $\Omega_1=\lambda\Omega'+\Xi$, the claim becomes

```math
\langle f_1,\Omega_1\rangle=e_0+\lambda\theta+\lambda^2e_2.
```

The rest of the proof, its *tail*, shows that this holds and that $f_1$ agrees with a few opened leaves of the tree.

Barring a lucky challenge, an invalid table makes the first claim false, and so the last. But a prover who knew $\lambda$ in advance could simply solve the last equation for $e_0$. That is our simulator. The challenge $\lambda$ is the first 24 bytes of $O(\mathrm{st},e_0,e_2)$, where $\mathrm{st}$ is the transcript's state, so the simulator picks the answer first and programs that one point. Since $e_0$ and $e_2$ give the point 384 random bits, the adversary is unlikely to have asked for it before.

Let $\mathcal{P}(x,w)$ be the real prover. For each shape, fix a public table $W^{+}$: for P it spends two dummies, and for A it has signatures by a throwaway key at $\mathrm{cov}=0$. Let $`\mathcal{P}^{*}(x;\lambda)`$ be the prover that runs on $W^{+}$, with the statement $x$ in the transcript, and sends $e_0:=\langle f_1,\Omega_1\rangle+\lambda\theta+\lambda^2e_2$.

We call the challenges up to $\lambda$ *good* if they meet the nondegeneracy conditions for hiding in G.5. Among these, $\lambda\ne 0$, and $\Omega'$ is nonzero at a fixed position $`p^{*}`$ in the zone. The prover abandons an attempt whose challenges are not good. That rule and the tests that the pads fit are part of condition E2 of C.8, which we assume.

**Lemma V (the view is uniform).** Fix good challenges, and take any table whose constant words are right. Let $u$ consist of all the clear messages before the tail, except $e_0$, $e_2$ and the product lane's slot value $\tilde{s}$, together with $\phi=\langle f_W,\Omega'\rangle$, the vector $f_1$ and the encoded rows' entries in the opened leaves. Then $u$ is uniform, over the zone and the mask. The value $e_2$, the encoded mask's entries in the opened leaves and, with least nonces, the tail apart from the sealed tree's salts and digests are functions of $u$ and the challenges, and $\tilde{s}$ is a function of earlier challenges. If the table is a witness for $x$, then $e_0$ is given by the formula of $`\mathcal{P}^{*}`$. Finally, each committed symbol is uniform, which is condition (U) in Appendix A of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md).

*Proof.* This is the lemma on hiding with lanes in G.5, which extends Theorem F.2 of that page and Theorem 2 of the page on [the product lane](../signing/product-lane-signature-proof.md). It cuts the randomness and the outputs into ordered blocks, such that each block of outputs is an onto additive function of randomness that no earlier block reads, plus a term free of it. Validity of the table is used only for $e_0$. ∎

So for any witness $w$ of $x$, the provers $\mathcal{P}(x,w)$ and $`\mathcal{P}^{*}(x;\lambda)`$ give the same probability to each good view with challenge $\lambda$. Also, the pair $(e_0,e_2)$ is uniform given the earlier messages. This is because $`\Omega_1[p^{*}]\ne 0`$ makes the map $(f_1,\phi)\mapsto(\langle f_1,\Omega_1\rangle,e_2)$ onto, and the earlier rounds do not depend on $\lambda$.

**Theorem Z (zero knowledge by programming one call).** Let $O$ be a random oracle, and let the other hashes be any functions. In each attempt, $\mathrm{Sim}(x)$ draws 32 bytes $y$, takes $\lambda$ from $y$, runs $`\mathcal{P}^{*}(x;\lambda)`$, and sets $O(\mathrm{st},e_0,e_2):=y$ if the earlier challenges are good. Suppose that provers have true randomness and make $n_A$ attempts in all. Then an adversary with unlimited computation, classical or quantum, tells real proofs from simulated ones with advantage

```math
z\le\epsilon+\mathrm{rp}+n_A\,2^{-192}+n_A^2\,2^{-384},\qquad\epsilon=\sqrt{2n_ANp},\qquad\mathrm{rp}=n_A\big(\sqrt{q\,2^{-384}}+q\,2^{-385}\big),
```

where $q=T_1+l$. For classical queries, $`\mathrm{rp}=n_A\,q\,2^{-384}`$.

*Proof.*

1. Fix $O$. As in Theorem C.1 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), we may draw the leaves' digests from their ideal distributions, which ignore the table, at a cost of $\epsilon/2$. The challenges now follow a strategy whose randomness is independent of the prover's.
2. In each attempt, sample the rounds before $(e_0,e_2)$. If their challenges are good, then by Lemma V the input $(\mathrm{st},e_0,e_2)$ takes any one value with probability at most $2^{-384}$. Sampling it makes no call to $O$.
3. Write a fresh $y$ at that input. By the adaptive reprogramming theorem of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361), with the prover's randomness as side information, this costs $\mathrm{rp}$, and only earlier queries count. Halt if $\lambda=0$ or if a point is written twice, which gives the last two terms.
4. Now $y$ may be drawn first, as part of the strategy's randomness. The attempt's record and the written point are functions of that randomness and of the view. So Lemma V, with Lemma 1 of the page on re-proofs, lets us swap $\mathcal{P}$ for $`\mathcal{P}^{*}`$.
5. Undo step 1 for $`\mathcal{P}^{*}`$, with $O$ and every $y$ fixed, at a cost of $\epsilon/2$. Retries, grinding and the wallet's tests of its output read only the record. (These tests are Check and *Fit*, the direct run of the in-circuit verifier.) ∎

The bound of Theorem P pays $z$ twice. At the counts of C.7, that comes to $2^{-94}$ from $\epsilon$, and $2^{-108}$ from reprogramming, or $2^{-262}$ classically. G.9 runs the simulator.

[Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove zero knowledge for hash-based proofs with the whole hash as a programmable oracle, and [Xie et al.](https://eprint.iacr.org/2019/317) mask by a random combination. For hash form K, Theorem 3 of [the three-hash ladder](../quantum-proofs/three-hash-ladder.md) simulates P by programming its leaves.

**Simulating without an oracle.** If the simulator need not be efficient, it can do without programming. It publishes random digests, and decides what they were digests of only when a leaf is opened. A leaf with content $u$ is hashed as $(u+\mathsf{T}s,s)$, where $s$ is a 64-byte salt and $\mathsf{T}$ is a public linear map drawn for each attempt. Let the *salt sampler* $\mathrm{kap}(\mathsf{T},u,d)$ return a uniform $s$ for which that hash is $d$, or any $s$ if there is none.

**Lemma D (any hash).** With true randomness and any hash, the objects are jointly within $\epsilon/2$ of draws from distributions $\mathsf{D}(x)$ that are defined for all $x$. Sampling $\mathsf{D}(x)$ takes one call of $\mathrm{kap}$ for each opened leaf of each attempt.

*Proof.* Draw $\mathsf{T}$, and digests of uniform strings. By Lemma V, draw uniform messages under the real challenges, and $f_1$ subject to its one equation, and compute the tail. In the opened leaves, draw the encoded rows' entries uniformly, solve for the mask's, and get the salts from $\mathrm{kap}$. This is the ideal record in the proofs of Theorems 3 and C.1 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). ∎

Why not simulate efficiently with the real BLAKE3? A simulator that made accepted proofs for every $x$, false ones included, would be a forger. And witness indistinguishability alone does not hide which note was spent. So we know two ways to reach the PRF and KEM assumptions without a trapdoor. Theorem P takes $O$ as ideal and uses Theorem Z. Theorem L uses Lemma D, and takes those assumptions against attackers who may call $\mathrm{kap}$, which is a heuristic too. We prove nothing between these two models. In hash form K we expect the second way to need that Keccak is a PRF beside $\mathrm{kap}$, and no random-oracle heuristic for $O$, but that is only a sketch.

**No refusal depends on a secret.** Simulated proofs always succeed, so real ones must not fail for private reasons.

**Lemma Fit.** Assume KC, that device rules A1 to A5 pass, and that values are in the specification's ranges. Then no step of a wallet is refused on private data, unless all 8 attempts to prove or to sign fail, which the term $\mathrm{ab}$ below counts.

*Proof.* By rule A2 every action is under a policy of a ref. The refs are one shared account, with $t\le\mathrm{rv}\le r$, or at most $\min(4,r)$ single accounts, with $t=1$, so the thresholds of the distinct policies add up to at most $r$. Repeats fill the remaining checks (Lemma I′ of B.1), and by KC every signature that passes Verify outside $\mathrm{Out}$ has a witness. The digest $R$ has 32 slots, paths have a fixed depth, and the running sum of values stays within $2^{58}$ of $2^{62}$. ∎

**What we ask of the signer (S0).** The key $\mathrm{vk}$ and its digest $\mathrm{kd}$ are functions of $\xi$, and $\xi$ and $\mathrm{uw}$ are values of $\mathrm{Ks}$ under the seed. A signature is a function of $(\xi,\mathrm{msg},\mathrm{rnd})$. Released signatures verify, and lie outside $\mathrm{Out}$. Nothing else is asked of ML-DSA.

**Time (CLK).** The model makes time an argument of commands, so it supposes that running times show nothing. The specification meets this for the scan, for the sequence of calls in P and A, and for a KEM trial, apart from the sampling of ML-KEM's public matrix. (A trial's work also varies if two scopes pass, which takes a guessed tag or the detection key $\mathrm{dt}$.) It does not meet it for Sign's loop, for grinding or for the number of approvals. KeyGen before approval meets it only if the device pads its time (condition E12 of C.8). The model also has ideal links, no faults, one registry and one build, and fresh ENROL nonces. Whether a key is shown to the adversary is decided when the key is made.

**The other terms of the bound.** Commitments hide by Lemma CH of base C.2. Let $D_g$ be the distribution of $`\mathrm{KH}_g`$ on 128 uniform bytes, for $g$ among cm, pk, ow, pol, rk, lk and nf. For each $g$, sum a commitment's $\chi^2$ divergence from $D_g$ over all messages. The lemma says that this sum is at most $p$, on average over the constants $\alpha$. Let $S$ be the largest such sum, let $\mu$ be the largest probability of one output under any $D_g$, and put $g'=16(\mu+\sqrt{\mu S})+2^{-235}$.

| Term | Meaning |
|-|-|
| $\mathrm{PRF}$ | In this appendix, the multi-key advantage against BLAKE3's keyed hash and XOF, on 33 bytes |
| $`\mathrm{PRF}_K`$; $\mathrm{PRF}^{+}$ | The multi-key advantage against KMAC256; the same, given $\mathrm{X0}$ |
| SIV; Gam | From the cell design's [privacy theorem](../zero-knowledge/cell-privacy-theorem.md): the memo's encryption, whose 16-byte tag costs $2^{-128}$ for each altered memo; the lemma that at most a share $g'$ of note keys or seeds opens a given output |
| $`e_{\mathrm{DK}}`$ | The advantage in the game of Theorem A of Appendix D, with the real ML-KEM. For padded KS, it includes $n2^{-182.5}$ for $n$ ciphertexts |
| $\mathrm{fil}$ | The probability that a filler ciphertext, made by Fill, passes Dec |
| $\mathrm{col}$ | The event that the challenger's values show a collision of $\mathrm{KH}$, $B$, SHAKE256 or headers |
| $`P_{\mathrm{sig}}`$ | The probability that two $\xi$ share a $\mathrm{kd}$, that an upgrade word equals another or a $\mathrm{kd}$, that two differently named signatures are equal, or that a $\mathrm{vk}$ of the adversary's gives an unsent $\mathrm{kd}$ |
| $`P_{\mathrm{obj}}`$ | The probability that two seeds give one object |
| $\mathrm{ab}$ | The probability that proving or signing, with a hidden seed, fails all 8 attempts |

The KEM's game has the oracles Issue, Chal and Dec. In its ideal world, a challenge ciphertext is distributed as a filler and its note key is uniform. Scopes are uniform, with one real key each. A challenge passes only at its owner, and anything else is decided by one test for each issued address, which does not read who owns it.

Dec returns the note seed, which we write as $\mathrm{nq}=F(\mu_s;\text{ks.n},\mathrm{ad})$, where $\mu_s$ is the payer's seed. The ideal world does not read it for challenges. The note key is $\mathrm{Note}(\mathrm{nq})=F(\mathrm{nq};\text{ks.k},\mathrm{ad},d,\mathrm{pk})$. As in the base design, $\mathrm{dk}$ is the address key, $\mathrm{sak}$ is the host's account key, and $\mathrm{pak}$ and $\mathrm{aak}$ let a delegate prove P and A. A host's *hedge key* is the key that it mixes into its randomness.

### C.3 The game PRIV

The challenger holds the honest seeds, devices and hosts, and a secret bit $\beta$. The adversary sends commands in pairs, one for each of two *sides*, and the challenger runs the one on side $\beta$. The advantage $\mathrm{Adv}$ is the difference that $\beta$ makes to the probability that the adversary outputs 1.

Some pairs must be refused, since a transaction of one cell plainly differs from one of two. Rather than list them, we let the challenger work them out. It also runs both sides *symbolically*, with a formal symbol, or *serial*, in place of each random value and each hash of a hidden key. Every message is then a *term*, built from serials and known strings. A pair is allowed if the two sides succeed or fail together and send the same terms, up to one renaming of serials that holds for the whole game.

For example, let one side spend a note of Alice's and the other a note of Bob's. Each sends a nullifier that has not been seen before, so the renaming can match them. Now let both transactions be dropped, and let Alice try again with the same note while Bob uses another. One side repeats a serial and the other sends a new one, so the pair is refused. We have found a leak: a retry shows that it reuses a note. Theorem P will say that the real bytes show no more than these patterns do.

The rules are those of base C.3, without joint sessions and with A for Au. We go through them in order, and for the longest lists we give only what changes.

**Commands.**

- Seed, Enrol, Account, Host and Addr set up wallets, and an address may be *handed* to the adversary or not. Feed gives a host chain data, drops and reorganizations included, and Scan reads it. Restore, Clone, Rollback, Lose and Crash disturb a host's state, and Idle does nothing.
- Build, Mint, Log (wallet rule W2), Share, Approve, ProveP, ProveA and Bump make a payment, and a *build* is what one Build makes. Release sends any of its cell fields, P and A, to the adversary or over an honest link. A re-offer under relay rule R6 is a Release to the same node.
- Delegate hands out the proving of a P or of A, and Accept takes an object back. Attest and Disclose serve disclosure proofs.
- Merge makes a tower step, a seal or a range seal. Its children count as sent. So does the maker's seed, which is a serial named by all the arguments, and whose calls are left open.
- Tell gives the adversary any predicate of the plaintext, the sent choices and the sent strings in a host's result.

Users' acts and all times are arguments of the commands. Chains, mempools, paths, plans and objects are the adversary's strings, common to both sides, and need not be valid. Randomness is fresh, or replayed from hidden randomness in the same role, or chosen by the adversary. This holds for the builder's $z$, the prover's $z'$, the operating system's bytes and the device's draws.

**Choices.** Three random *choices* are given away: the order of a build's actions, the scope of an address, and the seats of an account's members. As in the cell design's [privacy theorem](../zero-knowledge/cell-privacy-theorem.md), each is coupled across the sides, with its true distributions as marginals, and is sent. The order goes when the build is *first sent*, that is, when any term of it is, and no test reads it earlier. Seats go at Enrol if all the members' seeds are hidden. Otherwise the digests $\mathrm{kd}$ go then, and are ordered as strings.

**Keys.** To model corruption, a side may mark a key as *shown* when it is first made, and the adversary gets it. A build's shown keys go when it is first sent, with their subterms if the call that made them is open, and so do its open ciphertexts. The value $\mathrm{X0}$ is shown at Seed, without the seed.

To the base design's out-of-circuit keys we add $\xi$, $\mathrm{rnd}$, link keys, proof seeds, the KEM seed $\mathrm{sd}$ and the scopes' seeds $F(\mathrm{sd};\text{ks.key},j)$. None of these may be marked alone. Nor may the prover's hedge $G(\mathrm{prove};\ldots)$, the build's seed $r$ and digest $V$, or the keys $\mathrm{kn}$ and $\mathrm{ck}$. The value $\mathrm{fs}$ is a key only if it is nonzero, and the account's name $\mathrm{acc}$ can be hidden, as $\mathrm{pol}$ can. The payer's seed $\mu_s$ is shown together with $\mathrm{nq}$, which is more than the detection key really gives. In the game, $\mathrm{aak}$ holds $t$, the policy's mask, and all members' $\mathrm{kd}$, $\mathrm{uw}$, leaf preimages and $\mathrm{vk}$.

A call is *closed*, and its output is a serial, if a direct argument is a hidden out-of-circuit key. For $\mathrm{Ks}$ only its key counts, and the fields of $\mathrm{ZA}$ count as direct arguments of $\mathrm{vs}$, $\mathrm{acc}$ and $V$. The calls below are closed too, and all others are *open*.

- A keyed call under a hidden key, and $\mathrm{Com}$ with a hidden mask.
- $\mathrm{Note}$ with $\mathrm{nq}$ or $\mathrm{pk}$ hidden, $\mathrm{fp}$ with $\mathrm{pk}$ hidden, $F(k;\mathrm{bl},\mathrm{ow})$ with $\mathrm{ow}$ hidden, and Enc with $\mu_s$ and $\mathrm{dt}$ hidden.
- The *early digests*. These are the transaction's $\mathrm{B2}$ digests that base C.3 lists, such as the txid and $m$, while they lie above a closed $\mathrm{cm}$, $\mathrm{rk}$ or $\mathrm{out}$ that has not been sent.

**Rule X (what showing brings).** Chosen randomness is shown, and so is a key that an open call outputs. Other outputs of open calls are open terms. These include the plain digests, now with $\mathrm{St}$ among them, and an open $V$, which is sent only under an open $r$. Sending an open term sends its subterms, and the challenger refuses if one is an unmarked key. The exceptions are a closed $\xi$, $\mathrm{rnd}$, scope seed or filler's randomness, which are compared as serials.

The base design's list of what each key *brings* with it stands. For instance, each level of the key chain brings those below it, and Delegate needs the whole witness shown. For A, that is $\mathrm{aak}$, the signatures, the class $k$ and the mask of every $`\mathrm{rk}_i`$. We add four items.

- A seed brings its device's draws and $z$.
- A signature made for A brings $\mathrm{aak}$, and so does a member's seed or a Share to the adversary.
- If the incoming scan In accepts a pair (label, $\mathrm{cm}$) that the challenger did not build, at an address that is handed or whose $\mathrm{pk}$ is open, then its $\mathrm{nq}$, note key and $\mathrm{rcm}$ are shown.
- An address's shown $\mathrm{pk}$ brings the address, and a brought address counts as handed.

As before, an object whose seed is open needs its witness shown, and the command that makes it sends that witness. It is an open term, and skips steps 3 and 4 of the proof. An Approve under a shown seed sends $\mathrm{msg}$. An account is *closed* if its description $\mathrm{ZA}$ is hidden. Only the challenger's hosts name such an account to a device, on their own builds, and the adversary uses other paths.

**Rule Gt** is unchanged. It concerns the *gates*, the commitments that a fee bump opens. If a term over $`\mathrm{lk}_0`$ is first sent on both sides in one accepted pair, the two builds are paired, and each gate whose amount is equal on both sides has its seed sent then. Otherwise the gates stay hidden, and the challenger refuses Bump and the release of cell 0.

**Names.** Two serials are the same just when they have the same *name*, in which open arguments, such as a diversifier under a shown $\mathrm{dk}$, appear by value. Table C1 of base C.3 says what closes each serial and what names it. What it says of keys derived from the seed, signing randomness, memos, joint nonces and proof seeds gives way to these lines.

| Serial | Closed by | Name |
|-|-|-|
| $\xi$, $\mathrm{uw}$, $\mathrm{ck}$, $\mathrm{vb}$, $\mathrm{hk}$, $\mathrm{X0}$, nonces | The seed | Its input |
| $\mathrm{rnd}$ | $\mathrm{ck}$ | Its input, with one name for all attempts |
| A key tree's fillers; $\mathrm{acc}$ | $\mathrm{vs}$; a $\mathrm{vb}$ | The account |
| A link key | $\mathrm{vs}$ | Its input |
| $\mu_s$ | $\mathrm{ovk}$ or $\mathrm{fs}$ | The label $\mathrm{ad}$ |
| The memo key $\mathrm{km}$; the memo $\mathrm{mem}$ | The note key; $\mathrm{km}$ | The label |
| $G(\mathrm{prove};\ldots)$ | $z'$ or a hedge key | All its arguments |
| A proof seed | System bytes or $G(\mathrm{prove};\ldots)$ | All its arguments, with the witness as terms |

**Tests.** Wallets branch on their data, so the symbolic run $`\mathrm{Sym}_\beta`$ of side $\beta$ has to decide those branches from terms. A string equal to a sent serial is that term. An object is the name of its seed with the term $(\mathrm{id},\mathrm{root})$, and *listed* means built by the challenger. There are five tests.

- **Z1, trial decryption.** On the challenger's unsent data a trial goes by terms, and otherwise shown keys run it. The scans for own outputs (Own) and outgoing payments (Out) are decided as in the base design, and In as below. A note that opens, unless it is a mint, must then have $\mathrm{amt}\le v$. A memo under a hidden key can be read just when it is listed.
- **Z2, whether a nullifier or txid occurs.** This goes by terms on the challenger's unsent data, and by strings if the value is sent or open. Otherwise the answer is no. The same holds for $\mathrm{vb}$ and for link tags. An Accept or Share of the adversary's object or signature counts as sending the root or $\mathrm{msg}$ with which it is compared.
- **Z3, equality** of inputs, ids and txids goes by terms.
- **Z4, the wallet's own decisions** read only plaintext, choices, strings, verdicts and its log. They cover ranges, heights, pinned blocks, fees, the choice and fit of inputs, device rules A1 to A5, whether a log entry is live, and waits.
- **Z5, verification** is open. It covers Check, Fit, ids, roots, fee tokens, paths, Verify, the set $\mathrm{Out}$, and whether $\mathrm{vk}$ gives the leaf, which the adversary's $\mathrm{vk}$ never does for an unsent $\mathrm{kd}$. On any host, an unsent object or signature of the challenger's passes just when $(\mathrm{id},\mathrm{root})$ or $(\mathrm{kd},\mathrm{msg})$ match as terms (E10).

The rule for In changes because Dec now returns a list. A host whose $\mathrm{dt}$ is shown runs Dec on the strings, and Open at each returned $d$ whose $\mathrm{pk}$ is open. For the rest, first take a listed label whose note key is hidden. Let the ciphertext be the listed one if the owner's $\mathrm{dt}$ is hidden, or one on which Dec returns the listed $(d,\mathrm{nq})$ if it is shown. Then the owner accepts just when $(\mathrm{cm},\mathrm{hdr})$ are the listed ones, and others reject. Everyone rejects a listed filler. In any other case, such as the adversary's own cells, each entry of Dec's list gets the verdicts of Dec and Open at each handed address, which go to that address's owner. A hidden $\mathrm{pk}$ rejects.

**Assumption SYM.** Hosts and devices branch on nothing else. They put serials in order only once these are sent, or as arguments (the $\mathrm{kd}$, the nonces, and the policies in the prover's canonical list). The least member of a set goes by position, and the oldest log entry by step. Every value sent is described by its term, and Rule X omits no key.

**EQ (which pairs are allowed).** The challenger refuses a pair unless the two sides' success bits and patterns agree, up to one bijection of serials for the whole game that preserves their distributions. Lists go in the command's order, and some things count as sent although they are not.

- A Release or Mint, whether or not it succeeds, sends the build's shown keys, $\mathrm{rk}$ if $\mathrm{chg}$ is shown, and the ciphertext if it is open, so that In then reads strings.
- A $\mathrm{cm}$ sends its $\mathrm{hdr}$, and the digest of a ciphertext or memo sends it. A Merge sends its txids, and a Feed of evidence or objects sends the bodies that they name.
- An early digest stays a serial, and is sent again with any field below it. It is an open term once all the keys in its input are sent.

**LIM (the counts).** Over both sides there are at most $n$ each of cells (a mint counts as one), builds, addresses (issued or accepted by Dec) and outputs supplied by the adversary (a listed output counts as one when it is fed under a leaf that its build does not give). There are $4n$ released objects, and so $n_A=32n$ attempts to prove. Further, $n_s\ge 8n$ bounds the steps, seeds and signatures together, $U$ the seeds and accounts, $q$ the trials, and $B_c$ the times that the proof closes part of an oracle. There are $P_N$ pairs of an unsent serial and a value tested against it. As in the cell design, $q_m$ counts altered memos, $P_d$ pairs of diversifiers in one account of which one is closed, and $P_i$ pairs of a closed account's index and another shared path.

**The two readings.** In reading (a), the symbolic run reads whatever it is fed. In reading (b), data that fail the consensus rules C0 to C5, or whose evidence fails, are dropped. There, sending a signature or an object on $m_k$ also sends $m$, and the bijection must map nullifiers of closed accounts to each other. The symbolic run ignores such a nullifier if it is *out of place*, that is, not in its listed cell under an $m$ so sent, whatever the pinned blocks.

**The game PRIV+.** Seals and towers verify wallet proofs inside circuits, so they compute $O$, and in a game that contains them $O$ cannot be an oracle. PRIV+ hands that work to the adversary. Its Merge only sends the children, the maker's randomness and the txids. Each seal, range seal or tower object that is fed to a host comes with the adversary's table of verdicts, one for each statement and common to both sides. The host silently reads this table in place of its check or its cached pass. The *halting game* is PRIV+ under reading (a) with four changes. The challenger drops invalid data, by tests Z2, Z4 and Z5. Sending a signature or an object on $m_k$ sends $m$. The bijection maps nullifiers of closed accounts to each other. And the game halts as soon as either symbolic run finds such a nullifier out of place in valid data.

### C.4 The theorem and the leak

Two costs recur. The first is that of treating hidden keys as unknown to the adversary, when a query can aim at $v$ of them and hits each with probability $p'$. The second is that of replacing $N$ commitments by draws that ignore their contents.

```math
K(v;p')=(T+T_1+l)\,v\,p'+2B_c(B_c+l)\,p',\qquad C(N)=\sqrt{N\,2^{-257}}.
```

We write $K(v)$ for $K(v;p)$. The derivations from the seed cost $`e_K=\mathrm{PRF}^{+}+\mathrm{PRF}_K`$, and an enrollment that reaches the path of a closed shared account costs $`\mathrm{enr}=(T_1+2n_s)\,Up`$. Against quantum queries, $K$ becomes

```math
K^{\mathrm q}(v;p')=2\sqrt{DTvp'}+B_c\sqrt{4T_1p'}+l\,v\,p'+2B_c(B_c+l)\,p'.
```

**Theorem P (privacy of bytes).** Take the model of C.2, with KC, SYM and the conditions of C.8, and an adversary within LIM, classical in (a) and (d). Let

```math
\begin{aligned}\delta={}&e_K+K(n_s)+\mathrm{enr}+\mathrm{col}+n_s\,\mathrm{ab}+K(n_A;p^2)+z+e_{\mathrm{DK}}+K(3n)+C(9n)\\&+C(10n)+2K(2n;\mu)+C(3n)+2\,\mathrm{PRF}+C(9n)+g,\end{aligned}
```

where $z$ is the bound of Theorem Z, and $g$ collects the accidents in which a test passes or two values meet:

```math
g=(P_N+3q+1)\,g'+q\,\mathrm{fil}+(P_d+q_m)\,2^{-128}+P_i\,p+n^2p+P_{\mathrm{sig}}+P_{\mathrm{obj}}.
```

- (a) In PRIV+ under reading (a), and in the halting game, $\mathrm{Adv}\le 2(\mathrm{col}+\delta)$, and the challenger departs from $`\mathrm{Sym}_\beta`$ with probability at most $\delta$. In the halting game, a *departure* also includes that the two symbolic runs find different nullifiers out of place.
- (d) The same holds if the adversary gives each payment's plan, as the fields of $V$. The order of actions is still drawn from $r$.
- (e) Both hold for a quantum adversary, with every probability taken against such adversaries, and every advantage against quantum algorithms that also run the challenger and simulate the oracles, which takes about $4(T+l)^2$ multiplications more. Each $K$ becomes $K^{\mathrm q}$, except that $K^{\mathrm q}(4n;\mu)+2C(3n)$ replaces one $K(2n;\mu)$ and $C(3n)$, and $\mathrm{enr}$ becomes $`(2T_1+3n_s)^2\,Up`$.

SYM is a hypothesis on hosts and devices, which we take from the rules as they are written. The terms $\mathrm{PRF}$, $\mu$ and $e_K$ are assumptions on BLAKE3 and KMAC256, and $`e_{\mathrm{DK}}`$ holds those on ML-KEM.

The proof is in C.5. To get from there to the real system we take two steps, in this order: put BLAKE3 in place of $O$, and then put back the seals.

**Heuristic LZ.** The claims of Theorem P hold in PRIV+[h].

This treats BLAKE3 as ideal under one key while circuits compute it under others, which is our own reading of domain separation (B.5). We need it for as long as anyone keeps the proofs.

**Lemma S (seals are post-processing).** Each adversary in PRIV[h] gives one in PRIV+[h] with the same advantage, barring col, whose queries include the calls to $B$ of Merge and of the verdicts. So given LZ, claims (a) and (d) hold in PRIV[h], with those calls counted in $T_1$ and $T$. Claim (b) is that under reading (b) the bound grows by $\delta+\mathrm{I3}[h]$. The last term is the probability that spend authority fails for a closed account at $T_1+l$ queries, and Appendix B bounds it, from unforgeability and its own uses of the heuristic.

*Proof.* The output of Merge is a public function of what it sends in PRIV+. A fed string and the bodies that it names, which count as sent, fix its statement. So the new adversary can compute the verdict when it feeds the string, and caches return the same bit unless col occurs.

For (b), the same argument takes an adversary under reading (b) to PRIV+[h]. Until the halt, that game is the halting game, so the probability of an output in one world exceeds that in the other by at most the bound of (a) plus the probability of a halt in the first. In world $\beta$, put the hosts inside the forger. It takes every branch and success bit from $`\mathrm{Sym}_\beta`$, and runs a proving step or a device call only when a sent value first needs it. Each such step is a function of its arguments and its randomness, so until the first departure the forger sends exactly what the challenger does. It has $\mathrm{vk}$ and $\mathrm{X0}$, as in game MU of B.1, and makes the transparent signatures itself. So a device signs only when a signature or an object on $m_k$ is sent, which sends $m$. Every approval follows a Build, and $m$ fixes the cell. So barring a departure, a halt is one that $`\mathrm{Sym}_\beta`$ finds, and then it is the event I3. All objects in that game are real, so nothing is extracted beside a simulated proof. ∎

Form 0 has no seals, and there one model serves for all of (b). The challenger uses $K_z$ only as a black box, and Theorem Z holds whatever the other hashes are. So we may take all of the proof system's keys as the oracle, as Theorem L0 of B.2 does, and a departure and I3 are then events of one game.

It remains to say in plain terms what the patterns show. Here $c$ is the number of cells, $h$ the signed height, $e$ the fee exponent and $j$ the *rung*, which says how far the fee was bumped. A wallet normally sets aside a *reserve* from which to pay for bumps.

**Leak (to an observer who holds addresses).** Under reading (b), with only addresses shown, EQ compares L1 to L9.

- **L1, public fields.** These are $c$, $e$, $h$, $j$, the root and pinned blocks, the values of mints, and the transparent items, along with which seed and account index each of their keys belongs to. A transparent input shows that action 0 belongs to that single account, with $k=0$. Also public are what is released to whom at which command, and an attestation's kind, subject and height.
- **L2, success bits** that the adversary sees, and the answers to Tell. They show whether funds cover the payment and the reserve, whether the inputs fit, and whether device rules A1 to A5 pass, with $k\le\mathrm{kmax}$. They show the refusals and waits of wallet rules W1 to W3, any other stop, a need to read whole bodies (scan level B), and that an input was change mined at another rung.
  - A bump shows that the reserve was set aside and the session kept. After a Crash, a release or bump shows whether the payer keeps a record of the payment, and a re-offer under relay rule R6 fails.
  - A payer's disclosure proof shows that the spent note is on record or a dummy. A proof on a fed root shows that all inputs of nonzero value lie under it. The fact $b$ under a changed pinned block shows another class or another approval.
- **L3, repeats.** A nullifier repeats just when its note's leaf does, so a retry or a race shows the real inputs and their positions. Repeats also show in $m$, in an address proof's nullifier under one challenge, and in the KEM key of addresses that share a scope. A diversifier repeats just when its account, mode and argument do, and numbered and default ones use no randomness. Under chosen or replayed randomness, a build repeats just when $z$, the hedge keys and the whole input of $V$ do, and delays repeat likewise.
- **L4, payments to the adversary,** with their value, text and cell's core, when the build is first sent.
- **L5, reads:** a host's ranges of blocks, from its least cache record on, its scan level, and whether it reads the mempool.
- **L6, what the rules imply:** the threshold is at most the number $r$ of signature checks, and all inputs belong to one seed or to one shared account.
- **L7, equal bytes.** An object or a signature repeats just when all the arguments of its seed, or of $\mathrm{rnd}$, do. The witness is one of a seed's arguments. So if a payment is made again with all randomness replayed, A can show whether the same members signed.
- **L8, merging:** which transactions are bare and which share a seal, its format, and which copy of an object a one-layer seal or an aggregate holds.
- **L9,** the distributions of the choices.

*Proof.* Every other field is a serial whose distribution is fixed by its position. Roots are functions of L1 and of those fields, and $b$ contains all three $m_k$. Names show only through equality, which is L3 and L7. ∎

Outside the game there is also **L10, the network.** The entry node sees a transaction's origin, relays' answers show what they hold, witnesses are named by block, and the number and ends of members' links are visible.

Suppose that only addresses are shown, that every build, address and step has some fresh randomness, and that the adversary is not a payee. Then the accounts, the notes' age and value, the payee, the memo and which inputs are dummies act only through L1, L2, L9 and repeated nullifiers. So do the threshold, the number of members, who signed, $k$ and $\mathrm{kmax}$, the time of approval, the order of proving, delegation and the cap on bumps.

Reading (a) applies to light hosts, and to history that a node skipped or took from a snapshot. It adds one more leak, which is whether a host holds a nullifier that the adversary knows. Lemma NI of C.5 fails there.

**Further leaks.** Some items above look harmless until one follows them through the wallet and relay rules, and others lie outside the game. These are the ones that we know of, and we do not show that the list is complete. The first twelve follow base C.5.

1. A bump shows that a user acted, kept the session and did not sweep the account. The reserve can raise $c$, and waiving it lets one bit of the balance be tested. A retry can show in $e$ or $j$.
2. With $g$ scopes, two addresses link with probability $1/g$, and a holder of $m$ addresses links a new one with probability $1-(1-1/g)^m$. At our $g=4$, that is 25% for one, 68% for four and 90% for eight.
3. L8 shows how a block was divided, and relays' answers show what they hold. If a host loses a log entry, its earlier try can hold up the repeat, which then expires or is mined late. Re-offers tie a wallet's transactions together at its entry node, and one that brings a transaction back names that node to a spy. In the base design's relay model, a cheap flood does this to 2–11% of payments (base F.10).
4. Refusals under rule W2 show co-signers an earlier try's expiry and fate. A retry on other notes, made as soon as its wait ends, has a height 96–104 blocks above the expired try's, or at least 216 if $k>0$ (base F.2). Inputs that a retry must reuse can raise $c$, and retries from shared or slow accounts wait.
5. Filling blocks at a fee above the top rung forces tries to expire, and the gap between the heights of two tries shows $k$.
6. The gap between $h$ and the mining height shows slow signers, a host that was off at block $h+10$, or a session resumed from disk or from a clone. It also shows post-dating, at a statistical distance of at least 0.14 (Proposition T of base C.8).
7. Proving again, or under a changed pinned block, gives the last two bits of L2.
8. Wallets at pruned nodes can be made to pause. Reads more than 1,280 blocks deep go to a full node, and a need for level B invites a read.
9. Purely transparent transactions and coinbase outputs are in the clear.
10. A delegate who proves A holds $\mathrm{vk}$, and links all the payments that it serves for an account. Slow proving pushes wallets to delegate, and slow scans push them to export $\mathrm{ivk}$. In forms 0 and 1, the habits of a delegate or an unusual prover, in its nonces and randomness, stay on chain.
11. A host that is fed a stale tip after a loss can show a spent nullifier beside fresh ones.
12. Proving takes no longer for a larger quorum. But the time taken by approvals, by refs and by Sign's loop varies, and it reaches the payee and the entry node through item 6. The deadlines of A.8 pad refs, KeyGen and Encaps. Without them CLK fails for these steps, and even a keyless host sees a time that depends on the account's path.
13. Members' links show their ends and their number. An active attacker with a copy of $\mathrm{ZA}$ reads them as they run, and learns the txid, plan, quorum, $k$ and $\mathrm{vk}$.

Also, a user who needs more than $r$ accounts must split the payment into several transactions, and that shows.

**What each key adds.** We read this table off Rule X and the names. A key that is shown after it was made opens its line for the past too, though the theorem does not cover that case.

| Shown | What it adds |
|-|-|
| Addresses | Shared scopes, and nothing else in bytes |
| The detection key $\mathrm{dt}$ | Arrivals and their diversifiers; their contents, at addresses whose $\mathrm{pk}$ is open |
| The incoming key $\mathrm{ivk}$ | Receipts, and the owner's commitment $\mathrm{ow}$ |
| The outgoing key $\mathrm{ovk}$ | Payments of which a record was kept |
| The change key $\mathrm{chg}$ | Own outputs, and so the cells built, the change and the cap; in a payer's proof, the input's value and whether it is a dummy |
| $\mathrm{pak}$ | $\mathrm{ow}$, and spends of notes whose $\mathrm{rcm}$ and $\mathrm{bl}$ are known. Not the threshold, the members or the kind of account |
| The full viewing key $\mathrm{fvk}$ | All activity except unrecorded payees. With several accounts, the home account sees the change, and payments beside dummies. The kind of account, its threshold and size, and $k$ show only through plans, choices, success bits, time and, if randomness is reused, the repeats of L3 and L7 (Lemma VK) |
| The account key $\mathrm{sak}$ | The same, with the threshold and size; to an active attacker, members' links as they run (A.6) |
| The witness of one P | For both inputs, $\mathrm{pak}$, $\mathrm{ow}$, the note, its position and address, and whether it is a dummy; the outputs and the payee's address; the root, the outflow, the running sums and the cap. Not $m$, the memo, keys above $\mathrm{pak}$, the threshold or $k$ |
| The witness of A | $\mathrm{aak}$, which in the game covers all members and not only the signers; the signers, $k$, $c$, every $`\mathrm{rk}_i`$ and every action's policy; the $m_k$, as serials. No note, value or nullifier before release |
| A co-signer's view | $\mathrm{ZA}$, the other signers' $\mathrm{vk}$, the plan, and the outcome of rule W2 |
| A hedge key, with the randomness | $V$, that build and its witnesses |

### C.5 Proof of Theorem P

We work from the seeds down to the wire. First the keys become uniform (steps 0 to 2). Then the proofs are simulated (steps 3 and 4), so that no prover reads a hidden witness. That frees us to replace the ciphertexts, commitments and nullifiers (steps 5 to 9). What is left is the symbolic run, which EQ makes the same on both sides (step 10).

The main tool is K3 of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). The *row* of a key is the set of inputs to $B$ under that key. K3 lets us *close* the row of a hidden key, or a single point, by answering the challenger from a private oracle there, and *release* it if the key is later sent. Its cost is the function $K$. We count all the output blocks of one input as one point.

**Lemma ML (hosts' memory).** Barring col, and whatever restores, clones, rollbacks, losses and crashes occur, a host's cache records are functions of its keys and of the chain up to some block hash. The rest of its state is the result of a subset of the steps, and the subset depends on no key. What it reads depends only on its birthday, height, tip and setting.

*Proof.* A cache record names a block hash, which fixes the chain up to it unless col occurs. Each step writes once. It writes a log entry, a sent bit or the greatest tip, makes or drops a session or a first node, lets entries leave by height, or loses RAM in a Crash. Restoring, copying or losing state only picks which of these writes survive, and reads no key. The claim on reads is the scan's rule in base A.6. ∎

We also take five lemmas from base C.6, without their clauses on masks of cells and peers. Lemma Hr says that a build's seeds are uniform for each name, and U1 that distinct builds have distinct labels. Lemma CC replaces commitments by draws, and VK limits what $\mathrm{fvk}$ shows. Lemma NI, which holds barring I3, limits how outsiders can steer a wallet's plans.

Each step bounds the change in the probability of every event on the adversary's view and the challenger's history, and a halt is such an event. The symbolic run reads no unsent value, except the ideal KEM's keys in Dec.

**Step 0, seeds,** at cost $e_K$. A hidden seed is read only by $\mathrm{Ks}$ and $\mathrm{XK}$ (E3). Replace $\mathrm{Ks}$ by a random function, first under the seed and then under $\mathrm{ck}$. Now $\mathrm{X0}$ is an independent draw from its own distribution. Since tags make the inputs injective, $\xi$, $\mathrm{uw}$, $\mathrm{rnd}$, $\mathrm{vb}$, $\mathrm{hk}$ and the nonces are uniform for each name.

**Step 1, out-of-circuit keys,** at cost $K(n_s)+\mathrm{enr}$. In one use of K3, close the row of each hidden key of $F$, and of each hidden $\mathrm{nk}$, $\mathrm{bl}$, $\mathrm{rcm}$ and mask seed, as it is made. This takes in the keys of own and dummy notes, but not yet those of payments. Nothing is closed under $\mathrm{dt}$, the keys below it, $\mu_s$ or a filler's randomness. Those calls, among them the ones that give $\mathrm{sd}$ and $\mathrm{sg}$, are left to step 5. Close as points the other calls that hold a hidden out-of-circuit key, and release a gate seed's row under Rule Gt. Halt if two keys or points meet, if an open call lands on a closed input, if a closed diversifier equals another of its account, if U1 fails, or if the adversary names a closed account's path. The halts that $K$ and $\mathrm{enr}$ do not cover are paid in $g$.

BLAKE3, the provers, the KEM, Sign and the wallets' branches read only values that key no such call. The keys are fresh randomness or outputs with distinct names. One tag meets at most $n_s$ keys, and the tag bl, for instance, meets $7n$. The term $\mathrm{enr}$ is as in step 1 of base C.6.

**Step 2, names and verdicts,** at cost col and part of $g$. As in the base design, index the tables by terms, halt on a collision, and decide Own and Out by test Z1. From here on an open $V$ is unread.

**Step 3, completeness and randomness,** at cost $`n_s\,\mathrm{ab}+K(n_A;p^2)`$. Whenever tests Z4 and Z5 pass, a witness exists, by the openings of credited notes, the host's path and Lemma Fit. A foreign signature or object is refused by a test on the adversary's own string. Halt if a step fails all the same. We may now report success at once, and run each step and device call only when a sent value first needs it. As in base C.6, we also put off the open calls of a build whose $r$ is closed until it is first sent, and make those of any other build for both symbolic runs. Close the rows of the 64-byte seeds of released objects, so that each name has one run, on true randomness.

**Step 4, simulation,** at cost $z$. By Theorem Z, replace each released object whose seed is hidden by the output of Sim, once for each name. Paths, unsent signatures, $\mathrm{vk}$, the class $k$, the running sums and the gates' amounts now enter only names and the messages of commitments. Distinct terms give distinct strings, barring col, $`P_{\mathrm{sig}}`$ and $`P_{\mathrm{obj}}`$. The later reductions run Sim, $O$ and $B$ themselves. They run the real Keccak on $W^{+}$, on shown keys and in ML-KEM, but for no hidden witness.

**Steps 5 to 9** are as in the base design, with $\mathrm{Note}$ in place of its $G(\mathrm{note};\ldots)$. So Gam passes through $F$ once more, which is why $g'$ has 16 where the base design has 8. At a hidden $\mathrm{pk}$, In reads the listed row at the listed $(\mathrm{ad},d,\mathrm{nq})$, and answers no elsewhere. The sets that steps 1, 3, 6, 7 and 8 close are disjoint, since their parameter blocks or their keys differ.

- *Step 5* turns ciphertexts into fillers, at cost $`C(9n)+e_{\mathrm{DK}}`$, by Theorem A of Appendix D. An open ciphertext is tried as a string, so if it fails to decrypt, that is a verdict of Dec, under keys that are coupled across the sides.
- *Step 6* closes the rows of the payments' keys, at cost $K(3n)$.
- *Step 7* removes the commitments. Part (i) draws $\mathrm{rk}$, the links, $\mathrm{cm}$ and the unopened gates, at cost $C(10n)$. Part (ii) removes a hidden $\mathrm{pk}$ or $\mathrm{ow}$, at cost $K(2n;\mu)+C(3n)$. Parts (iii) and (iv) draw the nullifiers, by the PRF under $\mathrm{rcm}'$, $\mathrm{bl}'$ and $\mathrm{nk}'$ and then under $\mathrm{kn}$, at cost $`2\,\mathrm{PRF}+C(9n)`$.
- *Step 8* closes the early digests, at cost $K(2n;\mu)$.
- *Step 9* decides the remaining tests by terms, for the rest of $g$. The challenger is now $`\mathrm{Sym}_\beta`$.

**Step 10, coupling.** Fix the oracles. Draw everything when it is first sent, from randomness that the two worlds share: the serials, the choices, $\xi$, $\mathrm{uw}$, $\mathrm{rnd}$, the ideal KEM's keys, and Sim's randomness and $y$. A scope's key pair is drawn whole when its first address is handed, and In takes verdicts only from handed addresses. All the members of an account get their $\xi$ and $\mathrm{uw}$ together, since $\mathrm{aak}$ is sent whole. We sort these by $\mathrm{kd}$ and deal them out by seat, and $`P_{\mathrm{sig}}`$ covers ties. Each $\mathrm{vk}$ and each signature is then the same function of the same randomness in both worlds, whatever its distribution, which is why we need no secrecy of ML-DSA. Both worlds program $O$ alike, and they halt, refuse and apply Rule Gt alike. The steps apply to the halting game as they stand, since $m$ is an early digest and the halt treats the two runs alike. After them the two runs find the same nullifiers out of place, as part (b) of base C.6 shows. That they do not is an event on the challenger's history, so in the real game it too has probability within $\delta$.

For (e), follow the proof of part (e) in base C.6. Steps 1, 3, 6 and 8 close rows and points by keys that are unread, at cost $K^{\mathrm q}$ each, and step 7(ii) is Lemma CK there. Theorem Z covers step 4. Step 0, step 5 by Theorem A of Appendix D, and steps 7(iii) and 7(iv) are straight-line reductions, which simulate the oracles as [Zhandry](https://eprint.iacr.org/2012/076) does, at the cost stated in (e), or at unit cost for a machine with a random function of its own. The ideal Dec holds real keys and makes classical calls to $B$, under tags that steps 6 to 8 do not close. ∎

The host makes A with its own randomness. If that is fresh and the device cannot predict it, a malicious device cannot signal through A's bytes, except by aborting or delaying. It can signal through transparent signatures, and to whoever sees its ML-DSA signature.

**Corollary V (a sketch).** The base design's corollary says that, from one released fact $b$, nobody can get a transaction accepted under a changed pinned block $p_0$. We expect it to carry over under its hypotheses Va to Vd (base C.6), with A for Au and the extraction terms of Appendix B.

### C.6 The chain alone, and a route without programming

So far the adversary has seen everything that wallets send. An observer who sees only the chain should learn less, since the tries that were never mined are not there.

**Claim (c) (the chain alone).** Let the challenger also run the relays, the sealers and the miners. The adversary sees final blocks and the range seals that nodes serve, and may submit transactions, with no answer. For both sides it names what is mined where, at which rung, and under which seal and format. Suppose that sealers succeed and that EQ always passes. Then in forms 0 and 1, given LZ and E11, the bound of (a) holds with only the objects of mined transactions counted as released. With the bound of (b) instead, the leak is L1 without its recipients; the heights; L3, L4, L6, L7 and L9 on mined bodies; their order; L8; and the success bits that mined fields imply.

*Proof.* Seals and range seals are functions of those objects and of the sealer's randomness. An aggregate that is not mined succeeds and is never seen, so we need not compute it. Now apply Lemma S. ∎

A tower should hide more, namely which copies of the wallet proofs went into it and how they were merged. Its last hiding step, `top`, is witness indistinguishable, so we can try to swap each `top` for one that has the same statement and no history.

*Proof sketch for form T.* With the real BLAKE3, close the sealers' seeds. Then remake each `top` along a tree that is fixed by the mined set and the adversary's submissions, from the adversary's objects and from fresh proofs on the witnesses of the challenger's mined ones. The result is PRIV[h] with a second Prove beside each first, and Merge, so L7 now covers only bare objects. The bound grows by $`2(K(n)+\epsilon_{\mathrm{top}}+2n\,\mathrm{ab})`$, where

```math
\epsilon_{\mathrm{top}}=\sqrt{2\,n_{\mathrm{top}}R\,(\delta'+N\delta_1)}.
```

Here $`n_{\mathrm{top}}`$ proofs are remade, with $R=8$ attempts and $N$ sealed leaves each. The term $\delta'=2^{-256}$ is that of Lemma F″(b) in Appendix B of the [hash-node design](hash-node-design.md), and $\delta_1$ is the leaf term in Theorem C.1 of the page on [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md). By Theorem D.2 and Corollary D.3 there, with Lemma F″(b) in place of Lemma D.1(d), the real and the remade proofs are each within $`\epsilon_{\mathrm{top}}/2`$ of distributions fixed by their statements, for any hash.

That takes true randomness, that page's conditions (PWI) and (U) at this shape, children that pass Fit, and a fold that is complete for both values of the accumulator. The last is the hypothesis of base C.2, extended to the region's claims. The real and the remade `top` have the same statement up to the accumulator: the seal fixes the id and the rank (condition E10 of base C.10), and rule C3 computes the root from the mined bodies. In form M we remake `top` from the mined P's, and L7 then covers every P.

Under claim (c), unmined tries and history show only through later plans, the gap between $h$ and the mining height, and the seals that the adversary names. For this, E11 has to forbid cutting a member out of a finished seal. A cut, a dead slot or a reused commitment would count as releasing an unmined proof, with its $d_i$ or $R$, and our proof would no longer hide L3 for that try. For the seal of a dishonest sealer, only claim (b) remains.

Can we do without Heuristic LZ? Lemma D of C.2 simulates proofs for any hash, by calling the salt sampler $\mathrm{kap}$. Say that a term is *relative to* $\mathrm{kap}$ if it is taken against adversaries who may call that sampler too. To assume such terms small is again a heuristic, since $\mathrm{kap}$ is inefficient and is defined from BLAKE3 itself, and we give them no values. The theorem's second part goes one step beyond marks made in advance. If the keys behind the sent nullifiers are disclosed after the game, they show which account spent which note, and the released proofs add nothing to that.

**Theorem L (privacy without programming).** Take the hypotheses of Theorem P, for a classical adversary, but in PRIV+[h], with no oracle $O$.

- (i) Claims (a) and (d) hold with $z=\epsilon/2$, and with $`e_{\mathrm{DK}}`$ and $\mathrm{PRF}$ relative to $\mathrm{kap}$.
- (ii) For each sent nullifier, let EQ also compare, at the pair that first sends it, the terms of its note's leaf, of $\mathrm{nk}'$, $\mathrm{bl}'$ and $\mathrm{rcm}'$, and of $\mathrm{cm}$ if the note is a dummy. Let the challenger send their bytes after its last command, without applying Rule X. Then under reading (a), $\mathrm{Adv}$ is at most the bound of (i) with $`U_{\mathrm{nf}}`$ in place of $`2\,\mathrm{PRF}+C(9n)`$. Here $`U_{\mathrm{nf}}`$ is the probability that, while the challenger runs, an unsent closed nullifier meets a string or serial tested against it.

In both parts, an event charged from step 4 on is taken in the game that charges it, which calls $\mathrm{kap}$. The events of col, $`P_{\mathrm{sig}}`$, $`P_{\mathrm{obj}}`$ and $\mathrm{fil}$ do not read the inner values of Lemma D's sampler. We can bound $`U_{\mathrm{nf}}`$ only as a departure from the symbolic run, by (i) or by Theorem P with LZ, so (ii) does not free us of the PRF assumption.

*Proof.* (i) Follow C.5. Steps 0 to 3 run the real provers, and use no property of $O$. After step 3 the randomness is true, so in step 4 Lemma D replaces each released object with a hidden seed by a draw from $\mathsf{D}(x)$, once for each name, at cost $\epsilon/2$. That distribution is defined for all $x$, and reads no witness. The reductions of steps 5, 7(iii) and 7(iv) sample it with $\mathrm{kap}$. Everything else in steps 5 to 9 is statistical, counts queries to $B$ or charges the named events, and $\mathrm{kap}$ does not depend on $B$. Step 10 shares the randomness of the sampler and of $\mathrm{kap}$, and nothing is programmed.

(ii) First answer no to every test on an unsent nullifier, at cost $`U_{\mathrm{nf}}`$. Then go as in (i), leaving out steps 7(iii) and 7(iv). The keys $\mathrm{nk}'$, $\mathrm{bl}'$ and $\mathrm{rcm}'$ are parts of outputs of $\mathrm{Ex}$, independent of the masks, and after 7(i) and 7(ii) they are in no commitment. A nullifier is an open function of them and of the leaf. Step 10 couples them when that nullifier is first sent, so the bytes sent at the end agree. ∎

### C.7 The bound in numbers

We evaluate $2(\mathrm{col}+\delta)$ for a chain of $n=2^{40}$ cells and $U=2^{30}$ accounts, with a [script](../../code/systems/standard-parts-design/privacy_bits.py). The other counts are $q_m=2^{40}$, $n_s=2^{43}$, $B_c=2^{47}$, $q=2^{74}$, $l=2^{76}$, $P_d=2n^2$ and $P_N=2^{88}$, with at most $2^{20}$ leaves in a proof. The KEM's terms come from Appendix D, which takes $2^{36}$ keys. Its Module-LWE and failure terms come on top of everything here, and the failure term can be the largest. We evaluate $\mathrm{PRF}$ and $\mu$ as if BLAKE3 were ideal, with $\mu=p$ and with $K(9n)$ for each of the two PRF terms.

**However little the attacker works,** the bound is at least $2^{-46}$. That term allows for two equal diversifiers, which have only 16 bytes. Next come 16-byte tags that pass by accident, at $2^{-49}$ in the KEM's game and $2^{-51}$ for fillers. Memos cost $2^{-87}$, zero knowledge $2^{-94}$, and collisions among the challenger's $l$ calls $2^{-103}$. The commitments cost $2^{-104}$ on average over the constants $\alpha$, or $2^{-84}$ for all but about a $2^{-37}$ share of them (base C.9). With ideal hashes and complete circuits, [the remaining terms](../../code/systems/standard-parts-design/privacy_terms.py) are $2^{-160}$ for $`2P_{\mathrm{sig}}`$, $2^{-657}$ for $`2n_s\,\mathrm{ab}`$ and below $2^{-2000}$ for $`2P_{\mathrm{obj}}`$. All this is with Theorem A′ of Appendix D. Counting only the payments' calls to SHA3-512, its failure term starts at $2^{-91}$ at the estimated worst rate, and at $2^{-17}$ at the bound of $2^{-95}$ from Module-LWE. With Theorem A there and the published KEM bounds, $`e_{\mathrm{DK}}`$ alone starts at $2^{-8}$, and Theorem P pays it twice.

**As the work grows,** two kinds of term matter. *Online* terms count only the $T_1$ queries made before the challenger's last step. *Lasting* terms count all $T$, including those of someone who studies the chain years later. The table gives the count of bits at which each term reaches 1. Its quantum column is for part (e), at unlimited depth, and values $\mathrm{PRF}$ and $e_K$ by queries to ideal hashes. At $T=T_1=2^{64}$ that part then gives about $2^{-38}$, apart from the KEM's terms. As plain assumptions, it takes these terms against algorithms of $4(T+l)^2\ge 2^{154}$ multiplications, unless a random function comes at unit cost (C.5). That is more than a quantum search for a 256-bit key needs.

| Term | Kind | Classical | Quantum |
|-|-|-|-|
| Guessing a hidden key ($K$ and $\mathrm{PRF}$) | Lasting | 210.0 | 102.2 |
| The same in the base design | Lasting | 209.0 | 101.7 |
| Guessing a seed ($e_K$, with Keccak and $\mathrm{X0}$ ideal) | Lasting | 224 | 109 |
| Collisions ([as in base C.9](../../code/systems/sealed-cell-design/privacy_bits.out)) | Online | 127.5 | 84.1 |
| Enrollment, $\mathrm{enr}$ | Online | 225 | 111 |
| A $\mathrm{vk}$ that gives an unsent $\mathrm{kd}$, in $`P_{\mathrm{sig}}`$ | Online | 221 | 109 |

Paid twice, the KEM's oracle term gives about 178 classical bits by Theorem A′, or 174 with ML-KEM's expansions of seeds valued as ideal. By Theorem A, the one that covers quantum queries, our hybrid argument leaves at most 48 classical bits and 25 quantum ones. So with the KEM's terms, part (e) guarantees nothing at $T=2^{64}$. Claim (b) adds the bound on spend authority.

These figures credit BLAKE3 with more than its 128-bit target. At that target, one PRF term over $9n$ keys leaves 84 bits, or 82 in $\mathrm{Adv}$. The challenger's work counts against those bits too, so its $l$ calls alone would raise the bound from $2^{-46}$ to about $2^{-7}$. Likewise, $\mu\approx p$ is 256-bit preimage resistance at every target, in the sense of [Rogaway and Shrimpton](https://eprint.iacr.org/2004/035). With collision resistance alone, the terms $K(2n;\mu)$ would add about $1/4$ before any query.

[Aumasson, Neves, Wilcox-O'Hearn and Winnerlein](https://eprint.iacr.org/2013/322) designed BLAKE2b to be indifferentiable from a random oracle, and [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) prove that it is, classically and over a weakly ideal cipher. B.5 says what we add to it and to KMAC256. Keccak is the real function in our assumptions, as it must be while A computes SHAKE, but the evidence for ML-KEM, for KMAC256 and for the rarity of $\mathrm{Out}$ idealizes it.

Drawing the provers' randomness from $B$ has a cost. The salts alone, at 64 bytes for each sealed leaf, come to 9.2 MB for a P and 24.1 MB for an A at $r=3$. None of it can be precomputed, because the seed hashes the witness.

### C.8 What the proof needs of the specification

Theorem P is about the rules as we read them here, and not about a program. That the game misses no clause of Appendix A is part of Assumption SYM. Conditions E1 and E2 serve Theorem Z, E3 to E10 the rest of the game, and E11 claim (c). Condition E12 serves only the lists of leaks.

- **E1.** The keys $K_z$ of P and of A differ from all other keys, and each serves only its one step, which does no grinding and reads no XOF block. Neither circuit calls either key, signature checks included (B.2, E.6).
- **E2.** There is one sealed tree, opened once, at $`t_0\le t^{*}`$ points. A seeded pin, if there is one, lies in the tail, and so is a function of $f_1$. Set-up tests that the pads fit (G.5). With the product lane, this asks for $k_0=6$, at least 48 rows, no late G-pad at the position of a W-pad, and a constant in slot $\mathsf{s}$. Each attempt draws a fresh Hankel matrix $\mathsf{T}$, and the leaves' hash reads no $\mathsf{T}$, message or challenge. Grinding takes the least nonce. The prover aborts if its challenges are not good, and on nothing but challenges.
- **E3.** The seed is 256 uniform bits (base A.8), and enters only $\mathrm{Ks}$ and $\mathrm{XK}$.
- **E4.** The proof seed is 64 bytes of $\mathrm{H2}$ of all its arguments. The matrix $\mathsf{T}$, the salts and the masks are $F$ under that seed, with a tag and no further field.
- **E5.** The signing randomness $\mathrm{rnd}$ reads no part of the request but $\mathrm{msg}$. The keys $\xi$ and $\mathrm{ck}$ serve nothing else, and no delegate gets $G(\mathrm{prove};\ldots)$.
- **E6.** The digest $V$, mask seeds, hedge keys, shadow cells and mints meet conditions E2, E6 and E14 of base C.10.
- **E7.** Enc is total, the KEM accepts an account's own key, an address whose version the branch does not list is refused outright, and the digest $u$ of Appendix D hashes the padded ciphertext.
- **E8.** Conditions E4, E5, E8, E11 and E17 of base C.10 hold, and the host's chain has no gaps.
- **E9.** Nobody asks about a nullifier. Re-offers are those of relay rule R6, or users' acts.
- **E10.** The root and $\mathrm{msg}$ travel with objects and signatures, and are compared first.
- **E11.** No member is removed from a seal after sealing, and lists go by txid. Padding is a function of the members and the sealer's randomness, and range seals use the bare objects that blocks commit to. Form T also needs conditions E10 and E16 of base C.10.
- **E12.** Traffic with a device goes over private channels. Between members, plans, $\mathrm{msg}$, the root, the seat, $\mathrm{vk}$ and signatures go in the same way, or over an encrypted link. The work for each ref ends at a fixed deadline, and no program has a switch for its randomness.

The theorem does not cover relaying, members' links, deadlines or running times, faults, or keys shown after they are made, except for gates. It leaves out delays, and the one before a Build has no $m$ to hash, so equal requests at one tip wait equally long if the randomness is replayed. It also leaves out self-tests, SHOW, rebuilding an account, a malicious host that holds $\mathrm{fvk}$ and talks to the device, hash form K, upgrades and several registries. It admits what rules W1 to W3 decide as a leak, so it says nothing of whether they decide well.

## Appendix D. Delivery on whole ML-KEM calls

A shielded payment carries a ciphertext that tells the payee how to open the new note, and wallets find their notes by trying to decrypt every one. The ciphertext must not show whom it is for. It must also be a function of a short seed, so that the payer's signing device can recompute it and check that the payee will find the note. Can ML-KEM-1024 do this job through its three algorithms alone, with a proof that starts from published notions of security?

The wrapper of the [sealed-cell design](sealed-cell-design.md), our base design, encrypts the payer's seed $\mu$, and gets ML-KEM's randomness by hashing that same seed. The payee can then repeat the encryption to check it. That wrapper, called MK, needs only security against chosen plaintexts. But its randomness depends on its message, and its proof treats our hash as a random oracle.

Our wrapper, KS, never encrypts $\mu$. It uses a PRF to derive two siblings from it: ML-KEM's randomness $m$, and a *note seed* $n$, which is what it sends. Without $\mu$ the two look independent, so KS is an ordinary KEM-DEM. The payee can no longer repeat the encryption, and checks a 16-byte tag instead.

Privacy then reduces to chosen-ciphertext properties of ML-KEM, to its correctness and to assumptions on our hashes, with no oracle in the reduction (Theorem A). The oracle has moved into the published proofs of those properties, two of which Lemma X carries to ML-KEM-1024. Theorem F′ shows that, barring a decryption failure, payees still find what a device has approved. Our results are for classical attackers, except where we say otherwise.

The gain is a simpler model and simpler code, rather than a better bound. The published bounds are for one ciphertext, and at the scale of a chain our hybrid argument multiplies them by $2^{77}$. Theorem A′ does much better, by treating ML-KEM's own hash as an oracle. Beside paying the 16 bytes, we lose some features of MK. A wallet can no longer credit notes from a server's answers, and a payee can no longer prove delivery. Deriving $m$ is also outside FIPS 203's stated terms.

### Normative text

An account has $g$ key pairs, its *scopes*, which come from a seed $\mathrm{sd}$ that is derived from its *detection key* $\mathrm{dt}$. The number $g$ is a power of two, at most 16, and this design takes $g=4$. An address carries a 16-byte *diversifier* $d$, the public key $\mathrm{ek}$ of the scope that $d$ picks, and a value $\mathrm{pk}$ that names the owner inside the note. It also carries the base design's *address tag* $\mathrm{sg}$, a function of $d$ keyed by $\mathrm{dt}$. Addresses that share a scope are plainly linked. A *label* $\mathrm{ad}$ names the output that is being paid.

Below, $F$ is keyed BLAKE2b and $\mathrm{H2}$ is BLAKE2b, framed as in A.1, which hashes the output length. Outputs have 32 bytes, unless a subscript gives another length. The functions `KeyGen_internal`, `Encaps_internal` and `Decaps` are ML-KEM-1024's, called whole. A short [Python version](../../code/shared/uniform-ciphertext/wrappers.py) has the core of the scheme.

**Keys.** For $`j<g`$, the pair $`(\mathrm{ek}_j,\mathrm{dk}_j)`$ is `KeyGen_internal` on the two halves, in order, of $`F_{64}(\mathrm{sd};\text{ks.key},j)`$, with $j$ as one byte.

**Addr.** An address has the key $`\mathrm{ek}_j`$ at $j=\mathrm{scope}(d)=F_1(\mathrm{sd};\text{ks.scope},d)\bmod g$. The test that an address is *payable* includes FIPS 203's check of $\mathrm{ek}$. A key's digest is $h=\mathrm{H2}(\text{ks.ek};\mathrm{ek})$.

**Enc.** The payer derives the two siblings,

```math
n=F(\mu;\text{ks.n},\mathrm{ad}),\qquad m=F(\mu;\text{ks.m},\mathrm{ad},d,\mathrm{sg},h),
```

and runs `Encaps_internal` on $(\mathrm{ek},m)$, for a shared key $K$ and a ciphertext $y$. It masks the diversifier under $n$, masks $n$ under $K$, and tags the result:

```math
\begin{aligned}x&=d\oplus F_{16}(n;\text{ks.x},\mathrm{ad}),&u&=\mathrm{H2}(\text{ks.u};\mathrm{ad},h,\mathrm{H2}(\text{ks.y};y)),\\w&=n\oplus F(K;\text{ks.w},u),&t&=F_{16}(K;\text{ks.t},u,w,x,\mathrm{sg}).\end{aligned}
```

It sends $c=(y,w,t,x)$, of 1,632 bytes. The note key is $k=F(n;\text{ks.k},\mathrm{ad},d,\mathrm{pk})$. The function Lab recovers $d$ from $x$, given $n$.

**Dec.** For every scope $j$, the wallet gets $K$ from `Decaps` on $`(\mathrm{dk}_j,y)`$, and then computes $u$, $n$, $d$ and $\mathrm{sg}$ in turn. The scope *passes* if $\mathrm{scope}(d)=j$ and $t$ recomputes. Dec returns $(d,n)$ for every scope that passes, least first. The incoming scan In tries each, and if no scope passes, it rejects with a zeroed output.

**Fill** makes the ciphertext of a cell with no payee, from randomness $\omega$. It makes the key $`\mathrm{ek}_0`$ of $\mathrm{sd}=F(\omega;\text{ks.fk})$, and encapsulates to it with $m=F(\omega;\text{ks.fm})$. It outputs that $y$, followed by $`F_{64}(\omega;\text{ks.fw})`$.

**Pad.** That much is the *plain* form. The design uses the *padded* form, which recodes $y$ to look uniform by the padding code of A.6. The code reads no key, and lengthens $y$ by 120 bytes. The payer replaces $y$ by the 1,688-byte preimage under $\mathrm{Unc}$ of $\mathrm{Lift}(y,\beta,\tau)$, where $`\beta\Vert\tau=F_{184}(\mu;\text{ks.l},\mathrm{ad},d,\mathrm{sg},h)`$. In Enc and in Dec, $u$ hashes this padded $y$, so the tag binds the padding as it was sent. Only `Decaps` reads the decoded ciphertext, which Dec computes once for all scopes. Now $c$ has 1,752 bytes, and Fill is simply $`F_{1752}(\omega;\text{fill.bytes})`$.

**Use.** The outgoing scan and Disclosure compute $n$ from the payer's seed, and then Lab and $k$. The base design's scan by a server (level D), its Credit and its demand for a canonical seed do not apply. Callers take Dec's whole list. Work is constant, in the sense of base A.6, except when two scopes pass. A program refuses Addr, the test for payable, Enc and Fill until the device's self-test has passed, and refuses Keys until the host's has.

**Identifier.** The scheme's id is $\mathrm{H2}(\text{dk.id};\mathrm{byte},\mathrm{text})$, where the text is this normative text with the padding code. The byte is `0x40` plus $g$ for the plain form, and `0x60` plus $g$ for the padded one.

Why is $\mathrm{sg}$ in the tag? The payer knows $K$, so no property of the KEM stops it from making a valid ciphertext for a diversifier that was never issued. But only a holder of $\mathrm{dt}$ can compute that diversifier's $\mathrm{sg}$. Theorem A fails if $\mathrm{sg}$ is deleted, or is computed from $(d,\mathrm{ek})$, by the proposition on that tag in base D.1.

### What is known of ML-KEM

The padded form needs two of Xagawa's notions, both under chosen-ciphertext attack. *Strong pseudorandomness* (SPR) says that a ciphertext and its key look like a draw from a keyless sampler and a uniform key. *Strong smoothness* (SSMT) says that decapsulating such a draw gives a key that looks uniform. The plain form can use three others instead. These are the usual IND; weak anonymity (wANO), by which a ciphertext does not show which of two keys it is for; and WCPR, by which decapsulating under the wrong key gives a pseudorandom result.

| Property | Source | Model | Scheme treated |
|-|-|-|-|
| IND; correctness on a chosen $m$, with error $(q+1)\delta$ at $q$ queries | [Almeida et al.](https://eprint.iacr.org/2024/843), Theorems 4 to 6; Theorem 1 | Classical and machine-checked, with SHA3-512 an oracle and SHAKE256 a PRF, from Module-LWE with a hashed matrix | ML-KEM-768 |
| wANO, WCPR | [Bao and Pan](https://eprint.iacr.org/2026/396), Theorems 4 and 6 | Classical, with the same oracle and PRF. The underlying encryption is weakly anonymous and one-way, its ciphertexts are well spread under every key, and keys rarely collide | ML-KEM-768 |
| SPR, SSMT | [Xagawa](https://eprint.iacr.org/2021/1323), Theorems 4.1 and 4.3 | Quantum, with the rejection hash an oracle too | A generic transform |
| $F$ is a multi-key PRF | [Aumasson, Neves, Wilcox-O'Hearn and Winnerlein](https://eprint.iacr.org/2013/322), section 2.9; [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) | Classical, over a weakly ideal cipher | Keyed BLAKE2, without our counter in the salt |

We assume IND, wANO and WCPR for ML-KEM-1024, and we assume that $F$ resists collisions over its key and tag as well as its input. In these papers the failure rate $\delta$ is taken at the message that fails most often, and we return to its value after Theorem A′. The games all draw the key's seed and $m$ uniformly, which steps 1 and 3 of the proof of Theorem A supply. We need no robustness, and of binding only collision resistance of the half of SHA3-512 that gives $K$.

In related work, [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) introduce weak anonymity for KEMs. They show that with implicit rejection, an anonymous and IND-secure KEM need not give an anonymous KEM-DEM, which is why we also need SSMT or WCPR. Theorem 3.2 of [Xagawa](https://eprint.iacr.org/2021/1323) gets a pseudorandom KEM-DEM from SPR, SSMT, correctness and a pseudorandom DEM, for one key and one challenge, and steps 3 and 5 to 8 of Theorem A follow its plan. [Maram and Xagawa](https://eprint.iacr.org/2022/1696) prove SPR for round-3 Kyber, whose key also hashes the ciphertext, and [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086) build on the notion to encode ML-KEM as uniform strings. We use one-key games throughout, where [Duman et al.](https://eprint.iacr.org/2021/1351) treat IND with many keys.

**Applying Xagawa's theorems.** They are about a KEM built in two steps. The transform T derandomizes an encryption scheme with one oracle, and the transform SXY derives the key with a second. ML-KEM looks different, because it gets both values from one hash, of $m$ and of the public key's digest. But once the key is fixed, the two halves of that hash are two independent oracles of $m$, as in Almeida et al.'s proof of their Theorem 4. What remains is to show that ciphertexts look like draws from some sampler, and that such a draw is almost never a true ciphertext.

Letters are local from here to the end of the proof, and advantages are differences of probabilities. As in FIPS 203, K-PKE is the underlying encryption, $G$ is SHA3-512, $H$ is SHA3-256, $J$ and the noise PRF are SHAKE256, and $`R=\mathbb{Z}_{3329}[Y]/(Y^{256}+1)`$. We take $G$ on 64-byte inputs and $J$ on 1,600-byte inputs as random oracles, classical or quantum. The other calls are real, or independent of these two: $H$, the expansion of the matrix, and $G$ and the noise PRF on 33 bytes.

- $\mathrm{T}[\text{K-PKE},G_1]$ encrypts $m$ as $E(\mathrm{ek},m)=\mathrm{Encrypt}(\mathrm{ek},m,G_1(m))$. It decrypts $y$ to $m'=\mathrm{Decrypt}(\mathrm{dk},y)$, and rejects unless $E(\mathrm{ek},m')=y$.
- $\mathrm{SXY}[\mathrm{T},G_2,J]$ adds 32 uniform bytes $z$ to $\mathrm{dk}$, and encapsulates a uniform $m$ as $(G_2(m),E(\mathrm{ek},m))$. It decapsulates $y$ to $G_2(m')$ if T decrypts it to an $m'$ with $E(\mathrm{ek},m')=y$, and otherwise to $J(z\Vert y)$.
- The sampler $S$ reads no key. It draws $(u,v)$ uniformly from $R^4\times R$, and outputs the encoding of $`(\mathrm{Compress}_{11}(u),\mathrm{Compress}_5(v))`$.
- DS-IND is the advantage, given $\mathrm{ek}$ and $q$ queries to $G_1$, in telling $E(\mathrm{ek},m)$ for a hidden uniform $m$ from a draw of $S$. Disj is the probability that a draw of $S$ equals some $E(\mathrm{ek},m)$, for the worst $\mathrm{ek}$ and $G_1$.

We reach DS-IND through three advantages against K-PKE itself. In $\mathrm{pr}$, the distinguisher gets $\mathrm{ek}$, names $m$, and has to tell $\mathrm{Encrypt}(\mathrm{ek},m,r)$ for a uniform $r$ from a draw of $S$. In $a_1$, it has to tell the pair $(\rho,t)$ in $\mathrm{ek}$ from a uniform pair. In $a_2$, it gets a uniform $(\rho,t)$, and has to tell $`(\mathbf{A}^Ts+e_1,\ t^Ts+e_2)`$ from a uniform element of $R^4\times R$. Here $\mathbf{A}$ is expanded from $\rho$, and $s$, $e_1$ and $e_2$ from a uniform $r$, as in Encrypt.

**Lemma X (ML-KEM-1024 meets the premise of Xagawa's theorems).**

- (a) In a game with one key, made from a uniform seed, ML-KEM-1024 is $\mathrm{SXY}[\mathrm{T}[\text{K-PKE},G_1],G_2,J]$, where $G_1$, $G_2$ and $J$ are random functions, independent of each other and of the key. A query to $G$ costs one query to each of $G_1$ and $G_2$.
- (b) $\mathrm{pr}\le 2a_1+a_2$. Each $a_i$ is at most a Module-LWE advantage, plus the cost of replacing KeyGen's $G$ and the noise PRF by uniform strings. The instance has at most 5 rows, 4 columns and $\eta=2$, and its square block is expanded from a uniform $\rho$.
- (c) DS-IND is at most $`2\,\mathrm{pr}+q\,2^{-256}`$ for classical queries and $\mathrm{pr}+2q\sqrt{\mathrm{pr}+2^{-256}}$ for quantum ones, with $\mathrm{pr}$ taken against distinguishers that simulate $G_1$.
- (d) Every value of $S$ has probability below $2^{-12234}$, and $`\mathrm{Disj}<2^{-11978}`$.

*Proof.* (a) Key generation and $h=H(\mathrm{ek})$ read neither oracle, since their inputs have other lengths or go to another function. Let $G_2(m)$ and $G_1(m)$ be the first and second halves of $G(m\Vert h)$. Given the key, they are uniform and independent of each other. They are also independent of $G(m\Vert h')$ for $h'\ne h$, which the challenger never reads and a reduction can simulate. With these names, Encaps and Decaps are the functions above. To answer a quantum query to $G$, query $G_1$ and $G_2$ under the control $h'=h$. Where the control is off, swap the response register for one in uniform superposition, on which a query does nothing.

(b) This is the usual argument for the encryption of [Bos et al.](https://eprint.iacr.org/2017/634), as in Lemma M of [the page on MK](../delivery/cell-labeled-kem.md). Replace $(\rho,t)$ by a uniform pair, at cost $a_1$, and then the pair of $a_2$. Adding $`\mathrm{Decompress}_1(m)`$ keeps $v$ uniform, so the ciphertext is now a draw of $S$. Restore the key, at cost $a_1$ again. Once KeyGen's $G$ and the noise PRF give uniform strings, the secrets and noise are centered binomial. The two games are then Module-LWE with the matrix $\mathbf{A}$, and with $\mathbf{A}^T$ above the uniform row $t^T$.

(c) Draw $m$, $r$ and a function $\Phi'$ uniformly. Let $\Phi$ be $\Phi'$ with the value $r$ at $m$, and put $y=\mathrm{Encrypt}(\mathrm{ek},m,r)$. The run on $(\mathrm{ek},y)$ with $\Phi$ is the real game. In the run with $\Phi'$, the oracle is independent of $(\mathrm{ek},m,r)$. So we may replace $y$ by a draw of $S$, at cost $\mathrm{pr}$ for the output and $\mathrm{pr}$ for any test of the queries against $m$, and then $m$ is independent of the run. Classically, the two runs agree until $m$ is queried, which has probability at most $`\mathrm{pr}+q\,2^{-256}`$. In the quantum case, measuring a random query of the run with $\Phi'$ gives $m$ with probability at most $\mathrm{pr}+2^{-256}$, and we apply one-way to hiding, Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).

(d) A value of $`\mathrm{Compress}_{11}`$ has at most 2 preimages, and a value of $`\mathrm{Compress}_5`$ at most 105. So no output has probability above $`(2/3329)^{1024}(105/3329)^{256}<2^{-12234}`$, and there are $2^{256}$ messages. ∎

So Xagawa's Theorems 4.1 and 4.3 apply at the sampler $S$, since the ciphertexts are strings of 1,568 bytes whatever the key. The same proof serves ML-KEM-768 and ML-KEM-512, where we [compute](../../code/systems/standard-parts-design/privacy_bits.py) that Disj is below $2^{-8216}$ and $2^{-5733}$.

### Privacy of the wrapper

We want a payment to look like filler, even to an attacker who can submit ciphertexts and see which ones a wallet accepts. The game is that of base D.1. Wallets whose $\mathrm{dt}$ is revealed are fixed in advance and left to the adversary, so every wallet of the game keeps its $\mathrm{dt}$ hidden. The adversary has wallets issue addresses, and uses two oracles.

- *Chal* pays an issued address, under a label $`\mathrm{ad}_j`$ that the adversary picks. It returns the ciphertext $c_j$ and the note key $k_j$.
- *Dec* runs a wallet's decryption on any label and ciphertext, and returns the list of pairs $(d,n)$. We call this a *trial*. On a challenge $`(\mathrm{ad}_j,c_j)`$, a token stands in for the note seed $n$.

In the ideal world, $c_j$ is Fill, $k_j$ is uniform, and addresses show only which of them share a key. Each scope still has a real ML-KEM key. Only the payee's wallet accepts a challenge, and on any other input Dec runs the test of KS at issued addresses only. We write $`e_{\mathrm{DK}}`$ for the advantage in telling the worlds apart, a difference of probabilities. The advantages against ML-KEM are distances from 1/2, and so enter doubled.

The proof replaces one encapsulation at a time, each in a game with a single key. We do not know in advance which key a payment will go to. So with $n_K$ keys and at most $n_1$ payments to each, we prepare all $N=n_Kn_1$ *slots* that a payment might fill, although Chal uses only $n_C$ of them. There are $q_D$ trials, and the bound has these terms.

- $\mathrm{SPR}$, $\mathrm{SSMT}$, $\mathrm{IND}$, $\mathrm{wANO}$ and $\mathrm{WCPR}$ are the advantages against ML-KEM in the games above, and $`\mathrm{SPR}_{\mathrm{CPA}}`$ is the first without a decapsulation oracle.
- $\mathrm{prf}$ covers the derivation of a wallet's keys from its detection key $\mathrm{dt}$. $\mathrm{PRF}$ is the advantage against $F$ as a PRF, $\mathrm{CR}$ the probability of a hash collision, and $\delta$ ML-KEM's failure rate.
- $\mathrm{un}$ measures how well the tag $t$ can be predicted without the address tag $\mathrm{sg}$. It is the excess over $2^{-128}$ of the probability that a program outputs $(K,u,w,x,t)$ with $t=F(K;\text{ks.t},u,w,x,\mathrm{sg})$, for a uniform $\mathrm{sg}$ that it is not given.

The program picks $K$, so a small $\mathrm{un}$ is a separate assumption on $F$. For an ideal $F$ it is at most $`q\,2^{-256}`$ after $q$ classical queries. It is also below $2^{-180}$ for any program at all, by a Chernoff bound over the $2^{1024}$ possible outputs.

**Theorem A (privacy of KS).** Take $\mathrm{SPR}$, $\mathrm{SSMT}$ and $`\mathrm{SPR}_{\mathrm{CPA}}`$ at one sampler $S$, which gives no value a probability above $2^{-256}$. Then for plain KS,

```math
\begin{aligned}e_{\mathrm{DK}}\le{}&\mathrm{prf}+\mathrm{PRF}(6n_C\text{ keys})+g\,q_D\,\mathrm{un}+\mathrm{CR}\\&+2N(\mathrm{SPR}+\mathrm{SSMT})+2n_C\,\mathrm{SPR}_{\mathrm{CPA}}\\&+2N\delta+2n_C(g\,q_D+n_C)2^{-256}+\big((g+2)q_D+n_Kn_C\big)2^{-128}.\end{aligned}
```

The *KEM terms*, on the second line, may be replaced by $2N(\mathrm{IND}+\mathrm{wANO}+\mathrm{WCPR})$.

*Proof.* We move from the real world to the ideal one.

1. Make the KEM's seeds, the address tags and the scopes uniform.
2. Let Dec reject any $d$ that the wallet has not issued. In the game that rejects, $\mathrm{sg}(d)$ is independent of the values $(K,u,w,x,t)$ that a trial yields at a scope. So the real test would have passed with probability at most $2^{-128}+\mathrm{un}$, and we take a union bound over trials and scopes.
3. By the PRF under the payer's seed $\mu_j$, the KEM's randomness $m_j$ and the note seed $n_j$ are uniform and independent. So we can draw the encapsulations of all $N$ slots at the start. Unless one of them fails to decrypt, the payee's key can answer $y_j$ with $K_j$ from a table.
4. Halt if the $y$ of a slot is tried at that slot's key before Chal uses the slot, or if two challenges share a $y$. K-PKE.Decrypt reads just one $m$ from any $y$, so barring a failure this costs $2^{-256}$ for each of at most $gn_1q_D+n_C^2$ pairs, where $n_1\le n_C$. This is the only step that looks inside the KEM.
5. Slot by slot, replace $y_j$ by a draw of $S$ and $K_j$ by a uniform key (SPR). The reduction holds all the other keys, and makes this key's other payments from $\mathrm{ek}$. Thanks to the table, it never asks to decapsulate its challenge.
6. Use the PRF under $K_j$, and let the payee's key reject every other trial that reuses $y_j$. If $(u,w,x)$ is new, the trial would have had to guess a fresh tag. If it is the old triple, then the label is the old one too (CR). So $n$, $d$, $\mathrm{sg}$ and $t$ recompute as before, and another $t$ fails.
7. Now $w_j$ and $t_j$ are uniform, so $c_j$ passes at another key only if a tag matches by accident. The seed $n_j$ keys only $x_j$ and $k_j$, which become uniform as well.
8. Undo step 6, and run the real code on trials of $y_j$. Its decapsulation is pseudorandom (SSMT), so passing would still take a fresh tag. Then undo step 4.

Last, replace each $y_j$ by an encapsulation to a fresh key, which nobody decapsulates under ($`\mathrm{SPR}_{\mathrm{CPA}}`$). By the PRF under the filler's randomness, $c_j$ is then Fill. For the other KEM terms, step 5 makes $K_j$ uniform (IND) and moves $y_j$ to the fresh key at once (wANO), and step 8 uses WCPR. ∎

The reduction extracts nothing, never rewinds and programs no oracle. So it also covers a quantum adversary who talks to classical wallets, if the assumptions hold against one. The cited results on $F$, IND, wANO and WCPR are classical.

**Padded KS** meets the first bound at the sampler of Lemma X, with $n_C2^{-182.5}$ in place of the term in $`\mathrm{SPR}_{\mathrm{CPA}}`$. The randomness of Lift is uniform from step 3 on. The table and the halt go by the decoded $y$, which is still one value per trial. After step 5, the padded $y_j$ is within $2^{-182.5}$ of uniform (Lemma 1 of base D.2), and Fill is uniform. An attacker can pad the same $y_j$ differently, but that changes $u$, so steps 6 and 8 stand.

Theorem A serves as it is in step 6 of Theorem P of [the page on MK](../delivery/cell-labeled-kem.md), which proves the whole delivery layer private, since our ideal world is that of Theorem B there. The rest of that argument still treats $F$ as an oracle, including its Lemma S and its Theorem KE, for a wallet whose $\mathrm{dt}$ is revealed. So does the claim that a holder of the outgoing key, who learns $\mu$, cannot test $y$ against a known $\mathrm{ek}$ without $\mathrm{sg}$ (see part (c) of the proposition on that tag in base D.1).

### The bound at the scale of a chain

Take $n_K=2^{36}$ keys, $n_C=n_1=2^{40}$ payments and $q_D=2^{74}$ trials. (At counts of $2^{64}$, as on the page on MK, the term $n_Kn_C2^{-128}$ would be vacuous.) A [script](../../code/systems/standard-parts-design/delivery_terms.py) evaluates the main terms.

The wrapper's own terms are small. The tags cost $2^{-50.7}$, and 16 more bytes of tag would bring that below $2^{-178}$. The halt of step 4 costs $2^{-139}$. With $F$ ideal, the terms in $F$ give at least 179 bits against classical queries and 89 against quantum ones. The term $\mathrm{CR}$ is for 32-byte digests, so with $\mathrm{H2}$ ideal it gives about 128 and 85 bits, and the wallets' own $2^{76}$ digests $u$ start it at $2^{-105}$. The proof meets decryption failures only at uniform $m_j$, so $2N\delta$ may be read at FIPS 203's average rate, a heuristic estimate of $2^{-174.8}$. It then comes to $2^{-97.8}$.

The trouble is the factor $2N=2^{77}$ on the KEM terms. [Xagawa's](https://eprint.iacr.org/2021/1323) bounds allow $q$ queries in all to the three oracles, which may be quantum, and $`q_{\mathrm{Dec}}`$ decapsulations. Beside their terms in DS-IND and Disj (Lemma X), those on SPR and SSMT each have $`4(q+q_{\mathrm{Dec}})2^{-128}`$. That on SPR also has a failure term, of about $`16(q+q_{\mathrm{Dec}})^2\delta+16q^2\delta`$.

Of the oracle queries, the term in $2^{-128}$ needs to count only those to the rejection hash $J$. But it counts the reduction's too, and ours calls $J$ whenever it decapsulates a trial under another key. So we let the reduction simulate $J$, for itself and for the attacker, on inputs that begin with another key's rejection secret $z$, just as it simulates $G$ at other digests in Lemma X(a). This is exact unless the challenge key's $z$ is one of those, which costs $2^{-142}$ in all, and it leaves only the attacker's queries to $J$.

A key meets $`q_{\mathrm{Dec}}=gq_D/n_K=2^{40}`$ decapsulations on average. If the trials are spread evenly over the keys and $q$ is above $2^{40}$, then over both games and all slots we pay about

```math
2^{-48}(q+2^{40})+2^{82}q^2\delta.
```

The first term starts at $2^{-8}$ and reaches 1 by $2^{48}$ queries, and the second can be larger still. It is also quadratic in $`q_{\mathrm{Dec}}`$, so if all trials go to one wallet, the slots at its keys add $2^{195}\delta$.

Against quantum queries, the term in DS-IND gives out sooner. By Lemma X(c) it adds about $2^{78}q\sqrt{\mathrm{pr}+2^{-256}}$. Here $\mathrm{pr}$ includes the expansion of the 32-byte $r$, which a quantum search of $q$ steps finds with probability about $q^22^{-256}$. So the term is about $2^{-50}q^2$ or more, which reaches 1 by $2^{25}$ queries even with no advantage against Module-LWE. That counts only the attacker's work. The distinguisher in $\mathrm{pr}$ also runs the reduction's $2^{76}$ decapsulations. If we count them, even as classical calls, we must value $\mathrm{pr}$ at about $2^{-180}$ or more, and the term at $2^{-12}q$.

That is the price of our hybrid argument, which uses the KEM almost as a black box. The base design's proof for its own wrapper, MK, works directly with oracles, and in plain form it gives 123.5 classical and 102.8 quantum bits for its $`e_{\mathrm{DK}}`$, apart from the Module-LWE and failure terms (base C.9). We too can do better if we open the KEM, and pay for its decapsulations once per key instead of once per slot.

Let $\delta'$ bound the failure rate of K-PKE as specified, with its own hashes and samplers, at the worst message for each key and averaged over keys. We take such a bound as an assumption.

**Theorem A′ (failure paid once per key).** Let the adversary be classical, and make $q$ queries to SHA3-512 as a random oracle. Then the KEM terms of Theorem A may be replaced by

```math
\begin{aligned}&2\big[\mathrm{PRF}(J,n_K\text{ keys})+(q+n_C)n_K\delta'+g\,q_D\big(2^{-128}+\mathrm{PRF}(1,1)\big)+n_K^2\sigma+\mathrm{CR}(\text{SHA3-256})\big]\\&+(2N+2n_C)\,\mathrm{SPR}_{\mathrm{CPA}}+n_Kn_C\,\mathrm{Disj},\end{aligned}
```

where $`\mathrm{SPR}_{\mathrm{CPA}}\le 2\,\mathrm{pr}+(q+n_C)\,2^{-256}`$, with $\mathrm{pr}$ and $\mathrm{Disj}$ as in Lemma X. Here $J$ is ML-KEM's rejection function, and $\mathrm{PRF}(1,1)$ is for $F$ under one key $K$, on the two calls of one trial. The largest probability of any one $\mathrm{ek}$ is $\sigma$, at most $2^{-249}$ for an ideal SHA3-512. For padded KS, $n_C2^{-182.5}$ replaces $`2n_C\,\mathrm{SPR}_{\mathrm{CPA}}`$.

*Proof.* Follow Theorem A through step 4, and make each $J(z_i,\cdot)$ a random function. Let a trial at key $i$ look for a query $`(m,H(\mathrm{ek}_i))`$ to SHA3-512 that re-encrypts to $y$, take $K$ from its answer, and reject if there is none. This changes the outcome only if a queried $m$ fails to decrypt, or if the trial would have passed under a $K$ that nobody has read from SHA3-512 or $J$. Such a $K$ is uniform, and we take a union bound over the trials.

No decapsulation key is left, so step 5 needs only $`\mathrm{SPR}_{\mathrm{CPA}}`$, which the proof of Lemma M of [the page on MK](../delivery/cell-labeled-kem.md) bounds as stated. Step 8 costs $\mathrm{Disj}$, since otherwise no query re-encrypts to a draw of $S$. Then move $y_j$ to a fresh key, and restore decapsulation. Padding is handled as before. ∎

At our counts the tags now cost $2^{-49.8}$, and the oracle term $`(2N+2n_C)(q+n_C)\,2^{-256}`$ reaches 1 at $2^{179}$ queries. The term $\mathrm{pr}$ also pays for ML-KEM's expansions of 32-byte seeds, two in $a_1$ of Lemma X and one in $a_2$. With these ideal too, and $q$ counting their queries, each seed costs at most $`q\,2^{-256}`$, and the 179 falls to 175. The failure term is $2^{37}(q+2^{40})\delta'$, linear in $q$. For quantum queries, as a sketch, restricting the oracle to randomness that decrypts correctly should give a failure term of order $n_K(q+n_C)^2\delta'$.

The advantage against Module-LWE is still paid per slot, and is multiplied by about $2^{80}$. It is taken against algorithms that run the whole game, with $2^{76}$ lookups, and that encrypt and store each of the $q$ queries. At core-SVP rates the instance [costs](../../code/shared/lattice_prices.out) $2^{255}$ by the primal attack, at block size 874, and $2^{242}$ by a dual hybrid. If an advantage is read as work over cost, which is a heuristic, the factor leaves 175 or 162 classical bits.

An adversary chooses the messages that it queries, so the failure terms that grow with $q$ need the rate at the worst message, and FIPS 203 gives only the average. For ML-KEM-1024, [Barbosa et al.](https://eprint.iacr.org/2025/1562) prove a bound of $2^{-95}$ on the worst rate from Module-LWE, and estimate it heuristically at $2^{-169}$. At their estimate, our hybrid's term $2^{82}q^2\delta$, which covers quantum queries, guarantees nothing beyond about $2^{43}$ of them, and nothing at all if the trials go to one wallet. The term of Theorem A′ lasts to $2^{132}$ classical queries, and that of its quantum sketch to about $2^{66}$ quantum ones, before constants. At their bound of $2^{-95}$, the term of Theorem A′ starts at $2^{-18}$ and reaches 1 at $2^{58}$ queries, and the two quantum terms exceed 1 from the start.

### Funds without re-encryption

In the base design, the payee recovers the payer's seed and encrypts again, so it accepts only well-formed ciphertexts. Under KS it learns only the note seed, and a malicious payer can send a ciphertext that no seed would give. That does no harm to funds, because a wallet credits a note only after opening its commitment. In the other direction, the device has recomputed the ciphertext of every payment that it approves, so only a decryption failure can hide that payment from an honest payee.

The host picks the seed, though, and may know the payee's keys. So we assume that it is hard to find an $m$ on which ML-KEM fails, even given the decapsulation keys, and write $e_f$ for the probability of doing so. A holder of $\mathrm{dt}$ knows the key under which $F$ derives the KEM's seeds, so we take $F$ as an oracle here, beside SHA3-512. Then $e_f\le n_K(q+1)\delta'$ for classical queries (Theorem 1 of [Almeida et al.](https://eprint.iacr.org/2024/843)), and $e_f\le 8n_K(q+1)^2\delta'$ for quantum ones (Lemma 2.1 of [Xagawa](https://eprint.iacr.org/2021/1323)). Here $q$ includes the calls that devices make for the payments that they approve, and $n_K$ is 4 for one wallet and $2^{36}$ for all of them. At $\delta'=2^{-169}$ the bounds reach 1 at $2^{167}$ classical or $2^{82}$ quantum queries for one wallet, and at $2^{133}$ or $2^{65}$ for all. At $2^{-95}$ these become $2^{93}$, $2^{45}$, $2^{59}$ and $2^{28}$, and the last is below the devices' own calls. These bounds are for honestly drawn keys, so they do not cover a member of a shared account who picks $\mathrm{dt}$ (compare Theorem C(b) of [the page on MK](../delivery/cell-labeled-kem.md)).

The labels I6 to I8 below are integrity goals of [the cell design's specification](cell-specification.md), and DK3 is a property from base D.1.

**Theorem F′ (funds).** In the setting of Theorem F of the page on MK, let the adversary hold every full viewing key, every $\mathrm{dt}$ and every host. Suppose that it finds no collision of $F$ (over key, tag and input), of $\mathrm{H2}$, of $\mathrm{Com}$, or of the half of SHA3-512 that gives $K$.

- (a) *Credit* (I6). A note that the incoming scan credits is spendable, and every rescan agrees.
- (b) *One reading.* Two scopes that pass, and that open the note commitment $\mathrm{cm}$, agree on the note. For one $(c,\mathrm{ad},\mathrm{cm})$, all delivery proofs name the same $(d,\mathrm{sg},\mathrm{ek})$ (DK3).
- (c) *No stranding* (I7). Except with probability $e_f$, the payee's scan finds every approved payment to an honest address in the bodies that it reads. The payer's outgoing scan finds those that it keeps on record, with no error.
- (d) *Disclosure* (I8). Except with probability $e_f$, if a delivery proof verifies for an honest address, then the payee's scan finds the note on reading that transaction's body.

*Proof.* (a) The scan accepts only by opening the note under the wallet's own $\mathrm{pk}(d)$, and the proof of Theorem F(a) never reads Dec. So even a payer who picks $(m,n)$ freely, or a holder of $\mathrm{dt}$ who uses ML-KEM's rejection key, is credited only for a spendable note. Rescans agree because Decaps is a function on all inputs.

(b) The commitment binds its randomness $\mathrm{rcm}$, which binds $k$, which binds $(n,\mathrm{ad},d,\mathrm{pk})$. A delivery proof is an address and a seed $\mu$, and $n$ binds $\mu$. Equal $w$ then gives equal $(K,u)$, and so equal $\mathrm{ek}$. Another $\mathrm{sg}$ would give another $m$ with the same $K$, which is a collision.

(c) The device recomputes $c$ from an honest address, whose key is that of $\mathrm{scope}(d)$. The padding decodes exactly (Lemma 1 of base D.2). If Decaps returns $K$, then $u$, $n$, $d$, $\mathrm{sg}$ and $t$ recompute, and that scope passes. The scan tries every scope that passes, so no other can hide this one, and the KEM need not be robust. The outgoing scan never decapsulates.

(d) The address and $\mu$ recompute $c$, $k$, $\mathrm{cm}$ and the note's header, so the argument of (c) applies. ∎

Even a decryption failure need not lose the money. If the cell keeps an outgoing record, the payer can hand over $(d,k)$, and the payee then sweeps the note into one that its scan will find.

Without re-encryption we do lose three properties of the base design.

- The payee cannot prove delivery, since it never learns $\mu$. Holders of the outgoing key can, and the payee can still show $(\mathrm{pk},k)$.
- A note no longer has just one ciphertext, nor a $y$ just one label. The payer, a holder of $n$ and the address, or the verifier of a delivery proof can make another ciphertext or reuse $y$, in a transaction that they sign and pay for.
- A wallet cannot credit a note on a server's hint. Payer and server together could have it credit a note that no scan would find again.

Nor is a payment deniable. From $\mathrm{dt}$ one gets the decapsulation key and so $m$, and the address, $m$ and $n$ recompute a plain ciphertext. We claim hiding only for payments to an honestly generated key.

### Duties of the wallet around the KEM calls

Decaps, the check on public keys and all sizes are the standard's. What we take over is the randomness. Ordinary Encaps draws its own, so co-signers and verifiers could not check $c$, and a replayed generator would put the same $y$ on chain twice. The wallet therefore calls `Encaps_internal` on an $m$ that it derives from $\mu$, and the quality of $m$ is its duty. So is secrecy: $m$ can be recomputed from the outgoing key, or from a delivery proof. The wallet also derives the key seeds, and expands $K$, by BLAKE2b.

KS keeps no state and no counter, which is property DK5 of base D.1. Constant time (DK4) is left to the implementation. It must cover ML-KEM's calls, six hashes per scope, and our padding code.

### Costs and the choice of g

Each scope makes addresses less likely to link, and costs one decapsulation for every cell on the chain. The table is for padded KS on two implementations of ML-KEM, that of [note 000003](../../../000003-fast-mlkem-mldsa/) and AWS-LC's. The [times](../../code/systems/sealed-cell-design/scan_tables.out) are medians on one core of a Xeon Platinum 8375C, with AVX-512.

| Scopes per account, $g$ | 1 | 2 | 4 | 8 |
|-|-|-|-|-|
| Scanning a cell (µs), note 000003 | 32 | 38 | 49 | 73 |
| The same, AWS-LC | 55 | 85 | 141 | 256 |
| Restoring eight accounts over a year at 100 payments per second (core-days), note 000003 | 9 | 11 | 14 | 21 |
| The same, AWS-LC | 16 | 25 | 41 | 75 |
| Probability that two addresses link | 1 | 0.5 | 0.25 | 0.13 |
| Probability that one of four known addresses links a new one | 1 | 0.94 | 0.68 | 0.41 |

We take $g=4$, which the scheme's identifier fixes and the chain does not show. It is well short of [unlinkable addresses](../../goals.md#z4), as any $g$ would be. Two payers who each hold two addresses of an account find a link with probability 67%, and with three each, 90%. Separate accounts are no cheaper than scopes: each key still costs a decapsulation, and each account that a payment draws on also takes a signature check.

What a scope costs depends on the implementation: 6 µs with the first, 29 µs with the second, and 170 µs with the portable `ml-kem` crate. The base design's padded wrapper works inside ML-KEM, decrypting under each key but re-encrypting only once, and scans eight scopes in 56 µs. Our [diversified KEM](../delivery/lwe-diversified-addresses.md) takes 70 µs. Those are times with AVX-512, and with AVX2 the two take 65 and 74 µs (base D.3).

The other costs are modest. An address has 1,667 bytes, and encrypting takes 28 or 44 µs on a host. The device runs one Encaps per payee, and one KeyGen per address that it shows. Padding adds 120 bytes to a body of 2,423, and about 9 µs to the scan. We make it the default because filler is then just random bytes, which take 4 µs to make, against 13 or 43 µs with a key generation.

### Tests of KS

[The tests of the Python version](../../code/shared/uniform-ciphertext/tests.out) run KS with 1, 4 and 8 scopes, plain and padded. At $g=4$ a flip in any byte of a ciphertext is rejected. The plain form refuses 8 scripted attacks and the padded form 14, and each attack succeeds once the checks that stop it are deleted. No attack succeeds when only $h$ is left out of $u$, or $y$ in the plain form, or one of $u$, $w$ and $x$ out of the tag. These inputs are there for the proofs of DK3 and of step 6. Random inputs do not come near ML-KEM's decoding bound. [The prototype's tests](../../code/shared/sealed-cells/kem/tests.out) run attacks of the same kind on four implementations of ML-KEM. Its self-test notices 137 of [151 faults drawn by rule](../../code/shared/sealed-cells/kem/mutants.out), and the other 14 change no output on [48,000 ciphertexts](../../code/shared/sealed-cells/kem/src/bin/kem_io.rs). On our ML-KEM code, [taint tracking](../../bench/ct/README.md) finds no address in Dec that depends on the keys or the ciphertext, and no branch but the one for a second scope that accepts. It tests for constant time and does not prove it.

## Appendix E. The signature check as a relation

How do we verify an ML-DSA-87 signature inside a proof over a binary field, when neither signature nor key may be shown? This appendix writes the check as constraints, and from $r=3$ copies of it builds the authority proof A, which shows that enough members of each paying account signed. We prove that, under the digest of a real key, a witness of the check yields a hash collision or a signature that FIPS 204 accepts, and that nearly every such signature has a witness (E.4). The later sections give the costs, and price some alternatives.

Recall how ML-DSA verifies. It works in the ring $`R_q=\mathbb{Z}_q[\mathsf{X}]/(\mathsf{X}^{256}+1)`$, with $q=8380417$. A public key is $\mathrm{vk}=(\rho,t_1)$, where the seed $\rho$ expands into an $8\times 7$ matrix $\mathbf{A}$, and a signature is $(\tilde c,z,h)$. The verifier expands the hash $\tilde c$ into a sparse polynomial $c$, and computes

```math
w'=\mathbf{A}z-2^{13}c\,t_1.
```

It rounds each coefficient of $w'$ to one of 16 values, with the help of the *hint* bits $h$. It accepts if $z$ is short, $h$ is sparse, and the rounded vector $w_1$ hashes, with the message, back to $\tilde c$.

Three ideas make this affordable. The key enters the circuit already expanded, under a hash. Rounding and hints collapse into one integer per coefficient. And the ring equation goes to the *product lane*, which checks equations between integers in the exponent of the field's multiplicative group, while the *bit lane* takes SHAKE and the range checks.

The two lanes constrain a *region* of the witness. The rest of the witness is BLAKE3 calls, and *glue* constraints wire everything together (Appendix G). We count sizes in *blocks*, a block being the room that one hash call takes. It has 256 words of 64 bits, of which A uses 208. Names such as `ml.key` label constraints. A [script](../../code/systems/standard-parts-design/signature_check.py) recomputes the counts of hash calls, and runs the arithmetic of the hints and of the adder ring (E.4) on integers.

### E.1 The key digest

A public key has 2,592 bytes, and $\mathrm{tr}$ is its 64-byte SHAKE256 hash. If we treat $t'=-2^{13}t_1$ as an eighth column of $\mathbf{A}$, then $w'$ is one $8\times 8$ matrix times $(z,c)$. We store that matrix after the number-theoretic transform (NTT), in FIPS 204's order and with entries in $[0,q)$. For $`i<8`$ and $`j<7`$,

```math
Y_{ij}=\mathtt{ExpandA}(\rho)[i][j],\qquad Y_{i7}=\mathtt{NTT}(-2^{13}t_1[i]).
```

The product lane puts some bits of an entry on one side of its equation and the rest on the other, where they count negatively. A mask $N_j$ for each column says which. So the check *reads* a 23-bit string $x$, with bits $x_b$, as

```math
a=\sum_b\sigma_b2^bx_b=(x\oplus N_j)-N_j,
```

where $\sigma_b=-1$ if bit $b$ of $N_j$ is set, and $\sigma_b=1$ otherwise. In hexadecimal, $N_0,\ldots,N_7$ are 700000, 000fff, 7fff00, 700000, 000fff, 7fff00, 700000 and 700fff. To make this reading congruent to the entry, we store, for $`p<256`$,

```math
x_{ij}[p]=\big((Y_{ij}[\,4(p\bmod 64)+\lfloor p/64\rfloor\,]+N_j)\bmod q\big)\oplus N_j.
```

The strings are sliced into words. For $`u<4`$ and $`b<23`$, bit $l$ of word $(i,j,u,b)$ is bit $b$ of $`x_{ij}[64u+l]`$. The *expanded key* $\mathrm{Exp}(\mathrm{vk})$ is these 5,888 words, in the order $(i,j,u,b)$, and the *key digest* is

```math
\mathrm{kd}=\mathrm{KH}_{\mathrm{mlk}}([\mathrm{alg}],\mathrm{text},\mathrm{tr},\mathrm{Exp}(\mathrm{vk})).
```

This is BLAKE3 under the public key named mlk (A.1). The algorithm number $\mathrm{alg}$ takes one word, and $\mathrm{text}$ is a 32-byte constant fixed with it. Words are little-endian, and $\mathrm{text}$ and $\mathrm{tr}$ enter as their bytes. Hashing these 47,208 bytes takes 738 calls for the 47 chunks and 46 to join them, 784 in all. Any later circuit must keep this map from $\mathrm{vk}$ to $\mathrm{kd}$, or take a new $\mathrm{alg}$.

Nothing in the circuit ties the words of $\mathrm{Exp}$ to $\rho$, $t_1$ or $\mathrm{tr}$, and this has two consequences for our encoding. A member who hashes an all-zero $\mathrm{Exp}$ lets anyone sign for that member's own seat. And since $2^{23}=q+8191$, there are 8,191 residues with two encodings. A key has about 16 such entries, and so about $2^{16}$ digests. Testing that a policy's digests are distinct therefore does not show that other members' keys are.

### E.2 The signature check Vf

Put $\gamma=(q-1)/32$. The verifier rounds a coefficient $w'$ to the nearest multiple $2\gamma w_1$, and a hint bit moves $w_1$ to the multiple on the other side of $w'$. Both look awkward in a circuit. But $32\gamma\equiv-1\pmod q$, so multiplying by $-16$ brings $w_1$ from the top of the residue to the bottom.

For example, $w'=3\cdot 2\gamma+5$ rounds to 3 without a hint, and to 4 with one. Here $-16w'\equiv 3-80=-77$, and that residue has just two representatives $v$ in $[-q,q)$. The small one, $-77$, is 3 modulo 16. The large one, $q-77$, is 4 modulo 16. So the prover supplies $v$ alone: its low four bits are $w_1$, and its size is the hint. This works for every residue, by Lemma 3(a) of [hidden standard signatures](../signing/hidden-stock-signatures.md).

One check $\mathrm{Vf}(\mathrm{kd},\mathrm{msg})$ has the following words in the region. Integers are stored in *planes*, one for each of their bits.

- *Glued* to the rest of the circuit are $\mathrm{tr}$ (8 words), the message $\mathrm{msg}$ (4), $\mathrm{cx}$ (1) and $\mathrm{Exp}$ (5,888). The word $\mathrm{cx}$ is the bytes 0 and 6, followed by the 6-byte context $\mathrm{ctx}$ of A.1.
- *Free* for the prover to fill are $z+2^{19}$ ($7\times 256$ coefficients, in 20 planes), $v+2^{23}$ ($8\times 256$, in 24 planes), 128 bits $\mathrm{rej}$, and intermediate values.

The bit lane has 17,828 constraints on words, which include 11 Keccak-f permutations. They enforce the following.

1. Every coefficient has $|z|\le 2^{19}-121$ and $`-q\le v<q`$. The hint $`h=[\,|v|>(q-1)/2\,]`$ has weight at most 75.
2. The 64-byte hashes are $\mu=\mathrm{SHAKE256}(\mathrm{tr},\mathrm{cx},\mathrm{msg})$ and $\tilde c=\mathrm{SHAKE256}(\mu,\mathtt{w1Encode}(v\bmod 16))$.
3. The polynomial $c$ is the output of `SampleInBall`, of weight $\tau=60$, on the first 136 bytes of $\mathrm{SHAKE256}(\tilde c)$. The bits $\mathrm{rej}$ mark the bytes that it rejects.
4. The *monomials* are right. The product lane cuts its integers into digits of up to three bits, and looks up a power of the field's generator for each. Any function of three bits is affine in the products of those bits, so the bit lane commits these products and checks them.

The product lane has $280\times 64$ constraints. With $(\mathbf{A},t')$ the reading $a$ of the glued words, they enforce

```math
16(\mathbf{A}z+t'c)+v=0\quad\text{in }R_q.
```

The string $`x_{ij}[p]`$ is read at the point $`1753^{2\,\mathtt{BitRev}_8(m)+1}`$, where $m=4(p\bmod 64)+\lfloor p/64\rfloor$. That point is coordinate $m$ of FIPS 204's NTT, and $(\mathbf{A},t')$ are the polynomials with these values.

The glue enforces that $\mathrm{kd}$ is $`\mathrm{KH}_{\mathrm{mlk}}`$ of the constants and the glued $\mathrm{tr}$ and $\mathrm{Exp}$ (`ml.key`), that $\mathrm{cx}$ is its constant (`ml.ctx`), and that word 0 of the region is all ones.

The constraints themselves are written out on three other pages.

- *Ranges and the hint* are the carry chains of Lemma A1(b) of [the range and sampling lemmas](../recursion/sampling-folding-encoding-lemmas.md). For $z$ they have $n=19$, $B=2^{19}-121$, $c_0=s$ and $`c_{19}=0`$. For the range of $v$ they have $n=23$, $B=2^{23}-2^{13}$, $c_0=0$ and $`c_{23}=0`$, and for the hint $n=23$, $B=2^{22}-2^{12}$, $c_0=s$ and $`h=c_{23}`$.
- *The hint's weight and Keccak* are the adders and the 25 constraints per round in the proofs of Lemmas W and K of [the lemmas on the check](../signing/stock-signer-row-lemmas.md).
- *The sampler* is items 1 to 4 before Lemma A2 of the range and sampling lemmas. The two tests of item 2 are exact additions, with one AND for each carry.
- *A monomial* is one AND.
- *The product lane* is Section D of [its page](../signing/product-lane-signature-proof.md), at $(k,l)=(8,7)$ with a hidden matrix, $w=2\gamma v$, the masks $N_j$ of E.1 and a quotient $k'$ of 27 bits.

### E.3 The constraints of A

Each cell $i$ of a transaction publishes $`\mathrm{rk}_i`$, a commitment to the policies of its two inputs. A policy commits in turn to a threshold $t$ and to a tree of key digests, whose leaves are the members' *seats*. The proof A shows that each of these policies has enough signatures. Its relation is in A.3, and these are the constraints that express it.

- *The message.* Free values $`\mathrm{rk}_0,\ldots,\mathrm{rk}_{31}`$ give $R$ under $`\mathrm{KH}_{\mathrm{R}}`$, and free values $m_0,m_1,m_2$ give $M$ under $`\mathrm{KH}_{\mathrm{sc}}`$. Bits $x,y$ (`a.k.bit`) pick $m_k$: it is $m_2$ if $y=1$, else $m_1$ if $x=1$, else $m_0$. Then $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{cv}])`$, where $\mathrm{cv}$ is a free word.
- *The checks.* For every $`j<r`$, $`\mathrm{Vf}(\mathrm{kd}_j,\mathrm{msg})`$ holds (`ml.region`, `ml.msg`). With the member's upgrade word $`\mathrm{uw}_j`$, the leaf $`\mathrm{KH}_{\mathrm{pl}}(\mathrm{kd}_j,\mathrm{uw}_j)`$ (`sig.tie.key`) climbs the levels pn0 to pn3, by the bits of the seat $`\mathrm{idx}_j`$ (`sig.idx.bit`), to a root $`\mathrm{kr}_j`$ (`sig.leaf`). The check's policy is $`\mathrm{pol}_j=\mathrm{Com}_{\mathrm{pol}}(\mathrm{KH}_{\mathrm{pol}}([\mathrm{alg},t_j],\mathrm{kr}_j))`$ (`sig.alg`, `com.pol`).
- *The chain.* The count starts at $n_0=1$. Each later check has a bit $`\mathrm{nw}_j`$ (`a.nw.bit`), which is 1 if it starts a new run. If it is 0, then $`\mathrm{pol}_j=\mathrm{pol}_{j-1}`$ (`a.same`) and $`\mathrm{idx}_{j-1}<\mathrm{idx}_j`$ (`a.order`). The count is $`n_j=1+(1-\mathrm{nw}_j)\,n_{j-1}`$ over the integers, by the block's adder.
- *The slots.* For $`i<32`$, a bit $b_i$ (`cl.mask.bit`) says that cell $i$ is covered. For each action $`a\in\{0,1\}`$, two bits (`cl.ai.bit`) select a unit vector of length 4, and $`e_{ia}`$ is $b_i$ times that vector. It picks the policy $`y_a=\sum_{j<r}e_{iaj}\,\mathrm{pol}_j`$ (`a.pick`). If $b_i=1$, then $`\mathrm{rk}_i=\mathrm{Com}_{\mathrm{rk}}(\mathrm{KH}_{\mathrm{rk}}(y_0,y_1))`$ (`cl.rk`, `com.rk`).
- *The thresholds.* The word $\mathrm{cov}=\sum_ib_i2^i$ equals $\mathrm{cv}$ (`a.cov`). The word $`u_j=\sum_{i,a}e_{iaj}2^{i+32a}`$ has a bit for each of the 64 actions, so it is nonzero just when some action picks check $j$. For $`j<r`$ we ask that $u_j(n_j+t_j)=0$ in $`\mathbb{F}_{2^{64}}`$ (`a.need`), and for $j\ge r$ that $u_j=0$ (`a.spare`).

The root is $\mathrm{sn}(\mathrm{PART}(\mathrm{cov},M,R),Z)$, and the statement is $`\mathrm{St}=\mathrm{KH}_{\mathrm{agg}}([9,0],\mathrm{reg},\mathrm{root})`$. Altogether A makes $120+792r$ hash calls, and its region takes about 215 blocks per check. At $r=3$ that is 2,496 calls and a region of 644 blocks, or 3,140 blocks in all.

As in B.1, Col is the event of a hash collision, and a policy is *Met* on $\mathrm{msg}$ if $\mathrm{Vf}$ holds on $\mathrm{msg}$ at $t$ distinct leaves of its tree.

**Lemma (constraints of A).** Suppose that these constraints hold and Col does not occur. Then for each cell $i$ in $\mathrm{cov}$, both policies to which $`\mathrm{rk}_i`$ opens are Met on $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{cov}])`$.

*Proof.* Since $b_i=1$, the vector $`e_{ia}`$ has a single 1, at some $`j<4`$. No other action touches bit $i+32a$ of $u_j$, so $u_j\ne 0$. Hence $`j<r`$, $`y_a=\mathrm{pol}_j`$, and $n_j=t_j$ as words, so that $1\le t_j\le r$. The run of $n_j$ checks that ends at $j$ has one policy, and so one $(t,\mathrm{kr})$. Its seats rise, so its leaves are distinct, and $\mathrm{Vf}$ holds at each on the one $\mathrm{msg}$. ∎

This is the first half of Lemma I′ of B.1, read on the constraints. It says nothing when $\mathrm{cov}=0$, and indeed one signature under any key then gives a proof. Validators ask that $\mathrm{cov}$ cover every cell, and that there be at least one.

### E.4 The check is correct (KF) and complete (KC)

Appendix B assumes that a witness of the check yields a valid signature, and that nearly every valid signature has a witness. We prove both for the constraints of E.2, from six lemmas on their parts. The names are those of [the page that collects them](../signing/stock-signer-row-lemmas.md), whose Section 2 follows the same two proofs step by step through FIPS 204's algorithms.

| Lemma | Constraints | Proof |
|-|-|-|
| Z | The range of $z$ | Lemma A1 of [the range and sampling lemmas](../recursion/sampling-folding-encoding-lemmas.md) |
| H | The range of $v$, the hint and $w_1$ | Lemma A1(d) there, and Lemma 3(a) of [hidden standard signatures](../signing/hidden-stock-signatures.md) with $E=-v$ |
| W; K | The hint's weight; Keccak | On the page that collects them |
| B | `SampleInBall` | Lemma A2 of the range and sampling lemmas |
| R′ | The ring equation | Lemma 9 of [the product lane](../signing/product-lane-signature-proof.md), with $w=2\gamma v$ |

Each check's constraints are a shifted copy of the first's, and in the region they share only word 0. So we can treat the checks one at a time.

**Lemma KF (the check is correct).** Let a witness of A satisfy the constraints of both lanes and the glue, and let check $j$ open its key digest to $([\mathrm{alg}],\mathrm{text},\mathrm{tr},\mathrm{Exp})$ of some string $\mathrm{vk}$ of 2,592 bytes on which `ExpandA` stops, so that $\mathrm{Exp}$ is defined. Then FIPS 204's Verify accepts $\mathtt{sigEncode}(\tilde c,z,h)$ on $(\mathrm{vk},\mathrm{msg},\mathrm{ctx})$.

*Proof.* An entry of $\mathrm{Exp}(\mathrm{vk})$ is $s\oplus N$ with $s=(Y+N)\bmod q$, so its reading is $s-N\equiv Y$. Each is read at its own point of the standard's NTT (E.2), so $\mathbf{A}z+t'c$ is Verify's $w'$. Lemma R′ then gives $v\equiv-16w'\pmod q$, and Lemma H gives $v\bmod 16=\mathtt{UseHint}(h,w')$. Lemmas Z and W give Verify's tests on $z$ and $h$. Lemma K gives its $\mu$ and $\tilde c$, since $(\mathrm{cx},\mathrm{msg})$ is the standard's formatted message, and Lemma B gives $c=\mathtt{SampleInBall}(\tilde c)$. Last, the encoding decodes to the same $(\tilde c,z,h)$, by Lemma 4 of [hidden standard signatures](../signing/hidden-stock-signatures.md). ∎

The converse fails only on the set $\mathrm{Out}$ of signatures for which `SampleInBall` reads past 136 bytes. For a random SHAKE, a signature falls there with probability $2^{-87.7}$. The circuit has no counterpart of Verify's rules for parsing, since the host decodes the signature.

**Lemma KC (the check is complete).** Let $\mathrm{vk}$ be any string of 2,592 bytes, and $\mathrm{msg}$ any 32 bytes. Suppose that Verify accepts a string $\sigma\notin\mathrm{Out}$ on $(\mathrm{vk},\mathrm{msg},\mathrm{ctx})$. Then $\mathrm{vk}$ has a digest $\mathrm{kd}$, and the constraints of $\mathrm{Vf}(\mathrm{kd},\mathrm{msg})$ have a solution, which one pass over them computes from the run of Verify.

*Proof.* Verify ran `ExpandA` to its end, so $\mathrm{Exp}(\mathrm{vk})$ is defined. Set the glued words to $\mathrm{tr}$, $\mathrm{msg}$, $\mathrm{cx}$ and $\mathrm{Exp}(\mathrm{vk})$, set word 0 to all ones, and compute the calls of $`\mathrm{KH}_{\mathrm{mlk}}`$. Then the glue holds.

Decode $\sigma$ to $(\tilde c,z,h)$, and compute $c$ and $w'$ as Verify does. Lemmas 3(a) and 4 of [hidden standard signatures](../signing/hidden-stock-signatures.md) give $v\in[-q,q)^{2048}$ with $v\equiv-16w'$ and $v\bmod 16=\mathtt{UseHint}(h,w')$, where $`h=[\,|v|>16\gamma\,]`$ has weight at most 75. Verify also checked that $|z|\le 2^{19}-121$. So $v+2^{23}$ fits its 24 planes, and $z+2^{19}$ its 20. The constraints on ranges, hints and weight define their own carries, and hold exactly when these bounds do (Lemmas Z, H and W).

Each word of a sponge has one constraint that defines it (Lemma K), so computing the permutations solves those. They give Verify's $\mu$. Since $v\bmod 16$ is Verify's $w_1$ and Verify accepts, they also give the $\tilde c$ of $\sigma$. As $\sigma\notin\mathrm{Out}$, the sampler's constraints have a solution, with output $c$ (Lemma B).

The reading of $\mathrm{Exp}(\mathrm{vk})$ is the true key, as in Lemma KF, so $\mathbf{A}z+t'c=w'$. Multiplying $16w'+v\equiv 0$ by $-2\gamma$ gives $w'\equiv 2\gamma v$. Set every monomial to its product, and the "if" direction of Lemma R′ solves the product constraints. ∎

Both lemmas are about the constraints as described. That the prototype's circuit consists of them, with the checks placed apart, FIPS 204's twiddle factors and index orders, and fields wide enough for every stored sum, is tested (E.7) and not proved. This is why B.1 keeps KF and KC as assumptions. The [hash-node design](hash-node-design.md) uses the same constraints, at other positions and with other evaluators.

#### The adder ring

The product lane has a layer that is never committed (E.5). The *adder ring* is an option that avoids it, by checking the same equation with bit constraints alone. It takes the NTT of $z$, $c$ and $v$ with ordinary adders, and tests the equation at each of the 256 points. The [code for hidden standard signatures](../../code/shared/signature-rows) has a circuit of this kind.

Three economies keep it small. It seldom reduces modulo $q$, and lets integers grow under a public bound instead. It never subtracts, but complements the bits and keeps track of a public offset. And it nearly halves the multiplications by [Winograd](https://doi.org/10.1109/tc.1968.227420)'s trick for inner products:

```math
k_0Z_0+k_1Z_1=(k_1+Z_0)(k_0+Z_1)-k_0k_1-Z_0Z_1.
```

Here the $k_j$ are entries of the key's matrix, and the $Z_j$ come from the signature. The products $k_0k_1$ can be stored with the key, and the products $Z_0Z_1$ are shared by all eight rows. So a point takes 36 multiplications instead of 64.

**Terms.** Letters are local here. Each of the 64 bit positions of a word runs its own copy of each gadget, with its own constants. A constraint may read bits at any position (G.2), which is how the butterflies below move coefficients between positions. A *form* is an XOR of committed bits and of the constant 1 (word 0), and an AND constraint commits the product of two forms.

A *term* is an integer $X$ whose bits are forms. It comes with a public *bound* $m\ge X$, has no more bits than $m$ has, and has a public *offset* $o$. Its *value* is $(X-o)\bmod q$. A *wire* is a term whose bits are committed. The complement of an $n$-bit term has bound $2^n-1$, offset $2^n-1-o$, and the opposite value. Halves are taken modulo $q$.

**Five gadgets.**

- *Sum* adds terms. Let $m$ be the total of their bounds, of $n$ bits, and $o$ the total of their offsets. In each column $`k<n`$, from the lowest, replace three bits $a,b,d$ by their XOR until at most two are left, $x_k$ and $y_k$. If $`k<n-1`$, each replacement commits a carry $\kappa$ in column $k+1$, with $(a\oplus d)(b\oplus d)=\kappa\oplus d$. Then commit $`s_0,\ldots,s_{n-1}`$ and put $\kappa_k=s_k\oplus x_k\oplus y_k$. Ask that $\kappa_0=0$, and that $`(s_k\oplus y_k)(s_k\oplus x_k)=\kappa_k\oplus\kappa_{k+1}`$ for $`k<n-1`$. The output is the wire $s$, with bound $m$ and offset $o$.
- *Table* multiplies a digit $d$ of $n\le 4$ bits, at place $p$, by a constant $\lambda$. Let $t$ be its top bit, let $y$ be its lower $n-1$ bits XORed with $t$, and commit the products of the bits of $y$. Put $\alpha=\lambda 2^p/2$, $\omega=(2^{23}-1)/2$ and $T(y)=((2y+1-2^n)\alpha+\omega)\bmod q$. The output term has the 23 bits of $T(y)$, as polynomials in the bits of $y$, each XORed with $t$. Its bound is $2^{23}-1$, and its offset is $\omega-(2^n-1)\alpha$. To multiply a term of offset $o$ by $\lambda$, Sum the Tables of its 4-bit digits and add $\lambda o$ to the offset.
- *Reduce* shortens a wire and clears its offset. It Sums three things: the low 23 bits, with bound $2^{23}-1$ and the wire's offset; the Tables with $\lambda=1$ of the 4-bit digits from bit 23 up; and the constant $C\in[1,q]$, with bound $q$ and offset $C$, that makes the total offset 0 modulo $q$.
- *Product* takes wires $`a<2^{26}`$ and $y$, both of offset 0, to terms whose values add to $(2a-M)y$, where $M=2^{26}-1$. Let $3y$ be the Sum of $y$ and $2y$, of $n$ bits. For each $`g<13`$, let $b_0,b_1$ be bits $2g$ and $2g+1$ of $a$. AND constraints select $w=y$ if $b_0\ne b_1$, and $w=3y$ otherwise. One term is $4^g$ times the integer whose top bit is $b_1$ and whose $n$ lower bits are those of $w$, each XORed with $1\oplus b_1$. It has bound $4^g(2^{n+1}-1)$ and offset $4^g2^n$. The other is $4^g(1\oplus b_1)$, with bound $4^g$ and offset 0.
- *Close* tests that $q$ divides a nonzero wire $X$ of at most 27 bits. With $h=\lfloor X/2^{23}\rfloor$, commit the products of the four bits of $h$, and ask that the low 23 bits of $X$ be those of $(h+1)q$.

**The circuit.** Write $z_7=c$. The inputs are $z_j+2^{19}$ for $`j<7`$, in 20 bits, $z_7+1$ in 2 bits, and $v_i+2^{23}$ for $`i<8`$, in 24 bits. The added constants are their offsets. At each point there are also the key's 23-bit strings $`k_{i0},\ldots,k_{i7}`$ and $\xi_i$, of offset 0. An input or key string of $n$ bits has bound $2^n-1$. A hat denotes a polynomial's values at the 256 odd powers of 1753.

1. Each $z_j$ and $v_i$ passes eight levels of butterflies $(a,b)\mapsto(a+\zeta b,a-\zeta b)$, which split $\mathsf{X}^{2m}-\zeta^2$ into $\mathsf{X}^m-\zeta$ and $\mathsf{X}^m+\zeta$, starting from $\mathsf{X}^{256}+1$. A butterfly is one multiplication by $\zeta$ and two Sums, one of them with the complement. The product enters both with the largest integer of its bit length as its bound.
2. At each point, $Z_j$ is the Reduce of the result for $z_j$, and $\eta$ is the Sum of the Products of $`(Z_j,Z_{j+1})`$ over even $j$.
3. For each $i$, Sum the wire of $\hat v_i$, the Products of the Sums $`(k_{i,j+1}+Z_j,\ k_{ij}+Z_{j+1})`$ over even $j$, and the complements of $\eta$ and $\xi_i$. Then Reduce and Close.

The *key map*, which takes the place of $\mathrm{Exp}$, is

```math
k_{ij}=8\hat{\mathbf{A}}_{ij}\bmod q\ \ (j<7),\qquad k_{i7}=8\hat t'_i\bmod q,\qquad \xi_i=\sum_{j\text{ even}}(2k_{i,j+1}-M)k_{ij}\bmod q.
```

**Lemma (adder ring).** Let word 0 be all ones. For any input bits and key strings, the constraints have a solution if and only if, for every $i$ and at every point,

```math
2\sum_{j<8}k_{ij}\hat z_j+\hat v_i+\sum_{j\text{ even}}(2k_{i,j+1}-M)k_{ij}-\xi_i\equiv 0\pmod q.
```

The solution is then unique. Under the key map, the condition is $16(\mathbf{A}z+t'c)+v=0$ in $R_q$.

*Proof.* We go through the gadgets in order. Apart from the final test of Close, the constraints of each have exactly one solution.

*Sum.* The majority of three bits is $(a\oplus d)(b\oplus d)\oplus d$, so each replacement keeps the total modulo $2^n$. Since $s_k\oplus y_k=x_k\oplus\kappa_k$ and $s_k\oplus x_k=y_k\oplus\kappa_k$, the last constraints say that the $\kappa_k$ are the carries of $x+y$. So $s$ is the total modulo $2^n$. The total is at most $`m<2^n`$, so $s$ equals it, and values add.

*Table and Reduce.* If $t=0$ then $y=d$. If $t=1$ then $d=2^n-1-y$, and the term is $2^{23}-1-T(y)\equiv\omega-(2y+1-2^n)\alpha$. Either way it is $(2d+1-2^n)\alpha+\omega$ modulo $q$, and has the value $\lambda 2^pd$. So Reduce keeps the value, and its output is at least 1.

*Product.* The two terms add to $4^g(2^n+w)$ if $b_1=1$, and to $4^g(2^n-w)$ otherwise. In both cases that is $4^g(2^n+(2b_0+4b_1-3)y)$, so over all $`g<13`$ the value is $(2a-M)y$.

*Close.* For $1\le j\le 16$, the multiple $jq=j2^{23}-8191j$ has $h=j-1$, and $17q>2^{27}$. So for $`1\le X<2^{27}`$ the test passes exactly when $q$ divides $X$.

*Widths.* A wire below $2^{32}$ has at most 8 digits, so its multiple by $\zeta$ is below $2^{26}$, and the transforms have bounds below $`2^{24}+8\cdot 2^{26}<2^{30}`$. Then $Z_j$ has a bound below $4\cdot 2^{23}$. Its sums with key strings have bounds below $`5\cdot 2^{23}<2^{26}`$, and their triples have at most 27 bits. Four Products have a bound below $`2^{56}/3<2^{55}`$, so the last Sum has one below $`2^{55}+2^{56}/3+2^{31}<2^{56}`$. Its Reduce has at most 9 digits, and so a bound below $`11\cdot 2^{23}<2^{27}`$.

*The equation.* Eight levels of butterflies give the hat map, a ring isomorphism onto $`\mathbb{Z}_q^{256}`$ (see the proof of Lemma 9 of [the product lane](../signing/product-lane-signature-proof.md)), so $Z_j\equiv\hat z_j$. Expanding,

```math
(2k_{i,j+1}+2Z_j-M)(k_{ij}+Z_{j+1})-(2Z_j-M)Z_{j+1}=2k_{ij}Z_j+2k_{i,j+1}Z_{j+1}+(2k_{i,j+1}-M)k_{ij}.
```

So the value of the last Sum is the left side of the condition. Under the key map its last two summands cancel, and $`2k_{ij}`$ is 16 times the matrix's entry. ∎

In the proofs of Lemmas KF and KC, with the key map in place of $\mathrm{Exp}$, this lemma replaces the signed reading and Lemma R′. Its "if" direction gives KC, so no completeness is lost. It too is about the circuit as described. The prototype's adder ring is [tested](../../code/systems/standard-parts-design/authority/parts.out) against the same two implementations of ML-DSA as the product lane (E.12).

### E.5 What the lanes add to the proof

The lanes add rounds to the proof system, and each round needs a bound on its error and a mask for its message. Appendix G proves both, following Theorems 1 and 2 of [the product lane](../signing/product-lane-signature-proof.md), and here we put in A's parameters. The witness has $2^{\mathrm{nb}}$ blocks, the product lane has room for $2^e$ constraints, and the verifier opens $t_0$ columns of the first commitment, which has at most $L_0$ nearby codewords.

**Soundness.** Theorem I of Appendix G gives these errors, in units of $L_0/2^{192}$.

| Round | Error |
|-|-|
| The challenge that batches the product constraints | $2^e$ |
| The $e$ rounds of the first sumcheck layer | 5 |
| The challenge that joins the layers | 16 |
| The $4+e$ rounds of the second layer | 8, and 11 in one of them |
| The challenge that batches the remaining claims | 17 |
| The region's $\mathrm{nb}$ rounds over blocks | 2 |

All are below the $2^{31}$ that one round has even without lanes, so the bound of $2^{-132}$ per round stands. For $r\le 4$ [we compute](../../code/systems/standard-parts-design/lane_errors.py) that the largest, $2^eL_0/2^{192}$, is below $2^{-162}$ at the list parameter $M$ that Appendix G takes. It is below $2^{-168}$ at the least $M$ that gives 132 bits.

**The uncommitted layer.** A product constraint equates two products of five *gates*, each of degree 8 in fixed linear forms. One layer of sumcheck reduces the constraints to claims about the gates, and a second reduces those to claims about the witness. The ten tables of gate values are never committed. That does not affect the bounds in the random-oracle model. But the heuristic that carries them to a real hash must now cover a two-layer GKR protocol, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that it can fail for a GKR-based argument. E.10 prices removing the layer.

**Hiding.** Lemma (hiding with lanes) of Appendix G needs room for the random *pads* that mask the messages. The pads of the region's rounds compete with the masks of the opened columns, which requires $`t_0\le 121-2(2\,\mathrm{nb}+7)`$. The product lane takes a further $50+11e+2\max(0,e-\mathrm{nb}-2)$ *W-pads* from the random part of the witness.

| Checks, $r$ | 1 | 2 | 3 | 4 |
|-|-|-|-|-|
| $\mathrm{nb}$ | 11 | 12 | 12 | 13 |
| $e$ | 15 | 16 | 16 | 17 |
| $t_0$ | 38 | 43 | 46 | 42 |
| Largest $t_0$ allowed | 63 | 59 | 59 | 55 |
| W-pads | 219 | 230 | 230 | 241 |

The W-pads lie two to a position, from 97 on (G.5). They end at position 217 at the latest, clear of the pads that the lemma calls late. The lemma also asks for $k_0=6$, $R\ge 48$, and a multiple of the constant bit in every slot $\mathsf{s}$. A has $k_0=6$ and $R=52$, and each of its gates has $\mathsf{s}=0$ or 1 (Section C of the product lane). Set-up asserts all of these (C.8).

### E.6 Checking the hash keys and the evaluators

**The hash keys.** Our bounds treat BLAKE3 under the proof system's keys as an oracle, so we need to know that A never calls it under those keys. [A mechanical check](../../code/systems/standard-parts-design/authority/keys.out) reads this off the wired blocks of the circuit. At $r=3$ it finds 2,496 compressions and no extended output. Each has as its key one of 13 constants or the previous compression's output, and never a free value. Counters, lengths and flags are constant.

Each signature check makes 784 calls under mlk, one under pl, one under each of pn0 to pn3, and three under pol. The rest of A makes 96 under rk, 16 under R, three under st, two each under sc and agg, and one under msg. Where a key has two uses, their inputs differ in length. Start-up tests that the constants differ from the proof system's keys. A chained compression can still equal an inner call of the oracle, but only if their chaining values meet, and the model of B.2 assumes that they do not.

**The evaluators.** The verifier ends by evaluating the matrices of both lanes at a random point. For speed it runs compiled tables that regroup those sums, and so does the prover. The digest $\mathrm{reg}$ binds the constraints, but not the tables, and that gap matters. With 8 of the 53,484 bit constraints [blanked in the tables](../../code/systems/standard-parts-design/authority/evaluators.out), the verifier accepts a forger who knows only $\mathrm{vk}$.

A test that compared the tables with themselves would not find such a fault. So every role must run the *evaluator test* at start-up, which compares them with the constraints that $\mathrm{reg}$ digests. They agree for $r=1$ to 4, at random and at partly Boolean points, and the test catches the blanked constraints and three faults planted in the indices. The test says nothing about a fault that strikes after start-up. A fault on just one evaluation path would split consensus. It would touch supply integrity only in form T, and only if the faulty map were not multilinear.

### E.7 Comparing the constraints with the code

The labels of E.2 and E.3 are the names of checks in the code of [the relation](../../code/shared/sealed-cells/flat/src/relation.rs) and of [the signature check](../../code/shared/sealed-cells/mldsa/src/lib.rs). [Its tests](../../code/systems/standard-parts-design/authority/parts.out) run the range and hint constraints on all $2^{20}$ values of $z$ and all $2^{24}$ values of $v$, the count on all weights, and the sampler against `SampleInBall` on skewed streams. They also bound every sum that the product lane stores, and [one more](../../code/shared/sealed-cells/mldsa/tests/apart.rs) finds each check's bit constraints to be a shifted copy of the first's. [The code that builds the region](../../code/shared/signature-rows/mldsa/src/lib.rs) asserts the same of the product constraints.

The twiddle factors and index orders rest on runs against two public implementations of ML-DSA (E.12). The comparison does not cover the prover's regrouped sums, or the verifier inside the tower's circuits.

### E.8 The price of three checks

We take $r=3$ because it covers 2-of-3, 3-of-$`n`$ and payments from three accounts. It also fits in the same $2^{12}$ blocks as $r=2$, with the same depth of product lane, while $r=4$ outgrows both. Every wallet pays for all $r$ checks. So a single signer's proof takes 2.1 times as long as at $r=1$, and 2.7 times as long as in the base design (Appendix I).

Times are from [a benchmark](../../code/systems/standard-parts-design/authority/bench.out) on one core of a Xeon Platinum 8375C, and run from the minimum to the median. Proving includes verifying the $r$ signatures, building the witness and checking the result. Every shape here has between 132.1 and 133.3 bits per round.

| Proof | Blocks | Proving (s) | Verifying (ms) | Verifier's hash calls | Bytes | Proving with a seeded pin (s) | Bytes with one |
|-|-|-|-|-|-|-|-|
| A, $r=1$ | 1,127 | 0.22–0.23 | 1.9–2.0 | 1,692 | 73,243 | 0.19–0.20 | 65,627 |
| A, $r=2$ | 2,134 | 0.33–0.35 | 2.6–2.7 | 1,947 | 85,899 | 0.32 | 76,947 |
| A, $r=3$ | 3,140 | 0.46–0.47 | 3.3–3.4 | 2,082 | 93,883 | 0.42–0.44 | 83,755 |
| A, $r=4$ | 4,147 | 0.69–0.74 | 4.0–4.1 | 2,126 | 96,163 | 0.70–0.73 | 81,739 |
| P | 157 | 0.04 | 0.4 | 1,250 | 49,171 | 0.04 | 42,883 |

The value proof P is for a note tree of depth 48. Together P and A take 143 kB, or 127 kB with the seeded pin, against 114 kB in the base design. Verifying them takes 3,332 hash calls, against 2,716.

At $r=3$ the prover uses 0.3 GB. In its fastest run, the two levels of commitment took 0.16 s, the product lane 0.14 s, the region's rounds 0.07 s and the witness 0.02 s. [Without GFNI or wide carry-less multiplication](../../code/systems/standard-parts-design/authority/bench_plain.out), proving takes 0.42, 0.63 and 0.85 s at $r=1$, 2 and 3.

### E.9 Other ways to bind the key

Of a check's 1,007 blocks, 784 hash the key, 215 are the region, and 8 place the key in its policy. So the key is where to look for savings. A [script](../../code/systems/standard-parts-design/alternatives.py) computes the figures of this section and the next two.

| Binding | Blocks for the key | Effect |
|-|-|-|
| BLAKE3 of $\mathrm{tr}$ and $\mathrm{Exp}$, as in E.1 | 784 | The layout is fixed forever, and a key has many digests |
| SHAKE128 of the same bytes, in the bit lane | 882 | No gain |
| The same with twelve rounds, the permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342); RFC 9861) | 441 | A check is 34% smaller |
| Take $\mathrm{kd}=\mathrm{tr}$, and compute $\mathrm{tr}$, `ExpandA` and the NTT of $t_1$ in the lanes | about 1,100 | The digest depends on no layout. A check is 31% larger, and needs a bound on rejections. The [count](../../code/signing/stock-signer-row-lemmas/counts.out) is for form X of [the lemmas on the check](../signing/stock-signer-row-lemmas.md) |
| One matrix for all keys, as in class S of the [hash-node design](hash-node-design.md) | 99 | The region also [falls to 159 blocks](../../code/systems/standard-parts-design/authority/bench.out), but key generation is no longer the standard's |

### E.10 The price of removing the uncommitted layer

We could simply commit the ten gate values. We compute that this takes about 251,000 words, or 1,200 more blocks per check, which makes a check 2.2 times as large. Or we could verify the constraints in a single layer of sumcheck, of degree 40. We estimate 11 kB more proof, 9% more hash calls for the verifier and 17–39% more time, and the masks and seals would have to be redone.

The adder ring of E.4 needs no product lane, and leaves the verifier one claim about the region instead of two. The benchmark of E.8 times it too.

| At $r=3$ | Product lane | Adder ring |
|-|-|-|
| Blocks | 3,140 | 5,845 |
| Proving | 0.46–0.47 s | 0.55–0.57 s |
| Proof | 94 kB | 101 kB |
| Verifier's hash calls | 2,082 | 2,212 |
| Verifying | 3.3–3.4 ms | 6.1–6.6 ms |
| Prover's memory | 0.32 GB | 0.40 GB |

The adder ring stores the key differently, and so gives other key digests. A chain would have to choose at genesis.

### E.11 What SLH-DSA would cost

Could the same circuit check a hash-based standard instead? We price SLH-DSA-SHAKE-256f and -256s (FIPS 205), which share ML-DSA-87's NIST category. Their verifier walks hash chains whose lengths depend on the signature, while a circuit has a fixed size. It can allow every chain its full 15 steps. Or it can set a budget for the total, and have the signer try again when a signature exceeds it. We compute these sizes for one check, at 3.04 blocks per Keccak-f permutation, with a budget that 99% of signatures meet.

| Set | Full chains: permutations | Blocks | With a budget: permutations | Blocks |
|-|-|-|-|-|
| 256f | 17,803 | 54,100 | 9,703 | 29,500 |
| 256s | 8,578 | 26,000 | 4,858 | 14,800 |

An ML-DSA-87 check takes about 1,000 blocks. Hiding shapes of A's family, with $k_0=6$ in Appendix G, end at $2^{15}$ blocks, so three checks of these sets never fit, and 256f with full chains does not fit once. The figures with a budget allow four words per permutation for a selector, and nothing for carrying each chain's end to its place among the 67 that are hashed together, so they understate the size.

The SHA2 sets walk their chains with SHA-256, which is cheaper here. At one constraint for each 64 bits of addition or AND, and 192 constraints to a block, we estimate 1.9 blocks for a compression of SHA-256, 4.8 for one of SHA-512, and about 10,800 for a check of 256s with a budget. Three would about fill the $2^{15}$ blocks.

The device, which runs KeyGen and Sign twice from its seed, would pay too. Counting as [Saarinen](https://eprint.iacr.org/2024/367) does, they take about 17,400 and 350,000 permutations at 256f, and 279,000 and 3.3 million at 256s. At about 13,700 cycles each, the cost of a hash call on a Cortex-M4 (Table 5 there, from the pqm4 benchmarks), we estimate 10 billion and 98 billion cycles for an approval, against 44–106 million for the whole of [an emulated approval](../../code/shared/mldsa-signer/totals.out) with ML-DSA.

### E.12 Tests and limits of A

[The runs on A](../../code/systems/standard-parts-design/authority/) force about 70 false witnesses through the prover for each $r$ from 1 to 4, and all are refused. These runs have few queries and no grinding, and those for $r=3$ run at the real parameters too. Each of 27 named constraints has an attack that is refused, and that succeeds once the constraint is deleted. For 25 it succeeds on a real proof, and for the two that switch off the whole check, `ml.region` among them, on the relation run directly. A flipped bit is refused in each of a check's 44,636 words. The check agrees with two public implementations of ML-DSA on 817 honest, altered and boundary signatures, the boundary ones under a key with $t_1=0$, and a second implementation of E.1 reproduces $\mathrm{kd}$ on two test keys.

These forgeries run the honest prover on a false witness. G.9 adds provers that change one word of a proof, or cheat on the product lane in two fixed ways. Against provers who adapt several messages of the lanes' rounds, the evidence is Theorem I alone. The code that builds the witness is not constant-time, since it branches on the signature and the key.

## Appendix F. The one-layer seal and the tower

Each payment comes with two *wallet proofs*, the value proof P and the authority proof A, and for 512 payments they add up to 73 MB. Can one short proof stand in for them all, without recursion? The *one-layer seal* (form 1) is a single non-recursive proof that the verifier of every wallet proof accepts. Wallet proofs use BLAKE3, which the seal treats as an ordinary circuit. The seal's own trees and challenges use SHA-256, which no circuit computes, and which we can therefore model as a random oracle. In that model, if the verifiers were compiled correctly and the formats and hashed strings meet the conditions of F.2, an accepted seal yields accepted wallet proofs (Theorem S). It takes 137–226 kB for 1 to 1,536 payments.

The alternative, form T, carries the recursive tower of the [sealed-cell design](sealed-cell-design.md), our *base design*, over to our P and A (F.7). Its seal takes 71 kB, but supply integrity then needs 19 uses of the random-oracle heuristic, where the one-layer seal needs two. (That counts the uses, and says nothing of how strong each one is.) On the other hand, a one-layer seal cannot be merged or trimmed without the wallet proofs. It also has no hiding layer, so privacy rests on their own zero knowledge.

Letters and labels are local to this appendix. Where it differs from the consensus rules of A.4, those prevail: here a slot may hold no proof, whereas A.4 fills every slot.

### F.1 How the one-layer seal works

The *sealer*, who makes the seal, has to show that it ran the same two verifiers many times. That is a very regular computation, and sumchecks can check all the runs side by side.

Write $V_0$ for the wallet-proof verifier of Appendix G, with real BLAKE3. We [compile](../../code/shared/sealed-cells/seal/src/program.rs) it, once for P and once for A, into a *program*: a fixed list of BLAKE3 calls, some *auxiliary words* of 64 bits that hold its other values, and the constraints that link them. The runs are arranged in two *seal lanes*, lane 0 for the P's and lane 1 for the A's. A lane fixes the id and the rank, 0, that the statements of its proofs hold (A.11). Each wallet proof has a *slot* in its lane.

One expensive step is left out of the programs. The verifier $V_0$ has to evaluate its circuit's constraint matrices at a random point, and the program takes these values on trust, as *hints* $v_j$. Every slot of a lane asks about the same matrices. So a sumcheck can reduce all their hints to one evaluation, which the seal's verifier does itself.

The sealer commits to all the runs as one table of bits, read as 128 rows of a Reed–Solomon code over $\mathrm{GF}(2^{32})$. With few queries, such a commitment binds it only to a short list of candidates. So it at once answers a few random linear questions, the *decoding pins*, which single out one table $`W^{*}`$. The rest of the proof is about that table, and every stage has the same pattern: if something is false on the way in, then the verifier rejects or some claim is false on the way out, except for a small set of challenges.

The stages are analyzed in Section B of [the lemmas on sampling and folding](../recursion/sampling-folding-encoding-lemmas.md), and results numbered B1 to B11 are from there.

| Stage | What it does | Result |
|-|-|-|
| Layers 3 to 0 | Reduces the constraints of the BLAKE3 calls to four linear claims on $`W^{*}`$ | Theorem B8 |
| Accumulation (ACC) | Reduces a lane's hints to one evaluation of its matrices, and a claim for GL | Theorem B9 |
| Glue (GL) | Reduces that claim, and all the lane's other constraints, to one linear claim | Theorem B10 |
| End batching (EB) | Combines the six claims, which have eight terms in all, into one | Lemma B11 |
| Switch (S) | Turns that claim on bits into a claim on code symbols | Lemma B1 |
| Levels | Folds the table to ever shorter vectors, with pins and queries | Lemmas B2, B3 |
| Tail | Sends the last vector in the clear, and finishes the sumcheck | Lemma B4 |

**Order.** The table's Merkle roots and the pins come first, and then the layers. Only then is the statement absorbed, in the clear. It is followed by ACC and GL for lane 0, the same for lane 1, and then EB, S, the levels and the tail. Rounds are *ground*: the sealer must find a nonce that makes some bits of a hash zero, which makes each attempt at a challenge more expensive. The tail's rounds send no nonce, and the verifier finds the least one that works.

**The statement** is the number $n_l$ of slots in use in each lane $l$, and a *fact* for each slot: a cell's digest in lane 0, and the root of A in lane 1. No fact may be the zero digest $Z$. From each fact, the verifier builds the wallet proof's own statement $\mathrm{St}$.

Slot $i$ of lane $l$ has a public *live bit* $`\mathrm{lv}_i`$, which is 1 if $`i<n_l`$ and the slot's fact is not $Z$. In ACC and GL, a constant $c$ is read as $c\cdot\mathrm{lv}$, a dead slot's public words are 0, and the closing weight is multiplied by $\mathrm{lv}$. This design makes every slot live. It takes the first format that fits and repeats the list, so that facts $x,y,z$ fill eight slots as $x,y,z,x,y,z,x,y$ (A.4). The count $n_l$ is that of the padded list, here 8, so the number of payments is not in the statement. Live bits still have a job, because sumchecks run over a power of two, and indices past the last slot are dead.

**Formats.** A *format* $(g,a_0,a_1,X,\text{shape})$ comes from a fixed list. Its shape fixes the numbers of queries, and every round is ground to an error of $2^{-(128+X)}$. We take $X=4$. Lane $l$ has $N_l=8a_l2^g\le 8192$ slots, so $(g,a_0,a_1)=(3,9,8)$ holds 576 P's and 512 A's. We put $L_l=\lceil\log_2N_l\rceil$, or $L$ when the lane is clear. A slot's index has three parts: a high part $`\mathrm{ah}<a_l`$, a low part $`\mathrm{al}<2^g`$, and three bits for its place in a group of eight.

**Layout.** Rounding every dimension of the table up to a power of two would waste much of it, so the layout is *jagged*, in the sense of [Hemo et al.](https://eprint.iacr.org/2025/917), who commit to columns of different heights as one polynomial. A group of eight slots in lane $l$ has its calls in $C_l$ *tiles* of four *quarters* each, and its auxiliary words in $H_l$ more quarters. Tile $t$ gets the number

```math
\mathrm{Eu}(l,\mathrm{ah},t)=l\,C_0a_0+\mathrm{ah}\cdot C_l+t,
```

and its quarter $s$ gets $`U=4\,\mathrm{Eu}+s`$. The auxiliary quarters take the values of $U$ that follow. Each quarter is one block of the table, with number $B=U2^g+\mathrm{al}$, and the code's dimension covers the last block, rounded up by less than 1% in the listed formats. The layers run on the index $E=\mathrm{Eu}\cdot 2^g+\mathrm{al}$, which has $\mathrm{NE}$ bits, and read zeros above its last value.

A linear claim says that $`\langle w,W^{*}\rangle=v`$, for a public *weight* $w$. Weights have the form $\mathrm{in}\otimes\mathrm{eq}(r,\mathrm{al})\otimes\mathrm{top}[U]$, where $\mathrm{in}$ weighs the positions inside a block and $\mathrm{eq}$ is the multilinear extension of equality. All the irregularity is in the short table $\mathrm{top}$, which the verifier fills in.

**The hash** is $G=\text{SHA-256}(\mathrm{tag}\Vert\mathrm{data})$. The tag has 704 bytes, a whole number of SHA-256's blocks, so the state after it can be computed once. It starts with four zero bytes and a name. It holds the circuit digest $\mathrm{reg}$, a SHA-256 digest of the programs, with their constants, the matrices and the region, and the format's numbers in the clear. It also holds the kind of string, the level, the network, the branch of the consensus rules, and a salt. The tag must be longer than any string that a transparent script can hash, and no header or transaction may start as it does.

There are four kinds of string. The *columns* and *nodes* of the Merkle trees end in a block with their index, level and height. An *absorb* takes in a round's message, and opens with its length and the round's number. A *squeeze* derives challenges from an absorb, and is one block after a tag that is constant for each network. That block and the last of a column or node must include SHA-256's padding (rules y2 and y3 of the [seal theorems](seal-oracle-steps.md)).

### F.2 Soundness of the one-layer seal

Each stage has its own theorem. What remains is to join them, and to cover the ways in which our seal is untidy: its jagged layout, its dead slots, its late statement and its missing nonces. We first treat wallet proofs whose hints are all like P's, and F.3 adds the further hints of A.

Round errors are those of Definition 2 of [the seal for many blocks](../recursion/flat-block-seal.md). Each prefix of a transcript defines a *bad set* for the next challenge, and the conclusion holds on every accepted transcript that avoids all bad sets. A ground round's error is the probability that one attempt both passes the grinding test and is bad. Our conclusion is that an extractor outputs, for every live slot, a wallet proof that $V_0$ accepts.

There are three assumptions. The first and last are simple: RO says that $G$ is a random oracle, which may be queried in superposition, and LF that there are finitely many named formats, each with a shape whose pins, folds and queries have error at most $2^{-(128+X)}$ by the count of Lemma B3. The second, H2, says that the programs mean what we intend. It gives clause (b) of the assumption of the [seal theorems](seal-oracle-steps.md) that Theorem L1 of B.3 uses.

**Assumption H2 (correct programs).** For each lane, a fixed map reads a proof and the hints $v_j$ from the committed words of a slot. The slot's public words are those that the seal's verifier builds from its fact.

1. If the slot's calls are true BLAKE3 calls and all the program's constraints hold, then $V_0$, with these hints in place of its own evaluations, accepts that proof on those public words.
2. In that case the words that the program *exports* to ACC are also right. Those read as the hints, and as the arguments of the weights $u_j$ in $v_j=\langle u_j,M\rangle$, are $V_0$'s. Those read as monomials are the products of these arguments. Here $M$ is the table of the circuit's matrices.
3. Conversely, every input so accepted extends to a slot on which the calls and constraints hold.
4. The constraints left to GL have the form that Theorem B10 takes, in the layout of F.1, and the verifier runs GL as in that theorem.

All four are assumptions, and F.6 has a test of the first three. Appendix G fixes neither the format of a program nor the order of its exports. The results below hold for every format and order that meet H2, and that keep the product form, degrees and sizes of Theorem B9 and F.3.

**Lemma Z (jagged layout).** The switch replaces a weight $w$ by $\Phi(w)$, where $\Phi=\sum_j\sigma_j\mathrm{Fr}^j$, the $\sigma_j$ are challenges and $\mathrm{Fr}$ is squaring. For each of the eight terms of $w$ and each $j$, the verifier raises the tables $\mathrm{in}$, $\mathrm{eq}(r,\mathrm{al})$ and $\mathrm{top}$ to the power $2^j$, and multiplies the values of their extensions at its last point. Here $\mathrm{in}$ includes the $\mathrm{eq}$ factor on a block's symbols that EB gives every term (Lemma B11). Its *weight term* is the sum of these products, each times $\sigma_j$ and the term's coefficient to the power $2^j$. In the layout of F.1, the weight term is the value of the multilinear extension of $\Phi(w)$, and Theorem B8 holds.

*Proof.* The indices $(l,\mathrm{ah},\mathrm{al},t,s)$, together with those of the auxiliary quarters, map one-to-one onto the used block numbers $B$. Since $\mathrm{Fr}^j$ is a ring map, $\mathrm{Fr}^jw$ is the product of the $2^j$-th powers of three tables on disjoint index bits, and its extension is a product of three inner products. Apart from the factor that EB adds, $\mathrm{in}$ is itself a product $\tau\otimes\omega$, of weights on the two indices by which Theorem B8 numbers the instances within a tile. The entries of each sum to 1, so the marginals of $\mathrm{in}$ give $\tau$ and $\omega$ exactly. Lemma B1 allows any public $w$.

For the layers, read an absent $E$ as zero words with zero constants. The constraints of the calls have no other constant, so they hold there, and Theorem B8 runs on all $2^{\mathrm{NE}}$ values of $E$. A fold in that theorem is $`\langle w,W^{*}\rangle`$ with $`\mathrm{top}=\mathrm{eq}(\rho,\mathrm{Eu})\,\mathrm{eq}(\mathrm{rs},s)`$, where $\rho$ and $\mathrm{rs}$ are the challenges for the tile and the quarter. The constants of tile $t$ have weight $`\sum_{\mathrm{ah}}\mathrm{eq}(\rho,\mathrm{Eu})`$, because $\mathrm{eq}$ sums to 1 over $\mathrm{al}$. This $\mathrm{top}$ is for the tiles' quarters. It is 0 on the auxiliary quarters and on unused blocks, since the layers read those $E$ as zeros. ∎

Dead slots use the same trick. A slot of zeros satisfies every constraint once the constants are zero too, so nothing in the programs has to be switched off.

**Lemma B (live bits).** If a hint of a live slot is false, or a constraint that it leaves to GL, then ACC and GL end in rejection or in a false claim on $`W^{*}`$, with the errors of Theorems B9 and B10.

*Proof.* Put $`W'=\mathrm{lv}\cdot W^{*}`$, and replace each constant $c$ by $c\cdot\mathrm{lv}$. Where $\mathrm{lv}=1$ the program is unchanged. Where $\mathrm{lv}=0$ every word is 0. By induction, so is every affine combination, bit and Frobenius power of words, every product, every constraint and every factor of ACC, and each summand of ACC has a factor. So the event is that some constraint or hint of $(W',\mathrm{lv})$ is false, over all $2^L$ indices.

Now $\mathrm{lv}$ is one more public word of the slot, which $\mathrm{Fr}$ fixes and whose fold the verifier computes, so Theorems B9 and B10 apply as they stand. They end in claims on $W'$, and $`\langle w,W'\rangle=\langle w\cdot\mathrm{lv},W^{*}\rangle`$, where $w\cdot\mathrm{lv}$ is again a public weight fixed before EB. Indices past $N_l$ name no block, so with every slot live it equals $w$. A dead slot below $N_l$ removes one term from it, whose three factors are those of $w$ restricted to that slot, and the verifier subtracts that term's extension as in Lemma Z. No challenge, message or degree is added. ∎

**Lemma O (order).** The statement may follow the layers.

*Proof.* Take the layers' bad sets from Theorem B8. They read only $`W^{*}`$ and the transcript of those rounds, and not the statement. Suppose that some live slot of $`W^{*}`$ holds no accepted wallet proof. By H2 there are two cases. If a constraint of a BLAKE3 call is false then, barring a bad challenge, the layers have already left a false claim when the statement arrives. Otherwise a hint or another constraint of that slot is false. The other lane's rounds do not touch this, and its own lane's rounds turn it into a false claim, with the errors of Lemma B. A false claim among the six then survives EB: its challenge $\mu$ (degree 5), 11 rounds, and its challenge $\nu$ (degree 7). ∎

The nonces are left out of the tail to make seals harder to alter. By then the last vector is public, so anyone could pick another nonce, redo the remaining rounds, and get a second valid seal for the same statement.

**Lemma N (least nonce).** Writing out the tail's nonces maps accepted seals to accepted seals of the protocol that sends them. Given everything before it, any tail but the true one passes only by a round error. In each round, the verifier needs more than $2^{X+8}$ tries with probability at most $e^{-128}$.

*Proof.* The least nonce passes the grinding test. The last vector and the weight fix each round's true message, and any other message leaves a false claim unless the challenge is bad (Lemma B4). That error is per query, and the verifier's tries count as queries. A tail round is ground by $X+1$ bits, and $(1-2^{-(X+1)})^{2^{X+8}}\le e^{-128}$. ∎

For earlier rounds we have only a sketch: another nonce there would move the queries to columns that the seal does not open.

**The round errors.** Most challenges lie in $\mathrm{GF}(2^{128})$, and are bad only if they are zeros of a nonzero polynomial of some degree $a$. We grind such a round by $X+\lceil\log_2a\rceil$ bits, which brings its error from $a/2^{128}$ to at most $2^{-(128+X)}$.

| Stage | Degree $a$, with the challenges named as in its theorem |
|-|-|
| Layers | $142+\mathrm{NE}\le 157$ at the top; 7 for $\gamma$; 254 for $z$; 63 for $t$; 3 for $\alpha$ and in cubic rounds; 2 in quadratic rounds |
| GL | 2 for $\lambda$; $L+16\le 29$ at the first round; 2 in later rounds; 1 at the closing |
| EB | 5 for $\mu$; 2 in its rounds; 7 for $\nu$ |
| S and the tail | 1 for $\sigma$; 2 in the tail's rounds |

ACC runs over $\mathrm{GF}(2^{192})$ and needs no grinding. On [P's program](../../code/systems/standard-parts-design/one-layer-seal/formats.out) its products have degree 8 and 16 factors in all, so the degrees of Theorem B9 are at most $L+1$, 2, 1, 8 and 15, and it has 56 bits to spare at $X=4$. F.3 has the counts for A's. For the pins, folds and queries, a format's shape has to meet the target by an exact count of the errors in Lemma B3, at strength $s=R+3$ in that lemma's letters. [The prototype](../../code/shared/sealed-cells/seal/src/format.rs) makes this count, and derives the queries of each level from it. [A script](../../code/systems/standard-parts-design/one-layer-seal/levels.py) checks it in exact arithmetic for every listed format of F.4.

**The hash format.** Theorem 2 of [the seal for many blocks](../recursion/flat-block-seal.md) turns round errors into an extractor. It needs every hashed string to name its place in one fixed tree of calls. Ours do not quite: a squeeze's tag names no format, and the sealer chooses the salt. The next lemma shows that this costs nothing, under four rules that sharpen y1 to y5 of the [seal theorems](seal-oracle-steps.md).

The *head* $\eta$ of a tag is the tag without its kind and level. It is *listed* if all its fields but the salt are those of a format of LF, with that format's network and branch. A *digest field* is a place in a string that holds another string's hash.

- (f1) Apart from the strings of (f4), the verifier hashes only columns, nodes, absorbs and squeezes, of bounded length. A string parses as at most one of these, in one way. In one seal, all but the squeezes carry one listed head, and the squeezes carry the tag of its network.
- (f2) Round $i\ge 1$ has one absorb and one *bundle* of squeezes. The absorb holds $i$, the message in the clear, a digest field $\mathrm{st}'$ if $i>1$, and a digest field for each root sent. The head and $i$ fix where these fields lie, and every digest field holds a whole 256-bit value of $G$. The bundle consists of the squeezes $(\mathrm{st},\mathrm{nonce},i,j)$, for all $j$ up to a bound common to all formats. Here $\mathrm{st}$ is the absorb's value, and any further field counts as part of the nonce. One fixed block of the bundle is its digest, the $\mathrm{st}'$ of round $i+1$. The grinding test and the challenges are read from disjoint bits of the bundle, by rules that the format and round fix, and bad sets are measured on these bits.
- (f3) In each format, a label (level, height, index) fixes the kind of string. It has one parent, which is a node's label of greater height in that level, or else the absorb of one round. The parent has one digest field for it.
- (f4) All strings that are hashed under $G$ to compute a field of a tag are told from the others by a tag of their own. Networks, branches, $\mathrm{reg}$, formats, programs and matrices are fixed independently of $G$. Distinct ones give heads that differ outside the salt, which the verifier tests, refusing otherwise. The verifier $V_0$ does not call $G$. The statement is the clear message of an absorb.

A $(T,C)$ *run* is one in which all parties together make at most $T$ quantum queries and $C$ classical calls to $G$, a call of any length counting once. The verifier's calls are among the $C$, and so are its tries at least nonces. A run starts from a state that depends on $G$ only through the strings of (f4), so calls made before the chain began count too. The attacker chooses listed formats, salts and statements as it goes.

The extractor simulates $G$ and reads its record once, at the end, or at each verification if $T=0$. It verifies and decodes each seal. Against quantum queries the simulation takes time nearly linear in $T+C$ with quantum RAM, and of order $T(T+C)$ without. Write $\mathcal{E}(T,C)$ for the error in Theorem 2 of that page, at $p=p'=2^{-256}$. For round error $\varepsilon$ it has $\mathcal{E}(0,C)\le C\varepsilon+C^2p/2$, and at our parameters its leading quantum term is $2T^2\varepsilon$. For $T>0$ it covers fewer classical calls than for $T=0$, as Section E of that page computes.

**Lemma (hash format).** Assume RO, LF and (f1) to (f4). Let every format have round errors of at most $\varepsilon$ after grinding, with the conclusion that the extractor outputs a wallet proof that $V_0$ accepts for every live slot. Then in a $(T,C)$ run, the probability that an accepted seal has a live slot whose extracted proof $V_0$ rejects is at most $\mathcal{E}(T,C)$, for any number of seals and salts under listed heads.

The idea is to sort the strings into *types* that are coarser than their tags. The proof of Theorem 2 goes through as long as each type has at most one parent type.

*Proof.* Fix the values of $G$ on the strings of (f4), which fixes the listed heads. Give each bundle of round $i$ the type $(\mathrm{net},\mathrm{sq},i)$. Give an absorb the type $(\mathrm{net},\mathrm{ab},i)$ if its head is listed and its round $i$ is a round of that format. These two types forget the format, the branch and the salt. Give a column or node the type $(\eta,\text{label})$ if its head $\eta$ is listed, its label belongs to that format, and its kind and level are the label's. Fix $G$ also on all strings without a type, so that in the Fourier basis a query to one of them acts as a sign. Counting a bundle as one input, finitely many inputs remain, with uniform and independent values.

The parent type of $(\mathrm{net},\mathrm{ab},i)$ is $(\mathrm{net},\mathrm{sq},i)$, whose own parent is $(\mathrm{net},\mathrm{ab},i+1)$. That of $(\eta,\text{label})$ is the type of the parent in (f3). No type is its own ancestor, since heights and then rounds rise. An input has at most one digest field for each child type of its type, and none for other types, though which children it names may depend on the input.

Take the definitions of Section E of that page, with "type" for "tag". A *database* is a partial table of $G$. The *walk* from an input follows its digest fields downward, and assigns to each the entry of the named type with that digest, if there is exactly one. The event CL says that two entries share a type and a digest. The walk from a bundle $z$ defines a prefix of a transcript if it assigns all absorbs and bundles down to round 1, and all these absorbs carry one head. Unassigned columns are absent, and the head names the format. The event $g_z$ says that $z$ is an entry, that its prefix is defined, and that under that format the grinding test passes and the challenges are bad. Bad is the union of CL and all the $g_z$.

The three facts of that section hold when an input $x$ is added to a database.

1. At most a fraction $\varepsilon$ of the values of $x$ make $g_x$ true. The walk from $x$ reads only entries of types below that of $x$, so it does not read that value. It names at most one format and prefix, and the test and the challenges are independent.
2. For $z\ne x$, only one digest of $x$ can change $g_z$. By induction from $z$ downward, a walk assigns at most one input of each type. So it names at most one digest at the type of $x$, in a field of the input assigned at the parent type, and that input depends only on $z$ and on entries of ancestor types. A value of $x$ with another digest changes no step of the walk.
3. Each entry forbids at most one digest of $x$: its own if it has the type of $x$, the one in its field for that type if it has the parent type, and otherwise none. The digest named in fact 2 is in such a field, since $z$ and all assigned inputs are entries. So if no entry forbids the digest of $x$, adding $x$ changes neither CL nor any $g_z$ with $z\ne x$.

Now let the database be outside Bad, and take an accepted seal with its least nonces written out (Lemma N). The verifier's calls are entries, and from the last bundle downward each call of the transcript is the only match for its digest field. They carry one head, by (f1). So the walk gives the verifier's format, statement, messages, challenges and opened columns, and the walk from its bundle of round $i$ gives the $i$-th prefix. All the grinding tests pass, so no challenge is bad, and the conclusion holds. It remains to bound the probability of Bad. The classical case, the collision bound and the bound on bad challenges in the proof of Theorem 2 use only the three facts, the digest density $p$, and Lemmas 7 and 8 there. ∎

**Theorem S (seal).** Assume RO, H2, LF and (f1) to (f4). Then every round has error at most $\varepsilon=2^{-(128+X)}$. In a $(T,C)$ run, except with probability $\mathcal{E}(T,C)$, a straight-line extractor obtains from each accepted seal, for every live slot, a wallet proof that $V_0$ accepts in that slot's lane.

*Proof.* By Lemmas Z, B and O, a live slot of $`W^{*}`$ with no accepted proof leads to rejection or to a false claim at the switch. Lemma B1 keeps the claim false, and by Lemmas B3, B4 and N the verifier rejects it, all with the errors counted above. So off the bad sets every live slot holds an accepted proof, and Lemma B3 gives an efficient extractor for $`W^{*}`$. Now apply the lemma on the hash format. ∎

At $X=4$, [we compute](../../code/systems/standard-parts-design/seal.py) that $\mathcal{E}$ reaches 1/2 at $2^{127.9}$ classical calls, or at $2^{65.0}$ quantum queries beside at most $2^{64}$ classical calls. The quantum figure holds up to $2^{80}$ classical calls. From $2^{84.5}$ on, the terms of order $C^3p$ take the bound past 1/2 even beside one quantum query. The second bound in Section E of the seal for many blocks needs only facts 1 and 3 above, so it holds here too. It reaches 1/2 at $2^{124.4}$ classical calls beside one quantum query, and at $2^{95.9}$ beside $2^{60}$. At the same round errors, the bound that [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) prove for their compiler gives $2^{61.3}$ quantum queries.

Four more bits of margin ($X=8$) raise the two quantum figures to $2^{67.0}$ and $2^{63.3}$. The format with 576 + 512 slots takes 15 s at $X=4$. We estimate 8 s more at $X=8$ if every round is ground by four more bits, or 1 s and seven more queries if the queries keep their grinding. The ledger gains less: the wallet proofs keep their round error of $2^{-132}$, so form 1 cannot pass the 64.7 quantum bits of form 0 (B.3).

These figures idealize all of $G$. The [seal theorems](seal-oracle-steps.md) idealize only SHA-256's compression function, with their Lemmas M and H in place of our lemma on the hash format. Their bound reaches 1/2 at $2^{127.4}$ classical calls, or at $2^{64.9}$ quantum queries for a restricted class of attackers. Theorem L1 of B.3 takes that route to the ledger, and uses only the round errors from Theorem S. Both routes need H2, and each has its rules on the hashed strings as hypotheses. [The prototype's hashing](../../code/shared/sealed-cells/seal/src/oracle.rs) is written to those rules, and no proof covers the code.

Live bits do not hide what a dead slot holds. The [ledger rules for seals](seal-ledger-rules.md) treat what that would cost in privacy.

### F.3 Region claims: the second accumulation

The signature checks of A lie in a special *region* of constraints, whose matrices form a second table $M_2$, with its digest inside $\mathrm{reg}$. So A's verifier leaves four hints. As for P, the first two are $v_j=\langle u_j,M\rangle$, with $M$ on $m_1$ variables. The other two, $v_3=\langle u_3,M_2\rangle$ and $v_4=\langle u_4,M_2\rangle$, come from the region's bit lane and product lane. We give $M_2$ a sumcheck of its own, and merge the two by powers of one challenge.

The table $M_2$ has $m_2=22+\mathrm{nr}+s$ variables. The first $6+6$ are the positions of a row and of a column within their 64-bit words. Then come $\mathrm{nr}$ for the rest of the row's index, $s$ for the column's block, 8 for its word, and 2 that select a matrix. The two weights are tensor products, with their factors in that order:

```math
u_3=\mathrm{Lag}(z)\otimes s'\otimes\mathrm{eq}(\mathrm{xz}[..8+s],0)\otimes\mathrm{eq}(\mathrm{rs}[..s])\otimes\mathrm{eq}(\mathrm{rl})\otimes(\alpha,\alpha^2,1,0),
```

```math
u_4=\mathrm{eq}(\mathrm{xq}[4..10])\otimes s'\otimes\mathrm{eq}(p,\mathrm{xq}[..4],\mathrm{xq}[10..],0)\otimes\mathrm{eq}(\mathrm{rs}[..s])\otimes\mathrm{eq}(\mathrm{rl})\otimes(0,0,0,1).
```

All the challenges in these two lines are those of A's verifier in Appendix G. The vector $s'$ is the 64 values sent in its step L3, $\mathrm{xz}$ is the point of step N2, and $p$ is the point of four coordinates at which $v_4$ reads the index of a gate's nine linear forms (G.8). Also, $\mathrm{Lag}(z)$ is the vector of Lagrange coefficients at $z$, $\mathrm{eq}(x)$ is the table $\mathrm{eq}(x,\cdot)$, and $x[i..j]$ is coordinates $i$ to $j-1$.

What matters is that every argument is a committed word of the program. So are the monomials in each group of four arguments of $\mathrm{eq}$, each tied by a constraint. At any point, each $u_j$ is then a short product of *factors* that are affine in committed words, as Theorem B9 requires.

**ACC for lane 1** runs over the field of size $q=2^{192}$. Put $`e_i=\mathrm{lv}_i\,\mathrm{eq}(r_0,i)`$ for slot $i$, and identify tables with their multilinear extensions. Step 2 and the primed terms are what we add to Theorem B9.

1. The verifier draws $r_0$ and $\eta$. The sealer sends $V=\sum_ie_i(v_1+\eta v_2)$. Then $m_1$ rounds of sumcheck give a point $a$ and a last claim $w$.
2. The sealer sends $V'=\sum_ie_i(v_3+\eta v_4)$. Then $m_2$ quadratic rounds on $U'M_2$, where $U'=\sum_ie_i(u_3+\eta u_4)$, give a point $b$ and a last claim $w'$. The sealer sends $T'$, its value for $M_2(b)$.
3. The sealer sends $T$, its value for $M(a)$, and the verifier draws $\kappa$. They run a sumcheck over the slots on the equation below, in the eq rounds of Theorem B9.
4. The sealer sends the value of every factor at that sumcheck's last point, and the verifier draws $\beta$ to combine them. It tests the sumcheck's last claim against these values, and evaluates both tables itself, to test $T=M(a)$ and $T'=M_2(b)$.

```math
w+\kappa V+\kappa^2w'+\kappa^3V'=\sum_i\mathrm{eq}(r_0,i)\,\big[\,T(u_1+\eta u_2)(a)+\kappa(v_1+\eta v_2)+\kappa^2T'(u_3+\eta u_4)(b)+\kappa^3(v_3+\eta v_4)\,\big].
```

**Lemma ACC2 (second accumulation).** Let $\mathrm{deg}$ be the degree of the products in step 3, and $\mathrm{nf}$ the number of factors. If the constraints of the live slots of $`W^{*}`$ hold, and one of them has a false $v_j$, then ACC ends in rejection or in a false claim on $`W^{*}`$. The errors are $(L+1)/q$ at $(r_0,\eta)$, $2/q$ in each round of steps 1 and 2, $3/q$ at $\kappa$, $\mathrm{deg}/q$ in each round of step 3, and $(\mathrm{nf}-1)/q$ at $\beta$.

*Proof.* The constraints hold, so the monomials are the right products, and each factor is that of the true extension. Let $S,S'$ be the sums in steps 1 and 2 on the committed hints, and $`S^{*},S^{\prime*}`$ the same sums on the true values. Then $`(S-S^{*},S'-S^{\prime*})`$ is a nonzero pair of polynomials of degree at most $L+1$ in $(r_0,\eta)$, fixed by $`W^{*}`$ and the statement.

Say that $`S'\ne S^{\prime*}`$ at the challenges drawn. If $V'=S'$, the sumcheck of step 2 starts from a false claim, so $w'\ne U'(b)M_2(b)$, except with probability $2/q$ per round. The verifier forces $T'=M_2(b)$, so the two sides of the equation have different coefficients of $\kappa^2$. If $V'\ne S'$, they have different coefficients of $\kappa^3$. The case $`S\ne S^{*}`$ is that of Theorem B9, with the coefficients of 1 and $\kappa$. Since $V,V',T,T',a$ and $b$ all precede $\kappa$, the sides differ by a nonzero polynomial in $\kappa$ of degree at most 3.

The rest is Theorem B9 with more products, where a word that several factors use takes the sum of their weights. The factors are read as in Lemma B, so in a dead slot every product has a factor that is 0, and the weights $\mathrm{eq}(r_0,i)$ of step 3 give the same sum as the $e_i$. ∎

If instead a constraint is false, the layers or GL catch it. At $r=3$, where $s=10$ and the product lane has $e=16$ (E.5), groups of four give $u_3$ and $u_4$ 13 factors each, six of them shared. A's program has $\mathrm{deg}=13$ and $\mathrm{nf}=39$. With a degree below 63 and up to 64 factors, every error is at least 54 bits below the target of $2^{-132}$.

The program of A also asks a little more of GL, which draws $L$ challenges for the slots and 16 for the constraints, of which there may be 65,536. Above 2,048 calls, its last sumcheck has a twelfth index bit. That adds one round, of error $2/2^{128}$ before grinding, and multiplies the auxiliary words' weight by $1+\chi$, where $\chi$ is that round's challenge. Theorem B10 holds for any number of index rounds, and the remark there on tables of different lengths gives this factor.

Nothing else in the protocol changes, except that the digest in the tag also covers the region's text and its lane's (G.8).

**Corollary.** Under the assumptions of Theorem S, with H2 for the program of A too, an accepted seal yields for each live slot a wallet proof that $V_0$ accepts, with all its hints true, except with the same error.

**Keeping the lanes apart.** Supply integrity reads only the P's, so we would like it to survive a mistake in the larger machinery of A. It mostly does. Lane 0 has its own ACC and GL and its own evaluation of $M$. By Lemma O, its false claim enters EB as one of six, and survives $\mu$ and $\nu$ whatever lane 1 sends. So a wrong $M_2$, or a wrong constraint or constant in lane 1, is harmless to lane 0.

But the lanes share $`W^{*}`$, the pins, the layers, the layout's offsets, EB and S. If a weight term of lane 1 is not the extension of a weight fixed before $\mu$, it can cancel a false claim of lane 0. So the soundness of lane 0 needs Lemma Z for both lanes, Lemma O and rule y5 of the [seal theorems](seal-oracle-steps.md), though not H2 for A. A memory fault in shared code could also admit counterfeit value.

### F.4 What the one-layer seal costs

We timed [the one-layer seal](../../code/systems/standard-parts-design/one-layer-seal/tables.out) and [the tower](../../code/systems/standard-parts-design/tower/bench.out) on distinct payments of one cell, with $r=3$ signature checks and no seeded pin in the wallet proofs. The times are medians on one core of a Xeon Platinum 8375C. The one-layer seal has $X=4$, with grinding counted at its mean, and for each load it has a format with as few slots as possible. Each time is in two parts: the work that can be done as a payment arrives, its checks included, and the work that must wait until the block's list closes.

| Payments | One-layer seal | Sealer's memory | One-layer, ms per payment | Tower (71 kB), ms per payment |
|-|-|-|-|-|
| 1 | 137 kB | 0.4 GB | 5 + 354 | 4 + 934 |
| 16 | 149 kB | 0.5 GB | 5 + 38 | 53 + 109 |
| 128 | 184 kB | 1.8 GB | 6 + 29 | 28 + 13 |
| 512 | 206 kB | 6.4 GB | 6 + 28 | 28 + 6 |
| 1,536 | 226 kB | 20.1 GB | 6 + 28 | 29 + 5 |

From 512 payments up the totals are about equal, at 33 to 34 ms per payment, but the two seals do their work at opposite ends. Once a list of 512 closes, the one-layer seal still has 14 core-seconds to go, against 3, and it is three times as large. Of the 28 ms per payment that wait for the list, the commitment's first level takes about 12, the opening 6, ACC 5 and the layers 4. Checking either seal takes 8–10 ms.

The ledger prototype has to use a listed format, with 576 slots for P at 512 payments, and it does both parts when it seals. Appendix I has its times.

Size can be traded for time. At 512 payments, one shape gives 256 kB in 0.7 times the time after the list closes, and another 179 kB in 1.6 times.

**The listed formats** are below, and [their shapes](../../code/systems/standard-parts-design/one-layer-seal/formats.out) are with the code. A seal's size varies by about a kilobyte between runs. Lists are padded, so a half-full format costs nearly as much as a full one: 17 payments in 32 + 32 slots take 0.9 s, and 32 take 1.0 s.

| $(g,a_0,a_1)$ | Slots for P + A | Seal, kB | Time after the list closes, s | Memory, GB |
|-|-|-|-|-|
| (0, 1, 1) | 8 + 8 | 137 | 0.4 | 0.4 |
| (0, 4, 2) | 32 + 16 | 157 | 0.7 | 0.5 |
| (0, 4, 4) | 32 + 32 | 166 | 1.0 | 0.6 |
| (0, 9, 8) | 72 + 64 | 180 | 1.9 | 1.2 |
| (1, 9, 8) | 144 + 128 | 186 | 3.6 | 2.1 |
| (2, 9, 8) | 288 + 256 | 198 | 7.3 | 4.0 |
| (3, 9, 8) | 576 + 512 | 207 | 15 | 7.9 |
| (4, 9, 8) | 1,152 + 1,024 | 218 | 30 | 15.5 |
| (3, 36, 13) | 2,304 + 832 | 229 | 33 | 16.3 |
| (6, 4, 3) | 2,048 + 1,536 | 221 | 51 | 21.3 |
| (6, 5, 5) | 2,560 + 2,560 | 233 | 70 | 34.9 |

The format with 2,304 + 832 slots holds a full *range*, the bare proofs of 64 blocks (A.4). Sealing it takes 40 core-seconds in all.

**Without list decoding.** The decoding pins rest on our Lemmas B2 and B3. To see what they buy, we also ran the seal without pins, with the queries sized for an agreement just above $(n+k)/2$, and the other stages unchanged. That is unique decoding with a little slack, way (ii) of [the page on folded openings](../short-proofs/folded-tower-openings.md), whose bound is that of [Ben-Sasson et al.](https://eprint.iacr.org/2025/2055) with a weaker constant. [The script](../../code/systems/standard-parts-design/one-layer-seal/tables.py) checks that every level of these runs meets $2^{-132}$ by it.

The seal then roughly doubles, to 308, 359, 406 and 507 kB for 32, 128, 512 and 1,536 payments, and at 512 so does the work after the list closes, mostly in grinding. All of these exceed the 262 kB that A.4 allows a seal, so none is a listed format.

### F.5 What the theorem leaves to the programs

A fault in a program is silent: the seal verifies, and the wallet proofs that would contradict it are not on chain. If a compiled verifier lacks the selections on Merkle paths, say, then openings are unbound, false wallet proofs can be sealed, and on a chain that is counterfeit value. Counting constraints does not catch this, since a blank constraint counts like any other, and the digest in the tag fixes the programs without showing that they are right. [In our tests](../../code/systems/standard-parts-design/one-layer-seal/tests.out), a program with the verifier's last equation blank seals a forged P or A. So clauses 1 and 2 of H2 carry supply integrity in form 1, and A.4 asks for the test of F.6 at every release and start-up.

Clause 3 carries liveness. One bad wallet proof spoils a seal, so the sealer must check each proof first, the region's hints $v_3$ and $v_4$ included. A bare proof that Check accepted and the programs refused would make its range impossible to seal, which is why Check runs the programs too (A.1).

The bound of Theorem S is for the listed formats of one branch. A format whose shape misses the round error is outside it, and so is a seal checked under the $\mathrm{reg}$ or the formats of another branch. So is a build with a switch that lets tests cheat, which could accept a seal of one query, and for that reason such a switch changes $\mathrm{reg}$ (A.1).

The rest of the seal's verifier is ordinary code, which the theorem takes to follow F.1. The same tests have 25 attacks on 14 of its checks, false hints $v_1$ to $v_4$ among them. Each is refused, and succeeds once its check is left out. None cheats adaptively over several rounds.

### F.6 The program test

How does one test that a program is the verifier that it claims to be (H2)? The usual way is a set of bad proofs that must be refused. But a damaged proof usually fails several constraints at once, so it is still refused when one of them is missing. And P's program has 21,885 constraints and A's 31,902, so a bad seal for each, at 137 kB apiece, would come to 7 GB.

So we compare values instead of verdicts. On a proof made of junk, each of a verifier's checks fails by some particular amount. A program that computes the same checks must fail by the same amounts, and a blank constraint stands out by being satisfied. The test is [a short program](../../code/shared/sealed-cells/program-test/src/lib.rs) in two parts, and links no prover or compiler.

- A *second verifier* $V_2$ is that of Appendix G's tests (G.9), moved to the shapes of P and A, with $v_1,\ldots,v_4$ as inputs. It returns the grinding bits, the XOR of each computed root with the claimed one, the residual of the closing equation, each numerator and denominator, and all the exported values, with their places in the list (329 field elements for P, 523 for A).
- A *second interpreter* evaluates a program on its committed words. It fills them in through the program's list of *places*, which says how each word arises, and it asserts that each place, constraint, bit, word of a hint and word of the proof is used once, and that nothing reads the words that pad a slot.

A fault that $V_2$ shares with the verifier from which the programs are compiled passes the test, and so does one that the interpreter shares with the seal's verifier.

**Why two tests suffice.** By the interpreter's assertions, a hint has one copy, and every word that a program reads is a word of the proof, a public word, a hint, the output of a hash call, or a *site*, which holds something else that the verifier would compute: an input of a hash call, an intermediate result, a word selected on a Merkle path, a quotient, or one bit of a challenge word. Call the difference between a site and the value that it should hold, given the words before it in the verifier's order, its *shift*. A witness is then a proof, the hints, and one shift for each site. (A program that reads a padding word, or holds a hint in two words, has a free word besides these, and in the tests of F.5 each seals a forged P.) We test two things.

- *The site test:* each site has its own constraint, whose value is the site's shift, apart from three kinds. For a selection this holds when its bit is not shifted. For a quotient held as $y$ the value is $\mathrm{den}\cdot y+\mathrm{num}$, which is the shift times the denominator. For a bit held as $b$ it is $b^2+b$, and each challenge word $w$ has one more constraint, its *sum*, with the value $w+\sum_i\mathsf{x}^ib_i$, with one $b_i$ for each position that is not ground. We shift the bits in one run, and all the other sites in another.
- *The value test:* when all shifts are 0, the other constraints, the exported words and each quotient's numerator and denominator have the values that $V_2$ returns. The sums are among them, and their values are then the grinding bits. We run this on junk proofs.

Suppose that these formulas hold for all proofs, hints and shifts, and take a witness that satisfies all constraints. Each $b_i$ is then 0 or 1, and the powers $\mathsf{x}^i$ are independent over $`\mathbb{F}_2`$, so the sums force the bits' shifts to be 0. Go through the other sites in the order in which the verifier computes them. As long as no denominator is zero, the first test forces each shift to be 0. If none ever is, then by the second test the other constraints hold exactly when $V_2$ accepts with those hints.

At a zero denominator, the formula gives a quotient's constraint the value $\mathrm{num}$, whatever $y$ is. The verifier of an unpinned narrow shape has four kinds of quotient. It takes $1/s_6(z)$ in N1, which is its test that $s_6(z)\ne 0$, then $\alpha^{2^b}/(1+\alpha^{2^b})$ for the point $p$, and $(1+\chi)/\chi$ for the challenges of the levels' sum rounds. Each of these has numerator 1 where its denominator is 0, so the constraint fails, and $V_0$ rejects the same challenges (G.3). The Lagrange coefficients $s_6(z)/(z+\omega_i)$ have a zero denominator only where $s_6(z)=0$, and there the first quotient fails already. So no satisfying witness has a zero denominator.

**Results.** On the prototype's programs, at $r=3$, [the runs](../../code/systems/standard-parts-design/one-layer-seal/program_test.out) show no disagreement.

| Test | P | A |
|-|-|-|
| The site test | passed | passed |
| Honest proofs, accepted by $V_2$, the interpreter and the prototype's verifier | 16 | 16 |
| A bit flipped in each word of the proof and statement, refused by all three | 6,150 | 11,739 |
| Junk proofs on which $V_2$ and the interpreter give equal values | 60,000 | 160,000 |
| Random words on which the seal's code and the interpreter give equal values | 40 | 40 |
| Each constraint blanked in turn, caught | all 21,885 | all 31,902 |
| Programs with one word changed, caught | 385,538 of 385,548 | 580,221 of 580,234 |

The 23 changes that were not caught drop a term on a word that is always 0, or move a term to an equal word.

The two tests are cheap enough to run at every start-up, as A.4 requires. They need no test vector, prover, honest proof or matrix, but only the shapes, the ids and four numbers that describe the region, $(e,b_0,b_1,s)=(16,65,709,10)$ in Appendix G's notation, which must be read from the region that $\mathrm{reg}$ binds. Forty junk proofs for each program, seeded by the format head (A.11), take about a second in all. They miss a grinding test that is one bit short, or a selection that is checked on one side only, with probability $2^{-40}$ each.

**Limits.** The test catches faults, and not malice. Equality is only sampled, and no run shifts bits and other sites together. So a planted constraint that switches off when an AND of many bits is 1 would pass both tests. In our programs, single bits come only from the four calls that choose the queries. They enter the constraints with degree at most the lesser of $m_0$ and $d_0$, which is 11 in P and 13 in A, and do not enter exported words or denominators. Reading hash outputs as uniform, a difference triggered by those bits alone shows in each trial with probability at least $2^{-11}$ or $2^{-13}$, so the table's 60,000 and 160,000 junk proofs miss it with probability below $e^{-29}$ and $e^{-19}$. The forty at start-up are far too few for that. We have no such bound for whole words, since Frobenius powers give them high degree. Against malice, what remains is to repeat the table's runs and check those degrees at each release, and to build the programs reproducibly.

The test also stops at the loader of the programs. It does not reach the layers, the sumchecks, the commitment, the building of $\mathrm{St}$, or ACC's reading of the exported words as $v_1,\ldots,v_4$. It takes the matrices and the region as given. Their evaluators have a start-up test of their own, against sums over the entries (A.1).

### F.7 The tower (form T)

The base design's *tower* is a fixed stack of recursive proofs. Each step verifies its children, except for their matrix claims, which it *folds* by a sumcheck into a single claim, its *accumulator*. Whoever checks the step evaluates that one claim outside any circuit. Form T keeps this tower and puts our flat P and A under it. Like the base design, it rests on the recursion heuristic IH (B.3).

The one new problem is again A's region, whose claims are about a second table $M_2$ (F.3). So every accumulator is now $(\mathrm{point},y_1,y_2)$, with a value for each table, and Check evaluates both. A parent folds two claims for each P, four for each A, and four for each tower child. This is Lemma 2V in Appendix B of [the hash-node design](hash-node-design.md), and Lemma F1 of B.3 applies it to our fold.

The fold ends in one equation that ties $y_1$ to $y_2$, so a cheater can move the error of any false claim into $y_2$, even the error of a P. Supply integrity therefore also rests on Lemma 2V, on the check of $y_2$ and on the region's evaluator. Separate towers for the P's and the A's would remove that dependence, at the price of a second seal.

**Ids and ranks.** The flat proofs P (id 8) and A (id 9) have rank 0 and no accumulator. The tower's ids are 10 to 19, with 32 for `top` and 64 for the seal. Its inner steps, which stay with their maker, have a large shape W or a small shape D. The step `rel` is an aggregate that may be released to others and merged again, and `top` is the last hiding step.

| Shape or step | Ranks | Hash calls used, of those that fit | Bytes |
|-|-|-|-|
| W | 1 to 16 | at most 109,353 of 110,592 | 404,555 |
| D | 1 to 16 | at most 9,122 of 10,240 | 151,635 |
| `rel` | 5 to 9 | 3,278 of 3,360 | 85,323 |
| `top` | 17 | 3,278 of 3,360 | 85,323 |
| seal | 18 | 2,030 of 2,048 | 71,067 |

[The tower's code](../../code/systems/standard-parts-design/tower/) counts these calls and bytes. The ranks come from a dry run of its planner on $2^{18}$ wallet proofs, with two ranks at which `rel` is released, and none is spare. So supply integrity and spend authority both cross 18 ranks and a wallet proof, 19 layers in all. Without `rel`, proofs merged in order of arrival [reach shape D at rank 10](../../code/systems/standard-parts-design/tower/plans.out), so the seal would have rank 12, and there would be 13 layers.

G.7 lists these shapes, and each has round error below $2^{-132}$. None of them has a region or a seeded pin. The pinned option reuses the base design's shapes, with a larger W. Its seal takes 60,043 bytes: the base design's 60,019, and 24 for $y_2$.

The other rules are these.

- *Bind.* A child's own transcript already fixes its claims before the fold's challenge. But we want supply integrity not to depend on A's transcript or its in-circuit verifier, since an A whose claims could be adjusted might cancel a false claim of a P. So a slot for A directly hashes $\mathrm{St}$ and the field elements that define A's claims. These are the base design's 150 (for a shape with $\mathrm{nb}=12$) and, at $r=3$, 34 more, for the points at which the region's claims are read (B.3 lists them). Bind costs 74 hash calls, 2.2% of the first level.
- *The fold's order.* Its transcript starts from $\mathrm{reg}$. For each child it absorbs Bind's digest (for an A), the last state of the child's transcript, its id and rank, and $v_1$. Then come $v_2$ and both region values, in a hiding step the commitment to the pads, and the challenge.
- *Hiding.* No circuit has a trapdoor branch. The steps `rel` and `top` keep their padded folds, so they hide only as far as witness indistinguishability goes (Appendix C).
- *Set-up* asserts that everything else in A's four claims is a constant, or the same wire as an element that Bind hashes. It asserts that there are two flat wallet circuits with their own shapes, that P's id is below A's, and that only A has a region. It also asserts the table of steps, in which a step has at most 64 wallet proofs or 8 tower objects as children.
- *Start-up* also tests each circuit's tables of glue constraints, every path of Check, and the region's evaluators against its constraints. The flag for test hooks is in $\mathrm{reg}$.

### F.8 The tower's costs and tests

F.4 has the tower's times at each load. At 512 payments it takes 34 ms per payment, against [24 ms](../../code/systems/sealed-cell-design/tower/bench.out) for the base design's tower, and 33 ms with the pinned option. Up to 1,536 payments it needs 2.5 GB of memory. Its first level makes 3,417 hash calls per payment, against the base design's 2,786. Merging two `rel` objects takes 0.7–1.2 s, and checking one 11–12 ms.

[Two tests](../../code/systems/standard-parts-design/tower/tests.out) show what the new rules do. The first cuts each element of Bind's list in turn loose from A's transcript, as a faulty verifier for A might leave it, and uses it to cancel a false $v_1$ of a P. It rebuilds A's four claims from that list alone, which stands in for the set-up's assertion on wires. It leaves out $z$, in which the claims are not affine, and $s_6(z)$, which follows from it. The claims depend on all 34 new elements and on 127 of the other 148. All these attempts succeed without Bind, and none with it. The second moves a false claim into $y_2$, and proves it all the way up to the seal. The seal's proof verifies, and only Check's evaluation of $y_2$ refuses it.

On real wallet proofs, five histories of merging all give a seal for the same list. Altered seals are refused, and so are steps that the prover is forced to make on a wrong root or an altered A. A witness that is false only in the product lane is tried against A's own verifier (G.9), and not through the tower.

## Appendix G. The proof system

Every wallet proof and every step of the tower, here and in the [sealed-cell design](sealed-cell-design.md) (the *base design*), uses one hash-based proof system over binary fields. Other pages develop its parts: [a hiding oracle proof](../zero-knowledge/hiding-binary-iop.md), its [pinned](../recursion/pinned-folding-level.md) and [wide](../short-proofs/wide-aggregation-level.md) forms, and [the product lane](../signing/product-lane-signature-proof.md). Do they still work when put together? We write out the rounds, and bound the soundness error of each (Theorem I). At our parameters every round errs with probability below $2^{-132}$. We then show that a prover who masks its messages hides its witness, barring degenerate challenges (G.5). Both results concern the interactive proof, and neither limits the attacker's computation. Appendices H and C carry them over to hashes.

The prover lays its witness out as a table of 64-bit words, encodes each row by a Reed–Solomon code, and commits to the columns. The first half of the proof, the *front*, uses sumcheck to turn all the constraints into one linear claim about a random combination of the rows, their *fold*. Encoding is linear, so the verifier can spot-check the fold by opening a few columns. But the fold is too long to send. So, as in Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), the prover cuts it into shorter rows and commits again. Each spot check is just one more linear claim, and the same problem returns on a smaller table. After two or three such *levels*, the fold is short enough to send.

A *shape* fixes the sizes, and chooses among four options. A *hiding* shape masks what it sends. A *region* holds the bit constraints of the signature checks, and may come with a *product lane* for their ring equations. A *pinned* shape needs fewer queries at its last level, thanks to a coding theorem of ours. A *wide* shape has a faster front for large circuits, and the others are *narrow*. The value proof P uses only the first option, and the authority proof A the first two.

Letters are local to this appendix, and $\mathrm{vk}$ is a circuit's key, not ML-DSA's.

### G.1 Fields, code and shape

A *word* is an element of $`K=\mathbb{F}_2[\mathsf{x}]/(\mathsf{x}^{64}+\mathsf{x}^4+\mathsf{x}^3+\mathsf{x}+1)`$, with bit $i$ at $\mathsf{x}^i$. Most challenges lie in $F=K[\mathsf{y}]/(\mathsf{y}^3+\mathsf{y}+1)$, whose $q=2^{192}$ elements take three words each.

We read a vector $f$ as a polynomial in two ways. Sumcheck uses its multilinear extension $\tilde f(r)=\sum_p\mathrm{eq}(r,p)f[p]$, where $\mathrm{eq}(r,p)=\prod_b(1+r_b+p_b)$ and the $p_b$ are the bits of $p$, low bit first.

Encoding uses $\hat f=\sum_pf[p]X_p$, in a basis that suits binary fields. Put $s_0=Z$ and $`s_{i+1}=s_i^2+s_i`$. Then $X_p=\prod_bs_b^{p_b}$ has degree $p$ in $Z$. The code of length $n$ evaluates $\hat f$ at the points $`\omega_0,\ldots,\omega_{n-1}`$, where $`\omega_\iota`$ is the sum of the $`\omega_{2^i}`$ over the set bits $i$ of $\iota$. These are the Cantor basis: $\omega_1=1$, and $`\omega_{2^i}`$ is the root of $`Z^2+Z=\omega_{2^{i-1}}`$ whose bit 0 is clear. The polynomial $s_i$ vanishes on the first $2^i$ points.

A shape is written as the string

```math
\mathrm{nb},R,\mathrm{Ln},\mathrm{zk},\mathrm{ns},1,k,\ (k_l,d_l,t_l,g_l)_{l=0,\ldots,J}\ [\,/\varrho,A,\mathrm{mm}\,]\ @\,\mathrm{dom}.
```

The table has $2^{\mathrm{nb}}$ *blocks* of 256 words, arranged in $R$ committed rows, and $\mathrm{Ln}$ families of multiplication constraints on words. The flag $\mathrm{zk}$ is 1 in a hiding shape, and each column of the first commitment has $\mathrm{ns}$ words of salt. The byte $\mathrm{dom}$ enters the hash keys (G.6). Shapes that share it are told apart by the transcript's key or by the circuit's id (K2 in H.1). Only a pinned shape has the part in brackets, which G.3 explains.

Level $l$ folds $2^{k_l}$ rows into one. Its code has $n_l=t_l2^{d_l}$ points, cut into $t_l$ *strata* of $2^{d_l}$, and the verifier queries one point in each. The queries follow $g_l$ bits of *grinding*: the verifier rejects unless that many bits of the challenge are zero, so any prover must try many hashes. The last level's rows have length $k$. With $`m_l=\mathrm{nb}+8-\sum_{i\le l}k_i`$, those of level $l$ have length $D_l+1=k2^{m_l-m_J}$.

For example, A starts with 52 rows of 12,832 words, each encoded on 376,832 points, and opens 46 columns. The fold is cut into 32 rows of 401 elements, each encoded on 204,800 points, and 25 of those columns are opened. The second fold, of 401 elements, is sent.

Put $\mathrm{lo}=8-k_0$ and $\mathrm{ng}=\mathrm{nb}+2$. The number of usable blocks is $\mathrm{cap}=(D_0+1)/2^{\mathrm{lo}}$, and a shape is wide just when $k_0=7$. Shapes must meet the following conditions, in which $b_1$, $s$ and $e$ are sizes from G.2 and $\mathrm{mp}$ is from G.3.

| Shapes | Conditions |
|-|-|
| All | $3\le k_0\le 7$; $\max(6,k_0+1)\le\mathrm{nb}\le 19$; $1\le\mathrm{Ln}\le 2$; $R\le 2^{k_0}$; $`R+11\,\mathrm{zk}<128`$; $2\le k\le 2^{m_J}$; $`\mathrm{ns}=8\,\mathrm{zk}`$; $`0<\mathrm{dom}<256`$; the proof's rank in the recursion is below $2^{16}$ |
| All, at each level | $k_l\le 5$ if $l>0$; $`D_l+3\le n_l<2^{28}`$; $g_l\le 28$; $4\le d_l\le 24$; $2\le t_l\le 1024$ |
| Hiding | Narrow; $R\ge 16$; $t_0\le 64$; $g_l\le 24$; $\mathrm{nb}+\mathrm{Ln}+k_0\le 22$ |
| With a region | Narrow; no copies (G.8); $`b_1<\mathrm{cap}`$; $6\le s\le\mathrm{nb}$; if hiding, $`2(2\,\mathrm{nb}+\mathrm{Ln}+k_0)+t_0\le 121`$ |
| With the product lane | A region; $6\le e\le 20$; if hiding, $k_0=6$ and $R\ge 48$ |
| Pinned | $J>0$; $A\ge k+3\varrho-2$; $2^{\mathrm{mm}}$ divides $k$; $`\mathrm{mm}<m_J`$; $\mathrm{mp}\le m_J+1$; $\max(A,2^{\mathrm{mp}})\le n_J$ |
| Wide | $\mathrm{nb}\ge 12$; 2048 divides $\mathrm{cap}$; $n_0\le 2^{19}$; $6\le d_0\le 12$; $R=106$ |

### G.2 Tables and relation

An ordinary block holds one hash call, and obeys the same fixed constraints on its bits as every other. A circuit adds *glue*: constraints on whole words, which wire the blocks together and do field arithmetic. A region is a range of blocks in which the circuit may choose the bit constraints too.

The witness is a table $W\in K^{2^{\mathrm{nb}}\times 256}$. The top $k_0$ bits of a word's index within its block give its *row*. The other $\mathrm{lo}$ bits, with the block's number above them, give its *position* in that row. Rows from $R$ on are zero, and so are positions above $D_0$. In a hiding shape, the positions below 256 form the *zone*, which the prover fills with uniform words, and there is one more uniform row $G\in F^{D_0+1}$. We write $`\mathsf{z}_\beta`$ for the $2^{14}$ bits of block $\beta$, read as zero on the zone.

The table is *valid* for a circuit and a statement $x$ if it meets the following constraints, where $\circ$ multiplies entry by entry.

- **(bits)** $`\mathsf{A}\mathsf{z}_\beta\circ\mathsf{B}\mathsf{z}_\beta=\mathsf{C}\mathsf{z}_\beta`$ for each block outside the region. In a narrow shape these bit matrices express one BLAKE3 compression, a selector and an adder (section 2 and Appendix B of [the self-verifying proof](../recursion/self-verifying-proof-format.md)). In a wide shape they are the *carry block* of [the wide form](../short-proofs/wide-aggregation-level.md), section 2, with the 106 rows of its section 3.
- **(reg)** $\mathsf{A}'\mathsf{z}\circ\mathsf{B}'\mathsf{z}=\mathsf{C}'\mathsf{z}$, where the matrices may read any bits $\mathsf{z}$ of the region, and have nonzero rows only at the indices of the region's blocks, where (bits) has none. This is the *bit lane*. The region $\mathrm{Rg}$ is the blocks $`b_0\le\beta<b_1`$, and starts at the second block after the zone. It lies below $2^s$, where $s=\max(6,\lceil\log_2b_1\rceil)$.
- **(X)** The product lane has equations numbered $`y<2^e`$, each with five *gates* on either side. Gate $i$ has nine *slots* $`\mathsf{u}_0,\mathsf{v}_0,\ldots,\mathsf{u}_3,\mathsf{v}_3,\mathsf{s}`$, which are $F$-linear forms in the region's bits, or in equations 0 and 1 also in the zone's words (G.5). Its value is $`\mathsf{m}_i(y)=\prod_{j<4}(\mathsf{u}_j\mathsf{v}_j+\mathsf{s})`$. The equation is $`\mathsf{m}_0\mathsf{m}_2\mathsf{m}_4\mathsf{m}_6\mathsf{m}_8=\mathsf{m}_1\mathsf{m}_3\mathsf{m}_5\mathsf{m}_7\mathsf{m}_9`$. Equations 0 and 1 are dummies that serve hiding, and 2 to 63 are zero.
- **(mul), (lin), (dot)** These are the glue: $`a_\ell\circ b_\ell=c_\ell`$ and $`\mathsf{L}_\ell W=0`$ for $\ell=1,\ldots,\mathrm{Ln}$, and $`\sum_{i<8}a^{(i)}\circ b^{(i)}=c_{\mathrm{dot}}`$. Each vector has $2^{\mathrm{ng}}$ entries, which are $F$-linear in the words from 166 up of blocks outside the zone.
- **(pub)** Words 168 to 175 of the first block after the zone are $(1,x_1,\ldots,x_7)$. In our circuits $x_1,\ldots,x_4$ are the digest $\mathrm{St}$ of A.1, $x_5$ is the circuit's id, $x_6$ is its rank, and $x_7=0$.

An equation of (X) holds if both sides are zero, so a circuit that needs nonzero factors must enforce that itself. The lane's constants are multiples of the *constant bit*, which is bit 0 of a word that the circuit designates in the region (its *region word* 0, in the list of G.8). One (lin) constraint sets that word to all ones. The gate values are never committed.

### G.3 The protocol

We write $c$ for the running claim, and the verifier *draws* uniform challenges in $F$. Two kinds of sumcheck round recur. In both, the prover sends all but one coefficient of a polynomial $h$, the claim determines the missing one, and the new claim is the value of $h$ at a challenge $\chi$.

- An *eq round* $`\mathrm{E}_a(r)`$ serves a sum weighted by $\mathrm{eq}(r,\cdot)$. Send $h_1,\ldots,h_a$, draw $\chi$, and add $\sum_i(r+\chi^i)h_i$ to $c$.
- A *sum round* $\mathrm{S}$ serves a plain sum. Send $h_0,h_2$, draw $\chi$, and set $c=h_0+\chi(c+h_2)+\chi^2h_2$. This multiplies by $\chi$ any term of the claim that is free of the round's variable.

In a hiding shape, most values are *padded*: they are sent with a fresh *pad* added, which is a random entry of $G$ or of the zone (G.5). The verifier computes with what is sent, so $c$ picks up each pad with a public weight. The pads are committed, so this is one more linear term in $(W,G)$, to be checked with the rest. The padded messages are those of all eq rounds, of N1, N3 and L2, and of the sum rounds up to and including L4.

**Step 0.** The prover commits to the oracle $u_0$, whose column $u_0[\iota]$ holds the values at $`\omega_\iota`$ of the $R$ rows, and then of $G$ if there is one. A hiding shape stores that column as $`(\mathrm{salt},\ u_0[\iota]+T\cdot\mathrm{salt})`$, with its own $\mathrm{salt}\in K^8$. The matrix $T$ has entries $`T[i,j]=a_{i+j}`$, and the key $a\in K^{R+10}$ is sent with the commitment. Draw $\rho$.

#### The product lane

One sumcheck reduces the equations to a claim about the ten gates, and a second reduces that to the nine slots. Most of the second shares its rounds with N2 below, and only $4+\mathrm{ex}$ rounds run here, where $\mathrm{ex}=\max(0,e-\mathrm{ng})$.

- **X1.** Starting from the claim 0, run $`\mathrm{E}_5(\rho^{2^b})`$ for $`b<e`$ on $`\prod_j\tilde{\mathsf{m}}_{2j}+\prod_j\tilde{\mathsf{m}}_{2j+1}`$. Call the challenges $x'$, and the resulting claim $c'$.
- **X2.** Send the values $`\mathsf{m}_0,\ldots,\mathsf{m}_9`$ at $x'$, and draw $\gamma$. To index the gates by four bits, let $\mathrm{gate}(j)$ be $j$ for $`j<8`$ and $8+(j\bmod 2)$ otherwise, and give index $j$ the slots of $\mathrm{gate}(j)$. With $\bar\gamma=(\gamma,\gamma^2,\gamma^4,\gamma^8)$, the lane's claim becomes $`c''=\sum_{j<16}\mathrm{eq}(\bar\gamma,j)\,\mathsf{m}_{\mathrm{gate}(j)}+\gamma^{16}(c'+\prod_j\mathsf{m}_{2j}+\prod_j\mathsf{m}_{2j+1})`$.
- **X3.** On $c''$ and $`\Phi=\prod_j(\tilde{\mathsf{u}}_j\tilde{\mathsf{v}}_j+\tilde{\mathsf{s}})`$, run rounds $`\mathrm{E}_8`$ at $`\bar\gamma,x'_0,\ldots,x'_{\mathrm{ex}-1}`$. Their challenges begin the point $\mathrm{xq}$, and $c''$ now names the claim that they leave.

#### The narrow front

The families of products all have the form $`a_\ell b_\ell+c_\ell=0`$, and are checked side by side. Family 0 is (bits) together with (reg), with $a_0,b_0,c_0$ the three matrices applied to the bits. Family $\mathrm{Ln}+1$ is (dot), which counts $`c_{\mathrm{dot}}`$ at $i=0$ and divides it and the $a^{(i)}$ by $`\mathrm{eq}(r_{3..5},i)`$, so that the weighted sum over $i$ is the plain one.

Family 0 is much the largest, and two tricks serve it. Six bits of a constraint's index are read as one variable $Z$ on the first 64 points, and are settled in one round. This *univariate skip* follows [Gruen](https://eprint.iacr.org/2024/108). Of the $\mathrm{nb}+8$ variables that remain, the first six get fixed weights, which pack 64 one-bit errors into a word where they cannot cancel. The glue reads the variables from 6 on, and (dot) takes its $i$ from variables 3 to 5.

- **N0.** Build the point $r$. It starts with $r_b=\mathsf{x}^{2^b}/(1+\mathsf{x}^{2^b})$ for $`b<6`$, continues with $`x'_{\mathrm{ex}},\ldots,x'_{e-1}`$ if there is a product lane, and ends with $\pi^{2^i}$ for $`i<n'`$. Without the lane, $\pi=\rho$ and $n'=\mathrm{ng}$. With it, $\pi$ is the last challenge of X3 and $n'=\max(0,\mathrm{ng}-e)$. Put $\mu=\pi^{2^{n'}}$ and $`\mu_*=\mu^{\mathrm{Ln}+2}`$. Terms in $`\mu_*`$ occur only with the lane.
- **N1.** The sum of family 0, weighted by $\mathrm{eq}(r,\cdot)$, should be a multiple of $s_6(Z)$. Send the quotient's coefficients $`h_0,\ldots,h_{62}`$. Draw $z$, and reject if $s_6(z)=0$. Set $`c=s_6(z)\sum_ih_iz^i+\mu_*c''`$.
- **N2.** On $`\sum_\ell\mu^\ell(\tilde a_\ell\tilde b_\ell+\tilde c_\ell)+\mu_*\Phi`$ at $Z=z$, run $`\mathrm{E}_2(r_b)`$ for $b=0,\ldots,\mathrm{nb}+7$, and call the challenges $\mathrm{xz}$. With the lane, rounds $6,\ldots,5+e-\mathrm{ex}$ are *merged*: they are $`\mathrm{E}_8(r_b)`$, and their challenges also complete $\mathrm{xq}$.
- **N3** (hiding). The values $`a_\ell,b_\ell`$ of N4 will each carry $\lambda_1$ times a pad, which makes $`\sum_\ell\mu^\ell a_\ell b_\ell`$ a quadratic in $\lambda_1$. Send its coefficients $h_1,h_2$. Draw $\lambda_1$, and add $\lambda_1h_1+\lambda_1^2h_2$ to $c$.
- **N4.** Send the values $`a_\ell,b_\ell`$ at $\mathrm{xz}$ for $\ell=0,\ldots,\mathrm{Ln}+1$, each plus $\lambda_1$ times a pad if the shape is hiding. With the lane, also send the nine slots at $\mathrm{xq}$, unpadded. Draw $\alpha$, and with the lane reject if it is 1. Add $`\sum_\ell\mu^\ell a_\ell b_\ell+\mu_*\prod_j(\mathsf{u}_j\mathsf{v}_j+\mathsf{s})`$ to $c$, which cancels the products. Then add the linear equations that define the values sent, and those of (lin), each times a power of $\alpha$. The exponents are 1 and 2 for $a_0,b_0$; $3\ell$ and $3\ell+1$ for the other $`a_\ell,b_\ell`$; $3\ell+2$ for $`\mathsf{L}_\ell`$; and $`3\,\mathrm{Ln}+6+i`$ for slot $i$.

#### The wide front

A wide shape replaces N0 to N4 by steps W0 to W5 of [the wide form](../short-proofs/wide-aggregation-level.md), section 2, whose $\theta$ is our $\rho$ and whose own $\rho$ is a second challenge. The challenges of W1 are our $`\mathrm{xz}_{3..}`$. In W5, the definitions of the $`a_\ell,b_\ell`$ and (lin) take the exponents of N4, the equation that cancels the glue's products takes $`3\,\mathrm{Ln}+6`$, and (pub) is left to L1. These steps end with weights $\mathrm{wb}(\beta)$ on the blocks and $\mathsf{M}$ on a block's bits. In the steps below, $\mathrm{Mh}$ is then the product of these two, $\mathrm{wb}(\beta)$ is the block's factor in $\mathrm{wt}$, and $`\mathrm{xz}_{3..5}`$ stands in for $`\mathrm{xz}_{0..2}`$.

#### From bits and words to one row

The claim is now linear, but part of it is about bits, while the code encodes words. So the prover sends a weighted sum $`s'_i`$ for each of the 64 bit positions. Weighting sum $i$ by $\mathsf{x}^i$ gives one claim about words, in which errors could cancel. But squaring changes the weights and leaves bits alone, so repeated squaring gives 64 such claims, and these fix all 64 sums. This is a form of the *ring switch* of [Diamond and Posen](https://eprint.iacr.org/2024/504).

**L1.** Add $`\alpha^{3\,\mathrm{Ln}+5}`$ times the extension of $(1,x_1,\ldots,x_7)$ at $`\mathrm{xz}_{0..2}`$ to $c$, for (pub). The claim is now $`c=\sum_{\beta,j}\mathrm{Mh}(\beta,j)\,\mathsf{z}_\beta(j)+\mathrm{idle}(W,G)`$, where $j$ runs over a block's bits and $\mathrm{idle}$ collects the terms in glue, public words and pads. The weights on bits are

```math
\mathrm{Mh}(\beta,j)=[\beta\notin\mathrm{Rg}]\,\mathrm{eq}(\mathrm{xz}_{8..},\beta)\,\mathsf{M}(j)+\mathsf{M}'(\beta,j)+\mathsf{N}(\beta,j),
```

```math
\mathsf{M}=(\mathrm{Lag}(z)\otimes\mathrm{eq}(\mathrm{xz}_{0..7}))^{\top}(\alpha\mathsf{A}+\alpha^2\mathsf{B}+\mathsf{C}),\qquad\mathsf{N}=\sum_{i<9}\alpha^{3\,\mathrm{Ln}+6+i}\,\widetilde{\mathrm{slot}}_i(\mathrm{xq}).
```

Here $\mathrm{Lag}$ is the Lagrange basis on the first 64 points, and $\mathsf{M}'$ is like $\mathsf{M}$, for the region's matrices and all of $\mathrm{xz}$. With a region, run $\mathrm{nb}$ sum rounds on the block, drawing $\mathrm{rs}$, and without one read $`\mathrm{xz}_{8..}`$ for $\mathrm{rs}$. Then run 8 sum rounds on the word, drawing $\mathrm{rl}$. What remains is a weight $`\mathrm{ee}_i`$ for each bit position, which is $\widetilde{\mathrm{Mh}}(\mathrm{rs},\mathrm{rl},i)$ with a region and $\tilde{\mathsf{M}}(\mathrm{rl},i)$ without.

**L2** (hiding). The sums will be masked by positions 64 to 95. These get weights $\varpi$, which are the factors of $\mathrm{eq}((\mathrm{rl},\mathrm{rs}),\cdot)$ for the row and the five low bits of the position. Let $o_i$ be the sum of their bits $i$ under these weights, and let $\mathrm{star}$ be the word at position 96 of row $`\eta^*=\lfloor 166/2^{\mathrm{lo}}\rfloor+1`$. Send $h_1=\langle\mathrm{ee},o\rangle+\mathrm{star}$. Draw $\lambda_2$, and add $\lambda_2h_1$ to $c$.

**L3.** Let $\mathrm{wt}$ be $\mathrm{eq}((\mathrm{rl},\mathrm{rs}),\cdot)$ outside the zone, $\lambda_2\varpi$ on its positions 64 to 95, and zero on the rest of it. For $`i<64`$ send $`s'_i`$, the sum of the words' bits $i$ weighted by $\mathrm{wt}$. Draw $\sigma$ and $\sigma'$, and let $\sigma_j$ be $\sigma$ for $`j<32`$ and $\sigma'$ otherwise. Add $`\langle\mathrm{ee},s'\rangle+\sum_{j<64}\sigma_j^{2^j}\sum_i\mathsf{x}^i(s'_i)^{2^j}`$ to $c$. The claim is now

```math
c=\langle W,\Omega\rangle+\langle G,\Xi\rangle.
```

The weights $\Xi$ are those of the pads in $G$. The weights $\Omega$ are the sum of three parts: $\sum_j(\sigma_j\mathrm{wt})^{2^j}$; those of $\mathrm{idle}$ on $W$, times all the challenges drawn in L1; and $\lambda_2$ at $\mathrm{star}$.

**L4.** Run $k_0$ sum rounds on the row, drawing $r''$. They fold $W$ to $`f_W=\sum_\eta\mathrm{eq}(r'',\eta)W[\eta,\cdot]`$, fold $\Omega$ likewise to $\Omega'$, and scale $\Xi$. A hiding shape then folds in $G$ too. It sends $e_0=\langle f_W,\Xi\rangle$ and $e_2=\langle G,\Omega'\rangle$, draws $\lambda_3$, and sets

```math
f_1=f_W+\lambda_3G,\qquad\Omega_1=\lambda_3\Omega'+\Xi,\qquad c:=e_0+\lambda_3c+\lambda_3^2e_2.
```

In other shapes $f_1=f_W$ and $\Omega_1=\Omega'$. The front ends in the claim $c=\langle f_1,\Omega_1\rangle$.

#### The levels

From here on, $f$ is the current fold and $\Omega$ its weights, and a sum round rejects the challenge 0.

**Q($l$),** the queries to level $l$, follows a message that ends in a nonce word. The verifier draws $g_l$ bits, which must be zero, then an index $\iota_j=j2^{d_l}+(d_l\text{ fresh bits})$ for each $`j<t_l`$, and then $\gamma$. It opens the columns $u_l[\iota_j]$ and folds each to a value $V_j$, which should be $\hat f$ at the point $`\tau_j=\omega_{\iota_j}`$.

**O($l$)** passes from level $`l<J`$ to the next. The prover cuts $f$ into rows by the $`k_{l+1}`$ low bits of the position, and commits to their encodings $`u_{l+1}`$. Draw $\zeta$, and send $\hat f(\zeta)$, which singles out one of the tables near the new oracle. Run Q($l$). Add $\gamma\hat f(\zeta)+\sum_j\gamma^{j+2}V_j$ to $c$, and add the vectors $`(X_p(\zeta))_p`$ and $`(X_p(\tau_j))_p`$ to $\Omega$ with the same factors. Then run $`k_{l+1}`$ sum rounds, which fold the new rows.

**The last level,** if unpinned. Send $f$, and run Q($J$). Add $\sum_j\gamma^{j+1}V_j$ to $c$, and update $\Omega$ to match. Run $m_J$ sum rounds, and accept if $`c=\tilde f\,\tilde\Omega`$ at their challenges.

The verifier reads the circuit for only four numbers, the *hints*. Of these, $v_2$ is the glue's share of that last value $\tilde\Omega$. The others give $\langle\mathrm{ee},s'\rangle$, with $v_1$ for $\mathsf{M}$, $v_3$ for $\mathsf{M}'$ and $v_4$ for $\mathsf{N}$ (G.8). Outside a circuit the verifier computes them. Inside one they are free words, which the recursion must bind and check later. The base design's binding omits $\mathrm{rs}$ and $\mathrm{xq}$, so it is sound only without a region, and F.7 extends it.

#### A pinned last level

The *seeded pin* combines the last rows with random polynomials as multipliers, and the prover sends the result in the clear. For almost all seeds, agreement with the oracle on just $A$ points then determines the rows. With it, the base design's P makes 17 queries at its last level, where our unpinned P makes 28.

In O($J-1$), the seeds replace $\zeta$ and its answer. Read $u_J$ as $w=3\cdot 2^{k_J}$ rows $U_i$ over $K$. Draw $\varrho$ seeds $(y_p,a_p)\in K^2$, which define the multipliers $`z_i=\sum_{p<\varrho}y_pa_p^iX_p`$. Send the polynomial $`\mathsf{g}_1`$, of $k+\varrho-1$ words, which should equal $\sum_iz_iU_i$ at every point. Run Q($J-1$), give $V_j$ the factor $\gamma^{j+1}$, and run the $k_J$ sum rounds.

Three more steps finish the proof. They fold the last row further before sending it, and tie it to the oracle by a second polynomial $`\mathsf{g}_2`$. Put $\mu'=2^{\mathrm{mm}}$, $`Y=s_{\mathrm{mm}}`$ and $k^+=k+3\mu'-1$, and let $\mathrm{mp}$ be the larger of $m_J$ and $\lceil\log_2\max(k+\varrho-1,k^+)\rceil$.

1. Run $\mathrm{mm}$ sum rounds, drawing $\vartheta$, and reject the challenge 1 as well. Send the resulting fold $h$, of $k/\mu'$ elements. Draw $\zeta$, and reject if its third word is 0. Send $`\mathsf{g}_2`$, of $k^+$ words, and check that $`\prod_b(1+\vartheta_b)\sum_p\mathsf{g}_2[p\mu'+\mu'-1]X_p(\zeta)=\hat h(\zeta)`$.
2. Run Q($J$). At each point, write $V_j\prod_b\big(1/(1+\vartheta_b)+s_b(\tau_j)\big)$ as $\nu_0+\nu_1\zeta+\nu_2\zeta^2$, with coefficients in $K$. Then $`\mathsf{g}_2`$ should equal $\nu_0+\nu_1Y+\nu_2Y^2$ at $\tau_j$, and $\gamma^{j+1}\mathsf{y}$ times this value is added to $c$. The claim becomes $`c=\langle h,\Omega\rangle+\sum_j\gamma^{j+1}(\mathsf{g}_1+\mathsf{y}\mathsf{g}_2+\sum_iz_iU_i)(\tau_j)`$.
3. Extend $h$ and $\Omega$ by zeros. Run $\lceil\log_2w\rceil$ sum rounds on $i$, drawing $\mathrm{ri}$, and $\mathrm{mp}-\mathrm{mm}$ on the high bits of the coefficients' index, drawing $\mathrm{ra}$. Accept if the equation of G.8(b) holds.

### G.4 Soundness, round by round

A challenge is *bad* if it could rescue a prover who is cheating. Precisely, the protocol has *round-by-round knowledge errors* $\epsilon_i$ if two things hold (section 4.2 of [the hiding oracle proof](../zero-knowledge/hiding-binary-iop.md)). Each prefix that ends in the prover's $i$-th message has a set Bad of challenges, of density at most $\epsilon_i$. And a deterministic extractor $E$ maps every accepted transcript with no bad challenge, together with its oracles, to a valid $W$.

A cheater's oracle need not be an encoding at all, and several tables may each agree with part of it. But few can agree on more than $\sqrt{nD}$ points, the *Johnson bound*, so we set a threshold $A$ a little above that. At each unpinned level, fix an integer $M\ge 3$ with $`\sqrt{D/n}\,(1+\frac{1}{2M})\le 1`$, and put

```math
A=\Big\lceil\sqrt{nD}\,\Big(1+\frac{1}{2M}\Big)\Big\rceil,\qquad L=\frac{n(A-D)}{A^2-nD},\qquad B=\frac{8}{3}\,\frac{n^2(M+1/2)^3}{D}.
```

The tables that agree with the oracle on at least $A$ points form its *list*, which has at most $L$ members (Lemma 1 of the hiding oracle proof). The number $B$ limits the challenges at which folding two rows creates agreement that the rows did not have. This is *mutual correlated agreement*, as [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) call it.

[Ben-Sasson et al. (2020)](https://eprint.iacr.org/2020/654) proved correlated agreement up to the Johnson bound, and [Haböck](https://eprint.iacr.org/2025/2110) and [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) extended it to the mutual form. Our $B$ is from Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), which lowers the power of $M$ from the 5 of [Ben-Sasson et al. (2025)](https://eprint.iacr.org/2025/2055) to 3. Part 2 of [our short proof](../short-proofs/johnson-correlated-agreement.md) gives the same $B$. Any number of rows costs only a factor $q/(q-1)$ more (Lemma 2 of [the hiding oracle proof](../zero-knowledge/hiding-binary-iop.md); see also [Jo](https://eprint.iacr.org/2026/891)).

**Theorem I (round-by-round knowledge soundness).** Take a shape that meets the conditions of G.1, and any fixed matrices and forms, except that a wide shape uses the carry block. With the true values of $v_1,\ldots,v_4$, the protocol has the following errors for the relation of G.2.

| Challenge in the front | Error, in units of $L_0/q$ |
|-|-|
| $\rho$, in a narrow shape | $(\mathrm{Ln}+2)2^{\mathrm{ng}}$, or $2^e$ with the product lane |
| X1; X2 | 5; 16 |
| X3, and the merged rounds of N2 | 8, but $8+(\mathrm{Ln}+2)2^{n'}$ in the last round of X3 |
| N1 | 126 |
| The other rounds of N2; N3; L1 | 2 |
| N4 | $`3\,\mathrm{Ln}+5`$, or $`3\,\mathrm{Ln}+14`$ with the product lane |
| W0 | $`\max(2^{3(\mathrm{nb}-5)}+2^{13},\ (\mathrm{Ln}+2)2^{\mathrm{ng}})`$ |
| W1; W2; W3; W4; W5 | 2; 7; 765; 3; $`3\,\mathrm{Ln}+6`$ |
| L2; L3 | 1; $2^{31}$ |

| Later challenge | Error |
|-|-|
| A round that folds the rows of an unpinned level $l$, including $\lambda_3$ | $B_l/(q-1)+2L_l/q$ |
| $\zeta$ in O($l$), if level $l+1$ is unpinned | $`\binom{L_{l+1}}{2}2^{m_l}/q`$ |
| Q($l$), at an unpinned level | $`2^{-g_l}\big(((A_l-1)/n_l)^{t_l}+(t_l+1)L_{l+1}/q\big)`$ |
| The seeds | $(w/2^{64})^{\varrho}\binom{n_J}{k+2\varrho-1}\big/\binom{A-\varrho}{k+\varrho-1}$ |
| $\zeta$ at a pinned level | $(\varrho-1+k/\mu')/(q(1-2^{-64}))$ |
| Q($J$), at a pinned level | $2^{-g_J}\big(((\max(A,k^++\varrho-1)-1)/n_J)^{t_J}+t_J/q\big)$ |
| Any other sum round | $2/q$ |

Here $`L_{l+1}=1`$ if $l=J$ or level $l+1$ is pinned.

*Proof.* Through L3, the *candidates* are the pairs $(W,G)$ in the list of $u_0$. They are fixed before $\rho$, because the key $a$ is sent with the commitment. The rows of $W$ interpolate values in $K$, so they consist of words, and each candidate fixes its own bits and pads. Call a candidate *live* if every claim open at that moment is true of it, which at the start means that $W$ is valid. A challenge is bad if it makes a dead candidate live. So we follow one false claim about one candidate, count the challenges that make it true, and multiply by $L_0$.

Two facts do most of the work. The first is the *round lemma*. Let the true round polynomial $`h^*`$ have degree at most $a$. In an eq round the true claim is $`(1+r)h^*(0)+rh^*(1)=h^*_0+r\sum_{i\ge 1}h^*_i`$, while the prover's $h$ has $`h_0+r\sum_{i\ge 1}h_i=c`$. So if $c$ is false, then $`h\ne h^*`$, and they agree at no more than $a$ challenges, whatever $r$ is. A sum round is the same, with $`h^*(0)+h^*(1)=h^*_1+h^*_2`$. The second fact is Kronecker substitution: at $(\pi,\pi^2,\pi^4,\ldots)$, the extension of a nonzero table on $n$ bits is a nonzero polynomial in $\pi$, of degree below $2^n$.

*(a) The first challenge.* Since $`\mathrm{eq}(r_{0..5},i)`$ is a constant times $\mathsf{x}^i$, the errors of 64 bit constraints form one word, which is zero only if they all are. This leaves tables of errors on the last $\mathrm{ng}$ variables: $T_0$ for (bits) and (reg), one at each of the skip's 64 points, and $`T_\ell`$ for (mul) and (dot). The terms of $`\sum_\ell\mu^\ell\tilde T_\ell`$ have disjoint ranges of degrees, so they cannot cancel. With the product lane, $\rho$ combines only the equations of (X). Beside (lin) and (pub), we then keep open the claim (T) that all the $`T_\ell`$ vanish when restricted to the $r_b$ fixed so far.

*(b) The product lane.* In a round of X1, a false $c'$ gives 5 bad challenges. A false (T) gives one, since a restricted table is linear in the next variable. The $`T_\ell`$ were fixed at step 0, so it costs nothing to reuse $`x'_b`$ as $`r_{6+b-\mathrm{ex}}`$. In X2, let $\Delta_i$ be the errors in the ten values sent. The error of $c''$ is $`\sum_{j<16}\mathrm{eq}(\bar\gamma,j)\Delta_{\mathrm{gate}(j)}+\gamma^{16}\Delta`$. The sum has degree below 16 and is nonzero if some $\Delta_i$ is, and otherwise $\Delta$ is the error of $c'$. X3 is the round lemma, since $\Phi$ equals the gate's value on Boolean points.

After the last round of X3, we replace (T) and the lane's claim by the condition that $`\sum_\ell\mu^\ell\tilde T_\ell(\pi,\pi^2,\ldots)+\mu_*(h+h^*)(\pi)=0`$ at all 64 points of the skip. The restricted tables, $h$ and $`h^*`$ are fixed before $\pi$. Term $\ell$ has degrees from $\ell 2^{n'}$ to below $(\ell+1)2^{n'}$, and the last term has the nine degrees from $(\mathrm{Ln}+2)2^{n'}$ on. So if (T) or the claim was false, one of these polynomials is nonzero.

*(c) The narrow front.* In N1, the error has degree at most 126 in $Z$, and is nonzero at one of the 64 points. N2 is the round lemma, since the weights $\mathrm{eq}$ sum to 1 over any variable that a term ignores. Meanwhile its challenges restrict the errors of (lin) and (pub), with one bad value in each round. In N3 the error is a quadratic in $\lambda_1$ whose constant term is the old error. In N4 each equation has its own power of $\alpha$, and if all the values sent are true, the constant term is again the old error. For the wide front, Theorem W of [the wide form](../short-proofs/wide-aggregation-level.md) replaces (a) to (c). Its analysis of W0 to W5 does not read $R$, and the gates that the block of 106 rows adds are of the kind that its Lemma W3 weighs.

*(d) The linear check.* The transcript and the candidate fix the tables $\mathrm{Mh}$ and $\mathsf{z}$, so L1 is the round lemma. It ends in a claim about the true sums of bits under the weights $\mathrm{ee}$, and true hints give the true $\langle\mathrm{ee},s'\rangle$ (G.8). The error in L2 is linear in $\lambda_2$. In L3, if $s'$ is true, the old error stays. If $s'$ has errors $\Delta_i$, the coefficient of $\sigma_j^{2^j}$ is $\sum_i\mathsf{x}^i\Delta_i^{2^j}$, and these are not all zero, because the Moore matrix of a basis is invertible. So the error is not constant, and has degree at most $2^{31}$, in $\sigma$ or in the uniform value $(\sigma')^{2^{32}}$.

*(e) Unpinned levels.* In a round that folds rows, the candidates are the list of the folded oracle, with $G$ carried along unchanged until $\lambda_3$. Outside the exceptions to correlated agreement, each is the fold of a *parent* in the previous list, which interpolation finds since $A>D$. The round lemma adds two bad challenges for each dead parent.

In O($l$), the candidates become the list of $`u_{l+1}`$, and to be live one must also lie in the list of the folded $u_l$. The challenge $\zeta$ is bad if two of them agree there, and then we leave the bad set of Q($l$) empty. Otherwise at most one has the value sent. If it is outside the folded list, it agrees with the folded oracle on fewer than $A$ points. By the inequality of means, one query in each stratum is as good as uniform queries, so all land there with probability at most $((A-1)/n)^t$. In every other case, each dead candidate fails one of the equations that $\gamma$ combines, which gives it $t+1$ bad values. The last level is the same, with the row sent as the only candidate. Challenges with nonzero grinding bits are never accepted, which gives the factor $2^{-g}$.

*(f) A pinned level.* We argue as in Theorem A of [the pinned form](../recursion/pinned-folding-level.md). Let $\mathcal{S}$ be the set of points where $`\mathsf{g}_1=\sum_iz_iU_i`$. If it has fewer than $A$ points, there is no candidate, and Q($J$) is bad if all its queries land in the set. Otherwise, for good seeds, the seeded-pin theorem (Theorem 1 of [the seeded pin](../short-proofs/seeded-polynomial-pin.md)) says that on $\mathcal{S}$ the rows $U_i$ are fractions $P_i/\mathsf{D}$ over $K$. That is, $\mathsf{D}U_i=P_i$ there, with $\mathsf{D}\ne 0$, $`\deg\mathsf{D}<\varrho`$ and $`\deg P_i<k+\varrho-1`$. The fractions are fixed before Q($J-1$). If all are polynomials of degree below $k$, they are the one candidate for (e). If not, their class modulo such polynomials is nonzero, also when three rows over $K$ are read as one over $F$. Each fold makes that class zero for at most one challenge. The same goes for the $\mathrm{mm}$ rounds of step 1, which fold the components $`p_{(j)}`$ of a fraction $`p=\sum_{j<\mu'}X_j\,p_{(j)}(Y)`$, as in Theorem A.

So once $h$ is sent, either the claim is false of $h$, or $\hat h$ differs from the true fold, a fraction in $Y$ whose denominator is the norm of $\mathsf{D}$. Clearing that denominator leaves at most $\varrho-1+k/\mu'$ bad values of $\zeta$, poles included. At any other, a $`\mathsf{g}_2`$ that passes the check differs from the true one. Then $\mathsf{D}$ times the difference is a nonzero polynomial of degree below $k^++\varrho-1$, which vanishes wherever both $`\mathsf{g}_1`$ and $`\mathsf{g}_2`$ are right. Again Q($J$) is bad if all its queries land on such points. At any other point, the two errors lie in $K$, so one cannot cancel $\mathsf{y}$ times the other. What remains is $\gamma$, and sum rounds on products of two tables.

*(g) The extractor* starts from the last row as sent, and follows parents back to level 0. At an unpinned level it folds the oracle, and collects the set where the row that it holds agrees with the fold. That set has at least $A>D$ points, and with no bad challenge every parent agrees with its oracle on all of it, so interpolating each row there gives the level's table. At a pinned level each $U_i$ agrees with its row on $\mathcal{S}$, except at the fewer than $\varrho$ zeros of $\mathsf{D}$, and $A\ge k+2(\varrho-1)$ points are enough to decode it uniquely. So $E$ takes $O(n_l^2)$ field operations for each row of level $l$. ∎

With constant 1, [that count](../../code/systems/standard-parts-design/compilation.py) at level 0 comes to about $2^{43}$ for A and $2^{44}$ for the tower's shape W. Fast interpolation on $D_l+1$ points of the set takes $O(D_l\log^2D_l)$ for each row, or about $2^{33}$ for W's 106 rows. The estimate $t_X=2^{34}$ in H.8 needs such a method (H.9).

The seeded-pin theorem is stated for the monomial basis. Its proof uses only what the basis spans, and for every $k$ the $X_p$ with $`p<k`$ span the polynomials of degree below $k$. So it holds in our basis too, and the condition $A\ge k+3\varrho-2$ meets its hypothesis.

**Corollary (the lanes add no weaker round).** Each error that a region or the product lane adds to Theorem I, or changes in it, is below $2^{31}L_0/q$, the error of L3.

*Proof.* The conditions on shapes give $e\le 20$, $n'\le 21$ and $\mathrm{Ln}\le 2$. ∎

The *bits* of a shape are $-\log_2$ of its largest round error, at the best $M$ from 4 to 1,024 for each level. The prover's [*level function*](../../code/shared/cell-prototype/prover/src/circuit.rs), `bits()`, drops a few small terms, tries only powers of two for $M$, and by the Corollary needs no terms for the lanes. For A with up to four signature checks, the largest error of the lanes is $`2^eL_0/q<2^{-162}`$. The weakest rounds are the queries. At A's last level the threshold is 4.4% of the points, so each of the 25 queries is worth 4.5 bits, and 20 bits of grinding bring the round to 132.

### G.5 Hiding of the clear messages

The idea is to give each group of values that the verifier sees some randomness of its own. The zone's lowest positions mask the opened columns, positions 64 to 95 mask the sums $s'$, pads mask the sumcheck messages, and $G$ masks the folded row. Position 96, which $\mathrm{star}$ brings into the claim, masks $e_2$. Everything else is a function of these and the challenges, except $e_0$. On a valid table, $e_0$ is just the value that makes the front's last claim true, so a simulator can solve for it. That is how Theorem Z of C.2 simulates a proof with no witness. This section is about hiding shapes, with or without a region and the product lane.

**The pads.** A *G-pad* is an entry of $G$. N1 takes positions 128 to 190, and the other messages take, in order of use, 97 to 127, then 191 to 255, and then 63 downward. With a region those others number $`4\,\mathrm{nb}+2\,\mathrm{Ln}+2k_0+39`$, and must stay at or above position $t_0$, which is the reason for the bound in G.1. The G-pads of L2 and L4 are *late*.

The product lane needs more pads than that, so it takes them from $W$. *W-pad* number $i$ is the element of $F$ whose three words are at position $97+\lfloor i/2\rfloor$, in rows 42 to 44 for even $i$ and 45 to 47 for odd $i$. The first 18 are the *dummies* $`\delta_0,\ldots,\delta_{17}`$. The rest pad X1, then X3, and then $h_3,\ldots,h_8$ in the merged rounds. The pads of X1 reach $c$ with the further factor $`\gamma^{16}\mu_*`$, and those of X3 with $`\mu_*`$.

The gate and slot values are sent without pads, and the dummies mask all but $\mathsf{s}$ from inside equations 0 and 1. For $`i<10`$, gate $i$ has $`\mathsf{u}_0=\delta_i`$ and $`\mathsf{v}_0=\mathsf{s}=1`$, in equation 1 if $`i<2`$ and in equation 0 otherwise. Also in equation 0, gate 1 has $`\mathsf{u}_0=\delta_{10}`$, and gate 0 has $`\delta_{11},\ldots,\delta_{17}`$ in slots $`\mathsf{v}_0,\mathsf{u}_1,\ldots,\mathsf{v}_3`$. All other slots are zero. So each side of both equations has a gate of value 0, and they hold whatever the dummies are.

**The hypotheses.** Let $D_0\ge 255$ and $`\eta^*<R`$. The *randomness* is $G$ and the zone's rows below $R$, and in this section the *table* is $W$ outside the zone. Let $`t^*`$ be the least position of a G-pad, or 64 if that is smaller. Put $`I_q=[0,t^*)`$, $I_m=[64,96)$ and $`I_p=[t^*,64)\cup[97,256)`$, and let $I_w$ be the positions of W-pads, if any.

- *The pads fit* if none is used twice and $`t_0\le t^*`$. With the lane we also ask that $k_0=6$, $R\ge 48$ and $I_w\subset[97,256)$, that no late G-pad lie in $I_w$, and that every form in slot $\mathsf{s}$ be a multiple of the constant bit.
- Challenges are *good* if $\lambda_1,\lambda_2,\lambda_3$ and $`\mathrm{eq}(r'',\eta^*)`$ are nonzero, the weights $\varpi$ on rows below $R$ span $F$ over $`\mathbb{F}_2`$, and the $\mathrm{eq}(r'',\eta)$ with $`\eta<16`$ span $F$ over $K$. With the lane, $1+\alpha$, $\mathrm{eq}(x',0)$, $\mathrm{eq}(x',1)$ and the weights of $`\delta_{10},\ldots,\delta_{17}`$ in their slots at $\mathrm{xq}$ must be nonzero too.

The prover sends the true round polynomials, and $e_0$ and $e_2$ as in L4. On a table that is not valid we allow it more freedom. Its values before padding in X1, X3, N1, N2 and L1 may be any functions of the table, the dummies and the challenges. Its $`a_\ell,b_\ell`$, and its gates and slots other than $\mathsf{s}$ in the equations from 64 on, may be any functions of the table and the challenges.

**Lemma (hiding with lanes).** Let the pads fit, and fix good challenges and the $t_0$ indices of Q(0). Take any table, with constant bit 1 if there is a product lane. Let $\mathbf{u}$ list all messages after step 0, through the sum rounds of L4, except the slot value $\mathsf{s}$. Let it also list $\phi=\langle f_W,\Omega'\rangle$, the row $f_1$, and the $R$ row entries of each opened column of $u_0$.

- **(a)** Over the randomness, $\mathbf{u}$ is uniform.
- **(b)** The slot value $\mathsf{s}$ is a function of $\mathrm{xq}$. The message $e_2$, the hints and the opened columns' entries for $G$ are functions of $\mathbf{u}$ and the challenges. Also $\Omega_1[96]\ne 0$.
- **(c)** If the table is valid for $x$, then $e_0=\langle f_1,\Omega_1\rangle+\lambda_3c+\lambda_3^2e_2$. Here $c$ is the claim after the sum rounds of L4, and is a function of $x$, $\mathbf{u}$ and the challenges.
- **(d)** Each column of $u_0$ is uniform.

*Proof.* Only values that were sent are multiplied together, so $\mathrm{Mh}$, $\mathrm{ee}$, $\Omega$ and $\Xi$ are functions of the challenges. The weights $\Xi$ vanish outside $I_p$. Within the zone, $\Omega$ vanishes except on $I_m$, $I_w$ and $\mathrm{star}$, and at $\mathrm{star}$ it is $\lambda_2$. So $`\Omega'[96]=\lambda_2\,\mathrm{eq}(r'',\eta^*)`$ and $\Omega_1[96]=\lambda_3\Omega'[96]$ are nonzero. In L1, the term $\mathrm{idle}$ enters only the coefficient of degree 1, which is not sent, so the values of L1 read only the table. Those of L4 read $W$ only at positions where $\Omega$ has an entry.

(a) We cut the randomness and $\mathbf{u}$ into the stages below. Each stage's output is an onto additive function of its own randomness, plus a term that reads only the table and earlier randomness. So it is uniform given the earlier stages, and $\mathbf{u}$ is uniform by induction.

| Stage | Randomness | Output | Why it is onto |
|-|-|-|-|
| 1 | Whatever is in no pad, of $G$ on $I_p$ and of rows from 16 on at $I_w$ | None | |
| 2 | $\delta_0,\ldots,\delta_9$ | The gate values | Gate $i$ is $\delta_i+1$ in one dummy equation and 0 in the other, and both have nonzero weight |
| 3 | $`\delta_{10},\ldots,\delta_{17}`$ | The eight slot values | Each has its own dummy, with nonzero weight |
| 4 | The pads of N4 | The $`a_\ell,b_\ell`$ sent | $\lambda_1\ne 0$ |
| 5 | The pads of X1, X3, N1, N2, N3 and L1 | Those messages | Each element has its own pad |
| 6 | $W$ on $I_m$ | $s'$ | Entry $i$ reads bit $i$ of these words, with weights that span $F$ over $`\mathbb{F}_2`$ |
| 7 | Rows below 16 at $I_w$ | $f_1$ on $I_w$ | The span over $K$ |
| 8 | $W$ at position 96 | $\phi$ | The same, and $\Omega'[96]\ne 0$ |
| 9 | The late pads | L2 and the sum rounds of L4 | Each element has its own pad |
| 10 | $W$ on $I_p\setminus I_w$ | $f_1$ there | The span over $K$ |
| 11 | $W$ on $I_q$ | The opened row entries | Polynomials of degree below $`t^*`$ take any values at $`t_0\le t^*`$ distinct points |
| 12 | $G$ outside $I_p$ | $f_1$ there | $\lambda_3\ne 0$ |

The order matters in the middle. Stage 7 needs all of $G$ on $I_w$ to come earlier, which it does because no late pad lies there. Stages 8 and 9 read the zone only at $I_m$, $I_w$ and position 96.

(b) On this table the forms in slot $\mathsf{s}$ are constants, and no dummy sits there. Next, $e_2=(\langle f_1,\Omega'\rangle+\phi)/\lambda_3$. The hints $v_1,v_3,v_4$ are inner products of $s'$ with vectors fixed by the challenges, and $v_2$ reads only challenges. A column folds to $\hat f_1(\tau_j)$, and since $\lambda_3\ne 0$, that value and the row entries determine the entry for $G$.

(c) The dummy equations always hold, so with a valid table and true messages every error in parts (a) to (d) of the proof of Theorem I is zero. Thus L1 ends with $c=\langle\mathrm{ee},s'+\lambda_2o\rangle+\mathrm{idle}$. Whatever $\mathrm{ee}$ is, the additions in L2 and L3 cancel the first term, and bring in $\lambda_2$ times $\mathrm{star}$ and its pad. The ring switch adds $\langle W,\sum_j(\sigma_j\mathrm{wt})^{2^j}\rangle$, because squaring is additive and fixes bits. So the claim of L3 is true, and the sum rounds of L4 end with $c=\langle f_W,\Omega'\rangle+\langle G,\Xi\rangle$. Expanding $\langle f_1,\Omega_1\rangle$ gives the formula.

(d) Since $X_0=1$, a column is the uniform vector $(W[\cdot,0],G[0])$ plus terms free of it. ∎

If the prover takes the least nonce that works, every message after L4 is a function of $f_1$, the opened columns and the transcript, in pinned shapes too. The salts of $u_0$ are independent of everything above, and Theorem Z treats them and the digests of its tree by part (d). The verifier's rejections of $z$, $\alpha$ and later challenges read only challenges. So the lemma gives Lemma V of C.2, which writes $\lambda$ for $\lambda_3$ and $\theta$ for $c$.

### G.6 Compilation

Commitments become Merkle trees and challenges come from a hash chain, all by keyed BLAKE3. Each step of the chain and each height in a tree has its own *class* of key. The transcript's `key` is the digest $\mathrm{reg}$ of the registry of circuits, whose number is `gen`, or it is the circuit's own key $\mathrm{vk}$ (not ML-DSA's) for a circuit outside any registry.

```text
tag      = 1<<54 | gen<<40 | dom<<32 | rank<<12
K_m, K_t = 64 bytes of derive_key("pq shielded test proof keys", tag || key)
cls(i)   = derive_key("pq shielded test proof class", le64 i)

st_0 = key
st_n = keyed_hash(K_t xor cls(n), st_(n-1) || at most 124 words)
leaf = keyed_hash(K_m xor cls(0), column || level<<40 | index)
node = keyed_hash(K_m xor cls(i), left || right), at height i < d
root = keyed_hash(K_m xor cls(31), the top pairs of all t strata)
```

The fields of the tag do not overlap, since `gen` must be below $2^{14}$ and G.1 bounds $\mathrm{dom}$ and the rank.

Step 1 absorbs $(1,x)$, and a long message takes several steps. A challenge is the first three words of the state. Further ones come from the low halves of that step's extended output blocks: $\sigma'$ and W0's second challenge from block 1, and W0's eight words from blocks 2 and 3. Queries and seeds read the state and then whole blocks from 1 on. Q($l$) cuts its grinding bits and then its indices, low bits first, from $\lceil(g_l+t_ld_l)/64\rceil$ words, and $\gamma$ is the next three. The seeds take up to 186 words at our shapes, with no grinding. Where there is grinding, any 64-bit nonce that passes is accepted.

All this departs in thirteen ways (H.7) from the standard transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), which is why Appendix H proves its own Theorem C.

### G.7 Wire format and shapes

A proof is its messages in order, and any other length is rejected. An element of $F$ takes 3 words, a root 4 and a nonce 1. So a sum round takes 6 words, N1 takes 189, and L3 takes 192. Steps W1 to W5 take $6(\mathrm{nb}+5)$, 21, 2,295, $9(\mathrm{nb}+4)$ and $`3(5+2\,\mathrm{Ln})`$. Each nonce is followed by its $t_l$ openings. An opening is a column, of $`R+11\,\mathrm{zk}`$ words at level 0 and $3\cdot 2^{k_l}$ later, and then $d_l$ siblings of 4 words.

The first nine shapes below are this design's: P, A with $r$ signature checks, and the four of form T's tower (F.7). The other eight are the base design's (base A.3, which calls the shape of `rel` and `top` A), and all are pinned. A [script](../../code/systems/standard-parts-design/shapes.py) computes the lengths from this appendix, and the bits from every term of Theorem I. For the thirteen shapes without a region, [the prover's own verifier](../../code/systems/standard-parts-design/prover_shapes.out) reads the same lengths, and [the benchmark of A](../../code/systems/standard-parts-design/authority/bench.out) gives those of the other four, as objects, with 3 more bytes for the id and the rank.

| Shape | String | Bytes | Bits |
|-|-|-:|-:|
| P | `8,25,1,1,8,1,200,5,12,35,19,3,11,28,19@70` | 49,168 | 132.49 |
| A, $r=1$ | `11,52,1,1,8,1,298,6,13,38,19,4,13,24,20@71` | 73,240 | 132.43 |
| A, $r=2$ | `12,52,1,1,8,1,550,6,13,43,19,4,13,26,21@71` | 85,896 | 132.78 |
| A, $r=3$ (ours) | `12,52,1,1,8,1,401,6,13,46,21,5,13,25,20@71` | 93,880 | 132.48 |
| A, $r=4$ | `13,52,1,1,8,1,527,6,14,42,21,5,13,26,21@71` | 96,160 | 133.34 |
| W | `17,106,1,0,0,1,864,7,11,222,17,4,10,88,14,4,10,42,14@60` | 403,208 | 132.23 |
| D | `14,106,1,0,0,1,640,7,12,62,20,5,12,30,19@61` | 150,288 | 132.56 |
| `rel`, `top` | `12,52,1,1,8,1,420,6,14,40,20,5,13,25,21@62` | 83,976 | 132.13 |
| seal | `11,52,1,0,0,1,512,6,14,36,21,4,13,26,19@63` | 69,696 | 132.04 |
| `P_S` | `8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3@70` | 42,880 | 132.49 |
| `P_L` | `8,25,1,1,8,1,112,5,12,36,18,4,11,16,13/26,188,3@70` | 44,408 | 132.25 |
| `Au` | `12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4@71` | 70,408 | 132.78 |
| `J` | `12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4@72` | 86,352 | 132.20 |
| `W` | `17,106,1,0,0,1,704,7,11,198,17,4,10,82,14,4,9,30,12/77,956,5@60` | 353,464 | 132.23 |
| `D` | `13,106,1,0,0,1,512,7,12,59,18,5,11,20,17/83,759,4@61` | 129,256 | 132.12 |
| `rel`, `top` | `12,52,1,1,8,1,376,6,14,39,21,5,13,15,18/85,629,3@62` | 69,416 | 132.18 |
| `S` | `11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4@63` | 58,672 | 132.28 |

The shapes P and `P_S` are for block trees of depth 15, and `P_L` is for depth 24. A wallet proof travels with 3 more bytes, for its id and rank, and a tower object also carries its accumulator. The four shapes of A share one byte $\mathrm{dom}$, since a branch fixes one $r$, and have $e=15,16,16,17$. Their W-pads end by position 217 and their late G-pads lie from 244 up or below 64, as G.5 needs.

### G.8 Encodings

These details matter mainly to an implementer.

**(a) The hints.** We have $v_1=\langle\tilde{\mathsf{M}}(\mathrm{rl},\cdot),s'\rangle$, and without a region this is $\langle\mathrm{ee},s'\rangle$. The region's matrices vanish on blocks from $2^s$ on, so its hints need only $s$ coordinates for a block. The hint $v_3$ is $`\langle\tilde{\mathsf{M}}'(\mathrm{rs}_{<s},\mathrm{rl},\cdot),s'\rangle`$, with $\mathrm{xz}$ cut to its first $8+s$ coordinates. The product lane's hint reads the slot's index at the point $p$ with $p_b=\alpha^{2^b}/(1+\alpha^{2^b})$ for $`b<4`$:

```math
v_4=\sum_{i<9}\mathrm{eq}(p,i)\,\langle\widetilde{\mathrm{slot}}_i(\mathrm{xq};\mathrm{rs}_{<s},\mathrm{rl},\cdot),s'\rangle.
```

Since $`\alpha^i=\mathrm{eq}(p,i)\prod_{b<4}(1+\alpha^{2^b})`$, with a region we get $\langle\mathrm{ee},s'\rangle=\psi_1v_1+\psi_3v_3+\psi_4v_4$, where

```math
\psi_1=\sum_{\beta\notin\mathrm{Rg}}\mathrm{eq}(\mathrm{xz}_{8..},\beta)\,\mathrm{eq}(\mathrm{rs},\beta),\quad\psi_3=\prod_{b\ge s}(1+\mathrm{xz}_{8+b})(1+\mathrm{rs}_b),\quad\psi_4=\alpha^{3\,\mathrm{Ln}+6}\prod_{b<4}(1+\alpha^{2^b})\prod_{b\ge s}(1+\mathrm{rs}_b).
```

The hint $v_2$ sums the extensions of the glue matrices, at $`\mathrm{xz}_{6..}`$ and the point that the folds reach, with their factors from N2 and N4.

**(b) The pinned end point.** Split a coefficient's index as $p=p'+\mu'p''$, with $`p'<\mu'`$. Extend the opened columns $U(\tau_j)$ by zeros to a power of two, over which $i$ now runs. Put $`\Pi=\prod_b\mathrm{ri}_b`$ and $`C_p=\sum_i\mathrm{eq}(\mathrm{ri},i)\,y_pa_p^i`$, and

```math
\Gamma_j=\sum_{p''}\mathrm{eq}(\mathrm{ra},p'')X_{p''}(Y(\tau_j)),\qquad\Gamma'_j=\sum_p\mathrm{eq}(\mathrm{ra},p'')X_{p'}(\tau_j)\big(\Pi\,(\mathsf{g}_1+\mathsf{y}\mathsf{g}_2)[p]+C_p\,\widetilde{U(\tau_j)}(\mathrm{ri})\big).
```

The verifier accepts if $`c=\Pi\,\tilde h(\mathrm{ra})\,\tilde\Omega(\mathrm{ra})+\sum_j\gamma^{j+1}\Gamma_j\Gamma'_j`$.

**(c) Bases.** W3 sends its polynomial in the basis $X_p$, while N1 uses monomials.

**(d) Indices.** In a block's matrices, bit $i$ of word $j$ has index $256i+j$, as a constraint and as a column. Of the 32 glue matrices, those of $`a_\ell,b_\ell,c_\ell,\mathsf{L}_\ell`$ start at number $4(\ell-1)$, and $`c_{\mathrm{dot}}`$, $a^{(i)}$ and $b^{(i)}$ are numbers 8, $16+i$ and $24+i$.

**The circuit's key.** All items are little-endian 64-bit words. The key $\mathrm{vk}$ is BLAKE3 of the following.

1. The shape, as $\mathrm{nb}$, $R$, $\mathrm{Ln}$, $\mathrm{zk}+2[\text{pinned}]$, $\mathrm{ns}$, 1, $k+2^{32}\mathrm{dom}$, $J+1$, the levels, and $\varrho,A,\mathrm{mm}$ if pinned.
2. Two words $\mathrm{kb}$ and $\mathrm{tb}$, which say that the glue has $2^{\mathrm{kb}}$ *copies* of one gadget, from block $\mathrm{tb}$ up. Here $2^{\mathrm{kb}}$ divides $\mathrm{tb}$. Without copies both are 0, and the first 32 lists below are empty.
3. The glue's 64 sparse lists, the *wide image* of the carry block if the shape is wide, and the *narrow image* of $\mathsf{A},\mathsf{B},\mathsf{C}$, all as in section 4 of [the self-verifying proof's supplement](../recursion/self-verifying-proof-relations.md).
4. With a region, the *region digest*: BLAKE3 of the region's text, followed by the lane's if there is one.

*The region's text* builds its constraints from whole words. It is $b_0$, $b_1-b_0$, the numbers of nodes, constraints and leaves, and then the nodes, leaves and constraints. The *place* of word $j$ in block $\beta$ is $256\beta+j$, and all places lie in the region.

- A leaf $`(256\cdot\text{place}+i,\ \text{mask})`$ is that word, ANDed with the mask and rotated left by $`i<64`$.
- A node $2^{63}+\text{place}$ is that word. With $`a,b<2^{31}`$, a node $2^{62}+2^{31}a+b$ is the XOR of leaves $a$ to $b-1$, and a node $2^{31}a+b$ is the XOR of the earlier nodes $a$ and $b$. Node 0 is the XOR of no leaves.
- A constraint $`(2^{32}a+b,\ 2^{32}c+n)`$ says that node $a$ AND node $b$ is node $c$. It fills the 64 rows of $\mathsf{A}',\mathsf{B}',\mathsf{C}'$ at word $n\bmod 192$ of block $b_0+\lfloor n/192\rfloor$. The $n$ are distinct and below $192(b_1-b_0)$, and all other rows are zero.

*The lane's text* takes the equations in groups of 64, so that $e=6+\lceil\log_2(\text{groups})\rceil$. It is the numbers of tables, classes, groups and region words, and then the words' places, the tables, the classes and the forms. A table is 8 elements $T_0,\ldots,T_7$ of $F$. A class is 64 words $2^{48}n+2^{40}g+2^{32}i+\text{table}$, all with one $n\le 3$. For each group, gate and slot, five words give the form in equation $`l<64`$ of the group. Group 0 holds the constants of the dummy equations, and 1 stands for the constant bit.

- Five zeros are the zero form.
- $2^{32}+\text{class}$, followed by four words $`w_g+2^{32}w'_g`$, is the lookup $`T_0\cdot 1+\sum_{0<m<2^n}T_m\beta_m`$, with $g$, $i$ and the table from entry $l$ of the class. Here $\beta_1,\ldots,\beta_7$ are bit $i$ of the region words $w_g$, $w_g+1$, $`w'_g`$, $w_g+2$, $`w'_g+1`$, $`w'_g+2`$ and $`w'_g+3`$. They are meant as up to three bits and their products, and (reg) must enforce the products.
- $(2\cdot 2^{32}+w,b,o,0,0)$ is region word $w+l$ to the power $2^b$, plus $o\cdot 1$.
- $(3\cdot 2^{32}+w,0,0,0,0)$ is the element with words $w+l$, $w+64+l$ and $w+128+l$.

Every number of a node, leaf, table, class or region word that a text uses must lie in its list, with $a\le b$ in a node of leaves, $`g<4`$, $`i<64`$ and a power's $`b<64`$. Each text starts with its counts or has a fixed length, and an optional last part shows in the total length. So, barring a collision, $\mathrm{vk}$ fixes the shape, the glue, the narrow matrices, the region and the lane, and the carry block on words below 200.

### G.9 Tests

[A second verifier](../../code/shared/sealed-cells/reference/) is written from this appendix, with its own field arithmetic and BLAKE3. It sums every hint term by term, reads a region from the text that its digest covers, and takes only the glue from the prover's set-up. [In our runs](../../code/systems/sealed-cell-design/proof-system/) the two verifiers accept the same honest proofs, of P and of A for $r=1$ to 4, and reach the same state and hints on junk. Both refuse a change to any one word of a P or of an A at $r=1$ and 3, and, for P and for A at $r=1$, changes after which the prover continues from the new challenges. They also agree on the base design's shapes, wide ones included. The wide front is [tested](../../code/shared/cell-prototype/prover/tests/reference/) against a slow prover that computes every message from full tables.

For hiding, the same runs solve for masks under which another table gives the same view, apart from $e_0$, at sampled challenges. Once a pad is withheld from the solver, the message under it gives the difference away, unless that message is the same for both tables. The simulator of Theorem Z is accepted with its one call programmed, and refused without. These are samples, and no proof ties the prover's code to G.5.

[Two cheating provers](../../code/systems/standard-parts-design/authority/lane.out) have a witness for a real ML-DSA region that fails only (X). At toy numbers of queries the verifier refuses their proofs, and accepts them once the term that catches each is deleted. The other cheating provers here each change one word, and none adapts its lies over several rounds.

## Appendix H. Compiling the proof system with keyed hashes

Appendix G analyzes our proof system as an interactive oracle proof, in which the prover sends long tables and the verifier sends challenges and reads a few entries. The real prover sends Merkle roots in place of the tables, and takes its challenges from a hash of the transcript. [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) show that this *BCS transform* is sound with a random oracle, and [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) extend that to quantum attackers. Our proofs depart from their setting in thirteen ways (H.7), so we prove what we need directly, for the hashing that our verifier really does.

The result, Theorem C, is that one extractor, reading only the record of oracle queries, finds a witness for every accepted proof. On the shapes of Appendix G, our bound on its failure reaches 1 at between $2^{124.5}$ and $2^{125.9}$ classical queries, or at $2^{64.3}$ quantum ones. The theorem [treats keyed BLAKE3 as a random oracle](hash-modes.md), and it covers one layer of recursion. Appendix B uses it under the name EX. For the BCS transform itself, [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) give straight-line quantum extraction with statements chosen adaptively, as ours are.

The idea is that every request for a challenge can be read backward. It contains the previous state of the transcript, which we look up among the recorded answers, and so on back to the statement. The roots that we meet on the way lead down to their leaves, as in the extractor of [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1), from which Ben-Sasson, Chiesa and Spooner start. Leaves, each height of a tree, roots and each step of the transcript are hashed under different keys, so we always know where to look. The request thus becomes a partial run of the interactive protocol, and by Theorem I of Appendix G a fresh challenge is bad for that run with probability at most $\epsilon$.

Such a reading can change afterward only by luck, when a new answer equals a digest that the record already mentions. If each query mentions at most $w$ digests, then $Q$ queries should succeed with probability at most about $Q\epsilon+wQ^2/2^{256}$. The rest is care with the constants. And since the argument only asks what one new answer can change, it works for quantum queries too.

### H.1 The model of independent class keys

We recall what we need from Appendix G. Words have 64 bits, and $\mathrm{vk}$ is a circuit's key and not ML-DSA's. A *shape*, the set of parameters for one circuit, has several levels. The table $u_l$ of level $l$ has $n_l=t_l2^{d_l}$ entries. It is committed as $t_l$ trees of depth $d_l$, and the verifier $V$ opens one position in each. The root hashes the top two digests of all $t_l$ trees at once. The transcript is a chain of *steps*, each of which hashes the previous state, of four words, followed by up to 124 words of a message.

Theorem I gives every prefix of the protocol that ends in a prover's message a set $\mathrm{Bad}$ of challenges, of density at most $\epsilon_i$ in round $i$. Its extractor $E$ turns any accepted transcript with no bad challenge, together with its tables, into a valid witness $W$. The verifier also needs four values $v_1,\ldots,v_4$ that depend on the circuit's matrices. Here it always uses the true ones.

**Keys and classes.** A *key* is a tuple $\mathrm{kp}=(\mathrm{reg}\text{ or }\mathrm{vk},\mathrm{gen},\mathrm{dom},\mathrm{rank})$. It holds the digest of the registry or of a single circuit, the registry's number, the shape's domain byte and the proof's rank in the recursion. Under each key there are the following *classes* of inputs, from lowest to highest, each hashed under a BLAKE3 key of its own.

| Class | Words in an input |
|-|-|
| Leaf | At most 128 |
| Height $i$, for $1\le i\le 23$ | 8 |
| Root | $8t$, where $t$ is some $t_l$ used under $\mathrm{kp}$ |
| Step $n$, for $1\le n\le 1023$ | 5 to 128 |

**The oracle.** For each key, class and input, the oracle $O$ holds an independent uniform *answer*, made of 30 blocks of BLAKE3's extendable output. The first 256 bits are the *digest*. Asking for any part of an answer is one query, and a quantum algorithm that wants only part puts the other output registers in uniform superposition. All other inputs and later blocks are independent of $O$, so we count them among the random choices of the adversary $\mathcal{A}$. An *item* is a triple $(\mathrm{kp},x,\text{proof})$, where $x$ is the statement and its word $x_5$ is the circuit's id.

**Hypotheses.**

- **K1.** The keys form a finite set, fixed before the game, and all their class keys are distinct. No item's relation verifies proofs under a key of $O$. So $O$ covers either one rank or flat proofs.
- **K2.** The pair $(\mathrm{kp},x)$ fixes the circuit and the shape, and $V$ chooses them accordingly. For circuits in a registry, $V$ is the registry's verifier. Keys made from $\mathrm{vk}$ are only for circuits outside a registry.
- **K3.** Every root is sent as words 4 to 7 of a step's input, and every $d_l\le 24$.
- **K4.** All the words drawn between two messages are disjoint words of one answer, that of the earlier message's last step. They make up one round of Theorem I.
- **K5.** The relations, the devices and the challenger never query $O$. Honest provers and $V$ do, and their queries are recorded and counted.
- **K6.** Every registered shape draws at most 236 words in a round, has at most 1,023 steps, and has $`k_V<2^{13}`$ and $2\sum_ln_l\le 2^{21}$. Here $k_V=\mathrm{steps}+\sum_l(t_ld_l+1)$ is the number of queries that $V$ makes on one item.
- **No advice.** The starting state of $\mathcal{A}$ is independent of $O$, so every query made since the keys were fixed counts. The budgets $Q$, $T$ and $T_c$ below hold in every run.

Thirty blocks supply $4+29\cdot 8=236$ words of challenge, which is enough for the shapes of G.7. The conditions of G.1 admit shapes that draw more, which K6 excludes. Longer answers would cover those, with the same bounds and larger registers for the extractor. The listed shapes also meet the last two clauses of K6: at worst $k_V$ is [3,871](../../code/systems/standard-parts-design/tower/counts.out), with 126 steps, and $2\sum_ln_l$ is 1.8 million.

The other hypotheses put some duties on an implementation.

- *The set of keys must be closed.* The class keys must be distinct over all registries, all keys made from $\mathrm{vk}$ and all ranks in use. G.1 allows any rank below $2^{16}$, and a recursive step's test of its own rank binds only proofs made under keys in this set, so whoever calls the verifier must limit the range. Check admits only the ranks listed for an object's id, and by the third duty the object's children have lower ones.
- *The verifier for unregistered circuits must never run on a registered one.* It would accept any id and rank there, against K1 and K2.
- *A recursive step must verify only lower ranks.* Its constraints say so, and fix its children's key. Given K1, this yields K5, barring a collision under $`\mathrm{KH}_{\mathrm{agg}}`$. The flag that allows equal ranks (Appendix A of the [hash-node design](hash-node-design.md)) must be off.
- *Calls that use data as a key must miss $O$ by their form,* since the data could equal a class key. Our PRF's inputs have 33 bytes and the base design's key function takes 60, neither a whole number of words, and tagged hashes read output blocks numbered from $2^{54}$ up. In section 3 of [the cell design in BLAKE3's standard mode](cell-standard-blake3-mode.md), the signer's calls that derive its mask key and its masks do hash whole words under a secret key. With that layout the bounds gain $2^{-256}$ for each pair of such a key and a class key.

### H.2 Theorem C

Write $p=2^{-256}$. Over all registered shapes, let $\epsilon$ be the largest round error, with grinding included, and let $w$ be the largest $2t_l$, which is the most digests that one input holds. Likewise $k_V$ and $\sum_lt_l$ take their largest values.

A root's input is long, so counting it as one query is generous to the adversary. We therefore also count by *price*. A classical query has price 1, unless it is a root. A root's price is the number of its 64-byte blocks that occur in no earlier root under the same $\mathrm{kp}$, or 1 if there are none.

**Theorem C (straight-line extraction for one layer).** Assume the model and hypotheses of H.1, and the round errors of Theorem I. Let $\mathcal{A}$ output $n$ items, chosen adaptively, and run $V$ on them. There is an extractor $X$ that reads one record $D$ of the oracle, once, at the end. Let $\kappa$ be the probability that some accepted item gets no valid witness from $X$.

(a) *Classical, by price.* Let $Q$ be the total price of all queries, of which $V$ accounts for at most $n(k_V+\sum_lt_l)$. Then

```math
\kappa\le Q\epsilon+\tfrac{5}{6}Q^2p.
```

(b) *Classical, by calls.* With $Q$ queries in all,

```math
\kappa\le Q\epsilon+\left(\tfrac{w}{4}+\tfrac{1}{3}\right)Q^2p.
```

(c) *Quantum.* Let $T$ be the number of all queries, plus $nk_V$. Then

```math
\kappa\le cT^2\epsilon+\tfrac{c}{2}\,wT^3p+2nk_Vp.
```

For sequential queries, the lemmas of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) give $c=10$. [Our own oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) give $c=6$, for parallel queries too.

(d) *Two budgets.* Let there be $T$ quantum queries, and classical queries of total price $T_c$, with those of $V$ among them as in (a). Suppose that the order of the queries and the widths of any parallel batches are chosen classically, and that each classical query logs its input and its whole answer. The price of a root counts the blocks that are new among the *logged* roots. Put

```math
q'=(2T_c+wT)p,\qquad e=\sqrt{T_c\epsilon},\qquad u=T\left(\sqrt{6\epsilon}+\sqrt{6q'}\right),\qquad\omega=T_cq'+2\sqrt{q'T_cT}.
```

Then

```math
\kappa\le\left(u+2\sqrt{eu}+4.24\,e+\sqrt{\omega}\right)^2.
```

Part (b) is our main classical bound. Part (d) keeps a log beside the compressed oracle, as the hybrid oracle of [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) does. It is there because honest provers hash so much: over the life of a chain, counting their queries as quantum ones makes (c) weak before the attacker has done anything (H.8).

No bound multiplies $\epsilon$ by the number of items, rounds, circuits or keys. The proof bounds a single event of the record, outside which every accepted item extracts. So $n$ enters only through the verifier's queries and the extractor's time.

**Why only one layer.** Take an item of rank 1 whose relation verifies a child of rank 0, and suppose that both keys belong to $O$. If the relation queries $O$, then K5 fails. If it computes the real BLAKE3, then we do extract its witness, but to no purpose. An honest child proof, made with $O$, is not a valid witness, and the child inside the extracted witness has left no trace in $D$.

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion adds essentially no error if the relation may query the oracle and extraction is straight-line. For hash-based proofs they propose another idealization, in which a proof carries its relation's oracle queries and is not succinct, and they conjecture that the real system is as secure. Their theorem composes complete verifiers, while our tower defers claims to a fold (B.3), which [lies outside their setting](../recursion/proof-cycle-twins.md).

We therefore use Theorem C on one rank at a time, with the lower ranks on real BLAKE3. Passing from each rank to the next takes the *recursion heuristic* (B.3): we assume that an attack on the real hash gives one against the oracle, one layer at a time. Each rank then adds one term $\kappa$, at a budget that grows on the way down. The extractor asks the oracle nothing, but the reduction that runs it is the attacker at the next rank, and the heuristic lets that attacker's counterpart spend all of its time on queries. So let $t_X$ be the time to verify one item and extract from it, in units of one hash call, and count one query per unit. Then each rank adds $nt_X$ to $Q$ in (a) and (b), and to $T$ in (c), as in Theorem T2 of base B.5. With two budgets, extraction is classical work, and $nt_X$ is added to $T_c$ alone, as in Theorem 5 of [the tower theorem for quantum attackers](../quantum-proofs/tower-quantum-theorem.md) and Theorem TQ of base B.11. In the quantum cases the reduction also needs the record, which H.9 discusses.

### H.3 Reading a record

A *record* is a table of inputs with their answers. A *window* is a 256-bit piece of an input in which we expect a digest, and it *names* the classes, under the same $\mathrm{kp}$, where that digest should be found.

- Both halves of an input of height $i$ name height $i-1$, or the leaves if $i=1$.
- The $2t$ pieces of a root's input name height $d_l-1$, for every level $l$ used under $\mathrm{kp}$.
- In an input of step $n$, words 0 to 3 name step $n-1$ if $n>1$. Words 4 to 7 name the roots, whatever the circuit.

Let $\mathrm{Col}$ be the event that two entries with the same key and class have the same digest. Outside $\mathrm{Col}$, a window leads to at most one entry of a class that it names, and we can read a step's input $z$ as follows.

1. *Walk back.* Follow words 0 to 3 through $D$ to an input of step 1. This must be the key's digest ($\mathrm{reg}$ or $\mathrm{vk}$) followed by $(1,x)$, where the rank in $x$ and the domain of its id are those of $\mathrm{kp}$.
2. *Parse.* By K2 we now know the shape, and so the length and role of every step. The reading is undefined if the chain breaks, if a length is wrong, or if $z$ does not end a message. Otherwise the chain's inputs give $x$ and the messages sent in the clear, nonces included, and its answers give the earlier challenges.
3. *Recover the tables.* For the root of level $l$ and a position $i$, look up the root's entry of length $8t_l$, and take its piece number $\lfloor i/2^{d_l-1}\rfloor$. Descend by the remaining bits of $i$ through heights $d_l-1,\ldots,1$ to a leaf. If we reach a leaf of level $l$'s length whose last word is $2^{40}l+i$, its data are $u_l[i]$. Otherwise $u_l[i]=0$. In a hiding shape the leaves of level 0 are first unmasked, using the vector $a$ that is sent with their root.

The result $`\mathrm{rd}_D(z)`$ is a prefix of the interactive protocol. Put $g_z=1$ if it is defined and the challenge in $D(z)$ lies in $`\mathrm{Bad}(\mathrm{rd}_D(z))`$, and $g_z=0$ otherwise. The bad event $B$ is that $\mathrm{Col}$ holds or some $g_z=1$.

To see how a reading could change, suppose that the adversary hashes a pair $(h_0,h_1)$ at height 1 when no leaf has the digest $h_1$. We read a zero at that position. If a later leaf hashed to $h_1$, the table could change after its challenges were drawn. But each new leaf does so with probability only $p$, and the first lemma says that only such coincidences can change a reading.

**Lemma 1 (flips).** Let $\xi$ be an input outside a record $D'$. Let $L_1$ be the set of answers whose digest equals either the digest of an entry of $D'$ in $\xi$'s class, or a window of $D'$ that names that class. Let $L_0$ be the set of answers whose challenge lies in $`\mathrm{Bad}(\mathrm{rd}_{D'}(\xi))`$, which is empty if the reading is undefined or $\mathrm{Col}$ holds. For $y\notin L_1$, adding $(\xi,y)$ to $D'$ changes neither $\mathrm{Col}$ nor any old $g_z$, and $`g_\xi=1`$ exactly when $y\in L_0$. The density of $L_0$ is at most $\epsilon$, and that of $L_1$ is at most $w\lvert D'\rvert p$.

*Proof.* Every look-up in a reading searches a class for the value of a window that names it. So it can find $\xi$ only if $y\in L_1$. The reading of $\xi$ itself looks only at lower classes, so it does not depend on $y$. By K4 the round's challenge is a uniform part of $y$, which bounds $L_0$. For $L_1$, an old entry contributes one digest if it is in $\xi$'s class, one if it is a step that names that class, two if it is a tree node that does, and at most $w$ if it is a root that does. It is never two of these, since no class names itself. ∎

So a new entry can make $B$ true only if its answer lies in $L_0\cup L_1$, and false only if it lies in $L_1$. It does no harm that the digest and the challenge share bits, because we only take a union bound.

**Lemma 2 (read-out).** Suppose that $D$ is outside $B$ and holds the queries of $V$ on an accepted item. Let $z$ be the input of $V$'s last step. Then $`E(\mathrm{rd}_D(z),D(z))`$, which we take as the output of $X$, is a valid witness.

*Proof.* Outside $\mathrm{Col}$, walking back from any of $V$'s steps retraces $V$'s own chain. So the prefixes that we read extend one another, and share one table for each root. The input of $V$'s root query is the $t_l$ top pairs, and its digest is the level's root. The path that $V$ opens in tree $j$, at position $x_j$, enters piece $2j$ or $2j+1$ according to its top bit. Digests are unique, so our descent along $x_j$ is that path, and the opened leaf is $u_l[x_j]$.

Hence the interactive verifier accepts with these tables. Its tests of the grinding bits, the length and the final equation are those of $V$, and $v_1,\ldots,v_4$ are determined by the transcript. No $g_z$ is 1, so no challenge is bad, and Theorem I applies. ∎

For each item, $X$ makes at most $2\sum_ln_l\le 2^{21}$ look-ups in the trees, and then runs $E$.

### H.4 Proof of Theorem C

*Proof of (a) and (b).* Sample the oracle lazily, and let $D$ be the log. The event $B$ is false at the start. So by Lemma 1, $\Pr[B]\le Q\epsilon+pS$, where $S$ is the largest total, over all runs, of the numbers of digests in the sets $L_1$ of successive queries. By Lemma 2, it remains to bound $S$.

Let $a_c$ be the price spent on class $c$, and count leaves as height 0. A block of a root is one pair of windows, and every new block is paid for, so roots have at most $`2a_{\mathrm{root}}`$ distinct windows. Make a graph on the classes, with an edge wherever one names another. Give weight 2 to the edges between adjacent heights and between the root and a height, and weight 1 to those between adjacent steps and between a step and the root. Then

```math
S\le F(a)=\sum_c\frac{a_c^2}{2}+\sum_{\text{edges }uv}\mathrm{wt}(uv)\,a_ua_v.
```

If two classes $u$ and $v$ are not joined, then $F$ is convex along any line on which only $a_u$ and $a_v$ vary, with a constant sum. So one of the two can give up its whole budget to the other without lowering $F$, and some maximum is supported on a clique. Classes under different keys are never joined. So a clique holds at most the root and two adjacent heights, where $F\le\frac{5}{6}Q^2$, or the root and two adjacent steps, where $F\le Q^2/2$. This proves (a).

When we count by calls, an edge from the root to a height has weight $w$. With a share $r$ of the queries on the root and $m=1-r$ on two adjacent heights,

```math
\frac{F}{Q^2}\le\frac{r^2}{2}+wrm+\frac{3m^2}{4}\le\frac{1}{2}+\frac{(w-1)^2}{4w-5}\le\frac{w}{4}+\frac{1}{3}
```

for $w\ge 2$. This proves (b). ∎

Quantum queries cannot be logged, but [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* gives a substitute. It simulates the oracle perfectly while keeping a superposition of records, each with at most one entry per query. Roughly, if one new entry changes an event with probability at most $\delta$, then one query moves an amplitude of at most $\sqrt{c\delta}$ into it. A quantum query can also erase an entry, which is why Lemma 1 bounds changes in both directions.

*Proof of (c).* Use one compressed oracle that takes a key, a class and an input, and returns a whole answer. A classical challenger that meets K5 can be run, exactly, as part of $\mathcal{A}$. Run $\mathcal{A}$ and then $V$, and measure the record $D$. For $c=10$, repeat the queries of $V$ once before measuring, which is the extra $nk_V$ in $T$.

We use the framework of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) (Lemma 5.6 there), in the form given by Don, Fehr, Majenz and Schaffner, whose numbering we follow. By their equation (3), $\sqrt{\Pr[B]}$ is at most a sum over $s\le T$ of *transition capacities*, which bound the amplitude that one query moves between two sets of records. Here it moves from "outside $B$, with fewer than $s$ entries" to "in $B$, or with more than $s$ entries".

Fix the queried input and the other entries $D'$. We may take $`\lvert D'\rvert<s`$, since otherwise no record is on the starting side. Let $L$ be the set of answers at that input whose addition to $D'$ changes whether the record is in $B$. Their Theorem 2.4 bounds the capacity by $\sqrt{10\delta}$, where $\delta$ is the largest density of $L$. By Lemma 1, $L\subseteq L_1$ if $D'$ is in $B$, and $L\subseteq L_0\cup L_1$ if it is not. So term $s$ is at most $\sqrt{c(\epsilon+w(s-1)p)}$, and Cauchy–Schwarz gives $\Pr[B]\le cT^2\epsilon+\frac{c}{2}wT^3p$.

By their Lemma 2.6, applied to $V$'s inputs queried again for whole answers, $D$ holds all of $V$'s queries except with probability $2nk_Vp$. Lemma 2 finishes the proof for $c=10$.

For $c=6$ we use our oracle lemmas, whose labels are unrelated to hypothesis K4. Lemmas K4a and K4c replace Theorem 2.4, Lemma K4e replaces Lemma 2.6, and item S5 there extends the bound to parallel queries. ∎

*Proof of (d).* Lemma 3 of [the tower theorem for quantum attackers](../quantum-proofs/tower-quantum-theorem.md) bounds such an event under two budgets. Of its setting, it uses only the three conclusions of our Lemma 1, and a bound $q'$ on the density of $L_1$. Logged entries put at most two digests in $L_1$ for each unit of price. There are at most $T$ other entries, with at most $w$ digests each. Split each batch into single queries, as the proof there allows. By Lemma K4c, each moves an amplitude of at most $\sqrt{6(\epsilon+q')}$, so together they move at most our $u$. The rest of the proof of part (b) of that lemma goes through with $q'$ for its $q$. ∎

Parts (c) and (d) hold at any depth of queries. Section B.11 of the [base design](sealed-cell-design.md) proves a form for attackers of bounded depth, weighted by the number $N$ of section 5, item 1, of [the cell design in BLAKE3's standard mode](cell-standard-blake3-mode.md). That form needs each key to fix its shape.

### H.5 Price and compressions

Part (a) is 2.2 to 3.5 bits better than part (b), before the rounding of H.8, because it charges for long inputs. It is tempting to read its $Q$ as the number of BLAKE3 compressions that an attacker computes, as the counts "by blocks" do in B.3 and in the base design. The budget does convert.

**Lemma P (price).** Count as queries only the inputs that are hashed in full. Barring collisions among inner chaining values, computing their keyed hashes takes at least as many compressions as their total price.

*Proof sketch.* Assign to each input the compressions that no earlier input used. These include its final compression and one for each new block. So a step or a leaf costs at least 1, and a root at least its number of new blocks. ∎

We could not charge more for a step, since trying another nonce takes only one compression.

But the proof of (a) does not convert. If compressions are the queries, then a class can name itself. The middle blocks of a BLAKE3 chunk share their flags and counter, and so do the inner parent nodes of a root's hash when $t>64$. An adversary can then hash in an order that our model lacks: fix a chunk's value, hash its parents, send the root, and look for the chunk afterward. The count in Lemma 1 and the cliques of H.4 do not cover this.

So reading (a) in compressions is a heuristic, and we take it to say "about 127 bits". The [cell design](cell-standard-blake3-mode.md) has the same choice between pricing by blocks and losing 2.3 bits on its wallet proofs (section 5, item 1).

### H.6 Our notion implies a published one

Theorem I uses a notion of round-by-round knowledge soundness in which the extractor reads the whole transcript. Theorem C needs no other, but a reader who wants to use our protocol with a published compiler does. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) work with a *relaxed* notion, where a *knowledge state* says whether a candidate witness is good for a partial transcript, and an extractor carries witnesses back one round at a time.

**Lemma R (relaxed round-by-round knowledge soundness).** For an extractor $E$ that runs in polynomial time, as that of Theorem I does, errors $\epsilon_i$ in the sense of Appendix G are relaxed round-by-round knowledge errors in the sense of their Definitions 3.5 and 3.6, with no implicit instance and a trivial output relation.

*Proof.* On a full transcript, let the state be 1 if $V$ accepts. On a shorter transcript, with a candidate $W$, let it be 1 if $W$ is valid or the transcript holds a bad challenge. The extractor runs $E$ at the last round, and passes $W$ back unchanged at the others.

On the empty transcript the state says that $W$ is valid, and a prover's move never changes it. A middle round takes it from 0 to 1 only if the new challenge is bad. The protocol ends in a challenge. If the last round takes the state from 0 to 1, then the transcript is accepted, no earlier challenge is bad, and $E$'s output is invalid. So the last challenge is bad. ∎

In the *state-restoration* game, a prover may go back to any prefix and ask for the challenge that follows another message.

**Corollary (state restoration).** Fix a shape with $k$ rounds and largest round error $\epsilon$. If the shape has a seeded pin, let it draw $\varrho\ge 2$ seeds, of 128 bits each, so that every challenge has at least 192 bits. Over all statements of that shape, the state-restoration knowledge error for $t$ moves is at most $(t+k)\epsilon$ against classical provers, and at most

```math
80(t+k+1)(t+k)\,\epsilon+(t+k+1)\,k\,2^{-192}
```

against quantum ones.

*Proof.* The quantum bound is their Theorem 6.10, with its parameter $w$ set to $t$. Classically, the first time that a prefix is asked, its challenge is independent of the prover's view and of all other challenges. So it is bad with probability at most $\epsilon$, in whatever order the prefixes are asked. ∎

The quantum bound reaches 1 at $t=2^{62.8}$, against $2^{64.3}$ for Theorem C at $c=10$.

### H.7 The thirteen departures from BCS

Four of the departures, items 2, 3, 11 and 13 below, bear on whether BLAKE3 can stand in for the oracle, and so remain part of the random-oracle heuristic. The others are settled inside the model.

| | Departure | How we treat it |
|-|-|-|
| 1 | Our round-by-round extractor reads the whole transcript | Theorem C uses this notion directly. Lemma R relates it to a published one |
| 2 | Each class has a public key, and the keys are related by XOR | By K1. If keyed BLAKE3 is one oracle on key and input, distinct keys suffice. A $\mathrm{reg}$ or $\mathrm{vk}$ that the attacker chooses is outside the model |
| 3 | Inputs span many blocks, and can share prefixes | Each is one query, and the model has no inner chaining values. Roots cost the factor $w$ in (b) and (c), or their price in (a) (H.5) |
| 4 | A challenge is the transcript's state, extended by further output blocks | One answer holds them all, and Lemma 1 takes a union bound |
| 5 | Clear messages are hashed directly, with no tree | They lie in the steps' inputs, where we read them, and K2 fixes their lengths. A step in the middle of a message has no bad set |
| 6 | Many trees share a root, and nodes carry no position | We descend from the top, which gives the weights 2 and $w$. The position in a leaf is needed only for the form with bounded depth |
| 7 | Salts mask the columns through a matrix that the prover chooses, and later levels have none | The vector $a$, which fixes that matrix, precedes the first challenge. Leaves have no windows, and extraction works with or without salts |
| 8 | Positions are opened in mid-protocol | The bad sets depend on the tables, and Lemma 2 ties the openings to them |
| 9 | The prover grinds | The nonce is a message, $g$ bits of grinding put a factor $2^{-g}$ in $\epsilon$, and every try is a query |
| 10 | Statements are adaptive, and circuits share keys | We walk back first and then parse by the id, using K2 and K3. Without K2, $\epsilon$ is multiplied by the number of circuits that share $(\mathrm{kp},x)$ |
| 11 | The relation computes BLAKE3 | The theorem holds for any relation that does not query $O$ (K5). Idealizing some of BLAKE3's keys and not others is a heuristic, and so is recursion (H.2) |
| 12 | The values $v_1,\ldots,v_4$ are not hashed | No challenge depends on them, and the theorem is for items accepted with the true values. Inside a circuit, catching false ones is the job of the fold that accumulates them |
| 13 | The product lane has an uncommitted layer | Theorem I covers it, so it has no effect in the model. It makes the heuristic a stronger one (E.5, E.10) |

### H.8 What the bounds give

We take $\epsilon=2^{-132}$. The shapes of G.7 have at least 132.03 bits per round, with every term of Theorem I counted. The pinned shapes of E.8 and F.7 that it does not list have at least 132.0 by the level function of G.4, which drops a few small terms, so there our value relies on each shape's margin above 132. For shapes with a seeded pin it also relies on Theorem 1 of [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md).

The table gives $\log_2$ of the budget at which the bound on $\kappa$ reaches each value, for one layer, rounded down. A [script](../../code/systems/standard-parts-design/compilation.py) computes the figures of this section and the next.

| Bound | Reaches 1 | Reaches 1/2 | Reaches $2^{-20}$ |
|-|-|-|-|
| (b), for P, with largest $t_l=35$ | 125.9 | 125.4 | 111.9 |
| (b), for A, with 46 | 125.7 | 125.2 | 111.9 |
| (b), for the tower's wide shape W, with 222 | 124.5 | 124.0 | 111.9 |
| (a), for any shape | 128.0 | 127.5 | 111.9 |
| (c), $c=10$, for any $w\le 2048$ | 64.3 | 63.8 | 54.3 |
| (c), $c=6$, likewise | 64.7 | 64.2 | 54.7 |
| (d), $T_c=2^{68}$ | 64.7 | 64.2 | 54.6 |
| (d), $T_c=2^{75}$ | 64.7 | 64.2 | 54.3 |

Where the classical bounds reach 1, they are set by the length of the digests. Their tenths belong to the model, which ignores terms of the same order for BLAKE3's inner states, so (a) does not show that the real hash reaches 128 bits. (The [analysis of hash form K](../quantum-proofs/three-hash-ladder.md) keeps such terms, and gets 127.3 for supply integrity.) The quantum bounds are set by the round error instead: 64.7 is $66-\frac{1}{2}\log_26$, while the term in $T^3$ alone would allow 81.8 even for shape W.

Now consider a chain that has seen $2^{40}$ honest proofs, each made with about $2^{22}$ queries. Part (c) counts all $2^{62}$ as quantum. Against an attacker who does nothing, its bound is then already $2^{-4.7}$ at $c=10$, and $2^{-5.4}$ at $c=6$. (For A at $r=4$, which takes $2^{22.5}$ queries with its grinding, the first becomes $2^{-3.6}$.)

Part (d) counts the same work as classical. With $T_c=2^{68}$, which leaves room to spare, its bound starts at $2^{-57}$ for one quantum query, and with $T_c=2^{75}$ at $2^{-50}$. So our quantum figures at the scale of a chain come from (d), and rest on two lemmas of ours: K4c, and the lemma on two budgets.

Under the recursion heuristic, each layer adds one copy of $\kappa$. The tower has 19 layers, or 13 if planned without its releasable aggregate (F.7), and spend authority in the base design passes through 40. We take every copy at the budget of the last rank, the attacker's plus $Lnt_X$ for $L$ layers (H.2), with base B.11's estimate $t_X=2^{34}$. The classical columns have $n=2^{40}$ items. The quantum columns have $n=128$, as base B.11 allows per rank for spend authority. At $n=2^{40}$ extraction alone takes (c) past 1, and B.3 gives the figures with two budgets. The quantum columns, like the quantum figures of forms 1 and T there, are for class X, whose machines record a query at the price of a call. They do not carry over to a reduction that builds the record itself (H.9). The sum reaches 1 at these budgets of the attacker.

| Layers | (a) | (b), $w=444$ | (c), $c=6$ | (c), $c=10$ |
|-|-|-|-|-|
| 13 | 126.1 | 122.7 | 62.8 | 62.4 |
| 19 | 125.7 | 122.4 | 62.5 | 62.2 |
| 40 | 125.1 | 121.9 | 62.0 | 61.6 |

### H.9 Using the extractor in a reduction

The extractor reads everyone's queries, those of honest provers included. So a reduction must be able to run the honest provers itself. A replayed proof is extracted from its own prover's queries, so a witness is no evidence that the adversary knew one. Theorem C does not give simulation extractability, a variant of which [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove for the BCS transform itself. Nor does our theorem cover the transcripts of the tower's fold or of the preimage-proof signature.

All our figures count queries, and none counts gates. The time of $E$ is polynomial (G.4), and base B.11 estimates it at $2^{34}$, with [interpolation by additive transforms](cell-transfer-bounds.md). At the quadratic count of G.4, about $2^{44}$ for shape W, the last table of H.8 would stand. But form T's quantum figures for supply integrity in B.3 [would fall](../../code/systems/standard-parts-design/integrity_bits.py) from 62.5 to 59.4 and from 40.1 to 20.1.

In the quantum case the reduction must also simulate the compressed oracle, which takes $O(T^2)$ steps by Theorem 4.3 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280)'s paper on online extraction. Alternatively it can be given one more private random function, in the class X of machines of section 2 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). The gate counts of Lemma 6 and Theorem 5 there are, at 256-bit digests, for inputs of 826 bits. They do not apply here, where steps have up to 8,192 bits, and the largest root in G.7 has 113,664.

Through several layers this choice decides the result, because the attacker at the next layer inherits the cost of the record. In class X each layer adds only $nt_X$, as H.2 and H.8 assume. In that Theorem 5, an associative quantum memory (class AM) adds only 5,186 gates to a call on 826 bits, but the condition of that case fails for steps of 8,192 bits, if a hash call takes $2^{15}$ gates. Its other two simulations cost far more, even at that price and at the shorter inputs. For $n=128$ the budget is at least $2^{41}$ at the second layer.

- *With plain gates,* each layer roughly squares the budget. It is about $2^{80}$ at the third, where (c) is past 1.
- *With quantum RAM,* each layer multiplies it. The simulator of Lemma 6 takes $2^{21}$ gates per query or more, a factor of at least $2^6$, and (c) is past 1 from the sixth layer.

Both simulations charge classical queries to the quantum budget, so at $T_c=2^{68}$ part (d) is lost after one layer. [A far larger table in quantum RAM](../recursion/short-proof-tower-recording.md) records a BLAKE3 query of about 800 bits at the cost of three to seven textbook circuits for the hash. That is still too much: over 19 layers a factor of 2 per layer would leave (c) about 46 bits, and a factor of 3 nothing.

## Appendix I. Costs

This appendix has the measurements behind the tables of the main text. The standards cost most in the proving after approval, which takes 2.7 times as long as the base design's for one signer, because A checks three large signatures. An aggregator only verifies the two proofs, in 3,332 hash calls against 2,716 (E.8), and under the tower it pays 1.4 times as much.

### How we measured

We compare this design with the [base design](sealed-cell-design.md), on [one code base](../../code/shared/sealed-cells/) and for a payment of one cell. This design runs with $r=3$, padded KS and no seeded pin. The base design keeps its seeded pins, which save 12.8% of P and 15.5% of the tower's seal. Base G.1 sets it beside the cell and hash-node designs.

Times are medians on one core of a Xeon Platinum 8375C. Most come from benchmarks of the parts: the scan in Appendix D, the signature checks in E.8, the one-layer seal in F.4 and the tower in F.8. The ledger prototype has a benchmark of its own, for [this design](../../code/systems/standard-parts-design/ledger/bench.out) and for [the base design](../../code/systems/sealed-cell-design/ledger/bench.out). Its times are within a tenth of the others: in form T the authority proof takes 0.47 s against 0.17, a relay's check 3.8 ms against 2.3, and aggregation 35 ms against 24. [A script](../../code/systems/standard-parts-design/costs.py) gives the figures that are computed from sizes and times.

### Wallet and device

| One payment | Standard-parts | Sealed-cell |
|-|-|-|
| Proving P | 43 ms | 35 ms |
| Proving authority, one signer | 0.47 s | 0.17 s |
| The same, 2-of-3 | 0.47 s | 0.35 s |
| P, in bytes | 49,171 | 42,883 |
| Authority proof, in bytes | 93,883 | 71,443 |
| All proofs, in bytes | 143,054 | 114,326 |
| Body, in bytes | 2,543 | 2,279 |
| The device's reply | 7,219 bytes | 16 kB |

The times are those of E.8 and base G.1. The circuit of A, and so its prover's work, is the same for thresholds 1, 2 and 3. A payment of 32 cells uploads 1.75 MB, its body included.

We expand the prover's randomness with BLAKE2b, where the base design uses BLAKE3 (C.1 has the reason). The expansion alone [takes](../../code/systems/sealed-cell-design/proof-system/times.out) 5 ms longer for P and 11 ms for A, a few percent of a payment, and the times above include it.

Scanning one cell for one account takes 49 or 141 µs, depending on the implementation of ML-KEM (Appendix D). The base design takes 70 µs with its [diversified KEM](../delivery/lwe-diversified-addresses.md), at the Gaussian set L34. All three figures are with AVX-512.

For one account and one payee, the device runs ML-DSA's KeyGen four times, Sign twice and Verify once. It also computes three key digests, each a matrix expansion and 784 BLAKE3 calls, and makes one encapsulation and about 30 calls to KMAC256. We add these up from [runs of our signer](../../code/shared/mldsa-signer/totals.out) on an emulated Cortex-M4, without masking, in three layouts that trade memory for time.

| Millions of cycles | The seven calls of ML-DSA | The rest | In all |
|-|-|-|-|
| Matrix and secrets expanded once, into RAM | 33 | 11 | 44 |
| Matrix expanded at each use | 56 | 19 | 75 |
| The same, recomputing $t$ as well | 72 | 35 | 106 |

The table is at the [mean of 3.9 passes](../../code/shared/mldsa-signer/attempts.out) through Sign's loop. Both runs of Sign make the same passes. So at the 99th percentile, 16 passes, [Sign's times](../../code/shared/mldsa-signer/run.out) raise [the totals](../../code/systems/standard-parts-design/device_cycles.py) to 76, 175 and 204 million. The signer takes 60, 15 and 11 kB of RAM in the three layouts. The table leaves out the waits for the deadlines of A.8, the known-answer tests, the firmware's digest, the check of its signature and the hashing of the transaction.

For comparison, [Kim, van Vredendaal, Banegas and Seo](https://eprint.iacr.org/2026/635) time the two implementations of ML-DSA-87 in the pqm4 library (their Tables 3 and 5). The seven calls then take 36 million cycles with 108 kB of stack, and 89 million with 8 kB.

### Relay, aggregator and validator

The aggregation rows cover a block of 512 payments, merged in the order they arrive, and their figures are per payment. The times are from the benchmarks of [this tower](../../code/systems/standard-parts-design/tower/bench.out) and of [the base design's](../../code/systems/sealed-cell-design/tower/bench.out), those for validation from the ledger, and the base design's relay check from base G.1.

| Form T | Standard-parts | Sealed-cell |
|-|-|-|
| A relay's check of the proofs | 3.8 ms | 2.5 ms |
| Aggregation: checks and first level | 28.4 ms | 19.2 ms |
| Aggregation: after the list closes | 5.6 ms | 4.6 ms |
| Aggregation in all | 34.0 ms | 23.9 ms |
| Seal, in bytes | 71,067 | 60,019 |
| Validating the block | 24 ms | 20 ms |
| Sealing a block of one payment | 0.93 s | 0.72 s |

The one-layer seal grows with its block. These figures are from the ledger, which pads each list to one of the formats of F.4.

| Payments in form 1 | 1 | 16 | 64 | 128 | 512 |
|-|-|-|-|-|-|
| Seal | 137 kB | 159 kB | 180 kB | 185 kB | 208 kB |
| Time to seal | 0.4 s | 0.8 s | 2.3 s | 4.4 s | 17 s |
| Validating the block | 8 ms | 8 ms | 10 ms | 12 ms | 21 ms |

At 512 payments the ledger takes 34 ms per payment, against 35 in form T, and does all of that work after the list closes. The benchmark of F.4 takes as long, and does 6 ms of it as the payments arrive.

In form 0, the 13 payments of a full block carry 1.86 MB of proofs, and the block takes 48 ms to validate.

### What it costs that a one-layer seal cannot be merged

At 100 payments per second a block holds 7,500. They fill three seals of the largest format of F.4, 700 kB in all, and each needs 35 GB of memory to prove. They would also fill five seals of 1,536 payments, at 21 GB each. The capacity rule of A.4 asks for a cap of at least 10 seals.

Now let a rival block arrive that shares payments with ours. Every seal that loses a member must be made again from the start. A seal of the largest format takes 70 s on one core once its list closes, so redoing all three takes about 210 core-seconds, and that has to fit inside one block interval of 75 s. The tower needs about 35, since it redoes only the work that follows the close of the list, which takes [4.7 ms per payment](../../code/systems/standard-parts-design/tower/bench.out) in a block of 1,536.

A block found meanwhile can carry only bare proofs, and so 13 payments. If resealing takes $\tau$ seconds, that happens to a share $1-e^{-\tau/75}$ of blocks, or 12–33% for 10 to 30 s. Those times are assumed: our timings are on one core, and 10 to 30 s would need 21 to 7 cores with no loss from sharing the work. With one core for each seal and all at once, three seals take 70 s and 105 GB, for a share of 61%, and five take 51 s and 106 GB, for 49%.

The trouble then feeds on itself, because the bare block takes its payments out of the seals under way. If they are spread at random over five seals, each seal escapes with probability only $(4/5)^{13}$, or 5.5%.

A relay rule on where to split the list cannot settle this, since it binds no miner. One who ignores it, or simply follows the fees, takes the 13 best bids, and consensus accepts the block. So it is open whether form 1 stays live, and whether [nobody can block a spend](../../goals.md#z14) under it. One idea is to make the splits a public function that every miner can compute.

## Appendix J. The prototype, open problems and alternatives

### The prototype

The theorems are about a specification, and they assume correct circuits. A prototype with a ledger, a wallet and a software model of the device implements that specification on x86 with AVX-512, with the departures that A.11 lists. Its ledger, wallet, device model and mempool are the base design's code, run with a second rule set, and so leave out the parts that base Appendix I lists as not implemented, among them header sync, re-offers, the levels of reading and the device's updates. [Its runs](../../code/systems/standard-parts-design/ledger/) mine honest histories with real proofs, in forms 0, 1 and T, and on a chain that moves from T to 1. A second implementation agrees with it on the keys, notes, identifiers and facts of 40 cases, and a public library on their ML-DSA keys and signatures.

There are 252 to 265 scripted attacks on the ledger in each form. With relations that run directly, each is refused, and succeeds once the checks that stop it are deleted. All but one also run against the real provers, which are forced to prove whatever witness the attack supplies, and are refused there too. Fourteen of the code's 232 named checks have no attack in any form. Twelve of them serve joint transactions, which this design does not have, and the other two test an object's id and rank. In 400 random histories, with reorganizations, retries and lost logs, no invariant of the ledger or the wallet fails. These are a weak test, which notices 10 of 88 deleted checks within 40 histories. The attacks and the histories use a toy KEM.

The parts have [tests of their own](../../code/systems/standard-parts-design/), most of which force a false witness through the prover, see it refused, and see it pass once the check responsible is deleted. They are in B.7 for the circuits, Appendix D for KS, E.12 for the signature check, F.6 for the one-layer seal and F.8 for the tower.

### Open problems

The largest are whether form 1 stays live (Appendix I), and a bound on the KEM's terms against quantum attackers that is useful at the scale of a chain (Appendix D). Two of the hypotheses particular to this design also deserve proofs or better evidence. One is Assumption PRF+ of B.1, on the seed's other uses. The other is Assumption H2 of F.2, that the seal's compiled verifiers are the true ones. That the circuits are correct is also assumed, and B.7 says how much of that Lean checks.

Timing at hosts is outside the rules, since A.8 gives deadlines only to the device. The time to expand an ML-KEM matrix depends on the public key ([Arriaga, Barbosa and Jarecki](https://eprint.iacr.org/2025/1399)). So the time of a scan could identify the wallet, and the time of an encapsulation could identify the payee's public key, and a host should end each at a fixed deadline. It tries all four keys on every cell, so that decoded values do not steer the time, but constant time is left to the implementation (Appendix D).

### Alternatives

The main text weighs the simulation trapdoor, the seeded pin and the adder ring. These are other choices.

| Alternative | What counts against it |
|-|-|
| Detection by a server, credit from a hint, and proofs of delivery by the payee | They need decryption to re-encrypt, as in the base design, and KS does not |
| ML-KEM's ordinary randomized encapsulation | Co-signers could not check the ciphertext, and a replayed random source would repeat bytes on chain |
| Letting a request name an address's scope | It needs state, and addresses still link |
| Plain KS as the default | Its ciphertexts are not uniform bytes |
| A deadline for Sign | Lemma MU of B.1 does not cover it, so we list the time of signing as a leak instead (C.4) |
| A key digest that does not depend on our encoding | A check is about a third larger (E.9) |
| Hash form K with a seal | [Its value proof](../quantum-proofs/three-hash-ladder.md) takes a third longer, and most of its gain is for bare proofs, since a seal's circuit evaluates BLAKE3 again |
| Form M, and covers of seals | Once the covered evidence is dropped, supply integrity rests on the recursion heuristic |
| Filling seals in order of arrival | The chain would show when payments arrived |
| Splitting the list by a prefix of the txid, or into equal parts | An attacker can grind txids to steer the split |
| A relay rule under which a split stands once it is made | It starves some transactions, and binds no miner |

## Appendix K. The hash-based flat variant

This design changes two things at once in the base design's authority proof: it gives up recursion, and it checks a standard signature. To separate their costs, we undo the second change. The variant here keeps a flat proof with $r$ signature checks, but the signature is the base design's [preimage-proof signature](../signing/one-call-device-signatures.md), AP, which is itself a zero-knowledge proof of knowledge of a hash preimage. The page on [flat authority proofs](../signing/flat-authority-proof.md) has the circuit and its theorems, and here we place it in this design's ledger. The variant is an experiment: its rules are an outline, and its security argument is a sketch.

Flatness turns out to be cheap. Each check adds 339 hash calls and needs no region, and three take about a quarter of the time of three checks of ML-DSA-87. What we lose is [a device that never proves](../../goals.md#r5), and the short argument for spend authority, since the signature is again a proof inside a proof.

### K.1 Measurements

The payment has one cell, and aggregation is per payment, for 512 payments in form T. The variant's figures are from [the flat proof's prototype](../../code/signing/flat-authority-proof/prototype/), and the last two columns from Appendix I. The page on flat authority proofs has three sets of shapes, f, m and s, from fastest to shortest. The columns for $r=3$, 4 and 8 use m. The one for $r=16$ uses f, since m there has longer codes than the last clause of K6 allows (H.1).

| | AP, $r=3$ | $r=4$ | $r=8$ | $r=16$ | ML-DSA-87, $r=3$ | Sealed-cell, one signer |
|-|-|-|-|-|-|-|
| Hash calls in the authority proof | 1,136 | 1,475 | 2,831 | 5,543 | 2,496 and the region | 2,214 |
| Proving it, in seconds | 0.11 | 0.12 | 0.26 | 0.37 | 0.47 | 0.17 |
| Its size, in bytes | 72,267 | 77,739 | 85,931 | 103,891 | 93,883 | 71,443 |
| All proofs, in kB | 121 | 127 | 135 | 153 | 143 | 114 |
| A relay's check, in ms | 1.2 | 1.1 | 1.2 | 1.3 | 3.8 | 2.5 |
| Aggregation, in ms | 23 | 23 | 23 | 25 | 34 | 24 |
| Seal, in kB | 71 | 71 | 71 | 71 | 71 | 60 |

[On f](../../code/signing/flat-authority-proof/prototype/bench.out) the first three proofs take 0.08, 0.09 and 0.21 s, for 79, 84 and 93 kB. On m the one for $r=16$ takes 0.50 s for 96 kB, timed with the trapdoor's one extra call, which is about as long as three checks of ML-DSA-87.

The base design's proving time grows with the quorum: 0.35 s for two signers, 0.7 s for seven and 2.1 s for fifteen. So a flat proof with four checks is faster at every threshold that it allows. With eight it is slower for one signer, and faster for two or more. With sixteen it allows every threshold that the base design does, at twice that design's time for one signer. A relay's check takes half as long, and aggregation about as long.

Taken with P, the variant's proofs are 6–34% larger than the base design's, but only the base design's proofs have a seeded pin. The page on flat authority proofs compares the two with pins on both sides. The tower is that of F.7, except that at $r=16$ its shape W has to grow from 110,592 blocks to 116,736. [The ledger](../../code/systems/standard-parts-design/ledger/flows.out) mines the variant's payments in form T at $r=4$, 8 and 16, on these shapes, which its start-up tests against hypothesis K6 of H.1.

### K.2 Changes to the rules

The variant amends Appendix A as follows. A *set* is one fixed parameter set of AP.

1. *The signature* is the base design's AP, under a value of $\mathrm{alg}$ other than ML-DSA's and a text of $\mathrm{ver}$ of its own, so that no key or address is shared with ML-DSA or with another $\mathrm{rv}$. The spend key is $\mathrm{ask}=\mathrm{Ks}(\mathrm{seed};\mathrm{ask},\mathrm{path},\mathrm{tv})$. The signing randomness is one call of $\mathrm{Ks}$ under $\mathrm{ck}$, with the tag coin and a length fixed by the set. Its inputs are $\mathrm{kd}$, the set's id, the digest of the firmware with its table and the device's model, $\mathrm{msg}$, the digest of the request, and 256 bits drawn after approval. The same masks under two challenges reveal the key, so the firmware's digest covers all the bytes that are loaded (base A.10).
2. *The device* follows the base design's rules for implementing AP, for its table of sets and for striking a set (base A.1 and A.8). The last replaces the strike of our A.8, which later firmware may undo. It compares its two runs whole, and not by the tags of rule SR8. Under rule A6 it runs the signature check on the result, and makes transparent signatures twice. It signs only the full mask, for at most four refs, and wallets build no joint payments.
3. *The authority proof* has the relation of the page on flat authority proofs, in place of that of A.3, and checks AP under the key digest $\mathrm{kd}$. Each check has its own mask and class there, so the circuit is more permissive than that of A.3. It accepts several masks, so consensus admits joint transactions, and it accepts a stranger's signature on the empty mask. It has no simulation trapdoor, which saves one hash call, and no second proof for another party. Regions, the key mlk, the set $\mathrm{Out}$ and the value $y_2$ are not used.
4. *Consensus.* The text of $\mathrm{ver}$ fixes a number $\mathrm{rv}\le\min(r,15)$. The pair $(r,\mathrm{wa})$ is $(4,4)$, $(8,4)$ or $(16,5)$, so $r=3$ in K.1 is only for comparison. The validity form is T or 0. Bind, the fold's test $s_6\ne 0$ and the start-up tests stay, and the test that keys are distinct covers AP's keys too. The new $\mathrm{alg}$ and its derivations replace those of ML-DSA in what A.4 fixes for the life of the chain.
5. *Hosts* treat a signature as Appendix A treats $\mathrm{vk}$ with its signature, in storage, in known-answer tests and on links, where $\mathrm{kd}$ travels inside the encryption. The prover runs the signature check on the digest in $\mathrm{aak}$, and pads these tests to $r$, so that its time does not show the threshold. A delegate receives 16 kB for each of the $r$ checks.

### K.3 What the variant rests on

The theorems of Appendices B and C are for ML-DSA-87, $r\le 4$ and the circuit of A.3, so they do not cover the variant. Here is how we expect them to carry over.

*Given witnesses,* Lemma I′ of the page on flat authority proofs replaces ours, and its corollary carries the base design's theorems over to that relation. Assumption KF becomes the correctness of the circuit's check for AP. The masks give a thief nothing. The two policies of a cell are met on the one mask that holds it, and masks are disjoint. An honest policy has fewer than $t$ leaked keys, so if it is met, a conforming device signed, unless a signature was forged. That device signs only the full mask, and so every other mask is empty. Completing a payment, and Lemma Fit of C.2, need the analog of KC, that every valid signature passes the circuit's check, which we assume.

*Supply integrity* does not read the authority proof's relation. It needs the round errors and the check of the hash keys at the variant's shapes, and in form T the list that Bind hashes, which Lemma F1 of B.3 counts only for A at $r=3$.

*Spend authority* is where the variant loses. Theorem 1 of that page bounds each layer in a model of its own: theft reduces to forging AP, and forging AP is bounded with its hash as an oracle. The circuit computes that hash, so the two bounds share no model, and only a further use of the random-oracle heuristic chains them. That makes two uses in form 0, and 20 in form T against 41 in the base design.

The bound on forging, Theorem A-STD of base B.12, also needs keyed BLAKE3 to be one-way in its key, and devices without faults. It treats the functions that derive keys and signing randomness as oracles, and is stated for the base design's. That it holds with $\mathrm{Ks}$, the list $\mathrm{XK}$ and rule 1 in their place is part of the sketch. It makes KMAC256 an oracle, beside the real Keccak inside FIPS 203 and 205. Taking $\mathrm{Ks}$ as a PRF instead, as Lemma MU does, would multiply the bound by the number of keys.

*Privacy.* The variant's shapes meet the conditions of G.1 for hiding, and its circuit calls no key of the proof system (Lemma K′ of the page on flat authority proofs). So under conditions E1 and E2 of C.8, Theorem Z of C.2 simulates the proof without the signature's own simulator, and we expect Theorem P to carry over, once its clauses on the signer and on repeated bytes are reworded for AP. Claim (b) of C.1 rests on spend authority, and so inherits its two models.

*Signatures are secrets.* Whoever sees one is held back only by AP's zero knowledge. That includes hosts, delegates and co-signers, and the backup of a post-dated session, in which $t$ raw signatures wait on disk until the pinned block $p_0$ exists. On a link they are as secret as the link's KEM makes them.

*Upgrades.* Theorem U of B.4 has no counterpart. If a set turned out to leak, old signatures or one approval on old firmware would give up the key. Striking the set halts spending until the next branch, and how to retire a set safely is open.
