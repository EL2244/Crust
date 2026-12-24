# Committing to every BLAKE3 wire before the first challenge

A recursive proof verifies other proofs, so its circuit computes the very hash that makes Fiat–Shamir challenges. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) craft a circuit that computes this hash and use it to prove a false statement, in a protocol that leaves the circuit's inner wires uncommitted. So what do our proofs commit to, and when?

We answer for the 81 kB variant of our [recursive design](../systems/recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge. The variant is named for the size of such a proof. For each of its 16 circuits, the statement and a commitment to the witness are hashed before any challenge is read, and every wire of every BLAKE3 call is an XOR of committed bits. Lean proves this for its model of the verifier, for any circuit files that pass a mechanical check, run as compiled code, on logs in which no digest appears before it is computed. The theorem covers accepted proofs that decode to a table satisfying their circuit. Three of the circuits also verify proofs of another format, which leave rounds of Keccak uncommitted. These are facts about structure, and they give no soundness bound.

To see why the wires matter, recall the attack. The prover commits only to the circuit's input. The circuit outputs $(\gamma,\gamma-1)$ for some $\gamma$, and the prover claims that this is $(0,0)$, which it can never be. The verifier reduces the claim to another: that the line through the two outputs, $\gamma-X$, is zero at a challenge $r$. But the circuit takes its own digest as input, recomputes the commitment, and computes $\gamma$ just as the verifier computes $r$. So $\gamma=r$, and the reduced claim is true.

This works because $\gamma$ lives on an uncommitted wire. Had the commitment covered that wire, the prover would have had to write the challenge into the very commitment from which it is hashed.

## 1. What is hashed, and when

In [our proof format](self-verifying-proof-format.md), the witness is a *table* of 64-bit words, which the prover encodes by a Reed–Solomon code and commits to in a Merkle tree. The transcript is a chain of *steps*, each of which hashes more words into a state with [keyed BLAKE3](../systems/hash-modes.md). The state starts as the *registry key*, a digest of all 16 circuits. Each circuit has an *id* that names it, and a small number called its *rank*. The *hash keys* for a proof's transcript and trees are derived from the registry key, the proof's size and its rank alone, so different circuits and depths of recursion can share them.

- Step 1 hashes the statement $(1,h,\mathrm{id},\mathrm{rank},0)$. The digest $h$ covers the *header*: id, rank, registry key, the circuit's output, and an *accumulator*, which is one postponed claim about the circuits' matrices.
- Step 2 hashes the root of the table's tree. A hiding proof adds 62 words that say how the leaves are masked.

The first challenge comes from step 2, and all others from further along the chain. No circuit can contain the registry key as a constant, so each takes it from the witness and ties it to its own header and those of its *children*, the proofs that it verifies. Outside the circuit, the validator recomputes $h$ and the hash keys from the true registry key.

A root does not quite fix one table, because a cheating prover can commit to something that is close to several codewords. The root and the words beside it fix a short list of tables, and later challenges pick one. The first four lines below are the four *shapes*, or sizes, of our proofs.

| Proof | First challenge from step | Steps in all | Tables in the list, at most |
|---|--:|--:|--:|
| Pool: mergeable and hiding | 2 | 78 | 979 |
| Seal: the block proof | 2 | 72 | 223 |
| Big: merges many proofs | 2 | 130 | 197 |
| Mid: leads from Big back to Pool | 2 | 113 | 793 |
| History proof (steps numbered from 0) | 62 | 844 | 99 |
| Service proof (likewise) | 29 | 634 | 34 |

The last two are this variant's [*inner proofs*](../short-proofs/recursive-inner-proofs.md), which three of the circuits verify. A history proof shows that a note's nullifiers are absent from the chain's past, and a service proof shows the same of values handed to a *sync service*, a helper without keys. Before its first challenge, each hashes its statement, a mask on the leaf indices, and the upper nodes of its first tree, sent in place of one root. The list sizes are Johnson bounds. Scripts compute [the lists](../../code/recursion/self-verifying-proof-format/levels.py) and [the steps](../../code/recursion/recursive-build-census/hash_calls.py) of the four shapes, and [both for the inner proofs](../../code/short-proofs/recursive-inner-proofs/levels.py).

### Words outside the transcript

The verifier also reads words that no step hashes, and something else must hold each of them. Merkle openings are held by a root that was hashed earlier. In the four shapes that leaves two *hints*, $v_1$ and $v_2$, which are evaluations of the circuit's matrices. The validator recomputes them and checks the accumulator.

A parent instead *folds* its children's hints and accumulators into its own accumulator, by a sumcheck with a transcript of its own. The fold's first message precedes all its challenges, and holds each child's last state, id, rank and hints. The child's accumulator and evaluation points enter through that state. In Pool the message also commits to *pads*, which will mask the point at which the sumcheck ends. The fold's final value goes into the parent's header.

An inner proof has one unhashed value, which hashed ones fix, and some unused hints, which are multiplied by zero.

### The wires

A *call* is one BLAKE3 compression, and its inputs, counter, flags and outputs are all words of the table. Between them lie XORs, rotations and 32-bit additions. Only the carries are nonlinear: bit $i$ of $a+b$ is $a_i\oplus b_i\oplus c_i$, where $c_i$ is the carry into that bit. So if the table stores the carries, every wire is an XOR of its bits. Storing the sums does as well, since the same equation then gives the carries.

Big and Mid store all the carries. Pool and Seal store the sums, except for four that are XORs of other table entries. They add three values at once by storing their bitwise majority too, so the partial sum of two is not a wire (Lemma 1 of [the format](self-verifying-proof-format.md)).

The inner proofs likewise store the sums of the BLAKE3 calls that they prove. But they also prove calls of TurboSHAKE's permutation, 12 rounds of Keccak ([Bertoni et al.](https://eprint.iacr.org/2023/342)), and there they commit only to the inputs (section 6 of [their page](../short-proofs/recursive-inner-proofs.md)).

### What Lean proves

[The Lean theorems](../../lean/shared/recursive-ledger/RecursiveGate) concern Lean's own model of the verifier. They are Theorem D of [our machine checks](../systems/recursive-machine-checks.md).

Take a log of hashed messages in the order of their hashing, with no *late digest*: none appears in its own message or an earlier one. Let a proof be accepted on this log, and decode to a table that satisfies its circuit. Then steps 1 and 2 lie on the chain behind every challenge, the table lies in a short list fixed by step 2 and the hashes before it, and every wire of its calls is a fixed XOR of its bits (`Gt.first`).

Replace the block cipher of the verifier's BLAKE3 by an ideal one, as in Theorem A of the machine checks. Then late digests are rare: after $Q$ classical queries by all parties, forward or inverse, the conclusion holds for all such proofs except with probability $`Q/2^{152}+1027\,Q^2/2^{256}`$ (`Gt.first_run`). This bound reaches 1/2 near $Q=2^{122.5}$, short of the $2^{128}$ at which [profile P1](../../conventions.md#profiles-p1-and-p2) aims. It covers only the outermost proof of a recursion, since the children inside its table are verified on the real BLAKE3.

For the real hash we have no bound, and nothing records the order of an attacker's calls. A log can be ordered with no late digest exactly when no chain of messages, each holding the digest of the one before, returns to its start. So with the real hash, "before" means only this order of dependence.

As for folds, every challenge of a fold is hashed from its first message, which fixes the children, their claims and the pads. For this the log must have no collision, and no digest equal to the registry key (`first_fold`).

The circuit files are variables in these theorems, and enter through a mechanical check, the Boolean function `Gt.ok`. The proofs use only some of its tests: that the files, shapes and slots are well formed, and that the bit matrices of a call are the two fixed triples. Another test makes the registry key the digest of the files. [Compiled and run](../../lean/systems/recursive-machine-checks/tools), as part of `recAll`, the check [returns true](../../code/shared/recursive-proof/checks.out) on the files of [our 16 circuits](../../code/shared/recursive-proof), at the test parameters of the machine checks. So what the theorems say of those files also trusts Lean's compiler and the program that reads them.

## 2. The order inside a circuit

A parent runs the verifier on words of its own table, and nothing outside the circuit sees the order in which it hashes them. Its constraints have to enforce that order. In terms of the circuit file, we ask for five things.

1. Every call has a fixed length, flags and IV, with zeros past the end of its message.
2. Each step has the length that the format gives it and continues from the one before, and a step that gives no challenge is read by no other constraint. An inner chaining value of a step goes only to the calls that continue that step. No constraint fixes a step's output from words fixed before that step. The hash keys are derived from the registry key, and serve only as keys. The first step of a child holds its header's digest, and the first message of the fold holds each child's last state.
3. Every call in a Merkle path lies under a root that the transcript has hashed before the step that picks the path, and the path's index bits come from that step's challenge.
4. Every word that a constraint combines with a challenge is hashed, or fixed by constraints. Of these words, exactly $v_1$ and $v_2$ are left for the fold's first message to fix.
5. The calls that check payments themselves, as against other proofs, never read a challenge.

[A program](../../code/recursion/recursive-build-census/order) tests the rules on the circuit files. It takes no advice and shares no code with the prover. It finds the calls and their keys in the matrices, and follows the steps in order, marking the words that each step fixes. All 16 files pass. Rule 1 covers every call, and the other rules cover the Pool, Big and Mid children and the folds. For the two inner proofs, Lean's `firstH` shows that the statement, the mask and the first tree precede every challenge. It assumes two of the machine checks, `svOk` and the part `recOk` of `recAll`, and a further check `fstOk`. All three run as compiled code, and return true on our files ([the first two](../../code/shared/recursive-proof/checks.out), [the third](../../code/recursion/recursive-build-census/first.out)).

To see what the program catches, we changed the twelve circuits that have Pool, Big or Mid children, none of which verifies an inner proof. We removed, one at a time, linear equations that tie an input of a call that verifies or folds children. The program [flagged all 3,060 removals](../../code/recursion/recursive-build-census/order/order.out): 300 in each of ten circuits, and 30 in each of the two of shape Big, which hold 1.57 million of the 1.83 million such equations. It also flagged planted faults: constraints that read a child's first step or a hash key, or that tie a challenge to a word hashed before it or to a call that checks payments, and index bits cut loose from their challenge. Outside the circuits, a second program takes an object of each circuit from a test chain, and flips one bit in each word of its output, accumulator and proof in turn, or in every seventh word past the first 4,000 of a Big object. The validator's check [refused all 167,701 flips](../../code/recursion/recursive-build-census/flips.out).

The rules concern order alone. A circuit that hashes everything on time but leaves out one of the verifier's equations obeys them all. That fault is for the rest of `Gt.ok`, which matches the constraints to the verifier's program step by step. For files that pass, take a satisfying table whose header holds the registry key. Its calls form a log on which the run of each Pool, Big or Mid child is accepted, provided that this child's claims are true, and which, if there are such children, holds an accepted fold of all the claims (`Gt.reads`, Theorem B of the machine checks).

## 3. What this gives

### Against the Fiat–Shamir attack

In their section 5, Khovratovich, Rothblum and Soukhanov suggest making the circuits too weak to compute the hash, for instance by committing to intermediate values so that the depth falls. Our 16 circuits do this in the sense of depth, since only one layer of products lies between the committed table and the check.

But the relation that they express still contains the hash. A parent computes its children's challenges and Merkle paths, and if a child has the parent's shape and rank, it does so under the hash keys of its own proof. Of the 1,800 calls that verify a Pool child's proof, [we count](../../code/recursion/recursive-build-census) 941 that then have such a key as their chaining value. The inner proofs keep uncommitted layers, though these compute a fixed map other than BLAKE3. So does [the product lane](../signing/product-lane-signature-proof.md) of our circuit for ML-DSA signatures, which is not among the 16.

So committing first is evidence about this one class of attacks, and we have no proof that it stops them. The authors leave the security of such countermeasures as an open question.

Committed wires are also not the whole defense. [Fenzi](https://eprint.iacr.org/2026/1838) attacks variants of Spartan and Aurora, which commit to the whole witness, when a program chosen by the prover generates the matrices and only the program is hashed. Hashing the generated matrices reduces the case to that of given ones (Theorem 5.5 there). Our circuits are fixed, and the registry key covers their matrices in a compressed form. It hashes the matrices of a call once for all the calls of a circuit, and in four circuits a repeated part once with its count ([section 4 of the page on the relations](self-verifying-proof-relations.md#4-what-the-key-hashes)). The expansion only renumbers rows and blocks. [Arnon and Yogev](https://eprint.iacr.org/2025/329) change the Fiat–Shamir transformation itself, combining it with a new kind of proof of work. We do not use their version.

### Beside an idealized recursion

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) suggest, in their section 2.3, judging a hash-based recursion by a non-succinct *twin*. The twin moves each of the circuit's hash queries into the statement, with its answer, and the verifier checks them against the random oracle. There, as in our proofs, the circuit's hashing is committed before the challenges.

The likeness is only partial. Our calls are witness words under a root, which binds them only up to a list and barring collisions, and no verifier repeats them. The twin's circuit runs a whole verifier, while ours postpones the hints and accumulators through a fold whose challenges exist only in the parent's table. [Our page on twins](proof-cycle-twins.md) defines them for a recursion that folds, and its section 9 lists what they miss.

## 4. Departures from the BCS transformation

The standard way to compile an oracle proof with a hash is that of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), and a proof about our bytes must account for each departure from it. Our [standard-parts design](../systems/standard-parts-design.md), a ledger on ML-DSA and ML-KEM, uses the same oracle proof, and its Appendix H.7 lists thirteen. The first twelve apply here. The thirteenth is the product lane, which the 81 kB variant lacks.

Recursion in this variant adds eight more. We have met four: a statement that gives the header by its digest and the circuit by its id, hash keys shared across depths, the fold's separate transcript, and the late choice of a table from the list. The others are these:

- A nullifier's hash is split in two (Appendix A, section 13 of [the specification](../systems/recursive-design-specification.md)). The spending circuits hand on an inner chaining value, and the last compression runs elsewhere, on a value from the witness.
- Two kinds of keyed hash take their key from the witness. They query the proof system's own oracle, though at message lengths that it never uses. One chains a service proof's values, on 40 bytes. The other, on 33, serves the *simulation trapdoor* of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), a hash preimage of a public constant. Nobody generates such a preimage, but whoever found one could forge proofs.
- Inner proofs make one call per step, with the state as key, a tag in the counter and the upper half of the output as challenge. Their tree calls also carry data in the key.
- Some constants come from other hashes: the registry key from BLAKE2b, the inner proofs' starting states from TurboSHAKE128, and the trapdoor's target from SHAKE256.
