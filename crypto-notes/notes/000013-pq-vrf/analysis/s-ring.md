# Analysis of the ring VRF

A ring VRF proves an output under one key from a list of public keys, and does not reveal which key it is. We attack [our ring VRF](../designs/d-ring/README.md) and check it; "the design" below means that page and its folder. Its function, which maps a key and a hashed input to a value, is a keyed mode of the Ascon permutation, and the public key is its value at one fixed hashed string (§2 of the design). A VOLE-in-the-head proof shows that one key gives both the value and some public key in the ring.

**The design holds at its stated size,** which is 4,428 B for a verifier that reads a ring of 2^10 keys. The three findings below explain three of its rules. A weak device that hands the work on the ring to a host needs the whole *statement* (the hash of the ring, the input, the value and the message that the proof signs) at the start, and its proof counts as made *by name*, that is, under the member's own public key and without anonymity. A deployment of more than 2^30 keys needs longer keys. NIST's category 1, the level of AES-128, sets the target at 2^143 gates. The scripts and their outputs are in analysis/s-ring/.

## Findings

### 1. The host protocol must start from the statement

With this protocol, a weak device can leave the work on the ring to an untrusted host. In VOLE-in-the-head each committed bit is the slope of a line, of which the verifier learns one point. The device expands its seed tree and sends the host the *intercepts* of the lines for the bits that select its key. There are 11 of these in a ring of 2^10. The order would fail if the host returned the hash of the ring only after this step, or if this step came before the input. In the specification, which is the design's ref.py, the seed tree is salted with the whole statement, which includes the hash of the ring and the input. With the coins held fixed, a change to either one altered all 11 intercepts (*measured* with checks.py).

**The rule, at no bytes.** The host's request gives the statement first, so no step precedes the input (the design's §5). Hashing the statement only into the first challenge would allow preprocessing, since simulation (Lemma 1 of [proofs.md](../designs/d-ring/proofs.md)) relies only on the fresh salt (*sketched*). Repeated coins would then reveal the key, so the specification does not do this.

### 2. The host can do more than spoil a proof

The host returns the coefficients of a polynomial that looks up the member's key in the table of public keys (§5 of the design), so a host that sends wrong coefficients spoils the proof. A host that answers with zeros, however, receives a proof for a constant table, one that holds only that member's key. Since anyone can check that proof against the member's public key, it is **transferable evidence of who evaluated and signed**. This works even if the device knows the true hash of the ring. At full parameters, a proof of this kind verified for the member and failed for a different member (*measured* with host_names.py).

A hosted proof therefore counts as one made by name, without anonymity (proofs.md §4). The secret key remains safe (*sketched* there).

### 3. Key search against 2^30 Ascon keys

All public keys are made under the same hash H("key"), so key search against N of them is N times faster, and N counts every key of a deployment, not those of one ring. Remark 11 of 2023/1573 notes this loss when members share an instance, and removes it by giving each member its own. The design pays with 32 more key bits, which for an ideal permutation allow 2^29 keys at an error of 3q/2^128, and 2^30 at 4q/2^128 (proofs.md §3). A label for each deployment in that hash costs nothing.

The search in [a-cipher-modes.md](a-cipher-modes.md) §1 interpolates six rounds forwards and four backwards as polynomials in the key, then matches the two halves. It relies on our mode showing the whole 320-bit output, which Ascon's standard modes do not. Run against 2^30 keys of 160 bits, all evaluated at four hashed inputs that agree on the bits to which no key is added, and with free memory, it costs **2^141.1** gates (*estimated* by analysis/s-symmetric/counts.py). Many keys use up the protection of the longer key, which leaves the design's largest size with no margin. There, "holds" means on a par with bicliques on AES-128, at 2^141, rather than the nominal 2^143. A deployment with more than 2^30 keys requires longer keys.

## Tests and second computations

- **The circuit.** A separate implementation of Ascon agrees with ref.py, and every one of 100 faults in the circuit, each a flipped wire from which the later wires were computed, was caught (*measured* with checks.py).
- **Sizes.** sizes.py simulates and retunes the seed tree, without the design's calc.py or [the shared model](../model/proofs.md). Its five sizes for a verifier that reads the ring match to the byte. Its two for the tree of Ascon calls (§4 of the design) could be 16 B smaller, by grinding at the edge of the budget.
- **The scan.** The linkable ring signature of [note 000012](../../000012-pq-zcash/notes/keys/hash-ring-signature.md#ring-signatures) also reads its ring. Its scan of 2^20 keys, once the ring is hashed, was [measured](../../000012-pq-zcash/code/keys/hash-ring-signature/prototype/times.out) at 12 ms, which is close to the [8 ms](../designs/d-ring/README.md#summary) of the design's own scan.

## Limits

This analysis leaves out quantum queries and the design's "Slim" column. Theorem 2 of the design treats quantum queries, and its proof of anonymity and unforgeability for 2^64 proofs needs a salt of 24 bytes, which adds 8 B to the size above. Apart from finding 3, there is no cryptanalysis here of the Ascon mode. The tree of Ascon calls (proofs.md §4) exists as a sketch and was not run.
