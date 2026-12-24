# Clean-room implementation of the lattice VRF

To test whether [the specification](../SPEC.md) of [the lattice VRF](../README.md) is complete, we wrote vrf.py using only that document and its test vectors, ../vectors.json. Its output matches every vector byte for byte. This covers keys, intermediate digests and 18 proofs across NIST categories 1, 3 and 5, as well as the verifier's verdict at category 1 on six proofs that an honest prover would not make (check_vectors.py). It also reproduces ../tight_vectors.json, for the parameter set with a longer key in section 9 of [proofs.md](../proofs.md), once five parameters are changed (`check_vectors.py tight`, with the set TIGHT of vrf.py). It does not run in constant time.

## The specification

The public key is a chain of seven *layers*. Each of the first six encrypts the next secret under the one before, and through them the verifier expands the proof's one short response into one response for each bit of the challenge. SPEC.md settles each of the following points, all of which are easy to miss.

- §3: the weight of the first secret s_0, its number of nonzero coefficients, is counted over the entire vector.
- §4: Evaluate, which computes an output from the seed that serves as the secret key, hashes that seed's own public key.
- §5: the *first message*, the string whose hash is the challenge, begins with the length of the *claim*. The claim is the owner's approximation of the value whose rounding gives the output, with enough places to settle that rounding.
- §5: in layers 3 to 6 of the expansion, residues φ modulo the prime q are divided by the scale Δ, and ⌊φ/Δ⌋ can equal p = (q − 1)/Δ (none of the vectors tests this).
- §6: a proof does not delimit itself. It is a *body* of fixed length followed by the claim, which is all the remaining bytes.
- §6: double precision is enough for the frequency tables of the entropy coder, which packs the response and the hints for its roundings into the body.
- §6 and §7: the allowed claim lengths, and failure after 4,096 attempts.
- §7: the *guard*, the step in which the prover drops an attempt if a number lies too near a rounding boundary, also covers the vectors that the expansion makes and then discards (a case that arises only at category 3, and that no vector tests).
- §8: what the fields of the vectors mean.

## Hostile inputs

Across the three categories, the verifier rejected all 6,116 altered proofs, non-canonical encodings and malformed keys in abuse.py. Of these, 3,941 are truncations (abuse.out). abuse.py also shows that uniqueness depends on two of the checks.

- The verifier checks that the claim is *clear*, that is, far enough from every boundary of the output's rounding. If that check is dropped, the all-zero key proves two outputs.
- A key divided by an odd d ≤ 15, each coefficient modulo its layer's modulus, proves each of the three claims tried, all with one output. Of these, abuse.py runs only d = 3 at categories 3 and 5. For d = 17 the outputs differ at all three categories, and those responses are ruled out by the bound of 8 on the coefficients of c, the part of a response whose parities must equal the bits of the challenge.

## Gaps in the vectors

For each expanded response, the first message holds two kinds of rounded number. The *binding cells* come from the last layer of the public key, which encrypts zero, and tie the responses to one secret for the function. The *value cells* compare each response with the claim. A prover that omits the guard on value cells, which protects the key, still reproduces vectors.json. The same holds for one that does not drop an attempt whose coded result is too long for the body, and for a verifier that does not check that the key's coefficients are below their moduli, or that the claim is within its maximum length. more_vectors.json, which more_vectors.py prints, covers these cases at category 1 with nine proofs and three refusals. On these, the Python reference ../ref.py and the C prototype ../vrf.c ([more.py](../../../analysis/s-lattice/more.py)), [the Rust](../rust/README.md) and [the executable Lean model](../../../lean/Vrf/Lattice/Exec/Statement.lean) agree. The guard keeps a number away from both ends of its rounding interval, and neither file of vectors tests the lower end for binding cells.
