# Lean for the wider hash-based signer

These files go with [the page on the recursive design's signer](../../../notes/signing/recursive-hash-signer.md). Its main Lean results are in [the recursive ledger's development](../../shared/recursive-ledger): the signer and verifier on words (`WordSigSet`), the forgery bounds `QuantumVerifier.eufW` and `QuantumVerifier.euf_seeds`, which model the hash functions as random, and the theorems on routing and quorums. The files here are in `WideSignerLink/`.

`ParameterInstance.lean` states three facts at this signer's parameters, on the verifier's own definitions.

- `slack_iff`: an output of the hash is accepted exactly when its first 76 digits sum to between 81 and 84.
- `digit_incomparable`: if two accepted outputs differ in digest, neither output's digits lie below the other's (Fact 1, in Lemma 1′).
- `descent_std`: if a signature is accepted under the parameter that goes with the key, it contains a second preimage, a hidden chain value, or preimages of all the selected leaves (Lemma 2′).

`GamePins.lean` tests the games of `eufW` and `euf_seeds` at these parameters.

- `sign_fails`: with random functions, the signer gives up with probability at most $2^{-170}$, for any seed and message. It rests on `pr_unfit` in `SearchDensity.lean`, which counts the digests that fit the windows.
- `blind_loses`, `blind_loses_seeds`: if the message digest ignores the last word of the message, then one signing query and no evaluation win either game, except with probability $2^{-170}$.
- `deutsch_works`: Deutsch's algorithm is an attacker with one quantum query, and it learns the XOR of two bits of the hash with certainty.
- `game_text` writes out the other oracles and the winning condition of `eufW`.

`AcceptedSignatures.lean` derives signatures from circuits. A satisfying assignment to a circuit provides a signature for each slot, one that the verifier accepts. Two theorems state this, `row_vf` for a recursive step and `spread_vf` for the bounded-depth variant. The first makes an exception for a collision between the two openings of a slot's output, or an opening that hashes to zero. Both hold for an arbitrary ledger identifier, and their hypotheses are that the hash calls are correct and that the circuit passes the checks `checkCL` and `checkG`. Compiled versions of these checks accept the circuit files when run as part of [`recAll`](../../../code/shared/recursive-proof/checks.out) and [`relSpread`](../../../code/short-proofs/graded-tower-seal/proofs/test.out). The kernel does not check the hypotheses on any instance.

`Witness.lean` contains a signature from [the C signer](../../../code/signing/recursive-hash-signer), and the kernel checks it with BLAKE3 as the hash. The signature passes the verifier (`vec_accepted`), a slot's constraints can be solved for it (`vec_met`), and it fails after each of three one-bit changes (`vec_refused`). These checks depend on `FastCompression.lean`, which proves that BLAKE3's compression coincides with a reformulation the kernel evaluates quickly (`fastC_eq`). Allow several minutes and about 10 GB for the file.

`VectorTest.lean` is a program that takes [two vectors from the C signer](../../../code/signing/recursive-hash-signer/words.out), computes keys and signatures from Lean's definitions, and compares the results against the vectors. To run it, call `python3 runs.py WideSignerVectors` from the Lean folder. `SignatureWords.lean` sets out the format of these vectors.
