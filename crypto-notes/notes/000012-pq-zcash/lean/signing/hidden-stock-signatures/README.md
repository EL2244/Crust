# Lean for hidden signatures and links

These files check the deterministic steps of [Hiding standard signatures inside a proof, and linking proof systems](../../../notes/signing/hidden-stock-signatures.md). Probabilities, oracles and extraction are treated on that page, and are not modeled here.

## From witnesses to approvals

`Theft.lean` models Section A: handles, policies, notes, effect commitments, the three modes, the four forms and the early-leaf variant. Hashes, schemes and relations are arbitrary functions, apart from condition (KF) on honest keys. An honest key signs approvals only in Approve, which opens the effect commitments of its range, and certificates only in Certify. Sets `S`, `Smu` and `Str` hold the inputs that the witnesses, the target and the devices give to H, H_μ and H_tr, and a set `T` holds the pairs of a message and a signature decoded from the witnesses. `NoCollision` says that each hash is injective on its set, and `Forgery` that some pair in `T` is valid under an honest key that never signed its message. In a run of the game these sets are short lists, which a reduction searches. The names are in the namespace `HiddenSigRelation`.

| Theorem | What it says | On the page |
|-|-|-|
| `row` | With no collision, a signature check under an honest handle has that key's scheme and type, and gives a valid signature. | Lemma 2 |
| `theft` | With no collision and no forgery, valid witnesses for a part of an honest enrollment imply that the part is approved. | Theorem 1, steps 1 to 5 |

`TheftWitness.lean` tests these definitions on small ledgers, in the namespace `HiddenSigRelation.Example`. By `forms_occur`, the hypotheses of `theft` hold together with valid witnesses in each mode and each form, for both kinds of target. By `short_hash`, they also hold for a hash with at most 14 values and an honest key whose signature is valid on every message. Each of the following theorems weakens one rule, and gives witnesses for a part that is not approved, with no collision and no forgery.

| Theorem | The weakened rule |
|-|-|
| `one_signature` | Single mode does not test ak₁ = ak₂ |
| `leaf_in_first_proof` | (C3) stays in the first proof while rk omits the handles |
| `free_epoch`, `free_expiry` | (C3) reads another epoch, or another expiry, than the statement's |
| `expired_certificate`, `other_policy` | A certificate is tested against another expiry, or names another policy |
| `other_range`, `other_transaction` | The signed message has another range, or another sh |
| `no_pin` | (C2) does not compare the note with its pin |
| `unlinked_policy`, `inner_statement_free` | The two proofs of a split form do not share the policy, or the inner proof is for another statement |
| `digest_key_free` | In the digest form, μ₂ is not recomputed from the key that signs |

## The ML-DSA relation

`HintDecompose.lean`, `SampleInBall.lean` and `MlDsaRelation.lean` compare the relation R with the verifier of FIPS 204 in [note 000014](../../../../000014-standards/), in the same namespace. The theorems hold for the parameter sets with γ₂ = (q − 1)/32, which ML-DSA-65 and ML-DSA-87 have. An expanded key is (tr, Â, t₁), and exists when ExpandA ends. [`capped n`](../../shared/standards/Words/Ball.lean) is SampleInBall if it stops within n bytes after the eight bytes of signs, so the page's b is n + 8. Lemma 4 is proved in note 000014 (`sigDecode_sigEncode`, `sigEncode_sigDecode`).

| Theorem | What it says | On the page |
|-|-|-|
| `toE_spec`, `toE_onto` | A pair (r, h) has exactly one integer E in (−q, q] that is congruent to 16r and large just when h = 1. It gives UseHint, and every E arises. | Lemma 3(a) |
| `two_flags`, `sub_complete` | The two-flag encoding is sound, and complete outside three cases. The second is stated by intervals, which `E_intervals` translates to E. | Lemma 3(b), and existence in (c) |
| `flags_sound`, `flags_complete` | Flags that mark the kept bytes among n bytes of the stream exist just when the sampler stops within them, and they give its output. | Lemma 5, the sampler |
| `R_sound` | `Verify_internal`, which takes the framed message, accepts the encoding of a witness of R on the key's expansion. | Lemma 5, (KF) for R |
| `R_complete` | If it accepts, the key has an expansion, and the decoded response and the integers `toE` are a witness for every n within which the sampler stops. By `exists_capped` there is such an n. | Lemma 5, (KC) for R |
| `Example.R_holds`, `Example.verifier_accepts` | The hypotheses of these two hold at ML-DSA-65 with n = 128, for the key and the response that are zero. The kernel runs the hashes, in `MlDsaWitness.lean`. | |
| `mldsa_kf` | With this verifier and R as the registered scheme, the condition (KF) that `theft` assumes holds for every key and every framing of messages. It is in `Registration.lean`. | |
| `weights` | If L ≤ N ≤ 2L, a low part below L and one top bit of weight N − L reach exactly the range below N. | Lemma 10 of [the product lane](../../../notes/signing/product-lane-signature-proof.md) |

`Vectors.lean` runs the verifier on `vectors.txt`, read from standard input, and decides R on the decoded response and the integers `toE`. It prints [the count of verdicts](../../runs/HiddenVectors.out). Each of the 96 vectors has the verdict of OpenSSL 3.5. Four are signatures made by OpenSSL, chosen so that the sampler meets both sides of its test, and 40 are altered copies of them. The other 52 are built under keys with t₁ = 0, where any response and hint can be given the right hash. They sit on the edges of the norm bound, of the rounding and of the encoding of hints. [A script](../../../code/signing/hidden-stock-signatures/vectors.py) writes them. From the folder of [the Lean README](../../README.md), the run is

    python3 runs.py HiddenVectors

The verifier also runs [the published vectors](../../shared/standard-vectors/README.md).

## The arithmetic of links

`LinkArithmetic.lean` has these, in the namespace `Link`.

| Theorem | What it says | On the page |
|-|-|-|
| `wrap_lin`, `wrap_quad`, `wrap_sound` | On a checked row, an unverified pad fixes the parity of the tag minus the row's sum, in linear mode for M ≤ q, and in quadratic mode for a prime q ≥ 2M + n, with M even and sums at most n. | Lemma 8 |
| `wrap_complete`, `wrap_hide` | An honest row wraps at most once, and adding the row's sum permutes the pads. | Lemma 8 |
| `axu` | A nonconstant polynomial takes each value at most as often as its degree. | Lemma 9 |
| `resample` | The inequality behind rerunning a side that rewinds. | Theorem 3(a) |
