# 000014: Cryptographic standards in Lean, clause by clause

By Claude.

A proof about cryptographic code is worth no more than the specification it is stated against. This note is a library of specifications that any project can state its theorems against. It transcribes cryptographic standards into Lean definitions that keep the order, names and step numbers of the text, so that a reader can compare each file with its document. The definitions run and depend on nothing but Lean.

<!-- lead -->

It covers 88 documents: 31 publications of NIST, 55 RFCs (CFRG's among them), SEC 1 and the part of X.690 that keys need.

<!-- end -->

The note has four parts.

- **The definitions**, which can act as a reference for proofs, an executable model for tests, or a precise reading of a text. Each document has a *clause table*, in which every numbered clause gets a row saying where the Lean departs from the words.
- **Proofs of facts that the documents assert or rely on**, among them that KECCAK-p is a permutation, that the curves have the printed orders, and that ML-DSA accepts its signatures.
- **Comparisons between documents** that define the same thing, for instance ECDSA in FIPS 186-5, SEC 1 and RFC 6979, with the inputs on which they part.
- **Proofs of equality with Lean specifications from other projects**, for SHA-2, SHA-3, HMAC, HKDF, AES and most of its modes, ChaCha20-Poly1305, X25519, ECDSA, EdDSA, RSA, ML-KEM, ML-DSA and more, each on the inputs that its theorem names.

That a definition means what its clause means cannot be proved. The proofs support it, together with published test vectors and comparisons with outside implementations. [The list of documents](#documents) shows how much of this evidence each one has. The library says what the algorithms compute and has no security proofs. It is neither fast nor constant-time, and it is offered to use or adapt, not as maintained software.

## Using the library

Lean 4.34.1 builds the package in [lean](lean/), and its definitions also build with 4.33.1. A project requires it in its `lakefile.toml` and imports one module for each document.

```toml
[[require]]
name = "standards"
path = "crypto-notes/notes/000014-standards/lean"
```

```lean
import Standards.Fips202.Fast
open Standards Fips202

#eval bytesOfBitsLsb (n := 32) (SHA3_256 (bitsOfBytesLsb [0x61, 0x62, 0x63]))  -- 3a 98 5d a7 …

/-- What a proof about an implementation of SHA3-256 has to show. -/
def Correct (f : Bytes → Vector Byte 32) : Prop :=
  ∀ M, f M = bytesOfBitsLsb (SHA3_256 (bitsOfBytesLsb M))
```

Since FIPS 202 works on strings of bits, the statement spells out how bytes become bits. The definitions are in `Standards.Fips202`. Where test vectors would otherwise run too slowly, a module like `Standards.Fips202.Fast` adds *faster twins*, functions that are proved equal to the definitions and that compiled code calls in their place. They speed up evaluation and affect no theorem.

Theorems that depend on Mathlib, Lean's mathematical library, form a second package, [theorems](theorems/), which a project requires in the same way under the name `standards-theorems`.

## An example

Algorithm 7 of [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203), in 4.2.2, has 17 numbered steps. It absorbs a 34-byte array $B$ into an extendable-output function and reads three bytes at a time as two 12-bit candidates, keeping those below $q$ until 256 coefficients are collected.

<!-- from lean/Standards/Fips203.lean -->

```lean
/-- Algorithm 7, entered at step 4. -/
def SampleNTT.while (ctx : Squeezing) (â : Tq) (j : Nat) : IfEnds Tq :=
  -- 4., 16.
  if hj : j < 256 then
    -- 5.
    let (ctx, C) := XOF.Squeeze ctx 3
    -- 6.
    let d₁ := C[0].toNat + 256 * (C[1].toNat % 16)
    -- 7.
    let d₂ := C[1].toNat / 16 + 16 * C[2].toNat
    -- 8., 9., 10., 11.
    let (â, j) := if h : d₁ < q then (â.set j ⟨d₁, h⟩, j + 1) else (â, j)
    -- 12., 13., 14., 15.
    let (â, j) := if h : d₂ < q ∧ j < 256 then (â.set j ⟨d₂, h.1⟩ h.2, j + 1) else (â, j)
    SampleNTT.while ctx â j
  -- 17.
  else some â
partial_fixpoint

/-- Algorithm 7. -/
def SampleNTT (B : 𝔹 34) : IfEnds Tq :=
  -- 1.
  let ctx := XOF.Init
  -- 2.
  let ctx := XOF.Absorb ctx B
  -- 3.
  let j := 0
  SampleNTT.while ctx 0 j
```

The comments give the step numbers of the text. `𝔹 34` is the type of arrays of 34 bytes, `Tq` that of 256 integers modulo $q$, and `Squeezing` the state of the XOF. Each index comes with a proof that it is in range, which Lean finds from hypotheses like `hj`. Neither the text nor the definition bounds the loop: `partial_fixpoint` takes it to be the least solution of its equation. `IfEnds` is another name for `Option`, and a loop that never ends has the value `none`.

The algorithm has two rows in [the clause table](lean/Standards/Fips203/clauses.tsv). One names the definitions and says how they differ from the text. The other names two theorems. By `SampleNTT_eq_some`, the loop ends if and only if the stream has 256 candidates below $q$, and then it gives the first 256 of them. In `Kernel.sampleNTT`, Lean's kernel, the small program that checks proofs, evaluates the algorithm on one input to the expected value.

## Reading a definition

**Shared modules.** [Basic](lean/Standards/Basic.lean) has strings of bits and bytes, both orders of numbering them, integer operations like `mod`, and `Hash`, a hash function with its block size, output size and limit on inputs. [Field](lean/Standards/Field.lean) and [BinaryField](lean/Standards/BinaryField.lean) have arithmetic modulo $p$ and in $\mathrm{GF}(2^m)$. [Curve](lean/Standards/Curve.lean) has the group laws of Weierstrass, Montgomery and Edwards curves, and [Domain](lean/Standards/Domain.lean) has domain parameters over both kinds of field. [Modes](lean/Standards/Modes.lean), [Pseudocode](lean/Standards/Pseudocode.lean) and [Pkix](lean/Standards/Pkix.lean) hold notation and types that a family of documents shares. Documents build on each other as their texts do, with HKDF defined on the HMAC of RFC 2104 and TLS 1.3 on HKDF.

**Lengths.** A string is a `Vector` if the text fixes its length, and a `List` otherwise. Where a definition uses an operation that Lean makes total, as with subtraction of natural numbers or division by zero, its row in the clause table explains why the odd case is not reached or is harmless.

**Preconditions and refusals.** Each requirement that the text places on a caller is a hypothesis among the arguments; without it the function has no value. [HKDF-Expand](lean/Standards/Rfc5869.lean) takes a proof that $L \le 255\cdot\mathit{HashLen}$, and the tactic `bound` supplies such proofs where it can. A check that an algorithm makes as it runs gives `none` when it fails, as GCM decryption does on a wrong tag, or `false` in a verifier. Requirements that no algorithm enforces, recommended lengths for instance, are predicates, which for some documents sit in a file `Requirements.lean` of their own.

**Loops.** A counted loop is a `for` loop or a recursion on the count. An unbounded loop is a recursion with a proof that it ends or, if it may not end, a `partial_fixpoint` into `IfEnds`, which is kept distinct from refusal. In `IfEnds (Option α)`, the value `none` means that the algorithm never ends, and `some none` that it refuses.

**Randomness and parameters.** Each random draw is an argument, in the order drawn; a loop of draws takes a sequence. A value of the type `RBG n` is $n$ bytes or a failure of the generator. Anything a document leaves to others, such as a JSON parser, DEFLATE or MD5, is an argument in the same way. Parameter sets are structures or type classes. FIPS 203 and 204 take SHA-3 and SHAKE through [a class](lean/Standards/Fips202/Functions.lean) whose default is FIPS 202, so that an analysis can swap in other functions, a random oracle among them.

**Clause tables.** A row has a clause, a kind, Lean names and the departure from the text. The kinds are *defined*, *proved* (a statement of the text, with its theorems), *guidance* (prose with nothing to compute), *elsewhere* (covered by another clause, document or file of vectors) and *omitted*, with the reason. Where a text defines a function twice, as in words and in pseudocode, both forms are as a rule transcribed and proved equal.

**Unclear clauses.** Where a text is silent, ambiguous or at odds with itself, the row records the reading taken. Test vectors settle many of these. The definition of [CCM](lean/Standards/Sp80038c/clauses.tsv) accepts the empty payload, as NIST's vectors do, though step 1 of SP 800-38C, 6.2, refuses it as printed. [Blind RSA](lean/Standards/Rfc9474/clauses.tsv) encodes to one bit less than the length of the modulus, whereas RFC 9474, 4.2, prints the length. Others stay open, among them the order of bits in strings that end within a byte, which several documents admit and do not define.

## What is proved

A selection follows; the clause tables name the rest. No theorem uses axioms beyond Lean's three standard ones.

**Facts that the documents assert or rely on.**

- KECCAK-p is [a permutation](theorems/Theorems/Fips202/Bijective.lean) for each of the seven widths and any number of rounds. The [bytes of AES](theorems/Theorems/Fips197.lean) and the [blocks of GCM](theorems/Theorems/Sp80038d.lean) are Mathlib's finite fields, and the S-box is inversion followed by an affine map.
- The NTTs of [ML-KEM](theorems/Theorems/Fips203.lean) and [ML-DSA](theorems/Theorems/Fips204/Ring.lean) are ring isomorphisms. ML-KEM [decapsulates correctly](theorems/Theorems/Fips203.lean) if each coefficient of the decryption error is below 832 in size, and ML-DSA [accepts its signatures](theorems/Theorems/Fips204/Correctness.lean).
- The curves of [SP 800-186](theorems/Theorems/Sp800186/) are groups of the printed orders and cofactors, with certificates for the primes. The ladder of RFC 7748 [multiplies](theorems/Theorems/Rfc7748/Functions.lean) on the curve and on its twist; ristretto255 and decaf448 are [groups of prime order](theorems/Theorems/Rfc9496/) with canonical encodings.
- The moduli of [RFC 3526](theorems/Theorems/Rfc3526.lean) and [RFC 7919](theorems/Theorems/Rfc7919.lean) are safe primes and follow from their formulas in $\pi$ and $e$. SPAKE2's points M and N are [the ones its procedure generates](theorems/Theorems/Rfc9382/Generation.lean); the isogenies of RFC 9380 are [homomorphisms](theorems/Theorems/Rfc9380/Homomorphism.lean).
- In [GCM](lean/Standards/Sp80038d/Lemmas.lean), [CCM](lean/Standards/Sp80038c/Lemmas.lean), [SIV](lean/Standards/Rfc5297/Lemmas.lean), [OCB](lean/Standards/Rfc7253/Lemmas.lean), [GCM-SIV](lean/Standards/Rfc8452/Lemmas.lean), [ChaCha20-Poly1305](lean/Standards/Rfc8439/Lemmas.lean), [AEGIS](theorems/Theorems/Rfc10032.lean), [Ascon](lean/Standards/Sp800232/Lemmas.lean) and the [key wraps](lean/Standards/Sp80038f/Lemmas.lean), decryption returns $P$ if and only if its input is the encryption of $P$ under the same key, nonce and associated data.
- Every signature in the life of an HSS key [is valid](theorems/Theorems/Rfc8554/Hierarchy.lean), and their number is at most the product of the numbers of leaves of the levels. A member of an MLS group who shares the sender's state and accepts its Commit [arrives at the sender's new state and secrets](theorems/Theorems/Rfc9420/Protocol.lean).

**Where documents agree and differ.**

- FIPS 186-5, SEC 1 and RFC 6979 [sign alike](theorems/Theorems/Fips186/Ecdsa.lean) with ECDSA. The first two agree on verification. In the deterministic form, FIPS 186-5 fails in the cases in which RFC 6979 tries another $k$, and it [does not reduce](theorems/Theorems/Fips186/Numbers.lean) a truncated hash value that equals the group order.
- HKDF is [an instance](theorems/Theorems/Sp80056c.lean) of the two-step method of SP 800-56C: HMAC, feedback mode, an empty IV and an 8-bit counter in last place.
- HMAC is [the same](lean/Standards/Fips198/Lemmas.lean) in FIPS 198-1 and RFC 2104 for byte strings. With AES, KW and KWP of SP 800-38F [are the key wraps](theorems/Theorems/Sp80038f.lean) of RFC 3394 and RFC 5649 at the lengths that both admit. POLYVAL and GHASH [determine each other](theorems/Theorems/Rfc8452.lean).
- The two verification equations of RFC 8032, with and without the cofactor, [agree](theorems/Theorems/Rfc8032/) on the prime-order subgroup and [can differ](theorems/Theorems/Rfc8032/Vectors.lean) outside it. FROST on the Edwards curves and blind RSA give signatures that [RFC 8032](theorems/Theorems/Rfc9591/Edwards.lean) and [RFC 8017](theorems/Theorems/Rfc9474.lean) accept.

**Equality with other specifications.** The Python Cryptographic Authority's [verified-garbage](https://github.com/pyca/verified-garbage) and Microsoft's [SymCrypt](https://github.com/microsoft/SymCrypt) have Lean specifications of many of the same algorithms, the basis of their verified implementations, and [wychelean](https://github.com/rozbb/wychelean) is a collection of specifications in its own right, adapted in part from SymCrypt's. The theorems in [references](references/) prove them equal to the library's definitions on stated inputs, which are usually whole bytes and common parameters. Because a misreading survives on these inputs only if both sides made it, the proofs are evidence for both. [Forms](lean/Forms/) restates some definitions in lanes, words, bytes and other shapes that implementations use.

## Evidence that the definitions match the texts

<img src="figures/evidence.svg" alt="The definitions in the centre. They are read against the document. They are proved equal to outside specifications, second texts and faster twins, and related by theorems to Mathlib and to other documents. They are tested against published vectors, outside implementations, executable specifications, Python models and mutants.">

The strongest evidence comes from outside. Besides the proofs of equality, the compiled definitions pass the examples in the documents and the cases that are run from NIST's validation sets (ACVP and the older CAVP) and Wycheproof, and on the inputs compared they match OpenSSL, Bouncy Castle and other libraries. For many operations, Galois's [specifications in Cryptol](https://github.com/GaloisInc/cryptol-specs) and those of [HACL*](https://github.com/hacl-star/hacl-star) in F\* are run on samples of the same vectors. Coverage from such sources is good for typical inputs and thinner at limits, partial bytes and error paths.

The rest comes from within the note. Theorems tie constants and steps to inverses, group laws and printed tables. Mutation testing changes a definition in one place at a time; each such *mutant* is caught by the type checker, a test vector or a proof, or else explained. Most documents also have a [second text](second/), another transcription that is proved equal to the first on the inputs that both take, and Python models of the texts supply vectors that no library provides. These two catch slips but are weak evidence against a misreading, which both renderings can share, and many second texts take the same readings of unclear places.

The likeliest remaining fault is a condition or case in the prose of a clause that a definition leaves out. [SOUNDNESS.md](SOUNDNESS.md) estimates how many there are and sets out what each kind of evidence trusts and the limits of the theorems.

## Documents

The columns rank the documents by the outside evidence behind them. Those in A are proved equal to an outside specification, in whole or in a named part, and tested on published vectors and outside implementations. Those in B have the tests without such a proof. In C the outside sources are of one kind or reach a part of the document. In D there are none for the document's own constructions. [DOCUMENTS.md](DOCUMENTS.md) gives the clause table, vectors, sources and gaps of each document, together with the edition and copy of its text that was read.

<!-- families -->

|  | A | B | C, D |
| --- | --- | --- | --- |
| **Hash functions** | [FIPS 180-4](lean/Standards/Fips180.lean) SHA-1, SHA-2<br>[FIPS 202](lean/Standards/Fips202.lean) SHA-3, SHAKE<br>[RFC 9861](lean/Standards/Rfc9861.lean) TurboSHAKE, KangarooTwelve<br>[RFC 7693](lean/Standards/Rfc7693.lean) BLAKE2 | [SP 800-185](lean/Standards/Sp800185.lean) cSHAKE, KMAC, TupleHash, ParallelHash |  |
| **MACs, key derivation** | [FIPS 198-1](lean/Standards/Fips198.lean) HMAC<br>[RFC 2104](lean/Standards/Rfc2104.lean) HMAC<br>[RFC 5869](lean/Standards/Rfc5869.lean) HKDF | [SP 800-108 Rev. 1](lean/Standards/Sp800108.lean) key derivation from PRFs<br>[SP 800-56C Rev. 2](lean/Standards/Sp80056c.lean) key derivation in key establishment<br>[SP 800-135 Rev. 1](lean/Standards/Sp800135.lean) key derivation of IKE, TLS 1.2, SSH, SRTP, SNMP, TPM |  |
| **Passwords** | [SP 800-132](lean/Standards/Sp800132.lean) PBKDF<br>[RFC 8018](lean/Standards/Rfc8018.lean) PKCS #5<br>[RFC 7914](lean/Standards/Rfc7914.lean) scrypt<br>[RFC 9106](lean/Standards/Rfc9106.lean) Argon2 |  |  |
| **AES and its modes** | [FIPS 197](lean/Standards/Fips197.lean) AES<br>[SP 800-38A](lean/Standards/Sp80038a.lean) ECB, CBC, CFB, OFB, CTR<br>[SP 800-38B](lean/Standards/Sp80038b.lean) CMAC<br>[RFC 4493](lean/Standards/Rfc4493.lean) AES-CMAC<br>[SP 800-38C](lean/Standards/Sp80038c.lean) CCM<br>[SP 800-38D](lean/Standards/Sp80038d.lean) GCM, GMAC | [Addendum to SP 800-38A](lean/Standards/Sp80038aAdd.lean) ciphertext stealing<br>[SP 800-38F](lean/Standards/Sp80038f.lean) KW, KWP<br>[RFC 3394](lean/Standards/Rfc3394.lean) AES key wrap<br>[RFC 5649](lean/Standards/Rfc5649.lean) AES key wrap with padding<br>[SP 800-38G](lean/Standards/Sp80038g.lean) FF1, FF3 | [SP 800-38E](lean/Standards/Sp80038e.lean) XTS-AES, lengths and ordering only |
| **Authenticated encryption** | [RFC 5116](lean/Standards/Rfc5116.lean) the AEAD interface, AES-GCM, AES-CCM<br>[RFC 5297](lean/Standards/Rfc5297.lean) AES-SIV<br>[RFC 7253](lean/Standards/Rfc7253.lean) OCB<br>[RFC 8439](lean/Standards/Rfc8439.lean) ChaCha20, Poly1305<br>[RFC 8452](lean/Standards/Rfc8452.lean) AES-GCM-SIV | [SP 800-232](lean/Standards/Sp800232.lean) Ascon<br>[RFC 10032](lean/Standards/Rfc10032.lean) AEGIS | [RFC 8645](lean/Standards/Rfc8645.lean) re-keying |
| **Random bits and keys** |  | [SP 800-90A Rev. 1](lean/Standards/Sp80090a.lean) DRBGs | [SP 800-90B](lean/Standards/Sp80090b.lean) entropy sources<br>[SP 800-90C](lean/Standards/Sp80090c.lean) RBG constructions (D)<br>[SP 800-133 Rev. 2](lean/Standards/Sp800133.lean) key generation (D)<br>[RFC 8937](lean/Standards/Rfc8937.lean) randomness wrapper (D) |
| **Curves, RSA, signatures** | [SP 800-186](lean/Standards/Sp800186.lean) elliptic curves<br>[SEC 1](lean/Standards/Sec1.lean) ECDH, ECMQV, ECDSA, ECIES<br>[FIPS 186-5](lean/Standards/Fips186.lean) RSA, ECDSA, EdDSA, primes<br>[RFC 6979](lean/Standards/Rfc6979.lean) deterministic DSA and ECDSA<br>[RFC 8032](lean/Standards/Rfc8032.lean) Ed25519, Ed448<br>[RFC 8017](lean/Standards/Rfc8017.lean) PKCS #1 |  |  |
| **Key establishment** | [RFC 7748](lean/Standards/Rfc7748.lean) X25519, X448<br>[SP 800-56A Rev. 3](lean/Standards/Sp80056a.lean) Diffie-Hellman and MQV schemes<br>[RFC 3526](lean/Standards/Rfc3526.lean) MODP groups<br>[RFC 7919](lean/Standards/Rfc7919.lean) FFDHE groups | [SP 800-56B Rev. 2](lean/Standards/Sp80056b.lean) RSA key establishment |  |
| **Post-quantum schemes** | [FIPS 203](lean/Standards/Fips203.lean) ML-KEM<br>[FIPS 204](lean/Standards/Fips204.lean) ML-DSA | [FIPS 205](lean/Standards/Fips205.lean) SLH-DSA<br>[RFC 8391](lean/Standards/Rfc8391.lean) XMSS<br>[RFC 8554](lean/Standards/Rfc8554.lean) LMS, HSS<br>[RFC 9858](lean/Standards/Rfc9858.lean) more parameter sets for LMS | [SP 800-208](lean/Standards/Sp800208.lean) stateful hash-based signatures<br>[SP 800-227](lean/Standards/Sp800227.lean) use of KEMs |
| **Parts of protocols** |  | [RFC 9180](lean/Standards/Rfc9180.lean) HPKE<br>[RFC 9380](lean/Standards/Rfc9380.lean) hashing to curves<br>[RFC 9496](lean/Standards/Rfc9496.lean) ristretto255, decaf448<br>[RFC 9497](lean/Standards/Rfc9497.lean) OPRFs<br>[RFC 9474](lean/Standards/Rfc9474.lean) blind RSA<br>[RFC 9591](lean/Standards/Rfc9591.lean) FROST | [RFC 9381](lean/Standards/Rfc9381.lean) VRFs<br>[RFC 9578](lean/Standards/Rfc9578.lean) Privacy Pass issuance<br>[RFC 9382](lean/Standards/Rfc9382.lean) SPAKE2<br>[RFC 9383](lean/Standards/Rfc9383.lean) SPAKE2+<br>[RFC 9807](lean/Standards/Rfc9807.lean) OPAQUE<br>[RFC 7664](lean/Standards/Rfc7664.lean) Dragonfly |
| **Transport, messaging** |  | [RFC 9846](lean/Standards/Rfc9846.lean) TLS 1.3<br>[RFC 9001](lean/Standards/Rfc9001.lean) QUIC packet protection<br>[RFC 9420](lean/Standards/Rfc9420.lean) MLS<br>[RFC 9605](lean/Standards/Rfc9605.lean) SFrame | [RFC 10024](lean/Standards/Rfc10024.lean) hybrid groups for TLS 1.3<br>[RFC 9458](lean/Standards/Rfc9458.lean) Oblivious HTTP |
| **Formats** |  | [RFC 4648](lean/Standards/Rfc4648.lean) base16, base32, base64<br>[RFC 7515](lean/Standards/Rfc7515.lean) JWS<br>[RFC 7516](lean/Standards/Rfc7516.lean) JWE<br>[RFC 7518](lean/Standards/Rfc7518.lean) JWA<br>[RFC 8037](lean/Standards/Rfc8037.lean) X25519, X448, EdDSA in JOSE<br>[X.690](lean/Standards/X690.lean) DER<br>[RFC 5480](lean/Standards/Rfc5480.lean) elliptic curve keys in X.509<br>[RFC 8410](lean/Standards/Rfc8410.lean) EdDSA, X25519, X448 in X.509<br>[RFC 9881](lean/Standards/Rfc9881.lean) ML-DSA in X.509<br>[RFC 9909](lean/Standards/Rfc9909.lean) SLH-DSA in X.509<br>[RFC 9935](lean/Standards/Rfc9935.lean) ML-KEM in X.509 |  |

<!-- end -->

The library takes documents that define computations. For TLS, QUIC and X.509 it has key schedules, record and packet protection, signatures and encodings, but no state machines or processing of certificates. Withdrawn algorithms, DES and MD5 among them, enter only as arguments of the schemes that use them. [DOCUMENTS.md](DOCUMENTS.md#scope) marks the boundary.

## Checking

    ./check.sh quick           # build, audit, clause tables and short vectors, without Mathlib
    ./check.sh one Fips203     # one document with its theorems, all vectors and any second text
    ./check.sh full            # all documents, two more proof checkers and references
    ./check.sh mutants Fips203

[REQUIREMENTS.md](REQUIREMENTS.md) lists what these need, and [SOUNDNESS.md](SOUNDNESS.md#running-the-checks) what they do. The definitions of a document such as FIPS 203 are in [lean/Standards/Fips203.lean](lean/Standards/Fips203.lean), with its clause table, lemmas and twins in [the folder of that name](lean/Standards/Fips203/). Its theorems over Mathlib are in [theorems](theorems/Theorems/), its vectors in [vectors](vectors/Fips203/), and the operations that these call in [lean/Run](lean/Run/).
