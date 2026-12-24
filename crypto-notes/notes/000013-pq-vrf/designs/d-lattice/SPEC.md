# The lattice VRF: specification

The lattice VRF is a VRF from module-LWE, whose verifier expands one short response into 128 by means of the public key. [README.md](README.md) explains the design, and is best read first. [proofs.md](proofs.md) proves it, and [lean/Vrf/Lattice/Spec](../../lean/Vrf/Lattice/Spec/Scheme.lean) is this file in Lean, with the hash as an oracle.

This file fixes every byte. Sections 1 to 6 are needed to interoperate. Section 7 fixes the prover too, so that proofs can be compared with vectors.json.

## 1. Notation and parameters

R is Z[X]/(X^256 + 1), and f[n] is the coefficient of X^n in f. Vectors over R are listed element by element, and each element from f[0] to f[255]. Matrices are listed row by row. Indices start at 0, except for layers and digits. Floors and remainders act on each coefficient. A quotient such as y²/2ν divides by the whole product. A floor rounds towards −∞, and "mod q" gives a result in [0, q).

All integers are little-endian. LE_n(a) is the integer a in n bytes. Pack_L(a_0, …, a_(n−1)) is the integer Σ a_i·2^(Li) in nL/8 bytes, which is always a whole number.

| Parameter | Category 1 | Category 3 | Category 5 |
|-|-|-|-|
| Hash | SHAKE128 | SHAKE256 | SHAKE256 |
| Tests T | 128 | 192 | 256 |
| Ranks n_0; n_1; n_2 = … = n_5; n_6 | 3; 4; 9; 36 | 4; 6; 14; 48 | 6; 8; 17; 63 |
| Weight of s_0 | 512 | 512 | 576 |
| Layer 1: q_1, base B, digits ℓ | 2^15, 4, 6 | 2^14, 4, 6 | 2^16, 4, 7 |
| Layer 2: q_2, base B, digits ℓ | 2^20, 16, 4 | 2^22, 16, 4 | 2^23, 32, 4 |
| Mask factors λ_1, λ_2 | 5, 10 | 4, 14 | 7, 19 |
| Hint steps δ_1, δ_2 | 24, 48 | 24, 84 | 36, 100 |
| Prime q = q_3 = … = q_7 | 2^48 − 5·2^27 + 1 | 2^52 − 15·2^29 + 1 | 2^52 − 15·2^29 + 1 |
| Scale Δ | 2^25 | 2^27 | 2^27 |
| Radices r of layers 3 to 6 | 4, 4, 4, 2 | 4, 4, 4, 4 | 4, 4, 4, 4 |
| Binding rows; bytes of a binding cell | 8; 3 | 10; 4 | 13; 4 |
| Value modulus Q | 2^200 | 2^256 | 2^328 |
| Scalars m; bits β of each; G | 4; 34; 2^13 | 8; 25; 2^15 | 8; 33; 2^15 |
| Variance σ²; κ; bound Z | 1,450; 230; 190 | 2,188; 370; 234 | 1,830; 322; 214 |
| μ | 1 + 2^-7 | 1 + 2^-8 | 1 + 2^-8 |
| Bytes of the body; of the longest claim | 852; 99 | 1,256; 254 | 1,672; 326 |
| Bytes of the public key | 323,328 | 671,232 | 859,136 |

Always J = 45,045 and p = (q − 1)/Δ. A secret key is a seed of 32 uniform bytes. It must serve only one category.

## 2. Streams

XOF(tag, data) is the hash's output on

> "FanOutVRF" ‖ LE_1(category) ‖ LE_1(tag) ‖ data,

read as a stream of bytes. The name is nine ASCII bytes. For a public key pk and an input x of fewer than 2^64 bytes, put

> H(tag, data) = XOF(3, pk ‖ LE_8(length of x in bytes) ‖ x ‖ LE_1(tag) ‖ data).

An implementation should keep the sponge's state after pk. Successive draws continue the same stream.

- **Uniform(M).** Let L be the bit length of M − 1. Read ⌈L/8⌉ bytes as an integer, and keep its low L bits. Repeat until the result is below M. An implementation may stop after 2^21 bytes of a stream, or 2^24 at categories 3 and 5, and return 0. For each stream this happens with probability at most 2^-3000 ([Streams.lean](../../lean/Vrf/Lattice/Statement/Streams.lean)).
- **Ternary** is (Uniform(255) mod 3) − 1.
- **Fixed weight** w on n coefficients. For i = n down to 1, read 24 bytes as an integer u. If ⌊⌊u/2⌋·i/2^191⌋ < w, the next coefficient is (−1)^u, and w falls by one. Otherwise it is 0.

## 3. Keys

Layer i ≤ 6 has ℓ·n_i rows if i ≤ 2, and r·n_i rows otherwise. They form *blocks* of n_i consecutive rows. Layer 7 is the binding rows. The matrix A_i has those rows and n_(i−1) columns, and its coefficients are Uniform(q_i).

- For i ≤ 6 they come from XOF(0, LE_1(i)), and serve all keys.
- **A_7 comes from XOF(2, the encodings of t_1 ‖ … ‖ t_6).**

Layer i = 3, …, 6 has the *stride* τ = 4^(i−3). For a < r, *part a* of an element f is P_a(f), where

> P_a(f)[n] = f[n + aτ] if ⌊n/τ⌋ mod r = 0, and 0 otherwise.

So f = Σ X^(aτ)·P_a(f).

**KeyGen(seed).** From XOF(1, seed) draw s_0 with fixed weight over all its 256·n_0 coefficients, then Ternary s_1, …, s_6, and then Ternary e_1, …, e_7. Here s_i has n_i elements, and e_i has one for each row of layer i. Put k = s_6, and

> t_i = M_i + e_i − A_i·s_(i−1) mod q_i.

| Layer | The blocks of the message M_i, in order |
|-|-|
| 1, 2 | (q_i/B^d)·s_i, for d = 1, …, ℓ |
| 3 to 6 | Δ·P_a(s_i), for a = 0, …, r − 1 |
| 7 | zero |

Each t_i is encoded by Pack_L, where L is the bit length of q_i − 1. The public key is these seven strings in order. Key generation never restarts.

## 4. The function and the claim

From H(0, empty) draw b ∈ R^(n_6), with coefficients Uniform(Q). For z ∈ R^(n_6), let Dot(z) be coefficients 0 to m − 1 of Σ b_l·z_l, mod Q.

For m integers w, **Out(w)** is the first 32 bytes of H(2, Pack_β(⌊2^β·(J·w mod Q)/Q⌋)).

**Evaluate(seed, x)** is Out(Dot(k)), with the seed's own pk in H.

A *claim* of n bytes has P = 8n/m places, and the *unit* U = Q/2^P. It is Pack_P of m integers a in [0, 2^P), and stands for the *centres* v = a·U + U/2. It is **clear** if every centre has

> ⌊2^β·J·(v − G·U)/Q⌋ = ⌊2^β·J·(v + G·U)/Q⌋,

as integers, with no reduction.

## 5. Expansion

A *response* is (c, z), where c ∈ R has degree below T and z ∈ R^(n_0).

### Stretch(c, z): layers 1 and 2

For i = 1 and then i = 2, with that layer's B and ℓ:

1. Let φ_1, …, φ_ℓ be the blocks of c·t_i + A_i·z. Let y be the zero vector of R^(n_i).
2. For d = 1, …, ℓ, add B^(d−1)·(Cut((φ_d − (q_i/B^d)·y) mod q_i, q_i/B) mod B) to y.
3. Replace z by y − B^ℓ·Cut(y, B^ℓ).

Return z, whose coefficients may be negative. Each call of Cut runs through a whole vector, in the order of section 1. On one coefficient u, Cut(u, W) has two forms.

- **With masks** (the prover) it is ⌊(u − mask)/W⌋, using the next of that layer's 256·n_i·(ℓ + 1) masks.
- **With hints** (the verifier). Put ρ = u mod W. The *bucket* is ⌊min(ρ, W − 1 − ρ)/δ_i⌋. If it is below 32, read a *hint* of 0 or 1 under that bucket's table; otherwise the hint is 0. Return ⌊u/W⌋ − hint if ρ < W/2, and ⌊u/W⌋ + hint otherwise.

### Fan(c, z): layers 3 to 6

Before the layer of stride τ there are τ vectors z_0, …, z_(τ−1). At first z_0 is the result of Stretch. For each j < τ:

1. Put c^(j) = Σ_n c[j + nτ]·X^(nτ).
2. Put φ = c^(j)·t_i + A_i·z_j mod q, and let ζ_0, …, ζ_(r−1) be the blocks of ⌊φ/Δ⌋. Their coefficients lie in [0, p], with p included.
3. For each d < r, the new vector numbered j + dτ is Σ_a X^(aτ)·P_d(ζ_a).

Step 3 only moves coefficients. After layer 6, keep z_0, …, z_(T−1), which lie in R^(n_6).

### The first message

For each test j < T, put

> φ_j = c[j]·t_7 + A_7·z_j mod q, and ψ_j = Dot(z_j) − c[j]·v mod Q.

The first message is the concatenation of

1. LE_2(length of the claim in bytes) and the claim;
2. for j = 0, …, T − 1, the coefficients of ⌊φ_j/Δ⌋, which are the *binding cells*, each in 3 or 4 bytes as section 1 says;
3. for j = 0, …, T − 1, the m numbers ψ_j − (ψ_j mod G·U), which are the *value cells*, each in log₂(Q)/8 bytes.

The **challenge** is the first T/8 bytes of H(1, first message). Its bit j is bit j mod 8 of byte ⌊j/8⌋, counted from the least significant.

## 6. Verification

A proof is a *body* of fixed length, followed by a claim. The claim is all the remaining bytes, so the proof's length must be known.

**Tables.** A table gives each symbol s a frequency f(s), and these sum to 2^16. Let F(s) be the sum of the frequencies of the smaller symbols.

- The table for variance ν and bound C has the symbols −C, …, C. With g(s) = exp(−s²/2ν), put f(s) = 1 + ⌊(2^16 − 2C − 1)·g(s)/Σg⌋, where the sum is over those symbols. Then raise f(0) until the total is 2^16. Double precision gives these floors exactly. [Tables.lean](../../lean/Vrf/Lattice/Exec/Tables.lean) lists these tables and those of Gauss in section 7.
- In buckets 0 to 31, a hint of 1 has the frequencies below, and a hint of 0 has the rest.

> 31135, 27894, 24729, 21684, 18801, 16114, 13648, 11420, 9437, 7701, 6205, 4934, 3872, 2999, 2291, 1726, 1283, 941, 680, 485, 341, 236, 161, 108, 72, 47, 30, 19, 12, 7, 5, 3

**Reading a symbol** from an integer M. Find the s with F(s) ≤ M mod 2^16 < F(s) + f(s). Replace M by ⌊M/2^16⌋·f(s) + (M mod 2^16) − F(s).

**Verify(pk, x, proof).** Refuse if any check fails.

1. Check the length of pk, and that the coefficients of each t_i are below q_i.
2. Check that the claim has at least one byte, is no longer than section 1 allows, and is clear.
3. Let M be the body, as an integer. Read c[0], …, c[T − 1] with variance σ²/κ and bound 8. Read the coefficients of z with variance σ² and bound Z.
4. Run Stretch, reading the hints from M. Check that M is now 0.
5. Run Fan, and compute the challenge. Check that c[j] mod 2 is its bit j, for every j < T.
6. Return Out(v).

There is no norm test and no guard test. **The body's length and the bound 8 are part of the proof of uniqueness.** A verifier that accepts responses in some other encoding is not covered.

## 7. Proving

**Gauss(ν).** Let the integer y have probability proportional to exp(−y²/2ν), and put θ_i = ⌊2^127·Pr[|y| ≥ i]⌋ for i ≥ 1. Read 16 bytes as an integer u. Return (−1)^u times the number of i with ⌊u/2⌋ < θ_i.

**States.** A *state* is (c, z, m_1, m_2), where m_i lists the masks of layer i as a vector over R. The *move* has the same shape:

> V = (1, s_0, (e_1, s_1), (e_2, s_2)).

Put Λ_i = 1 + λ_i² and S = σ²·Λ_1·Λ_2. The product ⟨y, y′⟩ of two states sums the products of corresponding coefficients, with the weights κΛ_1Λ_2, Λ_1Λ_2, Λ_2 and Λ_1 on the four parts. Put N = ⟨V, V⟩.

**Prove(seed, x, rnd).** The 32 bytes rnd should be fresh. Zeros are safe if there are no faults. The pk used must be the seed's own.

Put w = Dot(k). The claim is Pack_P(⌊w/U⌋) for the least n ≥ 1 at which that is clear; fail if there is none up to the longest claim. Then make attempts a = 0, 1, …, 4095, each with the stream H(3, seed ‖ rnd ‖ LE_2(a)). Fail if all are dropped.

1. **Draw** a state y. In order, each of c[0], …, c[T − 1] is 2·Gauss(σ²/4κ), each coefficient of z is Gauss(σ²), and each mask of layer i is Gauss(σ²) + λ_i·Gauss(σ²), with the left term drawn first.
2. **Commit.** Compute the challenge of y, using its masks in Stretch.
3. **Walk.** For j = 0, …, T − 1, read 16 bytes as an integer, and let u be that times μ/2^128. If bit j of the challenge is 0, go on to the next j. Otherwise put

   > I = ⟨y, X^j·V⟩, g(n) = exp(−(n²N + 2n|I|)/2S),
   >
   > away = g(1) − g(2) + … − g(24),
   >
   > back = g(−1) − g(−2) + … − g(−24) if −N ≤ I < N, and 1 − away otherwise.

   Let ε be 1 if I ≥ 0, and −1 otherwise. If u < away, add ε·X^j·V to y. If away ≤ u < away + back, subtract it. Otherwise drop the attempt. The three numbers must be right to within 2^-114.
4. **Bound.** Drop the attempt if a coefficient of c exceeds 8 in size, or one of z exceeds Z.
5. **Guard.** Expand the new y, with its masks. Let h(j, τ) count the odd coefficients c[n] with n ≡ j modulo τ. Say that a number *keeps h from the ends of W* if it lies in [h, W − h). Drop the attempt unless all of the following hold, in every coefficient.
   - In step 2 of Fan, φ mod Δ keeps h(j, τ) from the ends of Δ.
   - In step 3 of Fan, the new vector j′ keeps h(j′, rτ) from the ends of p, even if j′ ≥ T.
   - φ_j mod Δ keeps c[j] mod 2 from the ends of Δ.
   - ψ_j mod G·U keeps (c[j] mod 2)·U/2 from the ends of G·U.
6. **Code.** Find the hints that make the two forms of Cut agree, or drop the attempt if there are none. List the symbols in the verifier's order. Start from the integer 0, and for each symbol s from last to first replace the integer M by ⌊M/f(s)⌋·2^16 + (M mod f(s)) + F(s). If the result fits the body, return the body and the claim. Otherwise drop the attempt.

### Rules that protect the key

- **Do not replace step 5 by a trial verification.** Whether an unguarded proof verifies depends on the secrets.
- **An attempt that is dropped in steps 3 to 5 must stay secret,** although it may be shown which of these three steps dropped it. Where in the walk, or at which bound or guard, may not be shown. The proof of pseudorandomness simulates only which step it was, and rejected walks are measurably biased along the secret (README.md, section 3).
- **Never walk twice from one state.** The two ends would differ by a known multiple of the secret move V, as with a reused Schnorr nonce.
- **Never show more of w than the shortest clear claim.** The value w has no noise, so Theorem 4 relies on its low places staying hidden.

### Constant time

Only these may affect branches or addresses: the public key, x, the claim, which draws of Uniform(255) were repeated, the verdicts of steps 3, 4 and 5, and a state that has passed step 5. So the coder need not be constant time.

Everything else is straight-line integer arithmetic. Gauss scans its whole table, which has 497 entries at category 1. The walk makes all T steps, with a step of zero where the bit is 0, and gives one verdict at the end. Multiplying u and every g(n) by exp(−N/2S) keeps them within [0, 1], so 128-bit fractions suffice. An exponential is a product of constants, one for each bit of its integer argument. vrf.c does all this. The claim gives the output, so Prove need not hide the output from a timing attacker. Evaluate must.

## 8. Test vectors

vectors.json has, for each category, the seed 00 01 … 1f, digests of the tables and of intermediate values, and whole proofs. Proof i has the input of i bytes equal to i, and rnd of 32 bytes equal to i. A digest of numbers is SHA-256 of their decimal forms joined by commas. There c has 256 coefficients, Gc and Gz are the nonzero θ_i, and Fc and Fz are the F(s) followed by 2^16. The "matrices" are A_1 to A_6, and "refused" names the step that dropped each attempt. In "first_proof", "first_state" is attempt 0 as drawn, the later fields belong to the finished proof, and "responses" is the result of Fan. The "edges", which categories 3 and 5 lack, are proofs that an honest prover would not make, each with the output that a verifier must give, or null. cleanroom/more_vectors.json exercises checks that these vectors never trigger, among them the guard on ψ_j. tight_vectors.json has the form of vectors.json, for the set of section 9 of [proofs.md](proofs.md), with the seed 20 21 … 3f.

At category 1, for proof 0:

    SHA-256 of pk     a03fd61e1d0620a5f91b3c5765068080248e484cf38fa9c7e943315b8e5c3ead
    claim             817de84653d0316c00f45c2749bc71262f6ffd855fc1c99105fc399e13375fb6a7
    challenge         ef5954531f4ff7286470ef6505178c17
    SHA-256 of proof  b7172178fa1e6399074b607cdd3eda20c888d66b240b33d4603e5b15a6b5dacc
    output            e3b30e6936e6ae67e757c5d503c5885481deb81f5b2103954db5275371d3daca
