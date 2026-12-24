# Proofs for the lattice VRF

The theorems below show that the lattice VRF of [README.md](README.md) is unique (Theorem 1), unbiasable (2), complete (3) and pseudorandom (4), and that its proofs cannot be altered (5). The first two theorems follow by counting, and section 1 is the only section they use. Sections 2 to 4 set out the honest prover, which the remaining three theorems use. Theorems 4 and 5 are the only ones that assume module-LWE.

The *owner* of a key holds a 32-byte seed, from which it derives the public key pk. It runs Evaluate to get the output for an input x, and Prove to get a proof, which anyone can check with Verify. All of them read the output of one hash as a [stream of bytes](SPEC.md#2-streams). The hash is SHAKE128 at NIST category 1, the level of AES-128, and SHAKE256 at categories 3 and 5. XOF(i, data) is the stream for the data under a byte that names the category and a byte i that names the use, and the key's matrices and secrets are drawn from such streams. H(i, data) is a stream whose input also holds pk and x. With i = 0, 1, 2 and 3 it gives the vector that stands for the input, the challenge, the output and the prover's coins. Prove works by *attempts*. Each one takes its coins from the seed, its own number and 32 bytes rnd that the caller supplies, and it either yields the proof or is dropped. Prove makes at most 4,096 of them.

The notation is that of [SPEC.md](SPEC.md). Numbers are for category 1, and calc.py prints the main ones for all three categories. Write |x| for the largest size of a coefficient of x, centred if x is a residue. The hash is a random oracle. No digest ever stands in for a longer string, so collisions play no part in that model. The sponge's own limit is not counted: SHAKE128 has inner collisions at 2^128 calls, which category 1 allows. Against quantum calls to an ideal permutation, the bound on its distance from a random oracle is only about 2^-4 after 2^64 proofs (end of [section 6](#6-pseudorandomness)).

An attacker makes h classical hash queries, and h′ quantum ones in D rounds. Its *work* is W = (√h + 2√(h′D))², where h includes the honest parties' queries. Key search on AES-128 succeeds with probability about W/2^128. We use two standard facts, in the forms that [section 10](#10-the-search-and-hiding-bounds) proves.

- **Search.** If at each point of the oracle, for each setting of the other points, a fraction at most ε of the answers is lucky, the attacker finds a lucky answer with probability at most Wε.
- **Hiding.** Let two games differ only in the oracle. Suppose that in the second, given the attacker's view, each point differs with probability at most ε. Then the advantage is at most √(Wε), and at most Wε for a classical attacker. The oracles may change with the classical history. If the games also differ after some classical event, add its probability in the second game.

**In Lean.** Each lemma and theorem of sections 1 to 9 is proved in [lean/Vrf/Lattice](../../lean/Vrf/Lattice/Statement.lean) against both quantum and classical attackers, at categories 1, 3 and 5 and at the parameter set of [section 9](#9-a-set-with-2-128-a-request), a variant at category 1 with a longer key. The [model](../../lean/Vrf/Lattice/Spec/Scheme.lean) matches SPEC.md byte by byte, and an [executable form](../../lean/Vrf/Lattice/Exec/Statement.lean), proved to agree with it except where it gives up on a stream (2^-200 for each), [reproduces](../../lean/run/lattice-vectors.sh) vectors.json, tight_vectors.json and cleanroom/more_vectors.json. A single oracle call returns a full stream, cut off after 2^21 bytes (2^24 at categories 3 and 5). Drawing beyond that end returns 0; the chance of this is below 2^-3000, and it is counted. The model admits only inputs shorter than 2^64 bytes. Every theorem states which honest calls enter its W. [The index](../../lean/Vrf/Lattice/THEOREMS.md) also lists the theorems that test the statements: witnesses that their premises can be met, broken variants of the scheme for which they fail, and pins, which fix exact values.

## 1. Uniqueness and unbiasability

We first recall what the verifier computes. The ring is R = Z[X]/(X^256 + 1), and f[n] is the coefficient of X^n in f. The public key is a list of seven strings t_1, …, t_7, one for each [*layer*](SPEC.md#3-keys). In an honest key, layer i encrypts a message M_i under the secret s_(i−1), as t_i = M_i + e_i − A_i·s_(i−1) mod q_i. Here A_i is a public matrix, the noise e_i is ternary, and s_i is a ternary vector of n_i elements of R. The messages of the first six layers carry the next secret s_i, and the last secret, k = s_6, is the key of the function. Their matrices come from XOF(0, ·) and serve all keys. Layer 7 consists of eight *binding rows*, which encrypt zero under k, and A_7 is drawn from XOF(2, ·) at t_1, …, t_6. Layers 3 to 7 share a 48-bit prime modulus q. The scale of their roundings is Δ = 2^25, and p = (q − 1)/Δ.

The input is hashed by H(0, ·) to a vector b of the length of k, with coefficients uniform modulo Q = 2^200. For a vector z of the same length, [Dot(z)](SPEC.md#4-the-function-and-the-claim) is the list of the first four coefficients of Σ b_l·z_l modulo Q, which we call its *scalars*. The honest value is w = Dot(k). The *digits* of four numbers modulo Q are the top 34 bits of each. With J = 45,045, Evaluate hashes the digits of J·w by H(2, ·), and the output is the first 32 bytes. A *claim* of P binary places names, for each scalar, an interval whose length is the *unit* U = Q/2^P and whose centre is v. The honest claim gives the top P bits of each scalar of w. With G = 2^13, a claim is *clear* if ⌊2^34·J·(v − G·U)/Q⌋ = ⌊2^34·J·(v + G·U)/Q⌋ for every centre, so that every number within J·G·U of J·v has the same top 34 bits modulo Q as J·v.

A proof is a *body* of fixed length followed by a claim, which Verify requires to be clear. The body encodes a response (c, z), where c ∈ R has degree below 128 and z has n_0 elements, together with bits called *hints* that correct roundings. The verifier [expands the response](SPEC.md#5-expansion) in two stages. *Stretch* carries it through layers 1 and 2, and *Fan* through layers 3 to 6, where it splits into 128 vectors z_0, …, z_127 of the length of k. The pair (c[j], z_j) makes *test* j, for which the verifier computes φ_j = c[j]·t_7 + A_7·z_j mod q and ψ_j = Dot(z_j) − c[j]·v mod Q. The *binding cells* are the coefficients of ⌊φ_j/Δ⌋, and the *value cells* are the scalars of ψ_j rounded down to a multiple of G·U. The *first message* consists of the claim with its length and the cells of all 128 tests, and the challenge is the first 128 bits of H(1, first message). Verify requires c[j] mod 2 to be bit j of the challenge for every j, and then hashes the digits of J·v as Evaluate does those of J·w.

This section treats Stretch and Fan as an arbitrary map that is fixed by the first six layers. It uses only that the body has 6,816 bits, that |c| ≤ 8, and that each z_j lies in [0, p].

**Lemma 1.** <sup>[Lean](../../lean/Vrf/Math/Torus/Statement.lean)</sup> Let x be a nonzero vector over R with |x| ≤ X, and let a be uniform modulo q. Then |a·x| ≤ E with probability at most 2·((2E + 35X)/q)^256.

*Proof.* Take an entry x_l ≠ 0, and add to a_l a real element f with coefficients uniform in [−1/2, 1/2). Multiplication by x_l is a nonsingular integer matrix, so a·x + f·x_l is uniform on the torus (ℝ/qℤ)^256. Each coefficient of f·x_l is subgaussian with variance at most 256X²/12. So |f·x_l| ≤ 17.5X with probability over 1/2, independently of a. If both events hold, the uniform point lies in a cube of side 2E + 35X. ∎

Fix any strings as t_1, …, t_6. Each body then determines the 128 pairs (c[j], z_j), without reference to A_7, t_7, the input or the claim. A *difference* (c̄, z̄) is the difference of two bodies' pairs at one index j, where c̄ is odd. So |c̄| ≤ 15, and c̄ divides J = lcm(1, 3, …, 15). The difference *fits* if |c̄·t_7 + A_7·z̄| < Δ.

**Lemma 2 (binding by length).** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Binding.lean)</sup> Except for a 2^-2751 fraction of matrices A_7, the following holds for every t_7. All differences that fit have the same ratio z̄/c̄.

*Proof.* For two differences put x = c̄·z̄′ − c̄′·z̄. There are at most 128²·2^(4·6816) such vectors, all fixed before A_7, and |x| ≤ 30p. If both differences fit, then t_7 cancels and |A_7·x| ≤ 30Δ. By Lemma 1, a nonzero x passes each of the eight rows with probability below 2^-3753. ∎

Let K be J times that ratio, or zero if no difference fits. It is a vector of integers that depends on pk alone. The *true digits* of (pk, x) are the top 34 bits of each scalar of Dot(K), and the *true output* is H(2, true digits).

**Theorem 1 (uniqueness).** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Unique.lean)</sup> An attacker of unbounded time and of work W, who chooses keys and inputs, gets any output but the true one accepted with probability at most W·2^-128.

*Proof.* Call an answer of XOF(2, ·) lucky if it is an exception to Lemma 2, and suppose that the key's is not.

Take a first message with a clear claim. Suppose that two bodies both lead to it, and that their c differ modulo 2 at some index. They have the same binding cells, so their difference there fits, and J·z̄ = c̄·K. They have the same value cells, so Dot(z̄) − c̄·v is within G·U of zero modulo Q. Multiply by the integer J/c̄. Then Dot(K) is within J·G·U of J·v modulo Q. The claim is clear, so it gives the true digits.

Hence a first message with other digits can answer at most one challenge, which is determined without H(1, ·). Call that challenge lucky, and apply the search bound. ∎

The Lean statement (`Vrf.Lattice.theorem1`) lets the attacker submit a list of triples of key, input and proof, and W counts two of the verifier's hash calls for each triple. `Vrf.Lattice.honestKeys` also covers the case of an honest key, whose seed the attacker may know or choose: any output other than that of Evaluate is accepted with probability at most W·2^-128. It requires a second count of the same kind, taken over differences with z̄ ≠ c̄·k. [Its W](../../lean/Vrf/Lattice/Statement/Lies.lean) counts one call for each key, 4,096 for each request to the owner, and two of the verifier's.

**Theorem 2 (unbiasability).** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Unique.lean)</sup> The true outputs of distinct pairs (pk, x) are independent and uniform, whatever the strings pk of the key's length. Further:

- an owner who chooses keys and inputs gets an output accepted in a fixed set of density ε with probability at most Wε;
- if distinct keys are fixed before an input of min-entropy γ, drawn independently of the oracle, compare their owners with owners who get independent uniform strings and may withhold any of them. The chance of any wanted pattern of outputs is larger by at most √(W·2^-γ) plus the error of Theorem 1.

*Proof.* The true digits do not depend on H(2, ·), and each pair has its own point of that oracle. An accepted output is read at a point of H(2, ·) that names (pk, x), whatever its digits, so the first part is the search bound. For the second, Theorem 1 makes each accepted output the true one. Then answer H(2, ·) on that input from an independent table until the input is revealed, and apply the hiding bound. ∎

The Lean form of this theorem (`Vrf.Lattice.theorem2`) allows the set to depend on the key and the input, and there W counts one of the verifier's hash calls. In the second part, each key may receive its own input, provided that no string appears among the inputs with probability above 2^-γ, and the error of Theorem 1 counts two calls for each key.

A malformed key can therefore only withhold outputs, or let others predict them. The definition of unbiasability is given in ePrint 2024/435.

## 2. Moves keep the first message

The [prover](SPEC.md#7-proving) works on *states*. A state y = (c, z, m_1, m_2) is a response together with the *masks* m_1 and m_2, which are Gaussian numbers, one for each rounding of layer 1 or 2. The *move* V = (1, s_0, (e_1, s_1), (e_2, s_2)) is a secret vector of the same shape. An attempt draws a state with even c and computes its first message and challenge. The *walk* then takes j = 0, …, 127 in turn. Where bit j of the challenge is 1, it adds X^j·V to the state, subtracts it or drops the attempt, with the chances that section 3 gives.

In layer i of Stretch, the message M_i has the ℓ blocks (q_i/B^d)·s_i for d = 1, …, ℓ, where the base B and the number ℓ are constants of the layer. Let φ_1, …, φ_ℓ be the corresponding blocks of c·t_i + A_i·z. The layer builds its result digit by digit in base B, in a running vector that starts at zero, and it makes every rounding with the function *Cut*. The prover's form is Cut(u, W) = ⌊(u − mask)/W⌋, with the layer's next mask. The W of a Cut is its divisor, and not the attacker's work. To get digit d, subtract (q_i/B^d) times the running vector from φ_d modulo q_i, apply Cut with the divisor q_i/B, and reduce modulo B. The running vector gains B^(d−1) times the digit. After the last digit, it loses B^ℓ times its own Cut with the divisor B^ℓ, and the result is the z of the next layer. The verifier has no masks. It takes ⌊u/W⌋, and corrects it by a hint of 0 or 1 from the body if u mod W or W − 1 − (u mod W) is below 32δ_i, where δ_i is another constant of the layer.

From here on the key is honest. Let y′ = y + γ·V, where y has even c and γ has coefficients in {0, ±1}. Then γ[j] ≠ 0 exactly where c′[j] is odd. The walk produces such a pair.

**Lemma 3.** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Moves.lean)</sup> With masks, Stretch(y′) = Stretch(y) + γ·s_2.

*Proof.* Suppose that the input of layer i gains γ·(1, s_(i−1)), and put η = γ·s_i. Then φ_d, less its masks, gains exactly (q_i/B^d)·η modulo q_i, because the masks gain the noise.

Suppose that before digit d the running vector has gained η − B^(d−1)·ξ for an integral ξ. This holds at d = 1, with ξ = η. The argument of Cut, less its masks, then gains (q_i/B)·ξ modulo q_i. So the digit gains ξ modulo B, and the statement holds for d + 1. At the end the vector has gained η − B^ℓ·ξ and the last masks have gained η, so the last Cut gains −ξ. The result gains η. ∎

Layer i of Fan has the *stride* τ = 4^(i−3) and splits by r, which is 4, 4, 4 and 2 in layers 3 to 6. *Part a* of an element f, written P_a(f), has the coefficient f[n + aτ] at each n where ⌊n/τ⌋ is a multiple of r, and 0 elsewhere. So f = Σ_a X^(aτ)·P_a(f), and block a of the message M_i is Δ·P_a(s_i). The layer receives τ vectors z_j, and in layer 3 the one vector is the result of Stretch. For each it puts c^(j) = Σ_n c[j + nτ]·X^(nτ) and φ = c^(j)·t_i + A_i·z_j mod q, and we define γ^(j) from γ in the same way. If ζ_0, …, ζ_(r−1) are the blocks of ⌊φ/Δ⌋, the new vector numbered j + dτ is Σ_a X^(aτ)·P_d(ζ_a), for each d < r.

The roundings after layer 2 have no masks. The prover instead drops an attempt unless the end of its walk passes the *guard*, which keeps these roundings away from their boundaries. Let h(j, τ) count the odd coefficients c[n] with n ≡ j modulo τ. The guard asks, in every coefficient, that φ mod Δ lies in [h, Δ − h) for h = h(j, τ), and that the new vector j′ lies in [h, p − h) for h = h(j′, rτ). Its last two conditions are that φ_j mod Δ lies in [h, Δ − h) for h = c[j] mod 2, and that ψ_j mod G·U lies in [h, G·U − h) for h = (c[j] mod 2)·U/2.

**Lemma 4.** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Moves.lean)</sup> If y′ passes the guard under a clear claim on w, then z′_j = z_j + γ[j]·k for every test, and y and y′ have the same first message.

*Proof.* Suppose that before layer i each z_j has gained γ^(j)·s_(i−1). Then block a of φ gains Δ·η + ε modulo q, where η = γ^(j)·P_a(s_i) and ε is γ^(j) times ternary noise. So |ε| ≤ h(j, τ).

Write γ^(j) = Σ_d X^(dτ)·γ_d, where γ_d is a polynomial in X^(rτ). It belongs to the new vector j + dτ. Multiplying by γ_d keeps the pattern of zeros in P_a(s_i). Hence P_d(η) = γ_d·P_a(s_i), and its size is at most h(j + dτ, rτ).

By the guard, subtracting ε from φ′ mod Δ stays within [0, Δ), and subtracting η from ⌊φ′/Δ⌋ stays within [0, p). So these are the remainder and quotient of φ, and the quotient has gained exactly η. The new vector gains Σ_a X^(aτ)·γ_d·P_a(s_i) = γ_d·s_i.

After layer 6 each γ_d is one integer. Then φ_j gains γ[j]·e_7, and ψ_j gains γ[j]·(w − v), where |w − v| ≤ U/2. The last two guards keep both within their cells. ∎

These bounds are worst-case bounds, and they rely on neither a noise heuristic nor a tail bound.

## 3. The walk

The product ⟨y, y′⟩ of two states sums the products of corresponding coefficients, with the factors κΛ_1Λ_2, Λ_1Λ_2, Λ_2 and Λ_1 on the four parts. Here Λ_i = 1 + λ_i², because a mask of layer i is drawn as one Gaussian of variance σ² plus λ_i times another, and σ², κ, λ_1 and λ_2 are [constants](SPEC.md#1-notation-and-parameters). Put S = σ²·Λ_1·Λ_2, and let N = ⟨V, V⟩ be the norm of the move.

Step j of the walk reads 16 bytes and scales them to a number u in [0, μ), where μ = 1 + 2^-7. If bit j of the challenge is 1, put I = ⟨y, X^j·V⟩ for the current state y, and g(n) = exp(−(n²N + 2n|I|)/2S). The number *away* is the series g(1) − g(2) + … − g(24). The number *back* is g(−1) − g(−2) + … − g(−24) if −N ≤ I < N, and 1 − away otherwise. If u < away, the walk adds X^j·V when I ≥ 0 and subtracts it when I < 0. If away ≤ u < away + back, it does the opposite. Otherwise it drops the attempt. SPEC.md asks that the three numbers u, away and back be right to within 2^-114.

Give a state the weight ρ(y) = exp(−⟨y, y⟩/2S). An *exact* prover draws states with even c by weight, and sums the walk's series to infinity. Call a key *short* if N ≤ S/α², where α = 1.190259…. The norm N is a constant plus independent bounded terms, so by a Chernoff bound a key is short except with probability 2^-134.

**Lemma 5.** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Laws.lean)</sup> Under a short key and a uniform challenge, the exact walk ends at each state y′ with probability

> 2^-128·μ^-(number of odd coefficients of c′)·ρ(y′)/ρ(states with even c).

This probability does not depend on the key. We use Gärtner's step (2024/2052, section 3.2).

*Proof.* Consider a step with bit 1, on a line of states in the direction X^j·V. The weights along it form a Gaussian of deviation at least α, and c[j] alternates between even and odd. Exactly one even point has −N ≤ I < N. Call it central. Give each edge of the line the alternating sum of the weights beyond it, as seen from the central point. Those weights decrease, so the sum is nonnegative.

The two edges at any other point add up to its weight. Those at the central point add up to its weight plus (odd − even), the difference between the line's two total weights. By Poisson summation that difference is at most 2α√(2π)·Σ exp(−π²α²n²/2) times the peak, with the sum over odd n > 0. The central weight is at least exp(−1/2α²) times the peak. The resulting ratio falls as α grows, and α was chosen to make it μ − 1.

The numbers "away" and "back" are the edges at the current point, divided by its weight. So their sum is at most μ, and each odd point receives exactly its own weight divided by μ. The step changes no other coefficient of c. Induction over j gives the formula. ∎

The prover of SPEC.md draws each Gaussian number with the sampler *Gauss*. It reads 16 bytes, takes one bit as the sign, and compares the rest with a table of the tail probabilities, scaled by 2^127 and rounded down.

**Lemma 6 (precision).** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Laws.lean)</sup> Under a short key, an attempt as specified is within statistical distance 2^-102.4 of an exact one.

*Proof.* A table has under 13.4σ entries, each right to 2^-127, and the tail beyond it weighs less than one such error. An attempt makes 38,272 draws.

A mask u + λu′ takes the value n with probability proportional to exp(−n²/2σ²Λ)·Σ_t exp(−(t − λn/Λ)²·Λ/2σ²). By Poisson summation, the second factor is constant up to a relative error of 2.1·exp(−2π²σ²/Λ), which is below 2^-400.

The deviation along a line is at most 1.4, so the terms after the 24th are below 2^-200. With the precision that SPEC.md asks for, each of the 128 steps errs by at most 2^-111.6. ∎

In Lean, `Vrf.Lattice.lemma6` assumes a short key whose s_0 has the number of nonzero coefficients that SPEC.md fixes (512 at category 1), as every generated key does, and covers every rule for the walk's steps that meets that precision. It counts half as much for a draw, and reaches 2^-103.1.

## 4. Responses stay unpredictable

**Lemma 7.** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Laws.lean)</sup> Fix the secrets, the noises and c. Draw the rest of a state twice, by weight. Over those draws and the matrices, each of the following has probability below 2^-1020: the two inputs of layer 1, or of layer 2, agree modulo 4; a given vector of Fan agrees; a given final z_j agrees modulo 4; the binding cells agree.

*Proof.* The difference x of a layer's two inputs is independent of its matrix A, and the two vectors φ differ by A·x.

The two draws of z, the inputs of layer 1, agree modulo 4 with probability about 4^-768. Modulo a power of two, every ideal of R is a power of (1 + X). So if x is nonzero modulo 4, the ideal that it generates contains 4, and each row of A·x is uniform on cosets of 4R. The first digits agree only if A·x lies within q_i/B of the masks' difference, which has probability at most 2/B for each coefficient. The output is congruent to the first digit modulo B. So the outputs of layer 1 agree modulo 4 with probability at most 2^-1024, and those of layer 2 agree with probability at most 8^-2304.

In the later layers x has a nonzero entry of size at most p, unless a mask exceeds 2^21. Its algebraic norm is at most (16p)^256 < q^145. So modulo q it generates a negacyclic code of dimension over 64, and any 64 consecutive coefficients of a row of A·x are uniform. Each new vector takes at least 16 of these from every row, and each floor agrees with probability at most 2/p. In layer 6 it takes 64 from each of 72 rows, and each agrees modulo 4 with probability below 0.51. The binding cells take 64 from each of eight rows. ∎

By Markov's inequality, except for a 2^-170 fraction of keys and oracles, **no value of an attempt's binding cells has probability above 2^-340.** Lean proves 2^-425, as in section 9, and a mean of at most 2^-510 over keys and oracles.

**Lemma 8.** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Smooth.lean)</sup> Take the coefficients of φ_1, …, φ_ℓ at two places of layer 1 or 2; or one coefficient of a later φ; or one scalar of Dot(z_j). Draw a state by weight, for a fixed c. On average over the matrices and b, their law is within 2^-400 of one that is uniform except in the low two bits, uniform, or uniform except in the low bit, respectively. This remains so if states are reweighted by any function into [0, 1] that does not depend on the matrix, or the vector b, that gives those coefficients.

*Proof.* This is the leftover hash lemma. A vector φ is A·(z − c·s) plus a constant. For a character χ, the mean over A of its squared bias is at most the chance that χ vanishes on A·x for every A. For the characters that the statement concerns, that needs x ≡ 0 modulo 4, or x = 0 when the modulus is q. So Lemma 7 applies. There are at most 2^200 characters. ∎

Lean's version (`Vrf.Lattice.lemma8`) states the law in layers 1 and 2 jointly with the masks that the layer has not yet read, which is the form that the proof of Theorem 3 needs when it bounds the length of the body.

## 5. Completeness

Prove takes the shortest claim on w that is clear, and fails if there is none up to the longest claim allowed, of 99 bytes. An attempt then has [six steps](SPEC.md#7-proving): it draws a state (1), computes the challenge (2), walks (3), checks the bounds (4), checks the guard (5) and writes the body (6). The end of the walk meets the *bounds* if |c| ≤ 8 and |z| ≤ 190.

The *code* of step 6 writes the body as one integer M. Its [*symbols*](SPEC.md#6-verification) are the coefficients of c and z and the hints. A fixed table gives each symbol s a frequency f(s) out of 2^16, and F(s) is the sum of the frequencies of the smaller symbols. One table serves c and one serves z, and the table of a hint depends on the argument of its Cut. *Writing* s replaces M by ⌊M/f(s)⌋·2^16 + (M mod f(s)) + F(s), and the *cost* of s is log₂(2^16/f(s)) bits. The prover starts from 0 and writes the symbols from last to first. The verifier *reads* them from first to last, and must end at 0. The attempt is dropped at this step if a hint is missing, which means that no hints make the verifier's Cut agree with the prover's, or if M overflows the body.

**Theorem 3.** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Complete.lean)</sup> Every proof that Prove returns is accepted, with the output of Evaluate. For any input, Prove fails with probability below 2^-132. For all but a 2^-132 share of keys and vectors b, each attempt succeeds with probability at least 0.17.

*Proof.* Reading a symbol inverts writing it, and the hints reproduce the masked floors. By Lemma 4 the verifier gets the prover's first message, and the walk has made c congruent to the challenge. A clear claim has the digits of J·w. This proves the first sentence.

The scalars w are uniform unless every element of k is divisible by (1 + X)^253, which has probability below 2^-5000. So the claim at P places is unclear with probability at most 4J(2G + 1)·2^(34−P). At the longest claim this is 2^-132.5.

Each attempt draws a fresh state. Given the earlier attempts, it repeats one of their first messages with probability below 2^-102, by Lemma 6 and the remark after Lemma 7, and otherwise meets a uniform challenge. So this error lowers each attempt's rate, and is not added to the total. By Lemmas 5 and 6 a walk survives with probability 0.608, and we know its end's law. That meets the bounds with probability over 0.919.

*The length.* Writing a symbol multiplies M + 2^16 by at most 2^16/f(s). So the body needs at most 16 bits more than the sum of the symbols' costs. Charge each Cut the greatest cost over the low two bits of its argument. By Lemma 8 these charges have known laws, and are uncorrelated with each other and with the cost of (c, z). Given the bounds, Cantelli's inequality then limits the chance of an overflow to 0.273, and some hint is missing with probability under 0.005. Also, c has more than 78 odd coefficients with probability under 0.0051. So with probability at least 0.919·(1 − 0.278) − 0.0051 > 0.658, the end meets the bounds, has hints that fit, and has at most 78 odd coefficients in c.

*The guard.* That event does not depend on the later matrices or on b. By Lemma 8, each odd coefficient of c adds at most

> Σ_i 512·n_i·(r/Δ + 1/p) + 4096/Δ + 4/G < 0.00721

to the expected number of failed guards, where the sum is over layers 3 to 6. A floor equal to p fails with no odd coefficient, which adds less than 2^-27. The lemma covers every shift of Dot(z_j), so it does not matter that the claim depends on b. Hence the guard passes with probability at least 0.43.

The errors of Lemma 8 total less than 10^-6, except with probability 2^-300. The product of the three chances exceeds 0.17, and 4,096 attempts all fail with probability below 2^-900. With a key that is not short, an input with no clear claim and the exceptions above, the total is below 2^-132. ∎

The true rate is 0.34 (*computed*) or 0.33 (*measured*, [time.out](time.out)). Even an attacker who knows the seed finds a failing input with probability at most W·2^-132. For this, take all points H(·) of one input as one point with a long answer, call it lucky if Prove fails under any of the 2^256 values of rnd, and apply the search bound. The exceptions of the key alone are fixed before the search, so W need not multiply them: the probability is also at most 2^-134 + W·2^-132 (`Vrf.Lattice.gapsSplit`, which has 2^-134.4 + W·2^-132.4). This matters at the other sets, where bad keys are the larger share (sections 8 and 9). The first term counts keys that are not short, keys with every element of k divisible by (1 + X)^253, and the 2^-170 fraction after Lemma 7. The second counts unclear claims, the 2^-300 of Lemma 8, and 4,096 failures under some rnd.

Lean (`Vrf.Lattice.failures`) bounds 4,096 failures by 2^-1129 for each short key outside the 2^-170 fraction and each b that has a clear claim and lies outside the 2^-300, and by 2^-1957, 2^-1136 and 2^-974 at categories 3 and 5 and at the set of section 9. In `Vrf.Lattice.theorem3` and `gapsSplit` W counts one call for each request and one more, and the rate is that of an exact attempt on a uniform challenge.

## 6. Pseudorandomness

The secrets s_1, …, s_6 and the noises are made from draws of Uniform(255), which reads a byte and repeats until the result is below 255. The *verdict* on an attempt says which of steps 3, 4 and 5 of Prove dropped it, if any did.

The attacker makes up to N_r ≤ 2^64 classical requests, each for an output or for a proof, in any order and with any rnd. With each proof it also gets what a constant-time prover may leak: the claim, which draws of Uniform(255) were repeated, the step of Prove (3, 4 or 5) at which each earlier attempt was dropped, and the end state of every attempt that passed the guard. The list cannot take in the scalars w: with them, 9,344 requests predict a fresh output by linear algebra modulo Q, except with probability 2^-128 ([Lean](../../lean/Vrf/Lattice/Witness/Scalars.lean)). In the *ideal* game, outputs are independent and uniform, and the oracle is set to match one only when its proof is requested. Let δ be the advantage in telling the two games apart. The advantage against pseudorandomness is at most 2δ, for any number of challenges, which N_r counts as requests.

The assumption is decisional module-LWE over R, with ternary noise and classical samples.

| Advantage | Rank | Modulus | Secret | Ring samples |
|-|-|-|-|-|
| ε_0 | 3 | 2^15 | ternary, of weight 512 | 24 |
| ε_1 | 4 | 2^20 | ternary | 36 |
| ε_2 | 9 | q | ternary | 72 |
| ε_k | 36 | Q′ = 2^144·q | ternary | 8, and four coefficients of each of M = 1,771,264 more |

The M samples of the last row are part of the security proof (step 6 below), and nothing forces their noise to be so narrow. Gaussian noise of deviation 3.2 would at most double the last term of Theorem 4, or quadruple it at the smaller Q′ below and in section 9. <sup>[Lean](../../lean/Vrf/Lattice/Statement/Wide.lean)</sup>

**Theorem 4 (QROM).** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Secrecy.lean)</sup> For the prover as specified, with its finite precision,

> δ ≤ ε_0 + ε_1 + 4ε_2 + ε_k + √(W·2^-135) + (N_r + 1)·2^-99.

For a classical attacker the root may be dropped, leaving W·2^-135. No reduction rewinds.

*Proof.*

1. **Coins.** Replace the streams that depend on the seed by private ones. By the hiding bound this costs √(W·2^-256). A repeated request gets the same answer. The draw of s_0 is within 2^-181 of uniform on its weight.
2. **Precision.** Stop unless the key is short and meets the remark after Lemma 7. Make the prover exact. Count attempts in the game of step 4, where challenges are uniform. There are at most 2^76, so counting them there adds under 2^-26 times the costs of steps 3 and 4. By Theorem 3 a request takes under six attempts on average, so by Lemma 6 making the prover exact costs N_r·2^-99.8. An input whose b falls in the 2^-300 of Theorem 3 may take 4,096. Except for a 2^-60 fraction of keys, such b are a 2^-240 fraction, so by the search bound they add at most N_r·2^-150 + W·2^-266.
3. **Fresh challenges.** Draw the starting states of all 2^76 possible attempts in advance, and call an attempt's binding cells its *tag*. The tags are distinct, except with probability 2^-188. Answer the attacker's queries under a tag from an independent table, until that attempt passes the guard. Of the other attempts, the attacker now learns only their verdicts. Stop at any verdict whose probability was below 2^-110, which costs under 2^-108 an attempt. A hidden tag then keeps 230 bits of min-entropy, so the hiding bound applies with ε = 2^-154.
4. **Simulation.** Each attempt now meets a uniform challenge. So by Lemma 5 we may draw its end directly. The bounds, the guard and the code are public functions of that end and the claim. If it passes the guard, then by Lemma 4 it gives the first message, and we set the challenge there to c mod 2. Drop the stops of steps 2 and 3. The proofs now use no secret but the claim.
5. **The key.** The secret s_0 and the noise e_1 now occur only in t_1. Make t_1 uniform, at a cost of ε_0. Then s_1 and e_2 occur only in t_2, and so on up to t_6. Each reduction puts its matrix into XOF(0, ·).
6. **The function.** Now k occurs only in t_7 and in the scalars w. We make all of these uniform, as shown below.
7. **The output.** Until an input's proof is requested, its digits are 136 uniform bits, since J is odd. The hiding bound on H(2, ·) gives the ideal game, at a cost of √(W·2^-136).

*Step 6* makes a sample for every input out of one fixed list, as Regev's encryption does; 2018/451 gives a tight QROM proof from LWE in the same spirit. Eight samples, reduced modulo q, give A_7 and t_7, and A_7 goes into XOF(2, ·) at the key's point. For each x, a private oracle picks a subset of the other M samples. Add them, add a uniform real number in [−1/2, 1/2) to each coefficient, multiply by Q/Q′ and take floors. Call the result (b, w̃), and let H(0, ·) return b.

A subset sum is a universal hash, and M exceeds its length in bits by at least 1,024. So b is within 2^-512 of uniform, and if the samples are uniform then so is (b, w̃). The hiding bound lets us ignore these distances (section 10, close samples). If the samples are real, w̃ − w is subgaussian, up to the floors. It exceeds E = 11,180·Q/Q′ with probability below 2^-149, and we call such an input lucky.

Call w̃ *fragile* if it has no clear claim, or if a scalar lies within E of a multiple of the unit of its shortest clear claim. Otherwise w has the same claim and the same digits. The reduction answers requests from w̃. It says "real" if it meets a fragile one, and otherwise repeats the attacker's answer. On real samples it plays the game exactly until then.

On uniform samples, a claim reaches P places with probability at most 2^(67.5−P). Its later places are still uniform, so it is then fragile with probability about 8E·2^P/Q. The product does not depend on P, and the sum over all lengths is below 2^-102. ∎

The Lean proof (`Vrf.Lattice.theorem4`) writes out the [simulator](../../lean/Vrf/Lattice/Statement/Simulator.lean) and the reductions, each with the circuit into which it turns a quantum attacker. In W, a request counts as two honest calls and the key as eight. The reductions for layers 3 to 5 draw on 36 samples, and the advantage ε_k is the larger of two, one for each sign of δ. Step 6 applies a [general theorem](../../lean/Vrf/Qrom/Statement/Rerand.lean) on such subset sums, and a grid that keeps b exactly uniform stands in for the real numbers. Steps 2 to 4 are a [general theorem](../../lean/Vrf/Aborts/Statement.lean) on Fiat–Shamir with aborts. That theorem sets a fresh challenge at every attempt through adaptive reprogramming (2020/1361; for signatures with aborts, see 2023/245 and 2023/246). It then hides the points of dropped attempts, on average over their three verdicts, so that no rare verdict needs a stop. `Vrf.Lattice.wideNoise` states the remark on Gaussian noise, with the same reductions and an E about four times as large. As Lean counts, that noise leaves the last term as stated at Q′ = 2^144·q and at its analogues in section 8.

**What the reductions cost.** Lean counts just their calls: one for each quantum query, or two in the last reduction, in the attacker's rounds. Their other costs follow. All of them have quantum access to a table of the proofs, as is customary, and draw the ends of walks from exact Gaussians. Without that access a reduction sorts the table with each round's queries, which passes over 2^127 entries at 2^64 proofs and D = 2^63, and we do not count this. Each simulates every requested proof, at about 2^40 gates a proof (*estimated*, [calc.out](calc.out)). Each answers queries to the hash from a private random oracle. The last reduction holds a second such oracle, for the subsets, and 392 GB of samples. A quantum-secure PRF can replace these oracles, at a cost of its advantage. That last reduction also computes H(0, ·) about 2^16.5 times more slowly than SHAKE does (*estimated*), which exceeds by two bits the [margin](README.md#3-the-design) of its LWE instance, the number of bits that [our estimator](../../model/lattice.md) leaves it over category 1. Q′, however, belongs to the proof rather than to the scheme. Setting Q′ = 2^132·q gives the instance 27 bits to spare ([calc.out](calc.out)) and turns the theorem's last term into (N_r + 1)·2^-90. Lean proves this case too. Below, the last reduction is called the slow reduction, and paying for it means taking this smaller Q′.

**What is not claimed.** The theorem leaves out requests in superposition. After 2^64 requests its last term is 2^-35, or 2^-26 once the slow reduction is paid for, and that term counts twice for pseudorandomness. Hence the theorem says nothing about smaller advantages. None of [our attacks](../../analysis/a-lattice.md) comes near that term, and a set in section 9 lowers it to 2^-65.

The theorem concerns a single key. A [hybrid argument](../../lean/Vrf/Lattice/Statement/Many.lean) extends pseudorandomness and Theorem 5 to n keys with no corruption, multiplying the bound by n. Its W also includes eight calls for every key and 8,193 for every request, and so after 2^64 requests the root is no smaller than 2^-29 for any key. Here N_r ≤ 2^64 counts the requests to all keys. Beside the lattice terms, and however little the attacker works, the bound on pseudorandomness then becomes [void](../../lean/Vrf/Lattice/Witness/Secrecy.lean) from 2^28 keys onwards, or from 2^34 against a classical attacker, and from 2^25 once the slow reduction is paid for. At W = 2^128 it is [void](../../lean/Vrf/Lattice/Witness/Void.lean) from 6 keys, or from 64 against a classical attacker. The lattice terms are summed over the keys too: if they are linear in cost and the slow reduction is paid for, one key's come to about 2^-7 at the cost of category 1, so their sum reaches 1 at about 2^7 keys (*computed*, [calc.out](calc.out)).

**The sponge.** Against quantum calls to an ideal permutation, Theorem 1 of [note 000012](../../../000012-pq-zcash/notes/quantum-proofs/sponge-quantum-indifferentiability.md) bounds SHAKE128's distance from a random oracle by about 2^-28 at 2^64 calls, and the bound is void from 2^83. Honest hashing counts too. That theorem charges 2k − 1 calls for a hash that runs through k blocks, and every call of H absorbs pk again. So a proof on a short input costs about 2^16 calls, and after 2^64 proofs the bound is only about 2^-4 (calc.py, and [in Lean](../../lean/Vrf/Lattice/Witness/Sponge.lean) from the theorem's formula). The theorem charges a game's dearest run, so the game must stop once its attempts pass a set total. The mean is 2.97 for each proof (*computed*) or 3.01 (*measured*, [time.out](time.out)), and a stop at 3.2 gives 2^-3.75. At the six that Theorem 3 allows the bound is 2^-2.5. A game can keep the answers that it has, so the matrices count only once, and verifying an honest proof adds nothing. At categories 3 and 5 the bound after 2^64 proofs is about 2^-130 or 2^-129, if no hash of smaller capacity shares the permutation.

## 7. Proofs cannot be altered

**Theorem 5.** <sup>[Lean](../../lean/Vrf/Lattice/Statement/Secrecy.lean)</sup> The attacker of section 6 makes an accepted pair of input and proof, other than those that it was given, with probability at most W·2^-128 plus the bound of Theorem 4.

*Proof.* The event can be tested, so go to the game after step 6. There the whole key is uniform. Two bodies with different c differ by a nonzero multiple of t_7 in some test, so they have the same binding cells with probability at most (2/p)^2048. There are only 2^13632 pairs. So each first message answers at most one challenge, and the search bound covers all that the simulator did not program.

Now fix one of the simulator's end states that passed the guard. Except with probability below 2^-140, its c has a coefficient that 4 does not divide, and each mask is smaller than the divisor of its Cut. We show that a body with the same binding cells must be its encoding, so that there is none if the state was dropped at the code. As above, it has the same c. Suppose that the two inputs of some layer differ, by x.

- *Layer 1.* The ideal of c contains 4, and t_1 is uniform. So A_1 is still uniform given A_1 mod 4 and the state's φ. As |x| < 2^9, each row of A_1·x is then uniform on cosets of 2^11·R. Equal outputs need equal digits. So each of 6,144 coefficients must fall in a given interval of length q_1/B + 64δ_1, which has probability at most 10/32. The total is below 2^-10300.
- *Layer 2.* Here |x| < 2^14, and each of 9,216 coefficients passes with probability at most 1/8.
- *Later layers and the binding rows.* As in Lemma 7, the outputs agree with probability at most (2/p)^512 < 2^-11200.

These bounds survive a union over 2^6816 bodies and 2^76 states. The exceptions total at most 2^-128 a request, which the honest calls in W pay for. So every layer has the same input in both. That fixes z and every hint. Reading a symbol is invertible and must end at 0, so it fixes the body. The input and the claim are part of the programmed point. ∎

In Lean (`Vrf.Lattice.theorem5`), the reductions are those of Theorem 4, run on the attacker together with the test of its pair, so W also counts the ten calls that the verifier makes.

Of course, the owner can produce many proofs for the same output.

## 8. Categories 3 and 5

Only constants change. Lemma 2 has 2^-2449 or 2^-1934, and Lemma 6 has 2^-101, or 2^-102 as Lean counts. Theorems 1 and 5 have 2^-192 or 2^-256, and the root in Theorem 4 has 2^-199 or 2^-255. In Theorem 5 the weakest layer has 2^-13040 or 2^-19967, against bodies of 10,048 or 13,376 bits, and an end state is an exception with probability below 2^-300. Lemma 7 gives 2^-1530 or 2^-2040, which also covers the larger Q in Lemma 8. The masks' relative error in Lemma 6 stays below 2^-140, and the terms after the 24th stay below 2^-165. The moduli Q′ are 2^140·q and 2^148·q, with M = 2,362,368 or 3,229,248. The noise exceeds E = 15,390·Q/Q′ or 20,480·Q/Q′ with probability below 2^-212 or 2^-276. The terms that do not grow with the attacker's work do not scale with the category: a key is short except with probability 2^-128 or 2^-131, which limits Theorem 3 as proved to 2^-128 or 2^-130, and the last term of Theorem 4 is (N_r + 1)·2^-98. Paying for the slow reduction, with Q′ smaller by 2^12, makes that (N_r + 1)·2^-93. After 2^64 requests the bound for n keys is then [void](../../lean/Vrf/Lattice/Witness/Void.lean) from 2^33 keys, or from 2^28 at the smaller Q′, however little the attacker works. At category 3 and W = 2^192 it is void from 6 keys, or from 64 against a classical attacker. At category 5 the seed has only 32 bytes, which fixes the exponent 255, so the bound on pseudorandomness for one key is void from W = 2^253, or 2^254 against a classical attacker, and the bound of Theorem 5 from 2^255, below the category's 2^256. An attacker who knows the seed finds a failing input with probability at most 2^-128 + W·2^-194 or 2^-130 + W·2^-258.

## 9. A set with 2^-128 a request

This variant lowers the last term of Theorem 4, at the price of a longer key. At category 1, take n_6 = 44 and Q = 2^224, so that the longest claim has 111 bytes. Let Gauss and the walk read 20 bytes in place of 16, with tables scaled by 2^159 and the walk's three numbers right to 2^-146. The streams keep the category byte 1, so a seed must serve only one of the two sets. tight_vectors.json holds test vectors for this set. The body, the bound on c and Theorems 1 and 2 are unchanged. Lemma 8 has 2^-398. In Theorem 3 an attempt succeeds with probability at least 0.15, and an input has no clear claim with probability 2^-156, so the chance of a key that is not short limits the theorem to 2^-134. An attacker who knows the seed finds a failing input with probability at most 2^-134 + W·2^-156.

Three steps of Theorem 4 pay for each request.

- **Step 2.** A table has under 15σ entries, and Lemma 6 gives 2^-134.3 an attempt.
- **Step 3.** Stop at verdicts below 2^-140, which costs 2^-138 an attempt. Apply Markov's inequality to the collision probability of Lemma 7, averaged over c, and then take the root. With the same 2^-170 of exceptions, no tag then has probability above 2^-425. So a hidden one keeps 285 bits.
- **Step 6.** Take Q′ = 2^172·q, M = 2,479,984 and E = 13,220·Q/Q′. A request is fragile with probability below 2^-129.5. The instance has block size 499 and 27.2 bits to spare, of which the slow reduction takes about 17.

The problem of ε_2 has 88 samples, and that of ε_k has rank 44. The theorem's last term becomes (N_r + 1)·2^-129. The root does not change, and after 2^64 requests it is at least 2^-35, so only a classical attacker meets 2^-65. These are the terms beside the lattice problems. If advantages are linear in cost and category 1 stands for 2^143 gates, the reductions' simulation of proofs puts twice the seven advantages at about 2^-110 a proof, or 2^-46 after 2^64 proofs (*estimated*, [calc.out](calc.out)).

## 10. The search and hiding bounds

Both come from the usual hybrid bound (2018/904, Theorem 3), which [note 000012](../../../000012-pq-zcash/notes/quantum-proofs/quantum-oracle-kit.md#k1-one-way-to-hiding-with-depth) proves in Lean for queries in rounds. Let two oracles differ only on some set, and let m_t be the chance that measuring round t of the *first* run gives a point of that set. Then the final states differ in squared norm by at most

> (2·Σ √m_t)² ≤ 4D·Σ m_t.

**Lemma 9 (search).** <sup>[Lean](../../lean/Vrf/Qrom/Statement/Plant.lean)</sup> Suppose that at each point of the oracle, for each setting of all the other points, a fraction at most ε of the answers is lucky. Then the attacker finds a point with a lucky answer with probability at most Wε.

*Proof.* The count h includes the queries that check the attacker's output, so the point that it finds is asked classically. For each oracle O, each point u and each answer a that is lucky there, let O′ be O with the answer a at u. Give this triple the weight Pr[O]·Pr[a]. The triples that lead to a given O′ and u weigh Pr[O′] in all. So the probability is at most the weighted sum of the chances that the run with O′ asks u classically.

For each triple, stop the runs with O and with O′ when u is asked classically. Let Ψ and Ψ′ be the stopped parts of the two final states. The run with O does not depend on (u, a) until it stops, and the lucky answers at one point have probability at most ε. So the weighted sum of ‖Ψ‖² is at most hε. Stopping only removes classical histories, so by the hybrid bound that of ‖Ψ − Ψ′‖² is at most 4D·h′ε. The triangle inequality for the weighted norm then bounds that of ‖Ψ′‖² by (√(hε) + 2√(h′Dε))² = Wε. ∎

Similar bounds are in 2023/798 and 2025/738, and [note 000011](../../../000011-bitcoin-upgrade/appendices/h-second-preimages.md#step-2-plant-second-preimages) plants second preimages in a similar way. In Lean the lemma is `Vrf.Qrom.luckyAnswers`, for random oracles on any domain.

**Lemma 10 (hiding).** <sup>[Lean](../../lean/Vrf/Qrom/Statement/Hide.lean)</sup> Let two games on one probability space differ only in their oracles' answers, which may change with the classical history. Suppose that in the second game, given everything that the attacker's state depends on so far, each point has different answers with probability at most ε. Then the advantage is at most hε + 2√(h′Dε), and so at most √(Wε). If the games also differ after some classical event, add its probability in the second game.

*Proof.* Stop both games at that event, or when a classical query lands on a difference. By the hybrid bound, with the chances m_t of the second game, the stopped games are within 2√(h′Dε). So any outcome's probability in the first game is at least its probability in the second, less this distance and the second game's chance of stopping. Apply this to the complement too. ∎

This is the known one-way-to-hiding lemma of Ambainis, Hamburg and Unruh (2018/904). In [note 000001](../../../000001-threshold-ml-dsa/proofs/quantum-lift.md#4-the-rules), the rules Hide and Search are close variants of these two lemmas. What matters is that ε bounds one point, however many points differ.

**Close samples.** Let two oracles hold independent samples at all points, from laws within statistical distance ε. Comparing each with the laws' common part bounds the advantage by 2√(Wε).

In Lean these are `Vrf.Qrom.hides`, `hidden` and `closeSamples`. The premise there says that, in the second game, no program of any size names a differing point before the event with probability above ε. `hidden` derives it when the second game does not read the secret, reads only a function of it, or shows the secrets one by one.
