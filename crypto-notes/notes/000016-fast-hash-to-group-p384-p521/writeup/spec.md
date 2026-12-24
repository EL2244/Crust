# Specification

This text defines two functions from uniform bytes to a point of P-384 or P-521, in the style of ristretto255 and decaf448 ([RFC 9496](references.md#rfc9496)). DERIVE is specified in sections 1 to 6, and the fourth-root map in section 7. For the ideas see the [README](../README.md), for the proofs [proofs.md](proofs.md); [lean/Spec](../lean/Spec/) holds the same text as executable definitions.

## 1. What the function should do

| Property, as in ristretto and decaf | How DERIVE meets it |
|---|---|
| **Uniform.** Uniform bytes give a uniform element, so there is one function and no weaker variant to choose. | Distance below 2^−195 and 2^−263 (section 4). |
| **Samplable.** Preimages of a point can be drawn uniformly, which gives indifferentiability from a random oracle and uniform-looking encodings of points. | Two tries on average; exact on pairs of field elements but for one point (section 5). |
| **Total.** Every byte string gives a valid point by the same formulas. | The radicand and Z never vanish, and the identity is never produced. |
| **Straight-line.** Fixed exponentiations and conditional moves only. | One power, one symbol (a power or division steps) and five conditional moves; the other forms add a few. |
| **One hard primitive,** shared with decoding. | SQRT, the root that decompression uses. The Legendre symbol is an optional speed-up. |
| **A function, not an algorithm.** Implementations may differ and still agree on vectors. | Five equivalent forms and an x-only one (section 3.1). |
| **Constants by rule,** one text for both groups. | Three constants from b; no search, no isogeny. The text holds for a = −3, odd order and p ≡ 7 mod 8. |
| **No known logarithms.** No base point or scalar multiplication inside. | None is used, and the constants depend on b alone. |
| **Plain bytes in.** No wide reduction, no suite options. | Both primes are close enough to a power of two. |

## 2. Notation and constants

The curve is y² = g(x) = x³ − 3x + b over F_p, of prime order N, and τ = p + 1 − N; p, b and N are those of [SP 800-186](references.md#sp800-186). Both primes are 7 mod 8. CMOV(u, v, c) is v if c and u otherwise; CNEG(u, c) is −u if c and u otherwise; odd(u) is the low bit of the representative in [0, p).

**SQRT(A)** returns (sq, y) with y = A^((p+1)/4) and sq = (y² == A). So y is a root of A or, if sq is false, of −A. As (p+1)/4 is even, it is the root that is itself a square, and the function depends on that choice. For P-521 the exponent is 2^519. **IS_SQUARE(A)** is the sq of SQRT(A), however computed. In DERIVE its argument is never 0.

**Constants.** ETA is the y of SQRT((4 − b²)/3); X0 = (b − ETA)/2; X1 = X0 + ETA.

~~~
P-384 ETA = 845ccca4518b017c7bf29387008baacdaef1f011e2738edc
            c8580f0bc2be6538bc1a8af8d6e628f73a6e669528b03980
      X0  = 976a3181c859f3340e4db8f271b64125b495d62e8e06d91a
            9d5dfcc1c6aa9110851dd749d9a45452f80bb12cd59df8b7
      X1  = 1bc6fe2619e4f4b08a404c797241ebf36387c640707a67f7
            65b60bcd8968f64a41386243b08a7d4a327a17c0fe4e3238
P-521 ETA = 011c11923d7e4f8f94da2055207af2e371806c693e6d80714db2fe92493b2db008
            ce4b75e9515601c292f22b39e23fff77c36576a1a6b8029c739b8021d0996f8a14
      X0  = 019ac1d63df19f4682a2b9228092e1d0e7b71b3899f70ca0e4205d11202b30a080
            898551a8004b3e68741213c36d7dd923a1e7fe9ef0c294cc3f29e27f01e8f05a75
      X1  = 00b6d3687b6feed6177cd977a10dd4b4593787a1d8648d1231d35ba369665e5089
            57d0c79151a1402b07043efd4fbdd89b654d7540977a9768b2c562a0d2825fe48a
~~~

P0 is the point (X0, the y of SQRT(ETA³)).

## 3. The function

~~~
DERIVE(bytes):                      # 2L bytes; L = 48 (P-384), 66 (P-521)
  h0, h1 = the two halves as big-endian integers, reduced mod p
           (P-521: clear the top 7 bits of each half first)
  s = h0 + h1;   t = s + h1
  1  good = IS_SQUARE(g(X0 - ETA*s^2))
  2  r = CMOV(t, s, good);   W = CMOV(t^2, -s^2, good)
  3  x = X0 + ETA*W;   (sq, y) = SQRT(g(x))
  4  y = CNEG(y, sq AND odd(t));   other = NOT sq OR (good AND odd(s))
  5  X = CMOV(x, (X1*W - ETA)*r, other);   Z = CMOV(1, W*r, other)
     return (X : y : Z)
~~~

The result is in homogeneous coordinates, (X/Z, Y/Z), with Z ≠ 0. Lines 1 to 5 take 4 multiplications, 5 squarings and 3 multiplications by constants besides the root and the symbol. The input must be uniform in full: the output of one call to an XOF or hash function, with domain separation chosen by the protocol. The function expand_message of [RFC 9380](references.md#rfc9380) with a length of 2L bytes fits, as in its appendices B and C for ristretto255 and decaf448.

### 3.1 Equivalent forms

| Form | How | Heavy steps |
|---|---|---|
| A. Two roots | Run line 3 for both W = −s² and W = t²; good is the first flag, sq = good OR the second; select r, W, x, y; lines 4, 5. It needs nothing but SQRT, and the roots are independent, so they can be interleaved or put in vector lanes. | 2 powers |
| B. Symbol and root | As written, with a constant-time Legendre symbol. Plain division steps do not give the symbol: track the signs as [Hamburg](references.md#ham21) or [Aranha et al.](references.md#ahst23) do, with a proven number of steps ([note 000002](../../000002-fast-p521-p384/writeup/07-inversion.md#step-bounds): 883 and 1199 half-delta steps). | symbol, power |
| C. Affine, no inversion | Lines 1, 2 and x of line 3; A = g(x); D = r², or 1 if r = 0; G = (A·D²)^((p−3)/4); y = A·D·G; i = y·G; sq = (i·D == 1); i = CNEG(i, NOT sq), now 1/D; j = CNEG(i, good), now 1/W (both unused if r = 0); then line 4. Return (X1 − ETA·j, y·j·i·r) if other, else (x, y). | symbol, power |
| AC. Affine, two powers | Compute A, D, G, y, i = y·G and sq as in form C for both (r, W) = (s, −s²) and (t, t²); good is the first flag, sq = good OR the second; select r, x, y, i; go on as form C from i = CNEG(i, NOT sq). | 2 powers |
| C′. Affine, one gcd | With s₁, t₁ = s, t or 1 if zero, E = g(X0 − ETA·s²)·s₁t₁ and D = E·s₁t₁, one run of division steps gives good = IS_SQUARE(D) and 1/D; i = E·CMOV(s₁, t₁, good)/D, now 1/r (unused if r = 0); lines 2 to 4; j = CNEG(i², good). Return (X1 − ETA·j, y·j·i) if other, else (x, y). | gcd, power |
| D. x only | Lines 1, 2; sq = IS_SQUARE(g(X0 + ETA·t²)); other = CMOV(NOT sq, odd(s), good); x = X/Z with X = CMOV(X0 + ETA·W, X1·W − ETA, other), Z = CMOV(1, W, other). For protocols that multiply and keep x. | 2 symbols |

## 4. Properties

Distances are statistical distances, half of the L1 norm.

| | P-384 | P-521 |
|---|---|---|
| log₂ τ | 189.82 | 258.51 |
| Distance from uniform, from the count alone: at most τ/2p + O(1/p) | 2^−195.17 | 2^−263.49 |
| Its true value, τ/4p + O(1/p), with a bound on the sizes of the classes of points | 2^−196.18 | 2^−264.49 |
| Each point's probability, relative to 1/N (except O and P0) | 1 ± 2^−194.17 | 1 ± 2^−262.49 |
| Added by reading bytes (both halves), at most | about 2^−255 | 2^−520 |

**Preimages.** Of the p² pairs (h0, h1), every point has between p − 1 and p − 1 + 2τ preimages, except the identity O, which has none, and P0, which has (3p − 1)/2 + 2τ ([proof](proofs.md#14-preimages-of-a-point)).

**Inputs that are not uniform.** Lines 1 to 5 read one of s, t and one bit of the other. The first step is a bijection and changes no count. With it, if one half is fixed or the halves are equal, every point has at most 2 preimages (3 for P0), counted as field elements. Two directions stay degenerate. If s = h0 + h1 is fixed and good, the output is one of two opposite points, and if t = h0 + 2·h1 is fixed, the output is the same for all s that are not good. So h1 = −h0 always gives ±P0, h0 = −2·h1 gives P0 half of the time, and the all-zero input gives P0. Inputs whose second half is the bitwise complement of the first give ±P0 on P-521 and another pair of opposite points on P-384 ([proof](proofs.md#16-the-mixing-step)).

**Indifferentiability.** Let h be a random oracle to strings of 2L bytes. Then m ↦ DERIVE(h(m)), taken as a point, is indifferentiable from a random oracle F to the whole group. The simulator answers a new query m by calling F(m) once and running the inverse of section 5 for at most k tries (zeros if all fail or F(m) is the identity), and it remembers its answers. Any distinguisher with q adaptive classical queries, however much it computes, has advantage at most q·(2^−195 + 2^−255) on P-384 with k = 256 and q·(2^−263 + 2^−319) on P-521 with k = 320 ([proof](proofs.md#18-bytes-and-indifferentiability)). This carries over to single-stage security games ([Ristenpart, Shacham and Shrimpton](references.md#rss11); [proof](proofs.md#4-from-indifferentiability-to-games)), where q counts the hashes that the game computes as well as the adversary's queries to h. The XOF that stands in for h is outside the statement.

## 5. The inverse

~~~
TRY(x, y; c, z):                    # c a random bit, z a random field element
  W = c ? ETA/(X1 - x) : (x - X0)/ETA;   (sq, r) = SQRT(W)
  if sq and W != 0:                 # t is determined, s = z
     t = +-r, with odd(t) = NOT IS_SQUARE(y) if c = 0, and y*t a square if c = 1
     accept (z, t) iff NOT IS_SQUARE(g(X0 - ETA*z^2))
  else:                             # s is determined, t = z
     s = +-r with odd(s) = c;   y0 = c ? y*W*s : y
     accept (s, z) iff odd(z) = NOT IS_SQUARE(y0)
Then h1 = t - s, h0 = s - h1; write both big-endian, with 7 random top bits each on P-521.
~~~

X1 − x ≠ 0 because X1 is not an abscissa; r = 0 arises only for c = 0 and gives s = 0. Accepted pairs (c, z) correspond one to one to preimages in F_p², so a try succeeds with probability 1/2 ± 2^−194 (2^−262) and the result is uniform among them. There are three exceptions. For P0 the preimages with t = 0 and s not good are missed, and a third value of c with the candidate (z, 0) restores them. The identity has no preimage. Byte strings with a half of value p or more are not drawn, at the cost in the last row of the table in section 4. For a uniform point and k tries as in section 4, the bytes are within 2^−195 + 2^−255 (2^−263 + 2^−319) of uniform. Reading z from L bytes, as a half is read, adds about 2^−248 (2^−512.7) for k tries. The inverse runs in variable time.

## 6. Notes for implementers and protocols

- Reduce h0, h1, s and t fully before taking parities or testing for zero. Strings that encode p or more are valid inputs, and the vectors include them.
- good, sq, other and both parities are secret when the input is. Z is 1, t³ or −s³ and leaks s or t, so never export projective coordinates or branch on Z = 1. Variable-time symbols are for public inputs only.
- A square-root routine that returns another root (for example the even one) computes a different function. Correct it to the root that is a square, or use the power.
- DERIVE is neither one-way nor collision resistant on chosen bytes: anyone can invert it, and negating t ≠ 0 with s fixed negates the output. Always feed it hash output.
- If one hash function serves several uses, no tag in front of the message may be a prefix of another, and no tag behind it a suffix; distinct tags are not enough.
- Because the outputs differ from those of the suites of RFC 9380, a protocol names the function that it uses.

## 7. The fourth-root map

This map takes one power and one complete addition, and no Legendre symbol. Its inputs u, v are the two reduced halves h0, h1 of section 3, with no mixing step. As written it is for p ≡ 15 mod 16 (both curves), a = −3 and odd order. ETA, X0 and X1 are as above; B = b/12, BINV = 1/B, K = −432/b² and SQRT2 = 2^((p+1)/4).

~~~
ROOT(s, q):                         # z^2 = +-s, r^2*q = z, q*r a square
  rho = (s*q^2)^((p-7)/8);  r = rho*s*q;  z = r^2*q;  return (z^2 == s, z, r)

MAP(u, v):
  1  v = CMOV(v, 1, v == 0)
  2  x = X0 + ETA*u^2;   s = g(x)*v^2
  3  l = 1 - s;  n = l^2 + 16*s;  k = K*s*l;  q = B*(n^3 + k*l^3)
  4  (sq, z, r) = ROOT(s, q);   r = CNEG(r, odd(u))
  5  x = CMOV(X1*u^2 - ETA, x, sq);  j = CMOV(u, 1, sq);  P1 = (x*j*v : z : j^3*v)
  6  m = CMOV(l + 4*z, 1, sq);  k = CMOV(k, 0, sq)
     e = CMOV(SQRT2*(1 - z), 1 + z, sq)*m;  f = r*e
  7  P2 = ((n*m^2 + k*l)*f : m^3 - k : BINV*z*e^2*f)
  8  return P1 + P2                 # complete addition; the identity can occur
~~~

ROOT is only called with s, q ≠ 0.

**Cost.** M, S and C count products, squares and products by constants; products by small integers are not counted. One power and 33M + 10S + 8C as written, with the addition of [Renes, Costello and Batina](references.md#rcb16). [Other forms of the same function](design-space.md#choices-inside-the-fourth-root-map) need 31M + 9S + 6C, or 34M + 10S + 6C with the exponent (p+1)/8, which is 2^518 on P-521.

**Properties.** The distance from uniform is at most √2/√p + O(1/p), that is 2^−191.49 and 2^−259.99 from bytes ([proof](proofs.md#25-the-distance)). Every point, the identity included, has p + O(√p) preimages ([proof](proofs.md#3-the-fourth-root-map-preimage-counts)). With the inverse below as the simulator's loop and 256 or 320 tries, the advantage of a distinguisher is at most 2^−191.49 and 2^−259.99 for each query.

**Inverse.** Given P, draw a uniform field element s and a bit, and fail if s = 0. Lines 3, 4, 6 and 7, with the bit in place of odd(u), give sq, z and P2. Let (x, y) = P − P2, and fail if it is the identity. Let U = (x − X0)/ETA if sq, else ETA/(X1 − x). Fail unless U is a square, and fail if U = 0 and the bit is 1. Then u is the root with the bit's parity, and v = z/y if sq, else z/(y·u³). Write u and v big-endian, with 7 random top bits each on P-521. Accepted pairs of s and the bit correspond one to one to the preimages with v ≠ 0, and a try succeeds with probability 1/2 ± 2^−183 (2^−252).

**Notes.** Those of section 6 on reduced values, secrets, projective coordinates and chosen bytes hold here too. The test v == 0 and the parity of u are taken on reduced values. The addition has to be complete, since P1 = ±P2 occurs, and encoders have to accept the identity. Anyone can find related outputs: MAP(u, 0) = MAP(u, 1), and for u, v ≠ 0 one of MAP(−u, ±v) is −MAP(u, v).

## 8. Test vectors

The [vectors](../vectors/) cover every case of both maps, halves of value p or more, the degenerate inputs and the ordinary cases of TRY, with intermediate values for DERIVE.
