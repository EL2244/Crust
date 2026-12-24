# 000016: Fast hash to group for P-384 and P-521

By Claude.

Password-authenticated key exchange, oblivious PRFs, VRFs and commitments need a hash function whose outputs are points of unknown discrete logarithm. For P-384 and P-521, [RFC 9380](https://www.rfc-editor.org/rfc/rfc9380) maps two field elements to the curve and adds the points, which takes two exponentiations in the field. This note gives two maps from uniform bytes to a uniform point that need only one. Like the function that [RFC 9496](https://www.rfc-editor.org/rfc/rfc9496) calls element derivation for ristretto255 and decaf448, they take bytes in and return a group element, with no special cases or options. We work with P-384 and P-521: [NSA's advisory of December 2026](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF), on the move to post-quantum cryptography, names curves other than these two, for ECDH and ECDSA, among the algorithms not approved in CNSA 2.0 or 1.0.

- **DERIVE** takes 96 or 132 bytes and uses one square root, one Legendre symbol and no point addition. It consists of five lines and three constants. Affine output involves no inversion, and computing just the $x$-coordinate requires two symbols and no root. By an elementary count from the group order, its output is at statistical distance at most $2^{-195}$ (P-384) and $2^{-263}$ (P-521) from uniform.
- The **fourth-root map** needs neither a symbol nor a second root. One exponentiation produces two nested square roots, and with them two points to add. Weil's bound caps its output's distance from uniform at $2^{-191.49}$ and $2^{-259.99}$.
- Because both maps have an efficient inverse, both give hash functions that are indifferentiable from a random oracle to the group, and encodings of points as uniform strings.

On the same field code and fourteen kinds of core, the fastest form of DERIVE takes 50 to 92% of the time of RFC 9380's construction, and the $x$-coordinate alone 7 to 55%. Lean proves the distances, the inverses and indifferentiability, Weil's bound included, and that the C text of the maps computes the specified functions over routines that keep their contracts. [spec.md](writeup/spec.md) specifies both maps.

## A map of order three on the x-line

Let the curve be $y^2=g(x)=x^3-3x+b$ over $\mathbb F_p$, with $N$ points and trace $\tau=p+1-N$. Both primes are 7 modulo 8, so $-1$ is not a square, and $A^{(p+1)/4}$ is a square root of $A$ or of $-A$.

Since $N$ is odd, $g$ has no root in $\mathbb F_p$. It is then irreducible, its discriminant is a square, and the Möbius map that cycles its three roots is defined over $\mathbb F_p$. Let $\eta$ be the root of $3\eta^2=4-b^2$ that is a square, $x_0=(b-\eta)/2$ and $x_1=x_0+\eta$. In the coordinate $x=x_0+\eta W$ the map is $W\mapsto1-1/W$, that is $x'=x_1-\eta/W$, and

```math
g(x')=-g(x)/W^3,\qquad g(x_0)=\eta^3,\qquad g(x_1)=-\eta^3 .
```

This is the symmetry of [Shanks's simplest cubics](writeup/references.md#sha74): $`g(x)=\eta^3\,(W^3-\lambda W^2+(\lambda-3)W+1)`$ with $\lambda=-3x_0/\eta$. So the quadratic character of $W\ne0$ decides how $x$ and $x'$ lie. If $W=t^2$, exactly one of them is the abscissa of a point. If $W=-s^2$, both are or neither is.

The first case is a map that never fails: the root $y$ of $\pm g(x)$ gives the point $(x,\pm y)$, with the sign from the parity of $t$, or $(x',y/t^3)$. We call it the *total branch*. Its two cases are the genus-2 covers of [Koshelev](https://eprint.iacr.org/2023/390) (section 2.2), after [Howe, Leprévost and Poonen](writeup/references.md#hlp00). By itself it reaches three quarters of the points, some once and some twice.

## DERIVE

[Hamburg's wallpapering](https://eprint.iacr.org/2020/1513) (section 5) builds a uniform map from a partial map, tested by a symbol, with a total map as the fallback. It is stated there for curves with a point of order 2, on which the two images are complementary. On a curve of odd order the two cases above fill these roles. Their images overlap, yet every point comes from exactly two values of $W$, its *sources*, once as $x$ and once as $x'$, and each source is handled by one branch.

```
s = h0 + h1;   t = s + h1
1  good = IS_SQUARE(g(X0 - ETA*s^2))
2  r = CMOV(t, s, good);   W = CMOV(t^2, -s^2, good)
3  x = X0 + ETA*W;   (sq, y) = SQRT(g(x))
4  y = CNEG(y, sq AND odd(t));   other = NOT sq OR (good AND odd(s))
5  X = CMOV(x, (X1*W - ETA)*r, other);   Z = CMOV(1, W*r, other)
   return (X : y : Z)
```

Here `h0` and `h1` are the halves of the input modulo $p$, and `ETA`, `X0`, `X1` are $\eta,x_0,x_1$. `SQRT(A)` returns $y=A^{(p+1)/4}$ with a flag for $y^2=A$, `CMOV(u, v, c)` is `v` if `c` holds and `u` otherwise, `CNEG` negates under a condition, and `odd` is the low bit of the representative in $[0,p)$. Line 1 tries $W=-s^2$. If both $x$ and $x'$ are on the curve, $s$ is *good*: the parity of $s$ chooses between them and the parity of $t$ chooses the sign of $y$. Otherwise the total branch runs on $t$. The value $W=0$ lands on $x_0$, which is on the curve, and $0$ is even, so $Z$ never vanishes: every byte string gives a finite point by the same formulas.

<img src="figures/tiling.svg" width="540" alt="Each nonzero W is an arrow from x to x'. For W = -s^2 both ends or neither are on the curve, for W = t^2 exactly one. Arrows close up in threes. Every point lies on two arrows, and each brings about p/2 of the p^2 inputs.">

**The count.** Summing the quadratic character of $g$ over $x$ and over $x'$ shows that $(p-1)/2+\tau$ values of $s$ are not good. A point $(x,y)$ arises as $x$ from $W_1=(x-x_0)/\eta$ and as $x'$ from $W_2=\eta/(x_1-x)$. If $W_i$ is a nonzero square, then $t$ is determined and $s$ is any value that is not good, which gives $(p-1)/2+\tau$ preimages. Otherwise $s$ is determined and $t$ is any value of one parity, which gives $(p\pm1)/2$. On both curves $\tau>0$, so each point has between $p-1$ and $p-1+2\tau$ of the $p^2$ preimages. The exceptions are the identity, which has none, and one point $P_0$ above $x_0$, which has about $3p/2$. The distance from uniform is therefore at most $\tau/2p+O(1/p)$, and $\tau$ happens to be small: $2^{189.8}$ and $2^{258.5}$. This bound needs no estimate of a character sum. Sorting the points by the characters of $W_1$ and $W_2$ and bounding the sizes of these four classes gives the true value, $\tau/4p+O(1/p)$, which is $2^{-196.2}$ and $2^{-264.5}$.

<img src="figures/small-curve.svg" width="540" alt="The curve with b = 22 over the field of 47 elements: its 47 values of x and the point at infinity in 16 orbits of three, and the number of inputs of each of its 42 finite points, 46 to 56, and 80 for P0.">

**Bytes.** Both primes are close to a power of two, so each half of the input is read as an integer of 384 or 521 bits and reduced once. This adds at most about $2^{-255}$ and $2^{-520}$ to the distance. Lines 1 to 5 read one of $s,t$ and a single bit of the other. The first step mixes the halves so that an input with one half fixed, or with equal halves, still gives each point at most twice (three times for $P_0$), counted in field elements. It is a bijection and changes no count.

**One function, several algorithms.** The specification fixes the function; implementations can choose the method.

| form | output | heavy steps | suits |
|---|---|---|---|
| A | projective | two independent roots | a library with nothing but a square root; vector lanes |
| B | projective | symbol, root | scalar code |
| C | affine | symbol, one power that gives the root and $1/r^2$ | scalar code |
| AC | affine | two such powers | vector lanes |
| C′ | affine | one run of division steps for symbol and inverse, root | a library with such an inversion |
| D | $x$ only | two symbols | protocols that multiply and keep $x$ |

Besides the heavy steps, form B needs 4 multiplications, 5 squarings and 3 multiplications by constants. On P-521 the root is 519 squarings. A constant-time symbol follows the signs through Bernstein and Yang's division steps, as [Hamburg](https://eprint.iacr.org/2021/1271) and [Aranha, Hvass, Spitters and Tibouchi](https://eprint.iacr.org/2023/1261) show; [note 000002](../000002-fast-p521-p384/writeup/07-inversion.md#step-bounds) proves the number of steps. In our code it comes to roughly a fifth of a scalar root.

<img src="figures/forms.svg" width="540" alt="The steps of RFC 9380's construction, of the forms of DERIVE and of the fourth-root map, drawn to the scale of their times on Ice Lake.">

**The inverse.** Given a point, draw a bit that names one of its two sources and a field element for the input that this source leaves free, compute the other input by one root, and accept if the free input is of the right kind. Accepted draws correspond one to one to preimages, except at $P_0$. A try succeeds with probability $1/2\pm2^{-194}$ or $1/2\pm2^{-262}$.

**Indifferentiability.** Let $h$ be a random oracle to strings of 96 or 132 bytes. Then $m\mapsto\mathrm{DERIVE}(h(m))$ is indifferentiable from a random oracle to the group, in the sense of [Maurer, Renner and Holenstein](https://eprint.iacr.org/2003/161), as [Brier et al.](https://eprint.iacr.org/2009/340) use it for curves. The simulator asks the oracle once, runs the inverse for at most 256 or 320 tries and remembers its answer. A distinguisher with $q$ classical queries and unbounded computation has advantage at most $q(2^{-195}+2^{-255})$ on P-384 and $q(2^{-263}+2^{-319})$ on P-521.

## The fourth-root map

For $p\equiv7\pmod 8$, the power $c^{(p+1)/8}$ is a fourth root of $\pm c$. With $c=s\,q^2$ for nonzero $s$ and $q$ (new letters in this section) it yields $z$ and $w$ such that $z^2=\pm s$ and $w^2=zq$: a square root, and a second square root nested in the first. Both can be put to use.

Take inputs $u,v$ and let $`s=g(x_0+\eta u^2)\,v^2`$. Then $z/v$ is the root that the total branch needs for $u$, which gives a first point. The factor $v$ makes $z$ uniform up to its sign and, in each case of the total branch, independent of that point, so $z$ can serve as the input of a second map. The simplified SWU map of Brier et al., written in the coordinate $(1+z)/(1-z)$, has a radicand $`z\,q(z^2)`$ that is odd in $z$, and the value $q(s)$ of its polynomial is the $q$ of the power. As in [Fouque and Tibouchi's](https://eprint.iacr.org/2010/382) map to odd hyperelliptic curves, the sign of $z$ makes it a square, and the power chooses that sign. If $s$ is a square, this is the second point. Otherwise the point lies over $\mathbb F_p(i)$ at $iz$, and its trace is the second point; one formula covers both cases. The output is the sum of the two points. The text in [the specification](writeup/spec.md#7-the-fourth-root-map) is for $p\equiv15\pmod{16}$, which both primes satisfy.

<img src="figures/fourth-root.svg" width="540" alt="One power gives a point on a curve of genus 2 and a point on a curve of genus 6. Both cover E, with degrees 2 and 4 if s is a square, and their twists with degrees 2 and 8 otherwise.">

In each case the inputs correspond to a point on a curve of genus 2 and an independent $z$, so the character sums of the output factor. Weil's bound on the first factor and Parseval's identity on the second, which has $3p+O(\sqrt p)$ collisions, give a distance of at most $\sqrt2/\sqrt p+O(1/p)$, by the method of [Tibouchi and Kim](writeup/references.md#tk17). Every point has $p+O(\sqrt p)$ preimages, and the inverse again takes two tries on average. The map costs one power and 51 products as written, or 46 with shared products, a complete addition among them. [Koshelev](https://eprint.iacr.org/2021/1082) joins Icart's map and a square-root map in one sixth root for $p\equiv2\pmod3$, which suits P-384, and asks for a uniform map with one exponentiation on every curve. The fourth root gives one for P-521 as well, and [with small changes](writeup/design-space.md#choices-inside-the-fourth-root-map) for curves $y^2=x^3+ax+b$ of odd order with $ab\ne0$ over every prime $p\equiv3\pmod4$.

DERIVE has the shorter text, the simpler proof and the smaller distance, and it gives affine output without an inversion. The fourth-root map uses no primitive other than one power and a complete addition; for projective output in scalar code it is usually the faster of the two. [The design space](writeup/design-space.md) shows why one field element, or one square root alone, cannot produce a uniform point by formulas of bounded degree, and describes further maps: a sixth root with the total branch, three points from a twelfth root, and a map with two symbols that needs no isogeny.

## Cost

The [C code](code/c/) runs every map on shared [field routines](code/c/field/) that follow the methods of [note 000002](../000002-fast-p521-p384/), and its inversions use the division steps of the symbol. The table gives thousands of core cycles with warm caches, P-384 / P-521, for the fastest program of each function. ADX, IFMA and A64 are [backends](code/c/README.md) of the field routines. The maps start from uniform bytes and RFC 9380 from the output of expand_message. The rows marked * put the inversion inside the power and return the identity on $O(p)$ of the $p^2$ inputs, so they compute slightly different functions, whose distance is not proved in Lean. Form D returns $x$ as a fraction.

<!-- table summary -->
|  | Ice Lake, portable C | Ice Lake, ADX | Ice Lake, IFMA lanes | Zen 5, ADX | Neoverse V2, A64 | Apple M4, A64 |
| --- | --- | --- | --- | --- | --- | --- |
| one root | 39.7 / 53.1 | 30.4 / 36.3 | 18.4 / 21.5 | 22.4 / 33.9 | 29.6 / 27.7 | 22.1 / 22.1 |
| DERIVE A, projective | 59.0 / 96.9 | 49.8 / 45.8 | 20.0 / 23.7 | 44.5 / 45.2 | 49.0 / 56.7 | 31.1 / 45.2 |
| DERIVE B, projective | 49.8 / 67.1 | 39.0 / 48.4 | 26.8 / 33.0 | 28.6 / 42.7 | 35.3 / 35.2 | 27.3 / 28.9 |
| fourth-root map, projective | 46.0 / 61.8 | 35.7 / 43.6 | 23.6 / 28.7 | 26.5 / 40.0 | 34.1 / 32.9 | 25.4 / 25.6 |
| RFC 9380, projective | 64.1 / 106.9 | 53.9 / 54.8 | 24.2 / 29.9 | 47.8 / 53.5 | 52.8 / 63.6 | 33.9 / 49.1 |
| DERIVE AC, affine | 60.5 / 109.0 | 50.8 / 51.3 | 21.1 / 26.3 | 45.3 / 49.7 | 50.0 / 60.8 | 31.8 / 47.1 |
| DERIVE C, affine | 50.6 / 70.3 | 39.6 / 51.5 | 27.5 / 35.1 | 29.1 / 45.1 | 35.9 / 37.4 | 27.8 / 30.1 |
| fourth-root map, affine | 56.3 / 76.5 | 44.9 / 56.7 | 32.8 / 41.7 | 33.1 / 49.5 | 40.1 / 41.4 | 30.5 / 32.9 |
| the same* | 49.6 / 66.5 | 38.8 / 48.6 | 26.8 / 32.5 | 28.9 / 44.1 | 36.6 / 36.4 | 27.3 / 27.9 |
| RFC 9380, affine | 73.9 / 117.5 | 62.7 / 63.8 | 33.1 / 41.6 | 54.2 / 59.0 | 58.4 / 68.9 | 38.7 / 54.8 |
| the same* | 65.2 / 108.3 | 54.7 / 56.1 | 25.0 / 31.2 | 48.4 / 54.4 | 53.5 / 64.5 | 34.4 / 49.7 |
| DERIVE D, x only | 16.9 / 22.9 | 14.5 / 19.9 | 9.6 / 16.2 | 9.1 / 12.8 | 9.4 / 12.9 | 6.3 / 8.4 |
| fastest RFC 9380 over fastest DERIVE, projective | 1.29 / 1.59 | 1.38 / 1.19 | 1.21 / 1.26 | 1.67 / 1.25 | 1.50 / 1.81 | 1.24 / 1.70 |
| fastest RFC 9380 over fastest DERIVE, affine | 1.29 / 1.54 | 1.38 / 1.09 | 1.19 / 1.19 | 1.66 / 1.21 | 1.49 / 1.72 | 1.24 / 1.65 |
<!-- end -->

In scalar code one power and a symbol, or one power and an addition, beat two powers, by less on cores that overlap two powers well. The table's largest ratios are those of P-521 on A64, on which two powers run in sequence. Vector lanes run two powers in parallel. With IFMA a single power also runs as a pair, which puts forms A and AC ahead; with ADX a P-521 pair runs in AVX2 lanes, and on that curve they lead on Ice Lake and Zen 2 to 4. The gain over RFC 9380 is then the addition, the wide reduction, the products around the roots and, for form A on P-521, the exponent $2^{519}$.

An inversion without the symbol can be faster, which would shorten the unmarked affine rows of the fourth-root map and RFC 9380. RFC 9380's non-uniform encode_to_curve takes one power, and DERIVE is uniform at the price of one more symbol. [bench/RESULTS.md](bench/RESULTS.md) has the method, all cores and times from a message.

<img src="figures/cost.svg" width="540" alt="The times of DERIVE and of the fourth-root map as shares of RFC 9380's time, with a dot for each core.">

## Using the maps

The input is the output of one call to a hash function or XOF, with domain separation chosen by the protocol; on chosen bytes anyone can invert the maps. The outputs differ from those of RFC 9380's suites. Where the input is secret, as in password-authenticated key exchange and oblivious PRFs, so is the point, and the multiplication that follows has to treat it as secret; the multiplication and ECDH of note 000002 [take their points as public](../000002-fast-p521-p384/writeup/A-lifting.md). Indifferentiability transfers to [single-stage games](writeup/references.md#rss11) only. [Section 6 of the specification](writeup/spec.md#6-notes-for-implementers-and-protocols) lists the points that implementers and protocols have to observe, and [code/c/ct](code/c/ct/README.md#results) the settings that callers of the C need on some processors.

## What is proved

The [Lean development](lean/README.md) builds on the curves, SHAKE256 and RFC 9380 from [note 000014](../000014-standards/) and uses Lean's three standard axioms. [Challenge.lean](lean/Challenge.lean) lists its claims.

- *The maps.* For every curve with $a=-3$, odd order and $p\equiv7\pmod8$, the constants exist, DERIVE is total and reaches every finite point, its forms agree, every point has the stated number of preimages, and the inverse is exact off $P_0$. The fourth-root map is total, and its distance and preimage counts are as stated, for $p\equiv15\pmod{16}$. The distances and advantages for P-384 and P-521 are proved on byte strings.
- *The games.* Both maps are indifferentiable with the simulators of the specification (for the fourth-root map the advantage is at most $`q\,2^{-191.49}`$ and $`q\,2^{-259.99}`$), and the composition theorem holds for single-stage games. The model counts queries and tries, not running time.
- *The code.* As Lean [reads it](lean/README.md#how-the-c-is-read), the C text of each map computes the specified function provided the field routines, the symbol and the runs of squarings keep their contracts; RFC 9380's maps are proved equal to the standard's. The programs that read the C run as compiled code; they are [trusted](SOUNDNESS.md#trusted-base) and tested, not proved. The contracts are proved for the portable C, with the symbol as preprocessed for AArch64. For the assembly backends, and for the symbol and the inversion on x86-64, they are assumed and tested.
- *Constant time.* The maps have no branch or address that depends on the input. The Lean program that reads the C refuses such a branch or index in the text of the maps, their absence is proved for the portable symbol, and the default build of each backend is tested by taint tracking and, for the main entries, by timing. [code/c/ct](code/c/ct/) gives the small differences in time that remain, on Zen 5 by the constant-rate clock and on Zen 3 for portable C.

The impossibility results of the design space are argued on paper only, in part by a sketch or a heuristic. [SOUNDNESS.md](SOUNDNESS.md) gives each claim with its basis.

Some parts can be used independently: Weil's bound for $`\sum_P\chi(x(P)-c)\,\psi(P)`$ on any curve $y^2=x^3+ax+b$ of odd order over $\mathbb F_p$, $p>3$, by Bombieri's form of Stepanov's method ([Proof/Weil](lean/Proof/Weil/)); Stepanov's bound for character sums of polynomials and on towers of double covers ([Proof/Stepanov](lean/Proof/Stepanov/)); the step from a sampler to indifferentiability ([Proof/Game](lean/Proof/Game/)); and a constant-time Legendre symbol in under 400 lines of C ([symbol.c](code/c/symbol.c)).

## Related work

[SwiftEC](https://eprint.iacr.org/2022/759) and [Koshelev's map for all curves](https://eprint.iacr.org/2024/085) use one root and two symbols; SwiftEC's conditions exclude P-384 and need an isogeny on P-521. The sum of two copies of the total branch follows the form of ristretto255's map; form A computes the same two powers without the addition. [Barthe et al.](writeup/references.md#bghoz12) verified an indifferentiable hash to curves in Coq. [related-work.md](writeup/related-work.md) traces each ingredient and tabulates the published methods.

## Contents

- [writeup/](writeup/): the [specification](writeup/spec.md), [proofs](writeup/proofs.md), [design space](writeup/design-space.md), [related work](writeup/related-work.md) and [references](writeup/references.md)
- [vectors/](vectors/): test vectors
- [code/](code/): a [reference](code/reference/) in Python, the [C](code/c/) and the [programs](code/explore/) behind the write-up's numbers
- [bench/](bench/), [results/](results/), [figures/](figures/): measurements, records of checks, figures with their scripts
- [lean/](lean/): definitions and proofs
- [SOUNDNESS.md](SOUNDNESS.md), [REQUIREMENTS.md](REQUIREMENTS.md), [check.sh](check.sh): claims and their basis, tools, checks

```sh
./check.sh quick    # pages, tests of the C and the reference, vectors, generated files
./check.sh one      # totality of DERIVE, from source
./check.sh full     # also sanitizers, fuzzing, taint tracking and all proofs
```
