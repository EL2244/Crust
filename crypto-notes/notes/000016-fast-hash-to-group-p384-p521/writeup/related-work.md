# Related work

This chapter locates the ideas behind the two maps in the literature and tabulates the published methods. Notation is that of [proofs.md](proofs.md); entries are in [references.md](references.md).

## The goal and the method of proof

Indifferentiability is due to [Maurer, Renner and Holenstein](references.md#mrh04) (Definition 3, Theorem 1). The concrete form with one simulator for all distinguishers is that of [Coron et al.](references.md#cdmp05) (Definition 1), and [Ristenpart, Shacham and Shrimpton](references.md#rss11) show that composition holds for single-stage games and can fail beyond them. [Brier et al.](references.md#bci10) reduce the task for curves to an *admissible encoding*: computable, close to uniform and samplable (Definition 4, Theorem 1). Their generalised notion (Definition 6, Lemma 11) lets the sampler fail, which fits DERIVE, whose image lacks the identity. They also give simplified SWU (section 7), the sum of two copies of Icart's map (Theorem 2), and the plain reduction of $k$-bit strings for primes close to $2^k$ (section 6.3).

[Farashahi et al.](references.md#ffstv13) analyse sums of maps by character sums (Theorems 3 and 7), which covers simplified SWU. [Tibouchi and Kim](references.md#tk17) extend this to two different maps, with a character-sum bound on one and bounded fibres on the other (Corollary 1). The proof for the fourth-root map uses the same method.

## DERIVE

DERIVE has the structure of [Hamburg's wallpapering](references.md#ham20) (section 5): a partial map, a total map on a second input behind it, and a bound by counting. The total map there is [Elligator 2](references.md#bhkl13), for curves with a point of order 2; the partial map is its variant with a square in place of the non-square. The paper also shows how knowing the group order makes the output exactly uniform (section 5.1), and suggests a trace from the cubic extension to reach other curves (section 7). DERIVE takes both maps from the order-3 symmetry of $g$ and counts by the two sources of each point.

In the coordinate $W$ the curve is $Y^2=X^3+mX^2-(m+3)X+1$ with $m=-\lambda$. [Washington](references.md#was87) (sections 1 and 3) attaches this curve to the simplest cubic fields of [Shanks](references.md#sha74), with the action $X\mapsto1-1/X$ on the roots and the point $(0,1)$. The identity $g(x')=-g(x)/W^3$ is a special case of Proposition 2.9 of [Rubin and Silverberg](references.md#rs01), who use it to construct twists of rank 2. The curves $y^2=\pm c(u^2)$, with $g=\eta^3c(W)$, are an instance of gluing two elliptic curves along their 2-torsion, made explicit by [Howe, Leprévost and Poonen](references.md#hlp00) (section 3.2, Proposition 4).

[Fouque, Joux and Tibouchi](references.md#fjt13) encode through a genus-2 curve that covers $E$ and its quadratic twist, for order divisible by 4. [Koshelev](references.md#kos24a) glues $E$ to its twist in every case of the 2-torsion. The covers for an irreducible cubic (section 2.2, equation (5)), taken with $-1$ as the non-square, are the two cases of the total branch. By Theorem 2 there, the sum of two copies is admissible. Because the paper aims at fields of high 2-adicity, it works with $p\equiv1\pmod4$ and a sign bit; for $p\equiv3\pmod4$ a single power suffices.

## The fourth-root map

[Hamburg](references.md#ham12) (section 2.3) explains why one power gives roots of coprime orders together but not two separate square roots. In the fourth-root map the two roots are nested, the first root serving as the input of the second map, and the radicand of that map is odd, so that the sign of the first root makes it a square. [Fouque and Tibouchi](references.md#ft10b) (Theorem 1) treat odd radicands. The odd curve used here is that of simplified SWU in the coordinate $u'=(1+z)/(1-z)$, a substitution of the form found in [Fouque, Joux and Tibouchi](references.md#fjt13). Simplified SWU descends from [Skałba](references.md#ska05), [Shallue and van de Woestijne](references.md#sw06) and [Ulas](references.md#ula07), and [Wahby and Boneh](references.md#wb19) generalise it; [Koshelev](references.md#kos26a) notes that its curve is also that of [Mestre](references.md#mes92) (Theorem 3) and of [Kuwata and Wang](references.md#kw93).

Koshelev gives a family of uniform maps with one power and no symbol: a [cube root](references.md#kos22a) for $j=0$ with $b$ a square; a [fourth root](references.md#kos22b) for $j=1728$, where the same power also reveals the branch (Lemma 3); and a [sixth root](references.md#kos24b) (section 2.1) that handles [Icart's map](references.md#ica09) and simplified SWU together, with the two points added, which needs $p\equiv2\pmod3$. Conjecture 1 of the last paper asks for such a map on every curve. Koshelev's [hashing-friendly curves](references.md#kos26b) share roots between several inputs.

[SwiftEC](references.md#crt22) parametrises the entire surface of Shallue and van de Woestijne. It needs one root and two symbols, has an elegant inverse, and has an $x$-only form without a root. [Koshelev](references.md#kos25) lifts its conditions on the curve.

## One field element

The image of Icart's map is $5/8$ of the curve, while simplified SWU with a sign rule has an image of $3/8$ ([Farashahi, Shparlinski and Voloch](references.md#fsv09); [Fouque and Tibouchi](references.md#ft10a)). [Tibouchi](references.md#tib14b) proves that maps of Icart's type are almost surjective only on supersingular curves. [Kammerer, Lercier and Renault](references.md#klr10) build more maps by radicals, which [Couveignes and Kammerer](references.md#ck12) and [Couveignes and Lercier](references.md#cl14) explain geometrically. [Koshelev](references.md#kos23) replaces the radical by a Lucas sequence on curves with a 3-isogeny, and [Fadavi and Rezaeian Farashahi](references.md#ff20) give a two-to-one encoding with an inverse for curves of prime order. For many protocols such a map suffices ([Hamburg](references.md#ham15), section 6; [Abdalla, Haase and Hesse](references.md#ahh21), Definition 6).

## Standards and interfaces

The curves are those of [SP 800-186](references.md#sp800-186); the vectors use SHAKE256 ([FIPS 202](references.md#fips202)) and the compressed points of [SEC 1](references.md#sec1). The interface is that of [RFC 9496](references.md#rfc9496): uniform bytes in, a group element out, with the hash left to the protocol. Like [decaf](references.md#ham15) and [jq255](references.md#por22), its function maps twice and adds. For P-384 and P-521, [RFC 9380](references.md#rfc9380) (sections 8.3 and 8.4) specifies simplified SWU with $Z=-12$ and $Z=-4$ on field elements reduced from 72 and 98 bytes, twice for the uniform suites and once for the others. For indifferentiability it refers to several of the papers above (section 10.1), and its appendices B and C show how a function from uniform bytes composes with `expand_message`. [OPRFs](references.md#rfc9497) and [Privacy Pass](references.md#rfc9578) use the uniform suites, and [CPace](references.md#cpace) uses the others so that implementations can work with $x$ alone. [Struik's draft](references.md#str22) (appendix K, table 2) maps strings of exactly 96 and 132 bytes to these curves by two copies of simplified SWU.

To send points as uniform strings, [Möller](references.md#mol04) uses the curve and its twist, [Elligator](references.md#bhkl13) represents about half the points of a curve with a point of order 2, and [Elligator Squared](references.md#tib14a) samples a preimage on any curve. [BIP 324](references.md#bip324) uses the inverse of SwiftEC, with exceptional inputs remapped so that every string decodes. [Dragonblood](references.md#vr20) shows what a variable-time map costs a password protocol, and [Naccache, Smart and Stern](references.md#nss04) why projective output needs care.

## Roots, inverses and symbols

One power gives the root of a quotient in [Ed25519](references.md#bdlsy12), a root and inverses in [Hamburg](references.md#ham12) and [Scott](references.md#sco20) (form C), and the root for either branch in [Wahby and Boneh](references.md#wb19) (section 4.2). [Faz-Hernández and López](references.md#fl20) run two maps in tandem, as form A can run its two roots. The symbol of forms B to D uses the division steps of [Bernstein and Yang](references.md#by19): [Hamburg](references.md#ham21) shows how to follow the signs, [Aranha et al.](references.md#ahst23) optimise the algorithm and check its theory in Coq, and [Bernstein et al.](references.md#bch26) prove the shorter step bound in HOL Light. [Pornin's binary gcd](references.md#por20) inverts in constant time and also adapts to the symbol. The addition is that of [Renes, Costello and Batina](references.md#rcb16).

## Implementation

The chains for roots on P-384 follow [Smith's](references.md#smi) chain for inversion. In the symbol, the limbs with a signed top limb and the multiple of $p$ that makes the shift exact are those of modinv64 in [libsecp256k1](references.md#secp). The matrix entries in the upper bits of the words, and the conditional compare in the step for AArch64, are as in [s2n-bignum](references.md#s2n). The folds for P-384 on 64-bit words are [Nettle's](references.md#nettle), with a quotient that is one too large as in s2n-bignum's bignum\_cmul\_p384. For P-521, nine limbs of 58 bits are the form used by ecp\_nistp521.c in [OpenSSL](references.md#openssl), and the product in 54 multiplications comes from [Ali and Cenk](references.md#ac16).

## Character sums and machine-checked proofs

The bound $\lvert\tau\rvert\le2\sqrt p$ is [Hasse's](references.md#has36). The bound on $\sum_P\chi(x(P)-\gamma)\psi(P)$ is a case of Weil's theorem ([curves](references.md#wei48a), [sums](references.md#wei48b)) in the form of Lemma 6 of [Farashahi et al.](references.md#ffstv13); [Perret](references.md#per91) treats multiplicative characters on curves. The Lean proof follows [Bombieri's](references.md#bom73) simplification of [Stepanov's](references.md#ste69) method. It treats characters of the group through [Lang's isogeny](references.md#lan56), as [Kohel and Shparlinski](references.md#ks00) do in their sums with an additive character, and rests on Mathlib's group law, by [Angdinata and Xu](references.md#ax23).

[Barthe et al.](references.md#bghoz12) prove in Coq that admissible encodings give indifferentiable hashing, and instantiate the construction $f(u)+[k]G$ with Icart's map. For hash functions to bytes there are machine-checked proofs for [prefix-free Merkle–Damgård](references.md#bbb12) and for the [sponge](references.md#abb19). [Hvass, Aranha and Spitters](references.md#has23) verify inversion by division steps. [VCVio](references.md#vcvio) is a Lean library for games with oracles.

## Published methods

The last column gives the leading term of the bound on $\Delta\sqrt p$ that the source states or that follows from its theorems. Most sources use the sum of absolute differences, which is $2\Delta$; those values are halved here. [design-space.md](design-space.md) sets the maps of this note beside several of these methods, with the bounds that its own lemmas give for them.

| Method | P-384 | P-521 | Heavy steps | $\Delta\sqrt p$ |
|---|---|---|---|---|
| Simplified SWU twice ([RFC 9380](references.md#rfc9380)) | yes | yes | 2 powers, addition | 45, with the sign set by the branch ([Farashahi et al.](references.md#ffstv13), Theorems 3 and 15, fibres of size at most 4) |
| Icart twice ([Brier et al.](references.md#bci10), Theorem 2) | yes | no | 2 powers, addition | 6 ([Farashahi et al.](references.md#ffstv13), Corollary 10 and Remark 11) |
| Genus-2 covers twice ([Koshelev](references.md#kos24a), Theorem 2) | yes | yes | 2 powers, addition | 1.41 (stated for $p\equiv1\pmod4$, which the proof does not use) |
| $f(u)+[k]G$ ([Brier et al.](references.md#bci10), Theorem 3) | yes | yes | 1 power, fixed-base multiplication | 0 |
| The same with $`k<L`$ ([Tibouchi and Kim](references.md#tk17), Corollary 1) | yes | yes | 1 power, short fixed-base multiplication | $O(\sqrt{p/L})$ |
| $[k]f(u)$ ([Koshelev](references.md#kos25), Theorem 3) | yes | yes | 1 power, a multiplication that merges with a following one | $4/\sqrt p$, that is $\Delta\le4/p$, for fibres of size at most 4 |
| Icart and simplified SWU by a sixth root ([Koshelev](references.md#kos24b)) | yes | no | 1 power, addition | $O(1)$ |
| [SwiftEC](references.md#crt22) (Theorems 2 and 3) | no | by a 5-isogeny (section 4.3) | 1 power, 2 symbols | 6 |
| Universal variant ([Koshelev](references.md#kos25), Corollary 1) | method applies, formulas are for $p\equiv1\pmod3$ | yes | 1 power, 2 symbols | $O(1)$ |
| Wallpapering ([Hamburg](references.md#ham20)) | no | no | 1 power, 1 symbol | 3 |
| Cube root for $j=0$ ([Koshelev](references.md#kos22a)) | no | no | 1 power | $O(1)$ |
| Fourth root for $j=1728$ ([Koshelev](references.md#kos22b), Corollary 2) | no | no | 1 power | 64 |
| Simplified SWU once (RFC 9380, `encode_to_curve`) | yes | yes | 1 power | not uniform |
