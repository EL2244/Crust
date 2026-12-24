# Additive randomized encodings with no decoding error: Lean

These files accompany [the page on additive randomized encodings](../../../notes/zero-knowledge/additive-randomized-encodings.md). Each party contributes random roots of a polynomial, and noise along the powers of those roots. The decoder pairs the summed vector with the polynomial, which cancels the noise.

Lean proves that the basic encoding, and the packed one with $d=1$, are correct and secure for an evaluator who is given the whole multisets of roots. It also checks parts of the robust encoding. The proofs use only the standard axioms.

Everything is in the namespace `ZeroErrorEncodings`. The roots are a tuple `c : ι → F`, of which party 2 holds the positions in `S`. So the page's $D$ is the size of `ι`, and its $b$ is the size of `S`. The $N$ blocks of a packed encoding are indexed by `K`, or by `ι` in `packed_correct`. Distances are stated as bounds on tests with values in $[0,1]$, and a *symmetric* test ignores the order of the roots.

## The basic encoding

| Theorem | File | What it says |
| --- | --- | --- |
| `kills`, `correct` | `InnerProductEncoding` | The polynomial $P_C$ cancels the noise, so decoding always returns $X+\beta\Gamma$. This holds with repeated roots, and over any nontrivial commutative ring. |
| `spans` | `InnerProductEncoding` | With distinct roots, the noise covers the vectors that pair to zero with $P_C$ exactly once (Lemma 3). |
| `newton` | `InnerProductEncoding` | The first $D$ power sums determine $P_C$ when $1,\ldots,D$ are nonzero in the field. |
| `sym_lhl` | `LeftoverHash` | In an abelian group of order $h$, a symmetric test separates a uniform tuple from one with any given sum on `S` by at most $\frac{1}{2}\sqrt{(h-1)/\binom{D}{b}}$, as in Lemma 2(1). |
| `collide` | `LeftoverHash` | The birthday bound. |
| `uniformU`, `hyp_nonempty` | `SummedVectorPrivacy` | With distinct roots, the summed vector is uniform among those that decode to the output. That set is never empty, so the simulator is well defined. |
| `privacy` | `SummedVectorPrivacy` | Any test of the multiset and the summed vector has advantage at most $\binom{D}{2}/q+\frac{1}{2}\sqrt{(q-1)/\binom{D}{b}}$ against a simulator that is given only the output. This is Theorem 4 with $\binom{D}{2}/q$ for $\pi(D,q)$. |
| `privacy_128` | `SummedVectorPrivacy` | At $q=2^{145}$, $D=407$ and $b=203$ the advantage is at most $2^{-128}$. |
| `collision_leak`, `single_root_leak` | `SummedVectorPrivacy` | The causes of the two terms. One test accepts every view on input $\Gamma$ in which a root repeats, and no view on another input $\Gamma'$. A second has advantage at least $1-D/q$ if party 2 has a single root. |

## The packed and robust encodings

A sharing system is given by its images in the blocks: the shares of $\beta$, $\Gamma$ and $X$ are uniform in cosets of three codes. `realP` is the real sum, and `simP` is the simulator, which is given only the coset of the output's sharings.

| Theorem | File | What it says |
| --- | --- | --- |
| `packed_correct` | `RobustPairTest` | At $N$ distinct points, interpolating the blocks' outputs gives $X+\beta\Gamma$ modulo $Z$, if the polynomial of the outputs has degree below $N$ (Corollary 8). |
| `packed_lhl` | `MdsLeftoverHash` | Step 1 of Theorem 7, for tests that are symmetric in each block, with $q^{w-s}$ in place of $(q-1)^{w-s}$. It assumes that the code takes every value on any $s$ coordinates. |
| `rs_mds` | `MdsLeftoverHash` | Reed–Solomon codes meet that hypothesis. |
| `packed_privacy`, `bad_blocks` | `PackedPrivacy` | The security bound of Theorem 7 for $d=1$, with $q^{w-s}$ in its middle bound on $\chi^2$. The first term is the probability that more than $t$ blocks have a collision, which is the binomial tail. |
| `packed_decodes` | `PackedPrivacy` | The real sum always decodes to a sharing of the output, and a simulator that is given another output never does. |
| `rs_onto`, `rs_product` | `PackedPrivacy` | The polynomials of Corollary 8 meet (S3) and the product condition of (S1). |
| `packed_128` | `PackedPrivacy` | At $(\kappa,m,D,N,t,s)=(11,5,10,101,39,53)$, the parameters of the 2,917-byte balance test, the advantage is at most $2^{-128}$. |
| `robust_correct` | `RobustPairTest` | The decoding identity of Theorem 10. |
| `robust_pair` | `RobustPairTest` | Lemma 2(2), for symmetric tests, with the looser bound $\frac{1}{2}\sqrt{(h-1)/\binom{D-1}{b-1}}$. |

## Other kinds of noise

In the basic encoding, the roots leave at most $\binom{a+b}{b}$ candidates for the sum of one party's roots. `SubspacePairs.lean` shows that this count is not peculiar to noise along powers (Section C). Suppose that the two parties each hold a value and a noise subspace, of dimensions $a$ and $b$, and that whenever the subspaces are independent their span determines the sum of the values. Then, among independent pairs with a given span, party 1's value has at most $\binom{a+b}{b}$ possibilities (`pair_values`). The proof uses Lovász's subspace form of [Bollobás](https://doi.org/10.1007/bf01904851)'s theorem (`bollobas`).
