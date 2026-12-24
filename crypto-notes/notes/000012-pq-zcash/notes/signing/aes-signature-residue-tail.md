# Two variants of the AES-256 proof signature: a residue tail and a suite without nonces

[Our AES-256 proof signature](aes-proof-signature.md) signs by proving knowledge of an AES key. It is meant for a setting in which a small *device* holds the user's seed and signs, and a hash-based proof may then have to check the signature ([Chapter 4](../../04-signing.md)). It takes 7.1 or 7.8 kB. Can a different ending to the proof make it shorter?

The proof commits to its secrets in polynomials, and ends with a linear claim about them, which it settles with a sumcheck. Here we store the secrets as the values, at points of $`\mathbb{F}_{2^{128}}`$, of polynomials with 16-bit coefficients. The claim then becomes one polynomial identity, and that sumcheck goes. We call this ending the *residue tail*. Together with a cheaper low-degree test, it brings the signature to 6.4 or 6.6 kB, with the same classical bound on forgery. In exchange, the signature is slower to verify and costs more inside a circuit.

A second variant, *suite K*, frees the signer from searching for nonces, and its signatures are longer as a result. Take 32-byte digests, an ideal hash, independent uniform 256-bit seeds used for nothing else, and correct firmware builds, free of faults and each under its own name. We reduce forgery in both variants to finding the AES key from the public key, for classical queries to the hash, and for quantum ones when no seed is stolen and the key is shown in every format, or numbered parameter set, that is signed or accepted. A key hidden under a commitment is covered classically when verifiers accept one such format, the hashes that tie the commitment to an enrolled key are independent of the ideal hash and, in suite K, no seed is stolen. We also measure their cost on an emulated device and inside a circuit.

## 1. Introduction

### The first form

We call the original protocol the *first form*, and its page the *main page*. The public key is two fixed blocks encrypted under a secret key $z$. The witness consists of *wires*, which are mostly the output bytes of the S-boxes. The prover packs the wires into field elements called *symbols*, and places these among the coefficients of low-degree polynomials, the *rows*. It evaluates every row at $N$ positions. The values at one position form a *column*, and the columns are the leaves of a Merkle tree.

The proof then has three stages. First the prover sends random combinations of the rows, to show that they have low degree. Next, several rounds reduce all the S-box equations to one linear claim about the symbols. Last comes the tail, in which a sumcheck turns that claim into a claim about one more combination of the rows. The verifier opens a random set $J$ of $\ell$ columns and checks all these combinations against them.

Random *pads* hide the field elements that the prover sends, and random *mask* rows hide the polynomials. All this randomness is the *tape*, which the signer derives from the request, a second secret $z'$ and the name of its firmware build. The name keeps two different builds from opening one tape in two ways.

Fiat–Shamir makes the proof a signature. In the weaker rounds the signer *grinds*: it searches for a nonce under which a few bits of the hash are zero, so that each of a forger's tries costs more. In the last round it also searches until $J$ needs at most a fixed number of Merkle siblings, the *cap*. If a search runs out of nonces, the signer refuses the request.

### The idea

The last claim gives each symbol its own weight. A linear combination of rows can give each row only one weight, and the first form closes that gap with its sumcheck.

Now let the rows have coefficients in $`\Sigma=\mathbb{F}_{2^{16}}`$. Fix two points $\vartheta_1,\vartheta_2$ in $`L=\mathbb{F}_{2^{128}}`$ whose minimal polynomials over $\Sigma$ are distinct and have degree 8, and let $f$ be the product of those polynomials. A row $P$ holds two 16-byte secrets, as its values $P(\vartheta_1)$ and $P(\vartheta_2)$. These depend only on the residue of $P$ modulo $f$, and each pair of values belongs to exactly one residue. So the prover can add a random multiple of $f$ without moving the secrets. The columns are values at points of $\Sigma$, where $f$ has no root, so a multiple of high enough degree makes the opened values uniform.

The weights can be stored in the same way. For any two weights $\upsilon_1,\upsilon_2\in L$, some polynomial $\mathsf{a}$ over $\Sigma$, of degree below 16, takes those values at the two points. The product $\mathsf{a}P$ then holds $\upsilon_1P(\vartheta_1)$ and $\upsilon_2P(\vartheta_2)$. One multiplication has given each secret its own weight. The prover adds up these products over all rows, masks the sum and sends it. The verifier checks the claim by evaluating the sum at $\vartheta_1$ and $\vartheta_2$, and checks the sum against the opened columns.

Multiplying by $\mathsf{a}$ would raise the degree by 15, and so let a false sum agree with the true one at many more positions. We therefore cut $\mathsf{a}$ into four pieces of degree 3, and send four sums.

We build on three earlier ideas. The check itself is the test of linear constraints in Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608) (Section 4.2, masked in Section 4.6.2), which puts the weights of each row in a polynomial and sends the sum of the products. There the secrets lie at points of the rows' own field. We move them to points of an extension, so that weights in $L$ need only coefficients in $\Sigma$, and we cut the weights' polynomials into pieces. [Cascudo, Cramer and Xing](https://eprint.iacr.org/2012/388) treat secrets placed at points of an extension field, and [Frigo and shelat](https://eprint.iacr.org/2024/2010) commit to 16-bit rows inside a proof over $`\mathbb{F}_{2^{128}}`$.

### What we prove

We call the new protocol the *second form*. A *format* is a numbered parameter set, whose number goes into the signature's hashes. Formats 81 to 84 belong to the first form, and 85 to 91 to the second. Most have a *shown key*, which the verifier sees. A format with a *hidden key* signs under a commitment to the public key instead (Section 10 of the main page).

**Main theorem.** Model the hash as an ideal extendable-output function. Let the seeds be independent, uniform, 256 bits long and used for nothing else, and let each firmware build be a correct signer, free of faults, under its own name. Suppose that only formats 85, 86 and 87 are signed and accepted. Consider a classical forger against $U$ keys who steals no seed, runs in time $t$, reads $Q$ 64-byte blocks of hash output (the verifier's included), and makes $q$ signing queries on 32-byte messages (refused ones included). It wins with a valid signature, under one of the keys, that no signing query returned for that format, public key and message. Its probability of winning is at most

```math
2U(1+2^{-125})\,\mathrm{Adv}^{\mathrm{prp}}(t')+\frac{Q}{2^{128}}+\frac{Q^2}{2^{257}}+\frac{(Q+U)U+2^{15}(Q+q)q}{2^{256}},
```

where $\mathrm{Adv}^{\mathrm{prp}}$ is the advantage against AES-256 as a pseudorandom permutation, and $t'=t+O(Q+U)+2^{26}(q+1)$.

This is the first form's bound. It follows from Theorem 10 below and Lemma 4 of the main page, with the counts of Section 3, and Theorem 10 also gives a bound for stolen seeds. At $U=2^{30}$ and $q=2^{94}$, the last three terms, the *oracle terms*, reach 1/2 at $Q=2^{126.7}$. We call this 126.7 bits, and count bits in this way throughout. Against sequential quantum queries the oracle terms give 62.2 bits, again as in the first form (Theorem 10Q). The hash calls are those of the main page's *suite P*, which makes whole calls of plain BLAKE3 and reads their output in 64-byte blocks. We assume that those blocks act as a random oracle ([hash modes](../systems/hash-modes.md)).

### What it costs

The first form has a *fast set* and a *short set* of parameters, and each has a counterpart in the second form. A *hash call* is one compression. The device is an emulated Cortex-M4 that computes everything twice and runs self-tests (Section 5).

| | Fast set (format 82) | Format 85 | Short set (format 81) | Format 86 |
|-|-|-|-|-|
| Signature, bytes | 7,775 | 6,620 | 7,146 | 6,396 |
| Signing on the device, cycles | 63M | 64M | 110M | 87M |
| Device RAM | 25 kB | 21 kB | 24 kB | 21 kB |
| Verifying in a circuit, hash calls | 271 | 297 | 240 | 264 |

Format 85 also needs 10 kB more flash than the fast set, and outside a circuit the second form takes 47 to 65% longer to verify. Part of the gain belongs to the new low-degree test, which alone would bring the first form to about 6.9 or 7.3 kB. FAEST-128 and ML-DSA-44 are shorter than all four of these formats, and ML-DSA-44 is also lighter on the device.

Suite K (Section 4) is the first form without nonces, on TurboSHAKE256. Its fastest set takes 10.5 kB and 81M cycles. With shown keys its bound has 124.2 bits, which 19 more calls of the hash raise to 126.7 if every accepted format makes them.

The theorem stops at two places. A circuit that checks the signature computes the hash itself, and so leaves the random-oracle model. Our circuit for the second form also adds rounds whose soundness is open (Section 6). And the theorem assumes no faults. Emulated faults extract the key from our firmware, and one glitch at a reset defeats even its guarded version (Sections 5 and 7).

## 2. The residue tail

We keep the notation of the main page. Results numbered 1 to 7 and the Corollary are found there, and Sections S0 to S13 in its supplements. In particular $`E=\mathbb{F}_{256}`$ is the field of the wires $\omega$, the map $\varphi_s$ is squaring repeated $2^s$ times, and $P[i]$ is coefficient $i$ of $P$. Within this section some letters, such as $q$, $t$ and $\rho$, are reused with local meanings.

### The commitment

Take $|\Sigma|=2^{16}$ and $|L|=2^{128}$, so that $D=[L:\Sigma]=8$. The $N$ positions $p$ have distinct points $\xi_p\in\Sigma$. Fix $k=Dk'$ and points $`\vartheta_1,\ldots,\vartheta_{k'}\in L`$ of degree $D$ over $\Sigma$, no two of them conjugate. The product $f$ of their minimal polynomials has degree $k$ and no root in $\Sigma$. By the Chinese remainder theorem, the map $`g\mapsto(g(\vartheta_a))_a`$ has kernel $(f)$ on $\Sigma[X]$, and is a bijection from $`\Sigma[X]_{<k}`$ to $L^{k'}$. Fix nonzero constants $\kappa_a\in L$, and put

```math
\mathrm{ev}(g)=\sum_a\kappa_a\,g(\vartheta_a).
```

The weights will be cut into $j$ pieces, where $j$ divides $k$. Each piece has degree at most $e=k/j-1$, and piece $i$ starts at degree $b_i=(e+1)i$, for $`0\le i<j`$. Put $d_0=k+\ell$ and $d=d_0+e$. The example in Section 1 has $k=16$, $j=4$ and $e=3$, as formats 85 and 86 do.

The prover commits to three kinds of row over $\Sigma$.

- There are $n_r$ *data rows* $`P_{\rho}`$. Their values $`P_{\rho}(\vartheta_a)\in L`$ are the *elements*. An element is either 16 wires, packed by an $E$-linear bijection, or one of the uniform pads $`a_{\tau},\varpi_0,\ldots,\varpi_6,\zeta`$, or unused. Given its elements, a data row is uniform of degree at most $d_0$. That leaves it $\ell+1$ free coefficients: $\ell$ to hide the opened columns, and one more to keep each unopened column unguessable.
- There are $j$ uniform rows $S_i$ of degree at most $d$, which mask the $j$ sums. With the data rows, they make $n_c=n_r+j$ rows $`P_1,\ldots,P_{n_c}`$.
- The low-degree test of round 1 has masks of its own.

The extra coefficient does the job of the first form's *spare* symbols, and that form's rows $\pi$ and $M$ are not needed. Its quantity $\Pi$, the sum of pads that hides the linear claim, becomes

```math
\Pi=\sum_s\varphi_s(\varpi_s)+\mathrm{ev}\Big(\sum_iX^{b_i}S_i\Big).
```

### The rounds

**Round 1** tests that all $n_c$ rows have degree at most $d$. A parameter $r$, with $`0\le r<D`$, chooses between two tests.

For $r=0$ we use the first form's test, the *base test* (Lemma 3). The prover sends $\eta$ combinations $R$ of the rows, with random coefficients in $\Sigma$, each under its own mask.

For $r\ge 1$ we use a [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), which we call *test M*. The prover sends only one combination, over $L$, but its coefficients are random polynomials of degree at most $r$. The challenge consists of uniform $c_t,\gamma_t\in L$ for $0\le t\le r$, and is expanded to the multipliers

```math
\Psi_q=\sum_{t\le r}\psi_{x(q,t)}X^t,\qquad\text{where }\psi_x=\sum_{t\le r}c_t\gamma_t^x.
```

The exponents $x(q,t)$ are distinct and lie below a bound $n'$. The mask is one uniform $\Lambda\in L[X]$ of degree at most $d+r$, committed as $D$ rows, and the message is $R=\Lambda+\sum_q\Psi_qP_q$.

In either test, a position $p$ *passes* if $R(\xi_p)$ equals the same combination of the entries of column $p$.

**Rounds 2 to 4** are the first form's. Their messages $\bar{m}$, $c'$ and $\hat{a}$ reduce the S-box equations to a claim that is linear over $`\mathbb{F}_2`$.

**Round 5** is the first form's *descent*. Each step sends one padded element $o_s$, draws a challenge $\delta_s$, and doubles the degree of the field over which the claim is linear. We go all the way to $L$, which takes $\nu=7$ steps (Lemma 2, with $L$ in place of $\Sigma$). The last claim reads

```math
\sum_{\rho,a}\upsilon_{\rho,a}P_{\rho}(\vartheta_a)+\mathrm{ev}\Big(\sum_iX^{b_i}S_i\Big)=Y,
```

with public $`\upsilon_{\rho,a},Y\in L`$. Let $`\mathsf{a}_{\rho}\in\Sigma[X]_{<k}`$ take the value $`\upsilon_{\rho,a}/\kappa_a`$ at each $\vartheta_a$. Cut it into pieces, $`\mathsf{a}_{\rho}=\sum_iX^{b_i}\mathsf{a}_{\rho}^{(i)}`$ with $`\deg\mathsf{a}_{\rho}^{(i)}\le e`$.

**Round 6** is the tail. The prover sends the $j$ polynomials

```math
W_i=S_i+\sum_{\rho}\mathsf{a}_{\rho}^{(i)}P_{\rho},
```

of degree at most $d$, and the verifier checks

```math
\mathrm{ev}\Big(\sum_iX^{b_i}W_i\Big)=Y.\qquad(\dagger)
```

An honest prover meets this check, because $`\mathrm{ev}(\mathsf{a}_{\rho}P_{\rho})=\sum_a\upsilon_{\rho,a}P_{\rho}(\vartheta_a)`$.

**Round 7** opens the columns. The challenge is the set $J$. The verifier checks that each $p\in J$ passes, and that all $j$ equations for $W_i(\xi_p)$ hold on column $p$.

Values that a check determines need not be sent. So an opened column carries only its data rows, and the verifier solves for the $S_i(\xi_p)$ and the test's masks. Likewise the prover omits $D$ coefficients of $`W=(W_i)_i`$, chosen so that the left side of $(\dagger)$ is a bijective function of them.

For AES-256 there are 17 challenges, against the first form's 19: three for the sumcheck go, and the descent gains one. Throughout, any basis with one monic polynomial of each degree may replace the powers of $X$.

### Why test M is sound

Both tests are analyzed by a union bound over sets of a little more than $d$ positions, so each set must have a tiny error. The base test buys this with more combinations: in format 87 it sends 320 bits for each coefficient. Test M sends 128, and the degree of the multipliers raises its error to the power $r+1$.

In exchange, test M certifies less. It shows only that the rows are *fractions*, with a common denominator of degree at most $r$. That suits the residue tail well. We need only the values at the points $\vartheta_a$, and a nonzero polynomial over $\Sigma$ of degree below $D$ cannot vanish there.

Below, $`\mathsf{c}_q(p)\in\Sigma`$ is the entry that a prover committed for row $q$ at position $p$, and $\bar{\mathsf{c}}(p)\in L$ is the entry for the mask. Some positions may be *erased*, with no column at all, and these never pass.

**Lemma M (test M extracts fractions).** Let $s=d+2+2r$, and fix any $`\mathsf{c}_q`$ and $\bar{\mathsf{c}}$, with erasures. Except with probability $\binom{N}{s}(n'/|L|)^{r+1}$ over the challenge, the following holds for every $R$ of degree at most $d+r$. If at least $s$ positions pass, then there are polynomials $\mathcal{D}\ne 0$ and $F_q$ over $\Sigma$, with $\deg\mathcal{D}\le r$ and $\deg F_q\le d+r$, such that $`\mathcal{D}\mathsf{c}_q=F_q`$ on the passing set for every $q$, and the fractions $F_q/\mathcal{D}$ are unique.

A set of $s$ positions passes only if the $\psi_x$ meet $r+1$ linear conditions. If they are independent, the challenge rarely meets them all. If they are dependent, the dependence is the denominator.

*Proof.* (a) Let $\alpha=(\alpha_0,\ldots,\alpha_r)$ be linearly independent polynomials of degree below $n'$ over $L$, and let $v\in L^{r+1}$. We claim that

```math
\Pr\Big[\sum_tc_t\alpha(\gamma_t)=v\Big]\le(n'/|L|)^{r+1}.
```

Draw the $\gamma_t$ in turn. Some nonzero functional vanishes on the at most $r$ earlier vectors, and takes $\alpha$ to a nonzero polynomial. So $\alpha(\gamma_t)$ lies in the span of the earlier vectors with probability at most $(n'-1)/|L|$. If $x$ draws do, the $c_t$ reach $v$ with probability at most $|L|^{-(r+1-x)}$. The binomial theorem sums these cases to the claim.

(b) On a set of $s$ positions put $\sigma_b(g)=\sum_p\iota_p\xi_p^bg(p)$, where $`\iota_p=\prod_{p'\ne p}(\xi_p+\xi_{p'})^{-1}`$. The interpolant of $g$ has degree below $s-a$ if and only if $\sigma_b(g)=0$ for all $`b<a`$. So if the set passes, then

```math
\sum_x\psi_xh_x=(\sigma_b(\bar{\mathsf{c}}))_{b\le r},\qquad\text{where }h_{x(q,t)}=(\sigma_{b+t}(\mathsf{c}_q))_{b\le r}
```

and the other $h_x$ are zero. Suppose that the $h_x$ span $\Sigma^{r+1}$, and hence $L^{r+1}$. Then the polynomials $\alpha_b=\sum_xh_x[b]T^x$ are independent, and (a) bounds the probability of this equation. The union over all sets of $s$ positions gives the lemma's error.

(c) Outside that event, the $h_x$ of a passing set of $s$ positions lie in a hyperplane over $\Sigma$. Its coefficients $\lambda_b$ give a polynomial $\mathcal{D}=\sum_b\lambda_bX^b\ne 0$ with $`\sigma_t(\mathcal{D}\mathsf{c}_q)=0`$ for all $t\le r$ and all $q$. So on this set each $`\mathcal{D}\mathsf{c}_q`$ agrees with a polynomial $F_q$ of degree at most $d+r$.

(d) It remains to glue the sets together. If two of them share $s-1$ points, then $`\mathcal{D}'F_q=\mathcal{D}F'_q`$ on those points. Both sides have degree at most $d+2r$, so they are equal. Swapping one point at a time connects all the sets, so they all give the same fractions. Write these as $F^0_q/\mathcal{D}^0$ over their least common denominator. A passing point at which some $`\mathcal{D}^0\mathsf{c}_q\ne F^0_q`$ is a root of $\mathcal{D}/\mathcal{D}^0$ for every set that contains it. There are at most $r$ such points, since any $r+1$ of them would lie in one set. The $\mathcal{D}$ of a set that contains them all serves on the whole passing set. ∎

### Knowledge soundness

Theorem 1 of the main page gives each challenge an *error*. Unless a satisfying witness can be extracted from the committed columns, an accepted prover must have been lucky at some challenge, and the error bounds the probability of that luck, whatever the prover sent before. This round-by-round form is the one that Fiat–Shamir needs.

**Theorem 8 (knowledge soundness).** Theorem 1 of the main page holds for the second form, with these changes. The challenges of the last sumcheck are absent. Each of the seven challenges $\delta_s$ has error $1/|L|$. The challenge of the base test has error $\binom{N}{d+2}|\Sigma|^{-\eta}$, and that of test M has the error of Lemma M. The error of $J$ is the probability that it lies inside a fixed set of $`d^{*}`$ positions, where $`d^{*}=d+e`$ for the base test and $`d^{*}=\max(d+1+2r,\ d+e+r)`$ for test M.

*Proof.* Take a challenge in round 1 that is not an exception of Lemma 3 or Lemma M, and any $R$. If at most $d$ positions pass the base test, or at most $d+1+2r$ pass test M, then $J$ must fall among them. Otherwise the rows are unique fractions on the passing set, with $\mathcal{D}=1$ for the base test. For test M the extractor finds them by solving for $\mathcal{D}$ on any $s$ passing points.

As $`r<D`$, we have $\mathcal{D}(\vartheta_a)\ne 0$. Define the elements and $\Pi$ by the values of the fractions at the $\vartheta_a$. They unpack to wires and pads, and are fixed before the challenge $\beta$ of round 2. Rounds 2 to 5 read only these values, so the first form's proof applies: if the wires do not satisfy the circuit and no challenge is lucky, the last claim is false.

Let that claim be false, and let $(\dagger)$ hold. Suppose that all checks of round 7 held at more than $d+e+r$ passing points. At those points

```math
\mathcal{D}W_i=F_{S_i}+\sum_{\rho}\mathsf{a}_{\rho}^{(i)}F_{\rho},
```

where $`F_{S_i}`$ is the numerator of row $S_i$. Both sides have degree at most $d+e+r$, so they are equal as polynomials. Evaluate at $\vartheta_a$, divide by $\mathcal{D}(\vartheta_a)$, weight by $\kappa_a\vartheta_a^{b_i}$, and sum over $a$ and $i$. The left side of $(\dagger)$ then equals the left side of the claim, so the claim is true, a contradiction. ∎

### Simulation

The *view* is what the verifier sees: the messages $R,\bar{m},c',\hat{a},o$ and $W$, and the data rows on $J$. Any witness can explain any view that meets $(\dagger)$, with one coefficient in each data row to spare.

**Theorem 9 (simulation, for any challenges).** Fix a satisfying $\omega$, the unused elements, all challenges, a view that meets $(\dagger)$, and the top coefficients $`\tau_{\rho}=P_{\rho}[d_0]`$. Exactly one tape gives them. Hence, if each challenge is any function of the earlier messages:

(a) Every entry of the view is uniform in its turn, except that $W$ is uniform subject to $(\dagger)$.

(b) Given the view and $\omega$, the data rows of any one column $p\notin J$ are uniform, so that it has $`h_{*}=16n_r`$ bits of entropy.

*Proof.* We solve for the tape. As in Theorem 2 of the main page, $\bar{m}$, $\hat{a}$ and $o$ fix the pads, and so all the elements. These fix $`P_{\rho}`$ modulo $f$, and the opened values fix it modulo $`Z_J=\prod_{p\in J}(X+\xi_p)`$. The two moduli are coprime, and $fZ_J$ is monic of degree $d_0$, so

```math
P_{\rho}=\tau_{\rho}fZ_J+(\text{a fixed polynomial of degree below }d_0).
```

Then $`S_i=W_i+\sum_{\rho}\mathsf{a}_{\rho}^{(i)}P_{\rho}`$, which has degree at most $d$ as required, and $R$ fixes the test's masks. This tape gives every entry of the view except perhaps $c'$. By completeness, the tape's own $c'$ meets $(\dagger)$. But $Y$ is $c'$ plus terms in the other entries, so only one value of $c'$ does, and the two agree.

All pairs of a view and a vector $`\tau=(\tau_{\rho})_{\rho}`$ are thus equally likely. As $\mathrm{ev}$ is onto, $(\dagger)$ always leaves $|\Sigma|^{j(d+1)}/|L|$ values of $W$, which gives (a). Given the view, $\tau$ is uniform, and $(fZ_J)(\xi_p)\ne 0$ for $p\notin J$, which gives (b). ∎

The theorem also covers a run that stops early: extend the run by any challenges with $p\notin J$.

The degrees matter. Firmware that draws the data rows, the $S_i$ or the test's masks with too few random coefficients still makes valid signatures, and they can leak. Verification will never show the mistake. It takes test vectors, or a computation of the rank of the map from tape to view.

### Masks one degree lower

The masks $S_i$ can, however, lose one degree. The top coefficient of each $W_i$ is then unmasked, but it involves only the $`\tau_{\rho}`$, which are independent of the witness. This lowers $d$, which helps soundness, and spends up to $j$ symbols of an unopened column's entropy. Formats 90 and 91 use it. With $e=2$, lowering the degree once more does leak in [a toy over $`\mathbb{F}_{16}`$](../../code/signing/aes-signature-residue-tail/sizing/rank_toy.py), for some weights.

**Lemma 9′ (masks one degree lower).** Let $e\ge 1$ and $d=d_0+e-1$, and let the $W_i$ have degree at most $d+1$. Let all else be as above at this $d$, with the $D$ omitted coefficients taken from degrees at most $d$.

(a) Completeness and Theorem 8 hold.

(b) Fix a satisfying $\omega$, the unused elements, all challenges, the vector $\tau$, and a view that meets $(\dagger)$ and

```math
W_i[d+1]=\sum_{\rho}\mathsf{a}_{\rho}^{(i)}[e]\,\tau_{\rho}\quad\text{for all }i.\qquad(\ddagger)
```

Exactly one tape gives them. Hence, if each challenge is any function of the earlier messages, the view has the following distribution, whatever $\omega$ is. The entries before $W$ are uniform in their turn. A vector $\tau$ is drawn uniformly, and $(\ddagger)$ sets the top coefficients. The rest of $W$ is uniform subject to $(\dagger)$, and the opened values are uniform.

(c) Given the view, $\omega$ and the unused elements, the data rows of a column $p\notin J$ are uniform on an affine space over $\Sigma$ of dimension at least $n_r-j$.

(d) If $`h_{*}=16(n_r-j)`$ is at least 256, Theorem 10 below holds for these masks too.

*Proof.* (a) All $n_c$ rows have degree at most $d$, as $d_0\le d$, and $`\mathsf{a}_{\rho}^{(i)}P_{\rho}`$ has degree at most $d_0+e=d+1$. The proof of Theorem 8 uses the degree of $W_i$ only once, and $\deg\mathcal{D}W_i\le d+1+r\le d+e+r$ still holds.

(b) As in Theorem 9, the view and $`\tau_{\rho}`$ fix $`P_{\rho}`$. Coefficient $d+1$ of $`\sum_{\rho}\mathsf{a}_{\rho}^{(i)}P_{\rho}`$ is the right side of $(\ddagger)$. So every tape meets $(\ddagger)$, and under $(\ddagger)$ the row $`S_i=W_i+\sum_{\rho}\mathsf{a}_{\rho}^{(i)}P_{\rho}`$ has degree at most $d$. The test's masks and $c'$ follow as before. A view fixes its challenges, so all pairs of a view and a $\tau$ that meet both conditions are equally likely. The $`\mathsf{a}_{\rho}^{(i)}`$ and $Y$ are functions of the entries before $W$. Given these and $\tau$, condition $(\dagger)$ leaves $|\Sigma|^{j(d+1)}/|L|$ values of the lower coefficients, because $b_0=0$, $k\le d$ and $\mathrm{ev}$ is already onto from degrees below $k$. So the stated distribution is uniform on the same pairs.

(c) Given the view, $\tau$ is uniform on the solutions of $j$ affine equations. The map $`\tau\mapsto(P_{\rho}(\xi_p))_{\rho}`$ is an affine bijection, as $(fZ_J)(\xi_p)\ne 0$. In (b) and (c), a run that stops early is extended as before.

(d) The main page's proofs use only two facts about the simulation. One is that the view can be drawn in its turn from the statement alone, and fixes the opened columns. The other is that an unopened column takes any given value with probability at most $2^{-256}$. That holds after its signing query by (c), and before it as in Theorem 10. ∎

## 3. The signature in the second form

The proof becomes a signature just as on the main page, with the hash calls of suite P. Each leaf is one oracle query on a whole column. The leaves have no salt, so an unopened column must be hard to guess.

The main page's bounds depend on the protocol through two numbers: $\varepsilon$, the largest error of a challenge after grinding, and $n_S$, a bound on the expected number of oracle queries in one signing.

**Theorem 10 (32-byte digests).** Let all digests have 32 bytes, let the masks $S_i$ have the degree of Theorem 9, and let $`h_{*}\ge 256`$ take the place of the main page's condition on the spare symbols. Then Theorem 3 of the main page (strong unforgeability), its Corollary (other relations and stolen seeds), its Proposition 1 (simulation) and its Theorem 4 (binding) hold for the second form. So does Theorem 7P (hidden keys) of Section S13, [the supplement on plain BLAKE3](aes-proof-signature-blake3.md), when commitments are accepted in one hidden-key format of this form. The formulas are the same, with $\varepsilon$, $n_S$ and the running times counted for this protocol.

*Proof.* Follow the proof of Theorem 3, reading $`d^{*}`$ for $d$ in $\varepsilon$ and in its case (A). Where that proof uses the spare symbols, use Theorem 9(b) after the column's signing query. Before that query the column's data rows are uniform, as $f(\xi_p)\ne 0$. A cap on siblings only shrinks the family of acceptable $J$.

The proof of Theorem 7P uses the calls that make and check the commitment, a tape call that holds the request and the witness in the clear, and the fact that $sid$ and the first round read the statement and the message. The second form keeps all of these. Theorems 8 and 9 serve for Theorems 1 and 2 as above. Two requests share the point of a leaf only if they agree on a column's data rows, which has probability at most $2^{-256}$ for each position. Leaves and the calls that give a request's digest are private points, whose addresses $n_S$ counts. So the term $n_Sq^2/2^{257}$ of $`\delta_{\mathrm{sim}}`$ already pays for both kinds of coincidence. ∎

### Formats and costs

In formats 85 to 91 every challenge has error at most $2^{-128}$ after grinding. Format 88 has short digests, and its round errors assume that the root admits at most $2^6$ columns at each position, as explained below. [Exact counts](../../code/signing/aes-signature-residue-tail/sizing/nonces.out) give $`n_S+1<2^{14}`$ in all seven formats. A signing makes at most $2^{25.1}$ queries, with every search run to the end of its range. A verification takes [fewer than $2^{17}$ products](../../code/signing/aes-signature-residue-tail/reference/sign_verify.out) of 64-bit words, and the extractor of Theorem 8 fewer than $2^{24}$ products of symbols. These values give the constants $2^{15}$ and $2^{26}$ of the main theorem.

The parameters are in Section 8. The second form's bytes and hash calls are counted by [the reference code](../../code/signing/aes-signature-residue-tail/reference/sign_verify.out), with the first block of each hash input cached, and by [the circuit generator](../../code/signing/aes-signature-residue-tail/circuit/rows.out).

| Format | Test | Bytes | Calls to sign | Calls to verify | Calls in a circuit: first signature; each further | Bound on forgery |
|-|-|-|-|-|-|-|
| 85 | M | 6,620 | 3,800 | 225 | 297; 258 | main theorem |
| 86 | M | 6,396 | 12,000 | 205 | 264; 225 | main theorem |
| 87 | base | 7,589 | 4,500 | 229 | 294; 256 | main theorem |
| 88, short digests | M | 5,780 | 6,500 | 223 | – | conjectured |
| 89, hidden key | M | 7,256 | 14,400 | 223 | 308; 264 | Theorem 10 |
| 90, deeper tree | M | 5,900 | 15,800 | 203 | – | Lemma 9′(d) |
| 91, deeper tree | base | 6,700 | 19,400 | 207 | – | Lemma 9′(d) |
| 82, first form, fast | base | 7,775 | 5,500 | 222 | 271; 250 | main page |
| 81, first form, short | base | 7,146 | 19,300 | 201 | 240; 219 | main page |
| 83, first form, hidden key | base | 8,909 | 19,100 | 257 | 312; 289 | Theorem 7P |

In the second form "each further" is the mean over a circuit that checks 14 signatures, and the second signature costs 7 to 8 calls more than the mean. Where a level of the tree has fewer nodes than there are paths, these circuits hash each node once. The same saving would take four calls off format 82, whose 20 paths end in 16 nodes.

The Merkle tree is binary only up to its *subtree height*. The root is one hash of the tops of all the subtrees, and every top that lies on no opened path is sent as a sibling. Formats 90 and 91 take a height of 10 in place of 6 to 8, which leaves fewer tops to send. Their longer paths suit verifiers outside a circuit.

A hidden key adds 240 bytes beside the signature, and the circuit's count includes the 8 calls that check them. The bound for format 89 has the two added terms of Theorem 7, and its oracle terms give [125.9 bits](../../code/signing/aes-signature-residue-tail/sizing/bits.out), with a constant term of $2^{-34}$ at $q=2^{94}$. If no seed is stolen, the weights of Proposition 13 below raise this to 126.7. They apply because suite P also reads the checksum $\mathsf{h}$ at one point with an address of its own, so that a query costs $\max(\varepsilon,2^{-128})=2^{-128}$ and not the sum.

All formats of one form share the keys $z,z'$, so a key has only the guarantee of the weakest format that verifiers accept. The two forms have separate keys. If both are in use, $U$ counts the keys of both.

**How much does the tail itself save?** With the base test it saves little: format 87 is 186 bytes shorter than the fast set. With test M, the fair comparison is the first form on test M, for which Lean gives the round errors (Section 9), though our theorems on signatures do not cover it. Take $k=16$, $r=3$ and no grinding in round 1. With ($N$, $\ell$, grinding bits for $J$, subtree height, cap) = (3584, 17, 8, 7, 122) or (1024, 24, 10, 6, 111), [we compute](../../code/signing/aes-signature-residue-tail/sizing/first_form_m.out) 6,912 or 7,344 bytes. Formats 86 and 85 are 7.5% and 9.9% shorter than these, and their last search for a nonce is about a fifth as long. These comparisons do not include the first form with Ligero's linear test, on its own rows, in place of the last sumcheck.

On one core of a 2.9 GHz Ice Lake server, [the reference code](../../code/signing/aes-signature-residue-tail/reference/times.out) signs in 1.2 ms with format 85 and 2.9 ms with format 86, and verifies in 0.231 and 0.201 ms. These are means of the best of several runs on each input. Timed in the same way, the fast and short sets sign in 1.0 and 2.8 ms and verify in 0.140 and 0.137 ms.

### Quantum queries

Part 3 of Section S13 proves the main page's quantum bounds for suite P in seven steps. Two of them depend on how a column is laid out, and the second form's columns make both easy. Many of their rows hold no wire, and an unopened column has far more than 256 bits of entropy.

**Theorem 10Q (the second form against quantum queries).** Take the setting of Section S13, part 3, with formats 85, 86, 87, 90 and 91 in place of the short and fast sets, and let no other format of this form be signed or accepted. Then Theorems 5W and 6W hold as stated there, and so do Theorems 5 and 6 of the main page.

*Proof.* We follow the seven steps. The cells are as in S13, and [the counts](../../code/signing/aes-signature-residue-tail/sizing/nonces.out) show that these formats keep within the limits on tops, messages and challenges.

In step 1, the blocks of the tape have the distinct offsets of Section 8, so a new request has a fresh tape.

In step 2, let $`\mathcal{Z}_r`$ be the leaf cells, at any position and under any head, that match the signer's column in the rows without wires. These are the data rows that hold only pads or unused elements, the $S_i$ and the masks of the test. The tape alone fixes them, and their values at any one position are uniform. They have 384 bits in formats 85, 86 and 90 and 832 in the others, so $p_Z\le 2^{-384}$. In units of $`\sqrt{d_QQ/2^{256}}`$ the step costs $4\sqrt{q2^{-128}}\le 2^{-15}$. Two signers meet in such a cell with probability at most $Nq^22^{-384}\le q2^{-278}$.

Step 3 uses Theorem 9(a), or Lemma 9′(b) in formats 90 and 91. We draw the view first, without the key, and then the vector $\tau$ given the view.

In step 4 we switch the unopened leaves back to the oracle. After that, nothing reads $\tau$ beyond what the view shows. By Theorem 9(b) or Lemma 9′(c), a query at position $p$ equals the unopened column of one signature with probability at most $`2^{-h_{*}}`$, and $`h_{*}\ge 384`$. A union over the signatures gives $\vartheta\le q2^{-384}\le 2^{-290}$, which is below the $2^{-256}$ that S13 allows. A search finds no nonce with probability below $2^{-253}$. This proves Theorem 6W.

In step 5 the sums that define $\mathfrak{a}$ and $\mathfrak{l}$ come to at most 29 and 345, with the larger term taken at each place of the chain. These are within $2^6$ and $2^{11}$.

Steps 6 and 7 use the shape of the tree and the chain, which has not changed, and Fact 1 of Section S2. That fact follows from Theorem 8 as it does from Theorem 1, and a set of at most $\ell$ columns lies inside a set of $`d^{*}`$. ∎

The oracle terms give [62.2 bits](../../code/signing/aes-signature-residue-tail/sizing/quantum.out) against sequential queries, or 61.8 with the constant of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) in place of ours. As in S13, the theorem does not cover stolen seeds, faults, signing queries in superposition, or keys for which a hidden-key format is signed or accepted.

The proof is for signers that search the full range of each nonce. [Our firmware](../../code/signing/aes-signature-residue-tail/device/shown.c) gives up after 28 to 32 times the mean number of tries in its long searches, and so [refuses](../../code/signing/aes-signature-residue-tail/sizing/cut_and_lists.out) with probability about $2^{-40.5}$, $2^{-43.8}$ and $2^{-41.0}$ in formats 85, 86 and 87. Lemma R of S13 covers such signers too, if each search stops at a public bound fixed by $(bid,gid)$ and a refusal shows nothing else. Its proof needs the columns, digests and states in the table of a withheld signature to be unread and hard to guess. Here an opened column has at least 448 uniform bits in its data rows, and a nonce of a round before the last passes with probability about $2^{-5}$ or more, above the $2^{-10}$ of that proof. The lemma adds at most 16 to the sum for $\mathfrak{a}$. As $`29+16<2^6`$, Theorem 5W keeps its constants for every rate of refusal.

We estimate the AES term as Section 8 of the main page does, with the inverter's circuits counted for the points of these formats. Take a reduction without quantum RAM, which passes over all $q$ signatures at each query, and an attacker whose own gates are few beside those that the reduction adds. For sequential queries the term is about $Q^2/2^{129.4}$, and the whole bound still gives 62.2 bits. For an attacker of depth $2^{64}$ it is about $Q^2/2^{131.2}$ and decides the bound, which gives 65.1 bits.

### Short digests, a conjecture

Merkle siblings fill more than half of a signature in format 85. Format 88 shortens the digests on the lowest $h=6$ levels of the tree to 24 bytes, under a salt. Such digests can collide within our budget of queries, so the root binds only a list of columns at each position, as in [our AES line signature](aes-line-signatures.md).

As long as no three inputs share a digest, each short level at most doubles the list, to $2^h$ columns in all. The union bound of Lemma M then grows by a factor $2^{hs}$, where $s=d+2+2r$. A larger $r$ can pay for that, though it also raises $`d^{*}`$ and so the error of $J$. The round errors of format 88 are proved in Lean with this bound on the lists as a hypothesis (Section 9).

The step from there to a signature is open. Triples are not the obstacle: three of $Q$ inputs share an address and a digest with probability at most $Q^3/(6\cdot 2^{384})$, which is [$2^{-6.5}$](../../code/signing/aes-signature-residue-tail/sizing/cut_and_lists.out) at $Q=2^{126.7}$. But Lemma M needs the lists to be fixed when the first challenge is drawn, and they need not be. A query can supply a short digest that an earlier node already reads, up to about $Q^2/2^{194}\approx 2^{59}$ times on average, and a column then joins a list late. Theorem 9 of the line signature treats such late links for its own tree.

**Conjecture (short digests).** Let the lowest $h\le 7$ levels have salted 24-byte digests, and let $r\ge 1$. Suppose that the error of test M, multiplied by $2^{hs}$ for $s=d+2+2r$, is still at most $2^{-128}$. Suppose also that every other challenge has error at most $2^{-128}$ after grinding, that $`h_{*}\ge 256`$ and that $`n_S+1<2^{15}`$. Then the signature keeps the bits of the main theorem, for an ideal hash and a classical forger.

Accepting such a format would weaken the quantum bound of every key, since short digests collide sooner, and would lose its improvement for attackers of limited depth.

## 4. No nonces: suite K and walks

A signer that searches for nonces may fail to find one. For a random oracle this is very unlikely, but that is no help to a theorem that treats the hash as one fixed function. Can we drop the searches, so that honest signatures verify under every hash?

Suite K does this for the first form, by using the *plain profile* of Section S1 of [the supplement on hidden keys](aes-proof-signature-hiding.md). Letters now have their meaning on the main page, so that $d=k+\ell-1$. Three things change.

- The signer sends all of its last polynomial $V$. The first form leaves out the top coefficient, which the verifier can recover only if no challenge $\rho_i$ of the sumcheck is zero.
- The tree is cut into $\ell$ subtrees of $2^h$ leaves, and $J$ has one position in each. So the positions are always distinct, and always need the same number of siblings.
- There is no grinding.

A cheating prover needs $J$ to fall inside a fixed set of $d$ positions. That set must meet every subtree, which leaves only $k-1$ points to spare. If it has $1+x_i$ points in subtree $i$, then $\sum x_i\le k-1$, and the error of $J$ is

```math
\prod_i\frac{1+x_i}{2^h}\le 2^{k-1-h\ell}.
```

More columns bring this to $2^{-128}$, and more combinations do the same for the low-degree test. The rounds in between cannot be mended in this way, because their errors are small multiples of $1/|L|$. With a shown key the multiple is 7 for the challenge $\beta$, 6 for $b_0$, and 2 for each of the eight challenges $b_i$ and $\rho_i$ with $i\ge 1$. So $\varepsilon=7/2^{128}$.

The hash is TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)), which we model as a random oracle. A *point* of the oracle is a string with its domain byte, and $Q$ counts whole calls. A 64-bit address in each string fixes its role, format, round, place and length. No input is cut into a chain of calls: $sid$, a leaf, a node, the root and a round take one call each, and the whole tape is the output of one call, on $z'$ followed by $bid$, $gid$, the statement, $m$, $aux$ and the witness. Strings that begin with the seed or $z'$ have a domain byte of their own, and no other suite may use these domain bytes or seeds. A key belongs to one network, whose name lists the accepted formats, so a new list means new keys.

**Theorem 11 (suite K).** Theorems 3 and 4 of the main page, its Corollary and its Proposition 1 hold for suite K. With $\varepsilon=7/2^{128}$, as in our formats with shown keys, Theorem 3 gives 124.2 bits.

*Proof.* The main page argues about abstract points, and needs that no point holds two digests of one type, which is still so. Its Theorem 2 simulates the view for every $\rho$, zeros included. The simulator solves the check $`(*)`$ on $V$ for some coefficient $V[\ell+j]$ with $\mathrm{eq}(\rho,j)\ne 0$. There is one, since these weights sum to 1. ∎

### Walks

Grinding makes each of a forger's tries cost more queries. A fixed chain of hashes does the same with no search. If a challenge is lucky with probability $7/2^{128}$ but takes seven queries to compute, then each query is worth $2^{-128}$ again. The price is that the verifier must follow the chain too. [Beullens, Kleinjung and Vercauteren](https://eprint.iacr.org/2019/498) and [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/756) use such slow challenge hashes to shorten signatures.

We call the chain a *walk*, and the format fixes its length $t_i$ in each round $i$. After that round's call, make $t_i-1$ more, each on the previous digest alone and under its own address. Read the challenge from the last point, the *challenge point*.

**Lemma 12 (walks).** Let $\epsilon_i$ be the error of challenge $i$. With walks, Theorem 11 holds with $Q\max_i\epsilon_i/t_i$ in place of $Q\varepsilon$, where the maximum runs over the challenges of all accepted formats. The signer's and verifier's counts of queries, $n_S$ and $n_V$, rise by $\sum(t_i-1)$.

The thing to show is that a forger can neither share one walk between two tries nor borrow one from the signer.

*Proof.* We follow the proof of Theorem 3, whose events Col and Luck are a collision of digests and a lucky challenge. Each added point reads one digest and gives one of a different type. So the bound on Col, the simulation in Game 2 and the reading back of transcripts from the table of queries all stand.

Give a query of the adversary or the verifier the weight $\epsilon_i$ if Col has not occurred and it is a new challenge point of round $i$ that reads back. Give all others weight 0. The weight is fixed before the answer and bounds the probability of Luck there. So Luck comes before Col with probability at most the expected sum of the weights.

A weighted point has the $t_i-1$ earlier points of its walk in the table. Each point of a walk fixes its successor, so different challenge points have disjoint walks. None of these points comes from a signing query, since the signer finishes its walks and the challenge point is new. So if round $i$ has $N_i$ weighted points, then $\sum t_iN_i\le Q$ in every run, and the weights sum to at most $Q\max_i\epsilon_i/t_i$. In part (b) of the Corollary, the real signers also finish their walks within one signing query, and each weighted point belongs to one seed. ∎

Walks of length 7 for $\beta$, 6 for $b_0$ and 2 for the other $b_i$ and the $\rho_i$ restore 126.7 bits, provided that every accepted format walks. They take 19 more calls and no more bytes. [Our implementation](../../code/signing/aes-signature-residue-tail/nonce-free) has three sets with shown keys, all with $k=8$ and $\eta=6$.

| Format: without walks; with | $N$, $h$, $\ell$ | Bytes | Permutations to verify: without walks; with |
|-|-|-|-|
| 69; 75 | 864, 5, 27 | 10,528 | 235; 254 |
| 70; 76 | 1472, 6, 23 | 9,856 | 227; 246 |
| 71; 77 | 4352, 8, 17 | 8,640 | 210; 229 |

### Suite K against quantum queries

**Theorem 11Q (suite K against quantum queries).** Take suite K with TurboSHAKE256 ideal, the formats of the table above (all without walks, or all with them), messages of 256 bits, and keys for which no other format is signed or accepted. The game and hypotheses are those of Theorem 3 of the main page, except that the hash can be queried in superposition, with $q\le 2^{94}$ classical signing queries to $U\le 2^{30}$ keys. Let a query read one whole call, on an input of any length. Then Theorems 5W and 6W of Section S13 in [the supplement on plain BLAKE3](aes-proof-signature-blake3.md) hold as stated, with $\varepsilon=7/2^{128}$, and so do Theorems 5 and 6 of the main page.

*Proof.* We follow the seven steps of S13, part 3. A cell is now the whole output of one call. A call of a round holds its next state in the first four words and its challenge in the rest, and a call in a walk reads only the state before it. Addresses are part of the string, so distinct points are distinct strings and cells are independent. There are no nonces, no refusals and no `abs` calls, and every $g_e$ is 0.

Steps 1 to 4 use the layout of the table and Theorem 2. In step 1 we switch every string with the secret domain byte that starts with a seed and an address for keys, or with a $z'$ and an address for a tape, so $\vartheta=U/2^{256}$ as before. The tape's call holds the whole request, so a new request has a fresh tape. All six formats have $k=8$ and five zerocheck rounds, and hence the 16 rows of the short and fast sets, in the same order. So rows 0 to 7 hold no wire (step 2), and rows 8 to 14 consist of wires and $\ell$ random coefficients (step 4). Theorem 2 holds for all values of the challenges, and its view contains all of $V$, so step 3 needs no test on $\rho_i$. With $N\le 4{,}352$, two signatures agree on rows 8 to 14 at some position with probability below $2^{-248}$, which the slack in $1.01$ and in $2^7q$ covers.

In step 5 each call of the chain is programmed on the cells whose state is the signer's, with $p_Z=2^{-256}$. The chain has 19 calls, or 38 with walks, and so the sum that defines $\mathfrak{a}$ in S13 is 19 or 38. The tree shows at most $\ell(1+h)+\ell h$ digests, and the sum that defines $\mathfrak{l}$ is at most 338. Both are within the constants $2^6$ and $2^{11}$.

Step 6 needs that no input has two slots that name the same address, and that none names its own. The root reads $\ell$ tops at distinct places, a node its two children, and a call of the chain the call before it. A cell is bad if it outputs a label, which is counted as before, or if it is a challenge point whose challenge is lucky. By Theorem 1, with the error of $J$ computed above, the lucky values of a cell have density at most $\varepsilon$. That covers a last call that gives $J\subseteq\mathcal{C}$ for a set $\mathcal{C}$ of at most $\ell\le d$ columns. Step 7 is unchanged, since round 0 holds $(gid,pk,m)$ in the clear, and all lengths are fixed by the format. ∎

For sequential queries, the oracle terms then give [60.8 bits](../../code/signing/aes-signature-residue-tail/sizing/quantum.out), with walks or without. As in Theorem 10Q, stolen seeds are not covered. The proof gains nothing from walks, whereas grinding brings suite P's oracle terms to 62.2 bits. The AES term, estimated as in Section 3, leaves 60.8 as it is, and brings the whole bound to 65.0 bits at depth $2^{64}$.

### Hidden keys

In Section S0 of [the supplement on hidden keys](aes-proof-signature-hiding.md), the device signs under a commitment $(\mathsf{u},\mathsf{w})$ to its public key. The *host*, the untrusted computer that drives the device, proves separately that the commitment holds an enrolled key. That proof is the *link*. In suite K the hash $\mathsf{h}$ of $\mathsf{u}$ is one call, on $gid$ and $\mathsf{u}$. By Lemma 5 of S0, the link and the signature speak of the same key unless $\mathsf{h}$ is bad, which has probability at most $2^{-128}$, or a public constant $\mathsf{n}$ is bad, which has probability at most $2^{-129}$.

Theorem 7(a) therefore adds $(Q+q)2^{-128}+2^{-129}$ to the term $Q\varepsilon$. We can do slightly better, because one query may try for a lucky challenge or a bad $\mathsf{h}$, but not for both.

**Proposition 13 (hidden keys).** Fix a network and one hidden-key format in advance. Let the two hashes that the link computes, $\mathsf{pad}$ and WRD (Section S1, part 9), be fixed functions independent of the oracle. Let the forger steal no seed. It wins with a link witness for some $pk_i$ and a valid signature under that commitment, on a message $m$ that no key equal to $pk_i$ signed. Then Theorem 7(a) holds for suite K, with its terms $Q\varepsilon+(Q+q)2^{-128}+2^{-129}$ replaced by

```math
Q\max(\varepsilon,2^{-128})+q2^{-128}+2^{-129}.
```

With walks, read $\max_i\epsilon_i/t_i$ for $\varepsilon$, as in Lemma 12.

*Proof.* The proof of Theorem 3 uses the fact that the circuit computes $F$ only in its last step. Until then it needs a statement that $sid$ and the first round read in the clear, as they read $(\mathsf{w},\mathsf{h})$ and $m$ here. So the argument for Theorem 11 covers forgeries in the hidden-key format: Game 2 simulates all signing queries, and Col and the reading back are unchanged. As in Theorem 7, the public calls by which a signer derives its commitment are part of a signing, and count in $n_S$ and not in $Q$.

Exclude a bad $\mathsf{n}$. The value $\mathsf{h}$ comes from one point, which holds $gid$ and all of $\mathsf{u}$. Its bad outputs depend only on $\mathsf{u}$ and have density at most $2^{-128}$, by Lemma 5. Give each new such point this weight, and each new challenge point its weight as in Lemma 12. A query has one address, and the points for $\mathsf{h}$ lie on no walk, so the weights of the $Q$ queries sum to at most $Q\max(\varepsilon,2^{-128})$. Signing queries add $q$ points for $\mathsf{h}$.

Suppose that no weighted event occurs, so that the forgery's $\mathsf{h}$ is good for its $\mathsf{u}$. If the forged root is that of a signing query to a key $j$, then outside Col the two have the same statement and message. That query's witness and the link witness are for the same $\mathsf{w}$ and $\mathsf{h}$, so $F(z_j)=pk_i$ by Lemma 5. A key equal to $pk_i$ signed $m$, and the forger has not won. Otherwise Theorem 1 gives wires that satisfy the statement, and by Lemma 5 they hold a preimage of $pk_i$. ∎

The hidden-key relation P5 has more S-boxes, and $\varepsilon=9/2^{128}$ on a set whose first and last challenges have errors at most $2^{-128}$. That gives [123.8 bits](../../code/signing/aes-signature-residue-tail/sizing/bits.out). At $k=16$, walks of 24 more calls in all raise it to 126.7. As in Theorem 7, the bound has a constant term that remains however few queries the forger makes: $q2^{-128}$, which is $2^{-34}$ at $q=2^{94}$.

[Our three such sets](../../code/signing/aes-signature-residue-tail/nonce-free/tests.out) have 12,880, 11,728 and 10,384 bytes, with 240 more for the commitment, and take 262, 247 and 231 permutations to verify without walks or the commitment. The proposition treats forgery only: we do not carry Theorem 7(b), that the key stays hidden, over to suite K.

### In the flat design

Our *flat design* is a ledger without recursion, in which validators derive every challenge from digests on chain. Section S9 of [the supplement on that design](aes-proof-signature-flat-design.md) tries several places for the signature. Its option I checks it inside the wallet's proof, where protection against theft is heuristic because the circuit computes the hash. In [a model of that circuit](../../code/signing/aes-signature-residue-tail/nonce-free/payment_rows.py) on 64-bit words, suite K's 10,528-byte set takes 313 permutations: 235 to verify without walks, and 78 for the key stream with which that design encrypts the signature. With its arithmetic it occupies as much of the wallet's circuit as 607 permutations would, against 663 for the format of Section S9.

## 5. On the device

The host sends the device a request, and the device signs once the user has *approved* it on the device's own screen. A single glitch could make it open one tape twice and give away the key. So our firmware computes everything twice, in two *lanes*, and refuses if they disagree. This is the main page's *schedule S⁻*.

A [*wallet shell*](../../code/shared/device-shell/) surrounds the signer, checking the request, displaying it and waiting for approval. The firmware also runs *self-tests*: it hashes its own code, tests its memory and computes a known answer. The table lists mean cycle counts, in millions, taken from the cycle model of an emulated Cortex-M4 with no wait states, so they are a model's counts and not a board's. The cost of the nonce searches is derived from the cost of a single try. The signer-only column draws on [the signers of this page](../../code/signing/aes-signature-residue-tail/device/cycles.out) and, for the first form, on [those of Section S13](../../code/signing/aes-proof-signature-blake3/device/run.out). The following three cover the firmware with the shell, run from reset through its last wipe, again [for this page](../../code/signing/aes-signature-residue-tail/device/whole.out) and [for the first form](../../code/signing/aes-proof-signature-blake3/device/whole.out).

| Format | Bytes | Signer alone | Firmware without the known answer | Whole firmware | RAM as linked, kB |
|-|-|-|-|-|-|
| 85 | 6,620 | 40 | 48 | 64 | 20.8 |
| 86 | 6,396 | 64 | 72 | 87 | 20.6 |
| 87 | 7,589 | 40 | 48 | 64 | 22.5 |
| 89, hidden key | 7,256 | 131 | 140 | 183 | 29.8 |
| Suite K, fastest set, no walks | 10,528 | 58 | 65 | 81 | 29.2 |
| Suite K, shortest set, no walks | 8,640 | 196 | 202 | 221 | 25.0 |
| First form, fast | 7,775 | 41 | 48 | 63 | 25.0 |
| First form, short | 7,146 | 88 | 95 | 110 | 23.7 |

With the long searches run to the firmware's bounds, the whole firmware would [take](../../code/signing/aes-signature-residue-tail/device/whole.out) 96M, 155M, 82M and 293M cycles in formats 85, 86, 87 and 89, against [about 140M and 490M](../../code/signing/aes-proof-signature-blake3/device/whole.out) for the fast and short sets. Suite K has no search, and its time does not vary.

For nearly the same mean cycle count, format 85 is 1,155 bytes shorter than the fast set and uses 4.2 kB less RAM, while needing 10 kB more flash. Format 89 competes most directly with [our proof of a BLAKE3 preimage](signer-proof-payments.md). Computed twice, that proof needs [138M](../../code/systems/recursive-design-specification/firmware.out) cycles and about half the RAM. However, it is 11,568 bytes long, compared with 7,496 for the signature and its commitment. [Our SPHINCS+C variant](recursive-hash-signer.md) requires 317M cycles and 29 kB per signature. On the other hand, it offers 150.9 bits for an ideal hash, and its firmware runs within 16 kB of RAM, which no format in the table does.

One pass of format 85's signer takes about 20M cycles, in about 20 kB with the signature. On a real board, [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) sign once with MQOM's two faster sets at NIST category 1 in 38 to 77M cycles and 10 to 12 kB, leaving out the buffers for key and signature. They list ML-DSA-44 at 12M cycles and 5 kB, and in our shell, with two passes and self-tests, it [takes 28M in 10.4 kB](../../code/signing/stock-mldsa-proof/device/run.out). Both have shorter signatures than any in the table, and so has FAEST-128.

### Two lanes are not enough

Two known attacks [take the key](../../code/signing/aes-signature-residue-tail/device/wallet_faults.out) of our firmware for format 85, as they do in the first form (Section 7 of the main page).

- **Watch the refusals.** Force one bit of the key to zero in one lane. The device refuses exactly if the bit was one, and 256 approved runs gave the key. This is an ineffective fault attack, of the kind that [Dobraunig et al.](https://eprint.iacr.org/2018/071) develop against redundant ciphers.
- **Fault both lanes alike.** The tape also depends on optional random bits, the *noise*, which repeat if the device's generator is dead or under the attacker's control. Replay a request with the same noise, and flip the same bit in both lanes. The lanes can then agree on new challenges for the old tape, as in the attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic signatures. Together the two runs can open enough columns to interpolate the rows, which hold the key. This gave the key in 26 of 200 replays, and nothing in 200 runs with fresh noise.

The same tests tried 600 random single faults on each of formats 85 and 87, and 5,545 in the control code of format 85. We found no secret in the replies, with one seed and one method of recovery. But 61 faults in the control code let an altered reply out, four wrote secret bytes over the screen after the approval, and 701 stopped the device with secrets still in RAM. One random fault in the shell gave a valid signature on another message, and one let an invalid reply out. One skipped instruction also disables the known-answer test.

## 6. Inside the recursive prover

Our [recursive design](../systems/recursive-design.md) checks signatures inside hash-based proofs that anyone can merge. Its prover works in *recursive steps* of a fixed size, each of which can verify earlier proofs. In the design's 81 kB variant a step has room for 3,903 hash calls. The design's own signature, our SPHINCS+C variant, takes 1,663, and the last step of a wallet's proof holds just one. Section S4 of [the supplement on faults](aes-proof-signature-faults.md) puts the first form's verifier in that place, where six checks of the fast set or seven of the short set [fit](../../code/signing/aes-signature-residue-tail/steps/steps.out). Here the circuit computes the hash, so unforgeability becomes an assumption.

A good part of a verifier's arithmetic is spent on the weights of the final claim. Within a circuit, the weights come from the host, which proves them correct in more rounds. The signatures of a step all share the challenges of those rounds. The first form calls for 21 of these *shared rounds*, or 24 if the key is hidden. Section S4 terms them the appendix and proves them sound in the random-oracle model. [Our circuit for the second form](../../code/signing/aes-signature-residue-tail/circuit) runs [40 to 58](../../code/signing/aes-signature-residue-tail/circuit/hashed_words.out) of them when it checks between 1 and 14 signatures, and whether those rounds are sound has not been settled. One necessary condition is clear. Every value those rounds read must first be hashed, or else a forgery could be made with no key.

The shorter signature does not help here, as it is only a witness in the proof. The last step has [1,679 calls](../../code/signing/aes-proof-signature-faults/circuit/steps.out) available for the checks, and finding its key in the account's list costs each check six more calls. Into that budget go [six checks of format 85 in 1,596 calls, or seven of format 86 in 1,619](../../code/signing/aes-signature-residue-tail/circuit/rows.out), as many checks as the first form manages. A step that verifies no other proof can hold 14 checks of format 85, one fewer than the 15 it holds of the fast set.

## 7. Faults and a guarded firmware

Schedule S⁻ loses the key because its refusals can be seen. The main page's *schedule S* tries to leave nothing to see. When the lanes disagree, it reruns the stage, and it sends the signature at a time that does not show the rerun.

### In a model

Section S3 of [the supplement on faults](aes-proof-signature-faults.md) treats a run as a list of *cells*, pieces of program that a supervisor starts in turn. Among other things, it trusts the memory protection that confines each cell, a timer, the latch that records approval, and the supervisor to start only honest cells. Its executable model has symbolic hashes and a finite menu of faults, and shows only public values whenever one cell or one stored word is faulted.

[A second model](../../code/signing/aes-signature-residue-tail/faults) adds the wallet shell and regards the wallet's viewing key as public. Like the first model, it reveals nothing but public values under one such fault. Its cells run from several separate copies of the code, and this remains true if any one copy is swapped for an arbitrary program. Words stuck at a value are outside its scope. Two faults defeat it. Two chosen faults give the seed in a single run that the user never approves, and by inspection they would do so whichever of our signers the shell ran. Two equal faults give $z$. We know of no chip that provides all that these models trust.

### On an emulated core

[The *guarded firmware*](../../code/signing/aes-signature-residue-tail/guarded) comes closer to the model than our other signers. It runs format 85, without the shell, on an emulated core with models of memory protection, a timer and traps. A short supervisor runs 35 cells, and the two lanes and a standby lane lie in three separately compiled copies of the code. It [sends after 70M cycles](../../code/signing/aes-signature-residue-tail/guarded/equal_bytes.out) on average, against 40M for the unguarded signer. Its time limits assume memory without wait states.

In [a sample](../../code/signing/aes-signature-residue-tail/guarded/sample.out) of 8,000 random transient faults in the cells that handle secrets, every run sent the true signature at the true time. Another 16,000 flipped bits of registers, in the other cells and the supervisor, sent no secret. But the firmware does not meet the model, and [these faults](../../code/signing/aes-signature-residue-tail/guarded/weaknesses.out) defeat it.

- **A glitch at reset gives the seed.** A warm reset leaves registers and RAM as they were, and the boot code lies outside the model. The host plants code and a table of addresses in a request, has it approved once, and resets the device at a moment when the registers point to them. One glitch at boot, which flips two bits of the program counter or skips three instructions, then runs that code before the memory protection is on, and it sends the seed. We found eight such moments after the approval, and none before it. If RAM and the registers are set directly to chosen values, the same glitch sends the seed with no approval. The unguarded firmware, and that of the SPHINCS+C variant, have no such protection at all. The only cure that we know is a chip that clears its registers at reset or cannot run code from RAM.
- **A held bit of RAM leaks.** Holding one bit at a fixed value is a single fault, but it outlasts the rerun, and the refusals return. Held while the trees are computed and then released, it reveals one bit of the seed per approval, and 256 approvals gave the whole seed. Held to the end, it always led to a refusal.
- **Flipped bits of flash disable wipes.** Two bits turn off both wipes of memory at the start of a run. Of the supervisor's 2,656 bits, flipped one at a time in mid-run, about a third stop the device with secrets left in RAM, and two make it refuse early with secrets left there.
- **Faults in the supervisor show in the timing.** About 1% of flipped register bits and [3% of skipped instructions](../../code/signing/aes-signature-residue-tail/guarded/campaign.out) move the time of sending. Some of the moved times differ between keys, and whether they depend only on public values is open.
- **Two equal faults** give the key on a replay, as in the model.

## 8. Byte format of the second form

We specify the format by its differences from the first form's, which is in Section S1 of [the supplement on hidden keys and quantum proofs](aes-proof-signature-hiding.md), with the hash calls of [Section S13](aes-proof-signature-blake3.md), part 1. We use their ASCII names, and a *word* has 64 bits. Whatever is not changed below stays: the fields and their constants, the relations `S` and `P5` with the outer bytes of `P5`, the calls of suite P with their limits, the rounds and nonces, the reading of `J` and the device rules. Both relations have `16 | nw` and `2 | np`. The suite number `su` is 7 in `gid` and `Gen`. Tags do not hold the suite number, so format numbers must be distinct across both forms.

In the rules below, `j`, `e`, `r` and `d` are those of Section 2. In the rules taken from S1 and S13, `d` is also that of Section 2, while `j`, `e` and `r` mean what they mean in S1 and S13. The other new names are these.

| Name | `Sg` | `k'` | `d0` | `sh` | `vt_a` | `kp_a` | `rows` | `nc` | `La` | `cm_t` | `gm_t` | `psi` | `al` | `V_i` |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| Symbol | $\Sigma$ | $k'$ | $d_0$ | $h$ | $`\vartheta_{a+1}`$ | $`\kappa_{a+1}`$ | $n_r$ | $n_c$ | $\Lambda$ | $c_t$ | $\gamma_t$ | $\psi$ | $\mathsf{a}$ | $W_i$ |

Polynomials are written in the basis `N_i` of S1, so `N_t` stands for $X^t$ and `N_((e+1)i)` for $X^{b_i}$. The products `N_((e+1)i) N_t`, for `i < j` and `t <= e`, have the degrees 0 to $k-1$. Products in this basis follow from the rule that `N_i W_b` is `N_(i+2^b)` if bit `b` of `i` is clear, and `N_i + N_(i-2^b) W_(b+1)` otherwise. Here `W_b` is the polynomial of that name in S1.

**Symbols.** `Sg` is the subfield of `K` with $2^{16}$ elements.

- Bit `i` of a 16-bit symbol stands for the product of `be_(2^b)` over the set bits `b` of `i`. So bit 15 is the word `487fc64e9636f697`, and as symbols `om(8) = 000b` and `om(32) = 002e`.
- The elements `lb_t = be_16^t0 be_32^t1 Z^t2`, for `t = t0 + 2 t1 + 4 t2`, are a basis of `L` over `Sg`. Here `be_16 = e96f9805d6ce0bb0` and `be_32 = ed57ce778f0d6244`.
- For `4 | u`, `words(F_0..F_(u-1))` lists the symbols `F_i[c]` in order of `c`, then of `i`. Each four in a row, `s_0..s_3`, give the word `sum s_t lb_t`.
- `Tr'_s(y) = sum_(i < 128/2^s) phi^(i 2^s)(y)`. The dual basis of `pack16` under `Tr'_3` is `dv_i = du_i (1 + Z)` and `dv_(8+i) = du_i`, for `i < 8`.

**Parameters.** A set is `(N, ht, k, j, tb, r, eta, sh, l, g1, g, cap, nz)`. The bit `tb` is 0 for the lower masks of Lemma 9′, and `cap` counts words. Put `e = k/j - 1`, `d0 = k + l` and `d = d0 + e - 1 + tb`. Let `rs` be the least power of 2 above `r`. Test M uses the exponents `rs q + t`, so $n'$ is `rs nc`. For `a < k'` put `vt_a = Z + om(2a)` and `kp_a = be_a`, and let `ev_i(F) = sum_a kp_a N_((e+1)i)(vt_a) F(vt_a)`. A set must meet these conditions.

- `64 | N`, `2^ht | N`, `N <= 2^16` and `l <= 6 floor(64/hb)`.
- `k = 8k' <= 32`, and `j` is 4 or 8. If `tb = 0` then `e >= 1`.
- `r <= 6`, `d + r <= 63` and `d0 + e <= 63`.
- If `r > 0` then `eta = 8`. Otherwise `4 | eta` and `nc + eta <= 121`.
- `sh <= min(7, ht)`, and if `sh > 0` then `r > 0`.
- `16(rows - j [tb = 0]) >= 256` and `Gr <= 4`.
- The three linear maps marked (#) below are bijective.

In place of `plain`, the last word of the input of `gid` is `j + tb 2^16 + r 2^32 + sh 2^48`.

**Rows.** The elements are, in order, the wires `t_u = pack16(v_16u..v_16u+15)` for `u < nw/16`, and then the `np' = T + 10 + 2nz` pads `a_t`, `p_0..p_6` and `ze_0..ze_(2+2nz)`. There are `rows = ceil((nw/16 + np')/k')` data rows. Element `u` is the value of `P_(u div k')` at `vt_(u mod k')`, and unused elements have weight 0.

The rows over `Sg` are, in order, the data rows, of degree `d0`, and `S_0..S_(j-1)`, of degree `d`. Together these are `P_0..P_(nc-1)`, with `nc = rows + j`. Then come `La_0..La_(eta-1)`, of degree `d + r`, for `nr = nc + eta` rows in all.

Symbols are hashed as *bit planes*. Places `0..nr-1` hold one symbol of each row. If `sh > 0`, the next four hold the salt `sa`, 16 bits each, low bits first. The rest are 0. There are `Gr = ceil((nr + 4 [sh > 0])/32)` blocks. Block `q` consists of 16 little-endian 32-bit words, and bit `x` of its word `b` is bit `b` of place `32q + x`.

**Sign.** For `i <= d + r` and `q < Gr`, the block `B[tape](z'; bid, gid, hs, m, req, noise, sec; 4i + q)`, read as planes, gives coefficient `i` of places `32q..32q+31`. The salt `sa` is coefficient 0 of its places, and the other symbols from place `nr` on are dropped. Cut each row at its degree. Add to each data row the polynomial of degree below `k` that moves its wire elements to `t_u` and leaves its other elements alone (#). The pads are the resulting values.

A leaf is `leaf_p = B[leaf](sid; planes of the column at om(p); p)`. A digest at height `s < sh` has word 3 cleared, and is sent as 3 words. For `s <= sh`, `node(s, p)` reads 3 words from each child and then `sa`, so `s` also fixes the length of a node's input. Send `root`, and then `sa` if `sh > 0`. A device that computes each stage twice (Section 7 of the main page) derives `sa` afresh in each computation. The steps, each with its message `M`, are as follows.

- *Step 0.* `M = (gid, hs, m)`, followed by `sa` if `sh > 0`, with the nonce as in S1. If `r > 0`, the challenges are `cm_0, gm_0, .., cm_r, gm_r` in `L`, and `psi_x = sum_t cm_t gm_t^x`. If `r = 0`, they are the symbols `Ga_0..Ga_(nc+eta-2)`, the 16-bit pieces of the challenge words, low bits first.
- *Step 1.* If `r > 0`, then `M = R[0..d+r]` in `L`, where `R = sum_t lb_t La_t + sum_(q < nc, t <= r) psi_(rs q + t) N_t P_q`. If `r = 0`, then `M = words(R_0..R_(eta-1))`, where `R_x = La_x + sum_q Ga_(x+q) P_q`. The nonce and challenges are as in S1.
- *Steps 2 to 5* are as in S1, with `Pi = sum_(s < 7) phi^(2^s)(p_s) + sum_i ev_i(S_i)`. The public bytes are padded to `8np + 16`.
- *Step 6.* For `s = 3..6`, put `o_s = p_s + sum_u rt(ga_u) Tr'_(s+1)(dv_i t)`, where byte `u` is byte `i` of element `t`. The elements here are the wires, then `pub` in pairs of words, then 1. `M`, `de_s`, `y` and `ga` are as in S1.
- *Step 7* has no message. The weight `wt` of a wire element or a public element is `sum_i ga dv_i` over its bytes. The weights of `a_t`, `p_s` and `ze_i` are `th_t`, `de_s` and `chi pw_i`. Add `wt(t) t` to `y` for each public element `t`, including 1. For each data row `q`, the symbols `al_(q,i,t)`, with `i < j` and `t <= e`, solve `sum_(i,t) al_(q,i,t) kp_a (N_((e+1)i) N_t)(vt_a) = wt(element k'q + a)` for all `a` (#).
- *Step 8.* `V_i = S_i + sum_(q,t) al_(q,i,t) N_t P_q`, with coefficients `0..d0+e`. The message `M = words(V_0..V_(j-1))` is hashed whole, but its first two words are not sent. The nonce has `nb = 3` bytes and `gb = g` grinding bits. `J` and its test are as in S1, with the size of `Sib` counted in words.
- *Step 9.* Send the data rows at `J_0, J_1, ..`, at 2 bytes for each symbol, then `Sib`, and then zeros up to the length `len = 32 + 8 [sh > 0] + 2 eta(d+r+1) + 16 np' + 2j(d0+e+1) + 3 [g1 > 0] + 7 + nz + 2 rows l + 8 cap`.

**Verify** is as in S1. The two unsent words are fixed by `sum_i ev_i(V_i) = y` (#). At each opened position, the values of the `S_i` follow from the `V_i`, and those of the test's masks from `R`.

**The sets.** In each set below the maps (#) are bijective. The last column [computes](../../code/signing/aes-signature-residue-tail/sizing/round_errors.py) the errors of the first and last challenges after grinding, as $-\log_2$ rounded down. At step 0 this is the test's error in Theorem 8 times `2^-g1`, and for format 88 also times $2^{hs}$. At step 8 it is $`d^{*}!/(d^{*}-\ell)!`$ times `2^(-hb l - g)`.

| Format, relation | `N, ht, k, j, tb, r, eta, sh, l, g1, g, cap, nz` | `rows` | `len` | $`d^{*}`$ | $`h_{*}`$ | Steps 0; 8 |
|-|-|-|-|-|-|-|
| 85, `S` | 1024, 6, 16, 4, 1, 3, 8, 0, 26, 0, 6, 448, 5 | 28 | 6,620 | 52 | 448 | 187.2; 128.8 |
| 86, `S` | 3584, 7, 16, 4, 1, 3, 8, 0, 18, 0, 5, 500, 5 | 28 | 6,396 | 44 | 448 | 139.3; 128.5 |
| 87, `S` | 1024, 7, 8, 8, 1, 0, 20, 0, 21, 5, 6, 396, 5 | 55 | 7,589 | 29 | 880 | 128.3; 128.4 |
| 88, `S` | 2048, 7, 16, 4, 1, 6, 8, 6, 23, 0, 1, 366, 5 | 28 | 5,780 | 55 | 448 | 137.7; 128.8 |
| 89, `P5` | 4096, 8, 24, 4, 1, 4, 8, 0, 19, 0, 6, 488, 7 | 43 | 7,256 | 57 | 688 | 162.1; 128.0 |
| 90, `S` | 4096, 10, 16, 4, 0, 3, 8, 0, 18, 0, 4, 440, 5 | 28 | 5,900 | 43 | 384 | 137.1; 128.3 |
| 91, `S` | 4096, 10, 8, 4, 0, 0, 24, 0, 16, 0, 2, 388, 5 | 55 | 6,700 | 25 | 816 | 160.4; 128.7 |

## 9. Lean

[The Lean proofs](../../lean/signing/aes-signature-residue-tail) cover the second form as an interactive proof. They give Theorem 8 with Lemma M (`PubR.rbrM`, `PubR.rbrP`) and completeness (`joinM`, `joinP`). For full runs they give Theorem 9 (`sim`) and the simulation in Lemma 9′ (`sim_low`), with explicit formulas for the part of the view that the sent values determine (`view`). The byte format's points, forms and omitted symbols for shown keys and `tb = 1` are an instance of these theorems (`fmtShown`), and its descent gives the weights of `sim`'s prover (`weightsShown`). An example carries the instance to format 90, with the degree lowered by one. In formats 85 to 91, every round has error at most $2^{-128}$ after grinding (`tail_list_test`, `tail_unique_fit`, `tail_hidden_key`). For format 88 the bound on the lists is a hypothesis. For format 89 the hidden-key circuit is not modeled, so the conclusion is only that the wires satisfy whatever constraints the verifier is given.

For the first form they add the following to the main page's Lean.

- Theorem 1 with the error of a random set $J$ (`few_set`), and errors of at most $2^{-128}$ for any coefficients that evaluate to the byte format's forms (`format_sound_all`).
- Simulation of a run that stops early, given a causal extension of its challenges (`sim_cut`).
- For an ideal oracle with the calls of suite P, one set and no signer, a bound of $Q/2^{128}+Q^2/2^{257}$ on the probability of an accepted signature, given already parsed and expanded, from which the key is not extracted (`ls_P`). The verifier, which here has no cap on siblings, accepts an honest signature in that form if its grinding bits are zero, no $\rho_i$ is zero, and its positions are distinct and below $N$ (`honest_all`).
- Round errors and completeness with test M (`Pub.rbrM`, `Pub.completeM`, `ls_aes_M`), for the two sets of Section 3, and for two with short digests given the bound on the lists.
- The algebra of the shared rounds (`shared_hints_sound`), and the integrity of schedule S as a symbolic machine without time or hiding (`any_order`, `spoiled`, `lanes_hidden`).

One theorem, `rec_fast`, concerns the recursive design with the fast set. It assumes a mechanical check of the circuit files and of the chain's table of configurations. The check [passes](../../code/signing/aes-signature-residue-tail/steps/steps.out), as compiled code, on our circuits for both variants of the design, without the optional clause by which the last step proves a payment's actions itself, in a table with one branch on a test network. The check fixes a hash constant of that network, so a table with a recursive branch passes it there only. The theorem also assumes a collision-free list of real hash calls from which every proof, at any depth, can be extracted. On that list each fold of deferred claims is sound, the descent from a proof to its children ends, and every history proof and every proof of a sync service decodes, as in the assumption of Theorem 5(c) of [the specification](../systems/recursive-design-specification.md). If the validator then accepts one line of raw blocks from the empty state, with constant issuance, the design's own transparent pool and a separate circuit key for each branch, the ledger's laws hold: honest notes on the chain stay covered by the pool's funds while unspent, and are spent at most once. Moreover, each spent honest note with threshold $t$ has $\max(1,t)$ entries in its list of keys whose key and message satisfy the signature's constraints on real BLAKE3. If the chain also has branches that are not recursive, an entry may instead pass the check of their hash-based signer. The exceptions are that someone finds a collision of a hash, a preimage of zero, or [the simulation trapdoor](../../08-zero-knowledge.md), in the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). The theorem does not show that these constraints express our verifier, or that an honest signature satisfies them, and nothing in it refuses the key that fills unused signature checks, whose seed is public. Of its hypotheses, only the check is run; no chain is exhibited that meets them all.

Unforgeability, Theorems 10Q and 11Q, Lemma 9′(d), Lemma 12 and Proposition 13 are argued on paper only, and Lean models neither the parsing of a signature's bytes nor our code.

## 10. Prior work and tests

The residue tail stands on the three works credited in Section 1. [Cascudo and Giunta](https://eprint.iacr.org/2021/694) and [Diamond and Posen](https://eprint.iacr.org/2024/504) give other ways to pass between a small field and a large one. Masked Reed–Solomon rows also go back to Ligero.

The base test follows [Feneuil and Rivain](https://eprint.iacr.org/2025/1085). Test M is related to the degree correction of [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/390). [Our page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md) treats it in general, in Theorem 1 for uniform multipliers and powers, and in Theorem 1G with Lemma 4 for the challenge used here. The cap on siblings follows [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) and [Baum et al.](https://eprint.iacr.org/2024/490). [Chiesa and Yogev](https://eprint.iacr.org/2021/188) analyze Merkle trees with separated domains, and in [a second paper](https://eprint.iacr.org/2021/281) allow digests short enough to collide. On side channels, [Aranha et al.](https://eprint.iacr.org/2025/1261) give a compact, constant-time FAEST for small devices, [Feneuil, Rivain and Warmé-Janville](https://eprint.iacr.org/2025/520) mask related signatures cheaply, among other ways by opening fewer shares than the sharing's degree allows, and [Fluhrer](https://eprint.iacr.org/2024/500) protects a hash-based signer.

[The reference code](../../code/signing/aes-signature-residue-tail/reference) accepts 200 of 200 signatures in each format of the second form, and [rejects](../../code/signing/aes-signature-residue-tail/reference/reject.out) a flip in any byte of a sample signature. A toy over $`\mathbb{F}_{16}`$ and [a test on the reference signer](../../code/signing/aes-signature-residue-tail/reference/rank.out) both find the ranks that Theorem 9 predicts. The device signers give the same bytes as the reference on three test inputs each.
