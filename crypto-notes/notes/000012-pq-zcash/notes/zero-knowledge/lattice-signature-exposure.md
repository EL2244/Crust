# What a lattice signature may show, and a split-prover barrier

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a spend is [authorized](../../goals.md#r3) by a curve signature under a freshly rerandomized key. The signature can be published, because the key does not reveal whose it is. And since the signature sits beside the payment's zero-knowledge proof, a wallet can [sign and prove in either order](../../goals.md#r6).

ML-DSA, the lattice signature of FIPS 204, does not set out to hide who signed: anyone can test a whole signature against a public key. The direct remedy is to [check the signature inside the wallet's hash-based proof](../signing/hidden-stock-signatures.md) and publish none of it. Then the proof must wait for the signature, and it grows. In [a prototype](../signing/product-lane-signature-proof.md), one hidden ML-DSA-87 signature takes the proof from 66 kB to 88 kB, or to 77 kB if all keys share one matrix.

Two shortcuts suggest themselves. We could publish part of the signature, and leave less to check inside the proof. Or we could make most of the proof early, and hand it to someone who adds the signature and finishes. The first goes surprisingly far: after one small change to the secret key, most of a signature can be shown without revealing whose it is. The second, done in the natural way, meets a barrier.

## The parts of a signature

ML-DSA follows Lyubashevsky's *Fiat–Shamir with aborts*. A key has a public matrix $A$, short secret vectors $s_1,s_2$, and $t=As_1+s_2$. To sign a message with digest $\mu$, the signer draws a random *mask* $y$ and rounds $Ay$ to its high bits, the *commitment* $w$. It hashes $\mu$ and $w$ to a *challenge* $c$, and computes the *response* $z=y+cs_1$. If the result fails certain tests, the signer throws this *trial* away and draws a new mask.

The signature carries $c$ and $z$, but not $w$. The verifier recovers $w$ by rounding $Az-ct$, which is close to $Ay$, and checks that $\mu$ and $w$ hash to $c$. What its rounding leaves over is the *remainder*.

To save space, the public key omits the low bits of $t$, called $t_0$, so the verifier rounds only an approximation of $Az-ct$. The signature therefore also carries *hints*, which mark the coordinates where this rounding would come out wrong. A signature has room for only so many hints, so one of the tests rejects a trial that needs too many.

We call the part that we publish a *view*. A view is *key-free* if its distribution is the same under every key, and it *links* if an observer can tell which of two keys made it. Our observer knows all the keys, even the secret ones. The digest $\mu$ hashes the public key along with the message, so we add a secret *salt* to every message.

## Rejection tilts the challenge

The challenge is a hash value, so it looks like the safest thing to publish. But we see only the challenges of accepted trials. Suppose that there are just two challenges, 0 and 1. Alice's key accepts half of the trials with challenge 0 and a quarter of those with challenge 1, and Bob's does the reverse. The hash is fair, yet two thirds of Alice's signatures carry a 0, against one third of Bob's.

In general, a key that accepts challenge $c$ at the rate $a(c)$ tilts the distribution of $c$ in proportion to $a(c)$. In ML-DSA the tilt comes from the limit on hints, because the number of hints depends on $ct_0$; [Blain](https://arxiv.org/abs/2610.10992) measures how the weight of the hints depends on $t_0$. The tilt is slight: we estimate that one challenge tells two typical keys apart with an advantage of about one in a thousand. It depends only on $t_0$, which the proof of unforgeability already treats as public. But a private payment needs a far smaller advantage than that, and Theorem 1 gives three ways to get it.

**Hide the challenge.** It is enough to hide part of the hash's input. If $b$ bits of $w$ stay secret, then the visible bits fit $2^b$ commitments, each with a challenge of its own. Their acceptance rates average out, and the tilt shrinks by a factor of $2^{b/2}$. Hiding $\mu$ works in the same way.

**Make the rate constant.** Run the unmodified signing algorithm on a secret key in which $t_0$ has been overwritten with zeros. This *zeroed signer* never sets a hint, so it never rejects a trial for having too many. Its keys are no longer standard, and we verify its signatures against the full $t$. Section F relates their unforgeability to that of Dilithium, the scheme behind ML-DSA.

**Thin the output.** Discard signatures with favored challenges until every key has the same tilt. Alice would discard half of her 0s, and Bob half of his 1s. Whether this can be done cheaply for all ML-DSA keys is open (Section I).

## What can be shown

The table compares the zeroed signer with the standard one. The standard signer gets one adjustment, because its hint test very slightly favors one of the 16 values that a coordinate of $w$ can take. So the *host*, the computer that drives the signing device and makes the proof, *recounts* the hints by a rule that treats all 16 alike. For a typical key, the count is too high once in a few million signatures, and the host then asks again.

A power of two in the table bounds the statistical distance between one signature's view and a key-free distribution. Here and throughout, a pair "x / y" is for ML-DSA-65 / ML-DSA-87.

| Row | View | Standard signer, with recount | Zeroed signer |
| --- | --- | --- | --- |
| 1 | The salted digest $\mu$ | key-free, if the signer always answers | the same |
| 2 | $w$, with $\mu$ hidden | $2^{-141}$ / $2^{-228}$ | $2^{-179}$ / $2^{-272}$ |
| 3 | $c$, or $(\mu,w)$ | shows the tilt (Section C) | $2^{-179}$ / $2^{-272}$ |
| 4 | The *truncated view*: $(\mu,w)$, and $z$ less the 6 / 5 low bits of each coefficient | shows the tilt | $2^{-134}$ / $2^{-201}$ |
| 5 | $z$ alone | open (Section I) | open |
| 6 | $(c,z)$; or $w$ with $z$ less 4 bits; or the remainder of the verifier's rounding | links (Section G) | links |

The line between rows 4 and 6 is a count of bits. If $w$ is to be independent of the visible part of $z$, then the hidden part of $z$ has to supply nearly all of its randomness. In ML-DSA-87, $w$ has 8,192 bits. Hiding five bits in each of the 1,792 coefficients of $z$ supplies 8,960, and hiding four supplies only 7,168.

Row 6 is for keys with independent matrices, as standard keys have. The view $(c,z)$ links by a test that is efficient given $t$, with advantage at least 0.68 / 0.61. The other two link almost surely, but by a search with unlimited computation.

The table is for an honest signer with a uniform digest and truly random masks. It treats SHAKE as a random oracle, and averages over a uniform matrix. Each bound is for one view alone. Rows 1 and 2 are both safe for the standard signer, but the same signature shown in both ways gives row 3.

Section E passes from one signature to many, and to a signer that derives its digest and masks by hashing, from a salt and randomness of 256 fresh bits each. Let $\varepsilon_V$ be the power of two that the table gives for a view $V$. An observer holds $N$ keys, asks adaptively for $Q$ signatures without repeating a message, and makes $q_H$ classical hash queries, with all three numbers below $2^{111}$. By Theorem 3, its advantage in linking is at most

```math
3\varepsilon_V\sqrt{QN}+(q_H+Q+1)2^{-254}.
```

The second term pays for the hashing, since the observer may guess a salt or the signer's randomness. The recount's retries raise its $2^{-254}$ to $2^{-220}$, and the truncated view adds a term $QN2^{-203}$. The theorem also covers quantum queries, with a larger second term.

Withholding part of a signature to keep its signer anonymous is the idea behind the anonymous signatures of [Saraswat and Yun](https://eprint.iacr.org/2009/307) and the partial signatures of [Bellare and Duan](https://eprint.iacr.org/2009/336). Both consider an observer who holds the secret keys, and both credit the idea behind our salt, hidden randomness in the message, to [Yang, Wong, Deng and Wang](https://eprint.iacr.org/2005/407). For Schnorr signatures, which do not abort, Bellare and Duan show the challenge and withhold the response, as in row 3. Others have also found it useful to do without hints. [Policharla, Westerbaan, Faz-Hernández and Wood](https://eprint.iacr.org/2023/414) verify a hint-free variant of Dilithium inside a STARK, and [Kosuge and Suzuki](https://eprint.iacr.org/2026/1731) publish $t_0$ and drop the hints to make ML-DSA into a ring signature.

This page asks whether an accepted signature shows whose key made it. Three other notes ask what signing may show without harm to the secret key. Note 000007 proves in Lean that [every attempt may show](../../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) its commitment $w_1$, its challenge and the positions that fail the norm checks. Note 000001, on threshold ML-DSA, counts [how fast unrejected responses give the key away](../../../000001-threshold-ml-dsa/ideas/walls/leaks-and-counts.md), and shows [how to make the rejection tests public](../../../000001-threshold-ml-dsa/ideas/test-opened/wrapped-response.md). Note 000003 simulates [what the timing of a signer shows](../../../000003-fast-mlkem-mldsa/writeup/signing-time.md), challenges included, from $t$ alone. Such a view is harmless to the secret key, but it depends on $t_0$, and so it can link.

## Handing off an unfinished proof

Our hash-based proof commits to a table of codewords, and later opens the table at a few random positions. There the verifier compares it with the *folded word*, a random combination of the rows that carries the claim being proved. An early prover who wants to fall silent, without handing over its table, would naturally open some positions in advance. But a prover who knows the positions before it is bound to the folded word can do what the zero-knowledge simulator does, and make up a word that fits.

Section H works this out for [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), according to the number of positions opened early.

- With up to 64, anyone can imitate the early prover's messages, openings and folded word for a true statement, without its witness. If that prover uses true randomness, the imitation is within statistical distance $2^{-118.7}$ (Theorem 7).
- With up to 8,192, the length of the folded word, a false statement survives the verifier's 48 checks among them with probability at least 0.26. Here challenges come from a random oracle, and no other evaluation of the folded word is fixed early (Theorem 8).
- With more than 256, the openings also reveal linear functions of the data that the table's randomness should hide (Theorem 8).

The barrier forces only an order: the folded word must be bound before the positions are known. It implies no cost by itself. Section H lists ways to respect that order and the cases that remain open, and Section I gives the sizes of the proofs that hide a signature.

## A. Distances

We want bounds that survive $2^{64}$ signatures. Adding up statistical distances would cost 64 bits. The Hellinger distance grows only with the square root of the number of samples, and so costs 32. [Yasunaga](https://eprint.iacr.org/2021/110) shows how to use it in this way in security games.

All sets are finite. For distributions $P,P'$, the statistical distance $\mathrm{TV}$ is half the $\ell_1$ distance. Put $\mathrm{BC}=\sum\sqrt{PP'}$, and define the Hellinger distance $\mathsf{h}$ by

```math
\mathsf{h}^2=1-\mathrm{BC}=\tfrac{1}{2}\Vert\sqrt{P}-\sqrt{P'}\Vert_2^2.
```

It is a metric with values in $[0,1]$. For a function $M\ge 0$ we write $|M|$ for its sum, and for a random variable $X$ we write $\Vert X\Vert=(\mathbb{E}X^2)^{1/2}$.

Part (b) of the following lemma suits rejection sampling, since it compares two distributions through their weights before normalization.

**Lemma 1 (distances).** (a) $`\mathrm{TV}\le\sqrt{1-\mathrm{BC}^2}\le\sqrt{2}\,\mathsf{h}`$. Applying the same random map to both distributions does not increase $\mathsf{h}$.

(b) Let $`M,M^{*}\ge 0`$, with $`M^{*}\ne 0`$ and with $M=0$ wherever $`M^{*}=0`$. Let $P=M/|M|$, or any distribution if $M=0$, and let $`P^{*}=M^{*}/|M^{*}|`$. Between $P$ and $`P^{*}`$, both $\mathsf{h}^2$ and $\mathrm{TV}^2$ are at most $`|M^{*}|^{-1}\sum(M-M^{*})^2/M^{*}`$.

(c) Let an adversary make $Q$ adaptive requests, each naming some $i\le N$. In one run each request is answered by an independent draw from $P_i$, and in another by an independent draw from $`P^{*}`$. The two transcripts have $`\mathrm{TV}\le(2Q\sum_i\mathsf{h}^2(P_i,P^{*}))^{1/2}`$. If the second run draws from $`P'_i`$ instead, they have $`\mathrm{TV}\le Q\sum_i\mathrm{TV}(P_i,P'_i)`$.

*Proof.* (a) By Cauchy–Schwarz, $\sum|\sqrt{P}-\sqrt{P'}|(\sqrt{P}+\sqrt{P'})\le\sqrt{(2-2\mathrm{BC})(2+2\mathrm{BC})}$, and $1-\mathrm{BC}^2\le 2(1-\mathrm{BC})$. For a random map with kernel $k(y\mid x)$, Cauchy–Schwarz gives $(\sum_xkP)^{1/2}(\sum_xkP')^{1/2}\ge\sum_xk\sqrt{PP'}$. Summing over $y$ shows that $\mathrm{BC}$ does not fall.

(b) If $M=0$, the bound is 1. Otherwise $\mathrm{BC}=\cos\theta$, where $\theta$ is the angle between the vectors $\sqrt{M}$ and $`\sqrt{M^{*}}`$. The distance from $`\sqrt{M^{*}}`$ to the line through $\sqrt{M}$ is $`|M^{*}|^{1/2}\sin\theta`$, so $`\sin^2\theta\le\sum(\sqrt{M}-\sqrt{M^{*}})^2/|M^{*}|`$. Each term of the sum is $`(M-M^{*})^2/(\sqrt{M}+\sqrt{M^{*}})^2\le(M-M^{*})^2/M^{*}`$. Finally $1-\cos\theta\le\sin^2\theta$, and (a) gives $\mathrm{TV}\le\sin\theta$.

(c) Given the history, the adversary's next request has the same distribution in both runs. So each request multiplies $\mathrm{BC}$ by at least $1-x$, where $`x=\max_i\mathsf{h}^2(P_i,P^{*})`$. Now use $1-(1-x)^Q\le Qx$ and (a). The second claim is a hybrid argument over the requests. $\square$

## B. What rejection sampling discloses

This section applies to any Fiat–Shamir scheme with aborts. Suppose that, for each fixed challenge, an accepted trial looks nearly the same under every key. The key can then show only through how often each challenge is accepted. [Barbosa et al.](https://eprint.iacr.org/2023/246) and [Devevey et al.](https://eprint.iacr.org/2023/245) met a related bias as a gap in proofs of unforgeability: programming only accepted transcripts shifts the hash toward challenges that are accepted.

**The signer.** Let $\mathcal{W}$ be the set of commitments and $\mathcal{M}$ the set of digests. The hash $H$ is a random function on $\mathcal{M}\times\mathcal{W}$, whose values are independent and identically distributed. We write $`\mathbb{E}_c`$ for the mean over a challenge with that distribution.

Fix a key, independent of $H$. A trial on $\mu$ draws fresh randomness, computes a commitment $w$ from it, and sets $c=H(\mu,w)$. It then aborts, or outputs a response whose *disclosed part* is $v$. The signer repeats trials until one is accepted.

**Real and ideal weights.** Let $m(w,c,v)$ be the probability, over a trial's randomness, that the commitment is $w$, that challenge $c$ would be accepted, and that the disclosed part would be $v$. We may scale $m$ by any positive constant. We compare it with the ideal weight

```math
m^{*}(w,c,v)=a(c)\,\nu(w)\,\nu'(v).
```

Here $\nu$ is uniform on $\mathcal{W}$, and $\nu'$ is a key-free distribution with $m=0$ wherever $\nu'=0$. The rate $a\ge 0$ may be any function of $c$ with mean $`\bar{a}=\mathbb{E}_ca>0`$.

Two numbers now describe the key. The first, $\sigma$, measures the tilt, and the second, $\varepsilon$, measures everything else:

```math
\sigma^2=\frac{\mathrm{Var}(a)}{\bar{a}^2},\qquad\varepsilon=\frac{\sqrt{\chi}}{\bar{a}},\qquad\text{where }\chi=\mathbb{E}_c\sum_{w,v}\frac{(m-m^{*})^2}{\nu\,\nu'}.
```

We also write $\sigma_W=\sigma|\mathcal{W}|^{-1/2}$ for what is left of the tilt after averaging over all commitments.

**The output.** Once $H$ is fixed, each commitment has just one challenge on $\mu$. So the signer outputs $(w,v)$ with weight $`M_{\mu}(w,v)=m(w,H(\mu,w),v)`$. Define $`M_{\mu}^{*}`$ likewise from $`m^{*}`$, and put $`Z_{\mu}=|M_{\mu}|`$. The output has distribution $`P_{\mu}=M_{\mu}/Z_{\mu}`$, or an arbitrary one if $`Z_{\mu}=0`$. The observer knows all of $H$, and we never program it. Means and norms below are over the choice of $H$.

**Theorem 1 (disclosure).** (i) *Distance from the ideal.* We have $`\Vert Z_{\mu}/\bar{a}-1\Vert\le\varepsilon+\sigma_W`$ and $`\mathbb{E}\sum|P_{\mu}-M_{\mu}^{*}/\bar{a}|\le 2\varepsilon+\sigma_W`$.

(ii) *Showing the challenge shows the tilt.* Take a second key with the same $\nu'$, and with rate $a'$, errors $`\varepsilon',\sigma'_W`$ and output $`P'_{\mu}`$. Put $`\Delta=\frac{1}{2}\mathbb{E}_c|a/\bar{a}-a'/\bar{a}'|`$. Then

```math
|\mathbb{E}\,\mathrm{TV}(P_{\mu},P'_{\mu})-\Delta|\le\varepsilon+\varepsilon'+(\sigma_W+\sigma'_W)/2.
```

The test whether $a(c)/\bar{a}>a'(c)/\bar{a}'$, which reads only $c$, has advantage at least $`\Delta-2\varepsilon-2\varepsilon'-\sigma_W-\sigma'_W`$.

(iii) *Hiding part of the commitment.* Let $w=(w',w'')$, where $w''$ has $2^b$ values and $b\ge 0$. Compare the distribution of $(w',v)$ under $`P_{\mu}`$ with that of a uniform $w'$ and an independent $v$ drawn from $\nu'$. Both $\Vert\mathsf{h}\Vert$ and $\Vert\mathrm{TV}\Vert$ are at most $\varepsilon+\sigma 2^{-b/2}$.

(iv) *Hiding the digest.* Let $\mu$ be uniform and hidden, so that $(w,v)$ has distribution $`\mathbb{E}_{\mu}P_{\mu}`$. Between this and $\nu\nu'$,

```math
\Vert\mathsf{h}\Vert\le 1.02\,\varepsilon+\sigma|\mathcal{M}|^{-1/2}+100(2+\sigma)|\mathcal{W}|^{-1/2}.
```

(v) *Thinning.* Let $\alpha\le a$ be a key-free rate with values in $`\{0\}\cup[\alpha_0,\infty)`$, mean $\bar{\alpha}>0$ and standard deviation $`\sigma_{\alpha}\bar{\alpha}`$. Using secret randomness, keep an output with probability exactly $\alpha(c)/a(c)$, read as 0 if $a(c)=0$, and otherwise sign the same $\mu$ again. Between the kept output and the key-free distribution proportional to $\alpha(H(\mu,w))\nu\nu'$,

```math
\mathbb{E}\mathsf{h}^2\le 1.02\chi/(\alpha_0\bar{\alpha})+10^4\sigma_{\alpha}^2/|\mathcal{W}|.
```

By (ii), the view $(\mu,w,c,v)$ is key-free exactly when the normalized rate $a/\bar{a}$ is, up to the stated errors.

*Proof.* Each value $H(\mu,w)$ is distributed as $c$. So by linearity, for every function $\varphi$,

```math
\mathbb{E}\sum_w\varphi(w,H(\mu,w))=\mathbb{E}_c\sum_w\varphi(w,c).\qquad\text{(L)}
```

In particular, $`\mathbb{E}\sum(M_{\mu}-M_{\mu}^{*})^2/(\nu\nu')=\chi`$.

(i) By Cauchy–Schwarz, $`(\sum|M_{\mu}-M_{\mu}^{*}|)^2\le\sum(M_{\mu}-M_{\mu}^{*})^2/(\nu\nu')`$, so $`\sum|M_{\mu}-M_{\mu}^{*}|`$ has norm at most $\sqrt{\chi}$. The ideal total $`|M_{\mu}^{*}|`$ is a mean of $|\mathcal{W}|$ independent copies of $a$, so $`\Vert|M_{\mu}^{*}|-\bar{a}\Vert=\bar{a}\sigma_W`$. Together these give the first claim. The second follows because $`\sum|P_{\mu}-M_{\mu}/\bar{a}|=|1-Z_{\mu}/\bar{a}|`$, which holds also when $`Z_{\mu}=0`$.

(ii) By (L), the two keys' ideal weights have $`\mathbb{E}\sum|M_{\mu}^{*}/\bar{a}-M_{\mu}^{\prime*}/\bar{a}'|=2\Delta`$. Use (i) for both keys, and the triangle inequality. Next let $T$ be the set of challenges that pass the test. By (L), $`\mathbb{E}\sum M_{\mu}^{*}\mathbf{1}[H(\mu,w)\in T]/\bar{a}=\mathbb{E}_c[a\mathbf{1}_T]/\bar{a}`$. This value differs by $\Delta$ between the two keys, because both normalized rates have mean 1. Use (i) again.

(iii) Let $\nu_1=2^b\nu$ be the uniform distribution of $w'$. Split the error as $`\sum_{w''}M_{\mu}-\bar{a}\nu_1\nu'=X+Y`$, where

```math
X=\sum_{w''}(M_{\mu}-M_{\mu}^{*}),\qquad Y=\nu_1\nu'\,2^{-b}\sum_{w''}\big(a(H(\mu,w))-\bar{a}\big).
```

Measure both in the norm $(\mathbb{E}\sum(\cdot)^2/(\nu_1\nu'))^{1/2}$. Since $`X^2\le 2^b\sum_{w''}(M_{\mu}-M_{\mu}^{*})^2`$, the norm of $X$ is at most $\sqrt{\chi}$. The tilt is in $Y$, which holds a mean of $2^b$ independent centered values and so has norm $\bar{a}\sigma 2^{-b/2}$. Apply the triangle inequality, and Lemma 1(b) with $`M^{*}=\bar{a}\nu_1\nu'`$.

(iv) If $\varepsilon>0.99$, use $\mathsf{h}\le 1$. Otherwise let $`\bar{M}=\mathbb{E}_{\mu}M_{\mu}`$. The proof of (iii), with $\mu$ as the hidden part, puts $\bar{M}/|\bar{M}|$ within $\varepsilon+\sigma|\mathcal{M}|^{-1/2}$ of $\nu\nu'$.

That is not quite the signer's distribution. Both draw $\mu$ and then sample from $`P_{\mu}`$, but $\bar{M}/|\bar{M}|$ draws $\mu$ in proportion to $`Z_{\mu}`$, while the signer's $\mu$ is uniform. By Lemma 1(a) and (b), the two have $`\mathbb{E}\mathsf{h}^2\le\mathrm{Var}(Z_{\mu})/\bar{z}^2`$, where $`\bar{z}=\mathbb{E}Z_{\mu}=\mathbb{E}_c\sum m\ge\bar{a}-\sqrt{\chi}\ge\bar{a}/100`$. Write $m(w,c)=\sum_vm(w,c,v)$. Then $`Z_{\mu}`$ is a sum over $w$ of the independent terms $m(w,H(\mu,w))$, so its variance is at most $`\sum_w\mathbb{E}_cm(w,c)^2`$. Cauchy–Schwarz over $v$ and the triangle inequality give

```math
|\mathcal{W}|\sum_w\mathbb{E}_cm(w,c)^2\le(\sqrt{\chi}+\Vert a\Vert)^2\le\bar{a}^2(2+\sigma)^2.
```

(v) The kept output has weight $`M'=M_{\mu}\alpha/a`$, and we compare it with $`M^{\prime*}=M_{\mu}^{*}\alpha/a`$. Both vanish where $\alpha=0$. Elsewhere $`(M'-M^{\prime*})^2/M^{\prime*}=(\alpha/a^2)(M_{\mu}-M_{\mu}^{*})^2/(\nu\nu')`$, and $\alpha/a^2\le 1/\alpha_0$. By Chebyshev's inequality, $`|M^{\prime*}|\ge 0.99\bar{\alpha}`$ except with probability $`10^4\sigma_{\alpha}^2/|\mathcal{W}|`$. Apply Lemma 1(b). $\square$

## C. ML-DSA's acceptance rate

To apply Theorem 1 we need the rate $a$, which we find here, and the error $\varepsilon$, which takes Section D.

### The scheme

ML-DSA-65 and ML-DSA-87 share the ring $`R_q=\mathbb{Z}_q[X]/(X^{256}+1)`$ with $q=8380417$, the mask range $\gamma_1=2^{19}$, and the rounding range $\gamma_2=261888$. So one analysis serves both. ML-DSA-44 has other ranges, and we do not evaluate it. The remaining parameters, whose roles follow, are

```math
(k,l,\eta,\tau,\beta,\omega,\lambda)=(6,5,4,49,196,55,384)\ /\ (8,7,2,60,120,75,512).
```

The matrix $A\in R_q^{k\times l}$ is expanded from a seed $\rho$, and $Ay$ has $n=256k$ coordinates. We write $`|\cdot|_{\infty}`$ for the size of the largest centered coefficient, and the secrets have $`|s_1|_{\infty},|s_2|_{\infty}\le\eta`$. The vector $t=As_1+s_2$ is split as $2^{13}t_1+t_0$, with the coefficients of $t_0$ in $(-2^{12},2^{12}]$. A key also has a secret string $K$, and a digest $\mathrm{tr}$ of its public part.

The set $\mathcal{C}$ of challenges holds the polynomials with $\tau$ coefficients $\pm 1$ and the rest zero. There are $2^{225.3}$ / $2^{257.0}$ of them. A challenge times a secret has coefficients of size at most $\beta=\tau\eta$.

Rounding writes a residue modulo $q$ as $2\gamma_2j+r$, with a *bucket* $j\in[0,16)$ and a *low part* $r\in(-\gamma_2,\gamma_2]$. Since $q=32\gamma_2+1$, one residue is left over. It goes to bucket 0, whose low parts are $[-\gamma_2,\gamma_2]$.

A *call* of the signing algorithm, Sign, takes a random string $\mathrm{rnd}$ and computes two 512-bit values: the digest $\mu=H_1(\mathrm{tr},\text{message})$ and a seed $\rho''=H_2(K,\mathrm{rnd},\mu)$. Trial number $\iota$ then computes

- the mask $y=H_3(\rho'',\iota)$, with coefficients in $(-\gamma_1,\gamma_1]$;
- the commitment $w$, the buckets of $Ay$, which the standard calls $w_1$;
- the string $\tilde{c}=H(\mu,w)$ of $\lambda$ bits (our $\lambda$ is twice the standard's), and the challenge $c=G(\tilde{c})\in\mathcal{C}$;
- the response $z=y+cs_1$, and the vectors $u=Ay-cs_2=Az-ct$ and $e=ct_0$.

A verifier who knew all of $t$ would compute $u$. The standard verifier can compute only $u+e=Az-2^{13}ct_1$, and hint $i$ says that $u_i+e_i$ and $u_i$ lie in different buckets. The trial is accepted if it passes four tests:

1. $`|z|_{\infty}<\gamma_1-\beta`$.
2. The low parts $r$ of $u$ have $`|r|_{\infty}<\gamma_2-\beta`$.
3. $`|e|_{\infty}<\gamma_2`$.
4. At most $\omega$ hints are set.

The *remainder* of the verifier's rounding is $r+e=Az-2^{13}ct_1-2\gamma_2w$.

**The oracles.** We model $H_1,H_2,H_3,H,G$ as independent random functions with uniform values. In the standard all five are SHAKE256, which $G$ follows with a Fisher–Yates shuffle. Their input lengths keep them apart: the last four take 128, 66, 832 / 1,088 and 48 / 64 bytes. We give messages one fixed length that keeps $H_1$ off these lengths, and off the 34 and 1,952 / 2,592 bytes of key generation. Key generation also hashes 66-byte inputs, which count as queries to $H_3$. We model SHAKE128, which expands the matrix, as a sixth independent random function. The seeds $\rho$ do not depend on it, so distinct seeds give independent uniform matrices. Treating a sponge as a random function rests on [indifferentiability](../quantum-proofs/sponge-quantum-indifferentiability.md), which holds for a bounded number of queries. So when we give the observer an oracle's whole table, that is a statement about the model.

### Two signers

**The standard signer with recount.** Bucket 0 has one more residue than the others, so a coordinate there needs a hint slightly less often. Call coordinate $i$ a *corner* if it lands on that extra residue: $w_i=0$ and $u_i+e_i\equiv-\gamma_2$. The host computes $u+e$ and $w$ from the signature and the public key, and counts each corner as one more hint. If the count exceeds $\omega$, it calls Sign again with the same $\mu$ and a new $\mathrm{rnd}$. That just continues the sequence of independent trials, so we can treat the recount as part of the acceptance rule.

**The zeroed signer.** Unmodified Sign runs on the secret key with $t_0$ replaced by 0. It then takes $e$ to be 0, sets no hint, and always passes tests (3) and (4).

### The rate

Tests (1) and (2) allow $L_z=2(\gamma_1-\beta)-1$ values for each coefficient of $z$, and $L_r=2(\gamma_2-\beta)-1$ for each low part. So test (2) asks that $u$ fall in one of the $16^n$ disjoint boxes

```math
\mathcal{B}_w=\{2\gamma_2w+r:|r|_{\infty}<\gamma_2-\beta\}.
```

A uniform $u$ falls in a given box with probability $\pi_0=(L_r/q)^n$, and in some box with probability $p_0=16^n\pi_0=0.3157$ / $0.3895$. Inside a box, the shift $e_i$ pushes coordinate $i$ out of its bucket with probability about $|e_i|/L_r$. Challenges for which $ct_0$ is large therefore need more hints, and are rejected more often.

**Lemma 2 (acceptance).** Fix $c$.

(a) Test (1) passes with probability $(L_z/2\gamma_1)^{256l}$, and $z$ is then uniform on the box $`|z|_{\infty}<\gamma_1-\beta`$.

(b) Test (2) passes with commitment $w$ if and only if $`u\in\mathcal{B}_w`$.

(c) Test (3) always passes.

(d) For $`u\in\mathcal{B}_w`$, the recount counts coordinate $i$ if and only if $r_i+e_i\notin(-\gamma_2,\gamma_2]$.

(e) For uniform $u$, each $w$ is accepted with probability $16^{-n}a(c)$. The zeroed signer has $a=p_0$. The standard signer with recount has $a(c)=p_0\Pr[\sum_iX_i\le\omega]$, for independent bits $X_i$ whose means are $`p_i=(e_i-\beta-1)_{+}/L_r`$ if $e_i>0$, and $`p_i=(-e_i-\beta)_{+}/L_r`$ otherwise.

*Proof.* (a) Since $`|cs_1|_{\infty}\le\beta`$, each $z$ in the box comes from a mask $y=z-cs_1$ that is in range.

(b) Test (2) says that $`u\in\mathcal{B}_{w^{\circ}}`$, where $w^{\circ}$ lists the buckets of $u$. Then $Ay=2\gamma_2w^{\circ}+r+cs_2$ with $`|r+cs_2|_{\infty}<\gamma_2`$, so $w=w^{\circ}$.

(c) We have $`|e|_{\infty}\le\tau 2^{12}`$, which is 200,704 / 245,760 and so below $\gamma_2$.

(d) Since $`|r_i+e_i|<2\gamma_2`$, the residue $u_i+e_i$ is in bucket $w_i$ if and only if $r_i+e_i$ is in that bucket's range of low parts. That range differs from $(-\gamma_2,\gamma_2]$ only by the corner.

(e) Given $`u\in\mathcal{B}_w`$, the $r_i$ are independent and uniform on $L_r$ values. For $e_i>0$, count those with $`\gamma_2-e_i<r_i\le\gamma_2-\beta-1`$. For $e_i\le 0$, count those with $-(\gamma_2-\beta-1)\le r_i\le-\gamma_2-e_i$. $\square$

We apply Theorem 1 with this $a$, with $G$ fixed, and with $\tilde{c}$ in the role of the challenge. Let $`f_w(u)\le\mathbf{1}[u\in\mathcal{B}_w]`$ be the indicator that $u$ is accepted with commitment $w$. Scaling away the constant of (a) leaves

```math
m(w,c,v)=\Pr_z[v(z)=v,\ f_w(Az-ct)=1],
```

where $z$ is uniform on its box and $v(z)$ is its disclosed part.

**The size of the tilt.** Lemma 2(e) is a formula, and we can [evaluate it on sampled challenges and values of $t_0$](../../code/zero-knowledge/lattice-signature-exposure/tilt.py). About 0.4% / 0.7% of the trials that reach the hint test fail it, and this fraction varies with the challenge. For two typical keys we estimate $\Delta\approx 0.0009$ / $0.0015$, which by Theorem 1(ii) is the advantage that one challenge gives. So a view of the standard signer must not determine the challenge, unless the output is thinned. The same samples give the *drop rate*, the fraction of signatures that the recount discards, as about $2^{-22}$ / $2^{-21}$.

The test in Theorem 1(ii) needs the two keys' $t_0$, and we do not count on its secrecy. [Barbosa et al.](https://eprint.iacr.org/2023/246) prove Dilithium unforgeable with $t_0$ public, and [Azevedo-Oliveira, Calle Viera, Cogliati and Goubin](https://eprint.iacr.org/2024/1373) recover it from a few hundred thousand whole signatures.

Our upper bounds must also cover keys that are not typical. For those it is enough to know that no $t_0$ makes the mean rate very small.

**Lemma 3 (mean rate).** Let $`a_{\mathrm{min}}=p_02^{-4.71}`$ / $p_02^{-8.60}$. For every $t_0$ and uniform $c\in\mathcal{C}$, we have $`\mathbb{E}a\ge a_{\mathrm{min}}`$. Except with probability $2^{-2^{300}}$ over $G$, the same holds for all $t_0$ at once when $c=G(\tilde{c})$ and $\tilde{c}$ is uniform. Where it holds, $\sigma\le 2^{2.36}$ / $2^{4.30}$.

*Proof.* We bound the number of hints by a Poisson variable. A bit of mean $p$ is $\min(1,Y)$ for a Poisson $Y$ of mean $-\ln(1-p)$. So $a(c)/p_0\ge F(\Lambda(c))$, where

```math
F(x)=\Pr[\mathrm{Pois}(x)\le\omega],\qquad\Lambda=\sum_i\psi(e_i),\qquad\psi(x)=-\ln(1-|x|/L_r).
```

Given the support of $c$, each $e_i$ is a sum of $\tau$ coefficients of $t_0$, of size at most 4096, with independent uniform signs. Since $\psi$ is convex and even, $\mathbb{E}\psi(e_i)$ is convex and even in each coefficient, and so is largest when all are 4096. This gives $`\mathbb{E}\Lambda\le\Lambda^{*}=69.93`$ / $102.64$.

Jensen's inequality would now finish the proof if $F$ were convex. But $F'(x)=-e^{-x}x^{\omega}/\omega!$, so $F$ is concave on $[0,\omega]$ and convex only above. We use its tangent $\ell$ at $`\Lambda^{*}>\omega`$ instead. On $[\omega,\infty)$, convexity gives $\ell\le F$. On $[0,\omega]$, the difference $F-\ell$ is concave and is nonnegative at both ends, since $\ell(0)=0.71$ / $0.08$ is at most 1. So $\ell\le F$ everywhere. As $\ell$ is affine and decreasing, $`\mathbb{E}F(\Lambda)\ge\ell(\Lambda^{*})=F(\Lambda^{*})=2^{-4.704}`$ / $2^{-8.590}$.

For a random $G$, the mean over $\tilde{c}$ is a mean of at least $2^{384}$ independent values in $[0,1]$. By Hoeffding's inequality it is off by $2^{-30}$ with probability at most $2\exp(-2^{325})$. Take a union bound over the $2^{13n}$ values of $t_0$. Finally, $a\le p_0$ gives $\sigma^2\le\mathbb{E}a^2/\bar{a}^2\le p_0/\bar{a}$. $\square$

## D. Regularity of boxes

Lemma 2(e) took $u$ to be uniform, and for a fixed key and challenge it is far from that. It has $256k$ coordinates of 23 bits, and it is a function of $z$, which has only $256l$ coefficients of 20 bits. But we need less than uniformity. It is enough that $u$ falls in the accepted part of each box about as often as a uniform vector would.

We argue as in the leftover hash lemma, by drawing two responses $z,z'$ and asking whether their values $u,u'$ are independent over the choice of $A$. Over a field they would be, unless one mask were a multiple of the other. But $R_q$ is a product of 256 fields, its *slots*, and one mask can be a multiple of the other in just a few of them. That is rare, but not rare enough to ignore. So we show two things. Fixing a few slots of $u'$ hardly changes its probability of landing in a box, and having many such slots is extremely unlikely.

Regularity over rings has a long history, including the bounds of [Stehlé and Steinfeld](https://eprint.iacr.org/2013/004) and of [Jin, Liu, Wang and Gu](https://eprint.iacr.org/2024/1695) for Gaussian inputs, and the leftover hash lemma that [Boudgoust, Jeudy, Roux-Langlois and Wen](https://eprint.iacr.org/2020/1020) use for binary ones. Here we need explicit constants for ML-DSA's own ring and boxes. Notes [000007](../../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) and [000001](../../../000001-threshold-ml-dsa/proofs/exact-tests.md) prove Fourier bounds for these boxes in Lean, for one view at a time, and [our key shift](../keys/stock-verifier-key-shift.md) has one on paper for a wide shift.

### Slots and frequencies

Modulo $q$, the polynomial $X^{256}+1$ has 256 roots $\zeta$, the odd powers of 1753. The slots of $x\in R_q$ are its values $x(\zeta)$. For a set $S$ of $s$ roots, let $I_S$ be the ideal of elements that vanish on $S$, so that fixing those slots picks out a coset of $I_S$. Under the inner product of coefficients, the annihilator of $I_S$ is the span $V_S$ of the vectors $`(\zeta^i)_{i<256}`$ for $\zeta\in S$. We often use the following fact, in which both maps are Vandermonde matrices times diagonal ones.

(V) Any $s$ consecutive coordinates determine an element of $V_S$. Any $s$ consecutive coefficients of $x$ map bijectively to its values on $S$, when its other coefficients are fixed.

For a function $\Phi$ on $`\mathbb{Z}_q^d`$, let $`\hat{\Phi}(\xi)=\mathbb{E}_x\Phi(x)e^{-2\pi i\langle\xi,x\rangle/q}`$. The mean of $\Phi$ over a coset $x+I_S^k$ is $`\sum_{\xi\in V_S^k}\hat{\Phi}(\xi)e^{2\pi i\langle\xi,x\rangle/q}`$. The term $\xi=0$ is the overall mean, so our task is to bound the other frequencies in $V_S^k$.

The uniform distribution on an interval of length $L$ has normalized Fourier coefficients of size

```math
D_L(j)=\left|\frac{\sin(\pi jL/q)}{L\sin(\pi j/q)}\right|\le\frac{q}{2L|j|}
```

for centered $j\ne 0$, and $D_L(0)=1$. Put $`\Theta(L,g)=\sum_{j\in\mathbb{Z}_q}D_L(j)^g`$. A box is a product of intervals, so its coefficient at $\xi$ is tiny as soon as many coordinates of $\xi$ are large. For up to four roots, we can check that every nonzero $\xi\in V_S$ has a large entry in every short window of coordinates.

**Lemma 4 (frequency sums).** Let $`\phi:\mathbb{Z}_q\to[0,1]`$, and let $S$ be a set of $s\ge 1$ roots.

(a) With $g=\lfloor 256/s\rfloor$, we have $`\sum_{\xi\in V_S}\prod_i\phi(\xi_i)\le(\sum_j\phi(j)^g)^s`$.

(b) For $s\le 4$ and $\phi(j)=\min(1,\varpi/|j|)$, the sum over $\xi\ne 0$ is at most

```math
E_s(\varpi)=q^s\min(1,\varpi\sqrt{L_0}/\Gamma)^{\lfloor 256/L_0\rfloor},
```

where $(L_0,\log_2\Gamma)=(4,17.20),(8,16.03),(10,14.83),(16,16.01)$ for $s=1,2,3,4$.

*Proof.* (a) Cut the coordinates into $g$ blocks of $s$, and drop the rest. Hölder's inequality bounds the sum by the geometric mean, over the blocks, of $`\sum_{\xi}\prod_{i\in\text{block}}\phi(\xi_i)^g`$. By (V), each of these is $(\sum_j\phi(j)^g)^s$.

(b) For odd $j$, the map $X\mapsto X^j$ permutes the coordinates up to sign, and permutes the sets $S$. Since $\phi$ is even, the sum is constant on each orbit of sets. There are 1, 129, 10,795 and 682,880 orbits.

For a representative $S$, let $\Lambda_S\subset\mathbb{Z}^{L_0}$ be the lattice of vectors that obey, modulo $q$, the linear recurrence with characteristic polynomial $`\prod_{\zeta\in S}(Y-\zeta)`$. Any window of $L_0$ consecutive centered coordinates of $\xi\in V_S$ is a vector of $\Lambda_S$, and by (V) it is nonzero if $\xi$ is. A nonzero lattice vector is at least as long as the least Gram–Schmidt norm of any basis. For every orbit, [a program](../../code/zero-knowledge/lattice-signature-exposure/windows.c) finds a basis of $\Lambda_S$ whose least norm is at least $\Gamma$, and checks this in exact arithmetic. So each of $\lfloor 256/L_0\rfloor$ disjoint windows has an entry of size at least $\Gamma/\sqrt{L_0}$. There are fewer than $q^s$ terms. $\square$

For $\varpi=q/L_r$, this gives $\log_2E_s\le-757,-290,-160,-68$.

The next lemma does both of our jobs. Applied to the box of responses, it says that a response rarely takes given values in many slots. Applied to $`\mathcal{B}_w`$, it says that fixing a few slots of $u$ does little. Let $\mathrm{box}(L,s)$ be the largest probability that a uniform point of a product of 256 intervals of length $L$ lies in a given coset of $I_S$, over all cosets and all $S$ of size $s$. Let $`g_w=f_w-\mathbb{E}_uf_w`$ be the acceptance indicator, less its mean for uniform $u$.

**Lemma 5 (boxes).** (a) $\mathrm{box}(L,s)$ is at most each of $\mathrm{box}(L,s-1)$, $L^{-s}$ and $(\Theta(L,\lfloor 256/s\rfloor)/q)^s$. For $s\le 4$ it is also at most $q^{-s}(1+E_s(q/2L))$.

(b) The mean of $`\mathbf{1}[\mathcal{B}_w]`$ over a coset of $I_S^k$ is at most $\pi_0\kappa_s^0$, where $`\kappa_s^0=(q^s\,\mathrm{box}(L_r,s))^k\ge 1`$.

(c) For $1\le s\le 4$, the mean of $g_w$ over a coset of $I_S^k$ has size at most $\pi_0\kappa_s$, where $\kappa_s=1.01kE_s(q/L_r)(2+\ln(n+1))$. For the zeroed signer the last factor is absent.

*Proof.* (a) A coset of $I_S$ lies in a coset of $`I_{S_1}`$ for any $S_1\subset S$, which gives the first bound. By (V), fixing $256-s$ coordinates leaves one solution, which gives the second. The Fourier expansion bounds $q^s$ times the probability by $`\sum_{\xi\in V_S}\prod_iD_L(\xi_i)`$, and Lemma 4 gives the other two.

(b) In each of the $k$ components, the coset mean of the indicator is $(L_r/q)^{256}q^s$ times the probability of the coset. The largest of $q^s$ such probabilities is at least $q^{-s}$, so $\kappa_s^0\ge 1$.

(c) The hint test couples the coordinates, and a second Fourier expansion separates them. On $x\in[0,n]$, write $\mathbf{1}[x\le\omega]=\sum_jc_j\theta_j^x$, where the $\theta_j$ are the $(n+1)$-th roots of unity. Then $|c_0|\le 1$ and $|c_j|\le 1/(2\min(j,n+1-j))$, so $\sum|c_j|\le 2+\ln(n+1)$. By Lemma 2(d), $`f_w=\sum_jc_j\prod_i\phi_{ji}(u_i)`$, where $`\phi_{ji}`$ is 1 on one interval and $\theta_j$ on another, of total length $L_r$. A character sum over an interval is at most $q/(2|\xi|)$, so $`|\hat{\phi}_{ji}(\xi)|\le(L_r/q)\min(1,(q/L_r)/|\xi|)`$. Subtracting the mean removes the zero frequency, and Lemma 4(b) bounds the rest by $(1+E_s)^k-1\le 1.01kE_s$. $\square$

### Responses that differ only in their low bits

When the view shows all but $b$ low bits of each coefficient of $z$, the two responses in our argument agree in their high bits. So their difference $d$ is small, and we need to know how often a small element vanishes in many slots. Lemma 4 is too weak for intervals this short, and we use the geometry of the ideal $I_S$ instead.

Let $B=2^b$, and let $d$ have 256 independent coefficients, each the difference of two uniform elements of $[0,B)$. A coefficient has the triangular distribution, taking the value $x$ with probability $(1-|x|/B)/B$. Let $\mathrm{tri}(B,s)$ be the largest $\Pr[d\in I_S]$ over sets $S$ of size $s$.

We cover the triangle with a Gaussian of width $\varsigma$, where $`\varsigma^2=\max_{0<x<B}\pi x^2/(-\ln(1-x/B))`$. For $b=5,6$ this is $\varsigma=1.131B$. With $`C(y)=y\sqrt{2\pi e}\,e^{-\pi y^2}`$, put

```math
\vartheta(x,d')=\min_{y\ge 0.4}\frac{\max(1,y\sqrt{d'}/x)^{d'}}{1-C(y)^{d'}},\qquad\mathsf{G}(d',s')=(\varsigma/B)^{d'}\,\vartheta(\varsigma q^{-s'/d'},d').
```

The proof will show that in dimension $d'$, no value of $s'$ slots is more than $\mathsf{G}(d',s')$ times as likely as it is for a uniform element. The cover costs a factor $\varsigma/B$ in every dimension, so it can pay to work in a subring of smaller dimension.

**Lemma 6 (triangles).** If $q^{s/256}\ge 16B$, then $\mathrm{tri}(B,s)\le B^{-256}$. For every $s\ge 1$,

```math
\mathrm{tri}(B,s)\le q^{-s}\max\ \min_{d'}\mathsf{G}(d',s_{d'})^{\min(s-s_{d'}+1,\,256/d')}.
```

Here $`d'\in\{16,32,64,128,256\}`$, and the maximum is over $`1\le s_{16}\le\ldots\le s_{256}=s`$ with $`s_{2d'}\le 2s_{d'}`$.

*Proof.* *An element that vanishes in many slots is long.* This is the norm argument by which [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523) show that short elements are invertible. In $\mathbb{Z}[Y]/(Y^{d'}+1)$, let $\Lambda$ be the ideal of elements that vanish modulo $q$ at $s'$ given roots. It has index $q^{s'}$. A nonzero $x\in\Lambda$ generates an ideal inside $\Lambda$, so its algebraic norm is at least $q^{s'}$. The squared sizes of its complex embeddings have mean $\Vert x\Vert_2^2$, so by the inequality of means that norm is at most $\Vert x\Vert_2^{d'}$. Hence $\Vert x\Vert_2\ge q^{s'/d'}$. Since $`\Vert d\Vert_2<16B`$, the first claim just bounds $\Pr[d=0]$.

The dual lattice $`\Lambda^{*}`$ is $1/q$ times the integer lifts of the annihilator. The polynomial $\sum_i\zeta^iY^i$ vanishes at every root except $\zeta^{-1}$, so these lifts vanish at $d'-s'$ roots. By the same argument, a nonzero dual vector has length at least $q^{-s'/d'}$.

*Gaussian mass.* Let $`\rho_{\varsigma}(x)=e^{-\pi\Vert x\Vert^2/\varsigma^2}`$. Poisson summation gives

```math
\rho_{\varsigma}(\Lambda+x)\le\rho_{\varsigma}(\Lambda)=\varsigma^{d'}q^{-s'}\rho_1(\varsigma\Lambda^{*}),
```

and it gives $\rho_j(\Lambda')\le j^{d'}\rho_1(\Lambda')$ for any lattice $\Lambda'$ and any $j\ge 1$. Suppose that the nonzero vectors of $\Lambda'$ have length at least $y\sqrt{d'}$, and take $j^2=2\pi y^2>1$. Then $\rho_j(\Lambda')\ge e^{\pi(1-j^{-2})y^2d'}(\rho_1(\Lambda')-1)$, so $\rho_1(\Lambda')-1\le C(y)^{d'}\rho_1(\Lambda')$. This is [Banaszczyk](https://doi.org/10.1007/BF01445125)'s bound. If the least length is only $x$, scale by $j'=\max(1,y\sqrt{d'}/x)$ and use $`\rho_1(\Lambda')=\rho_{j'}(j'\Lambda')\le j^{\prime d'}\rho_1(j'\Lambda')`$. So $\rho_1(\Lambda')\le\vartheta(x,d')$.

By the choice of $\varsigma$, the triangular distribution is at most $`\rho_{\varsigma}/B`$ everywhere. Taking $`\Lambda'=\varsigma\Lambda^{*}`$, we find that every coset of $\Lambda$ has probability at most $\mathsf{G}(d',s')q^{-s'}$. In particular, $\mathsf{G}\ge 1$.

*Subrings.* Let $o=256/d'$, and write $`d=\sum_{j<o}X^jd_j(X^o)`$ with independent $d_j$ of dimension $d'$. The map $\zeta\mapsto\zeta^o$ takes $S$ onto some number $`s'=s_{d'}`$ of roots, and its largest fiber has size $\varphi\le\min(s-s'+1,o)$. Fix the $d_j$ with $j\ge\varphi$. The values of $`d_0,\ldots,d_{\varphi-1}`$ at the $s'$ roots form a vector in $`\mathbb{Z}_q^{\varphi s'}`$, which takes each value with probability at most $(\mathsf{G}q^{-s'})^{\varphi}$. The linear map from this vector to $`(\sum_{j<\varphi}\zeta^jd_j(\zeta^o))_{\zeta\in S}`$ is a Vandermonde matrix on each fiber. So it is onto $`\mathbb{Z}_q^s`$, and each target has $q^{\varphi s'-s}$ preimages. Hence $\Pr[d\in I_S]\le\mathsf{G}^{\varphi}q^{-s}$. Squaring is two-to-one on roots, which gives the constraints on the $`s_{d'}`$. $\square$

### The bound on $\varepsilon$

We treat two choices of the disclosed part $v$. With $z$ hidden, $v$ is empty. In the truncated view, $v=\lfloor(\gamma_1-z)/2^b\rfloor$, which is the standard's encoding of $z$ less $b=6$ / $5$ low bits.

Each value of $v_i$ then leaves a *cell* of $2^b$ possible values for $z_i$, except at the two ends of the range $\gamma_1-z_i\in[\beta+1,2^{20}-\beta-1]$. These *edge* cells have 59 and 60 points for ML-DSA-65, and only 7 and 8 for ML-DSA-87. A response with many coordinates in edge cells would hide too little, so we set such responses aside.

Let $\mathcal{E}$ be the set of $v$ with more than $J=31$ / $23$ edge coordinates. For uniform $z$ the mean number of edge coordinates is $x=0.1453$ / $0.0256$, so $\mathcal{E}$ has probability $\vartheta_0\le x^{J+1}/(J+1)!\le 2^{-206.7}$ / $2^{-205.8}$. The *trimmed* signer, which we use only in the analysis, is a zeroed signer that also rejects $v\in\mathcal{E}$. Its $\nu'$ is the distribution of $v$ given $v\notin\mathcal{E}$, and its rate is $a=p_0(1-\vartheta_0)$.

**Theorem 2 (regularity).** Let $s_1,s_2$ be arbitrary with coefficients of size at most $\eta$, and let $A$ be uniform and independent of them. With the norm taken over $A$ and $G$, the following are upper bounds on $\log_2\Vert\min(1,\varepsilon)\Vert$.

| Signer | Response | ML-DSA-65 | ML-DSA-87 |
| --- | --- | --- | --- |
| Standard, with recount | hidden | $-141.57$ | $-228.96$ |
| Zeroed | hidden | $-179.3$ | $-272.9$ |
| Trimmed | truncated | $-134.2$ | $-202.1$ |

The outputs of the zeroed and trimmed signers have $`\mathbb{E}\,\mathrm{TV}\le 2^{-204}`$.

*Proof.* *Two responses.* Write $`\chi=\mathbb{E}_c\chi_c`$. It suffices to bound $`\mathbb{E}_A\chi_c`$ for each fixed $c$, and to divide by $`a_{\mathrm{min}}^2`$ for the standard signer, or by the square of the constant rate for the others. By Lemma 2, $`m-m^{*}=\Pr[v]\,\mathbb{E}[g_w(u)\mid v]`$. Draw $v$, and then draw $z$ and $z'$ independently given $v$. Put $y=z-cs_1$ and $u=Ay-cs_2$, and define $y'$ and $u'$ likewise. Then

```math
\chi_c\le 16^n\,\mathbb{E}_{z,z'}\sum_wg_w(u)g_w(u'),
```

where for the trimmed signer only $v\notin\mathcal{E}$ contributes.

*The contribution of one pair.* Fix $(z,z')$. At each root, the values of $y$, $y'$ and $s_1$ are vectors in $`\mathbb{Z}_q^l`$. Let $S'$ be the set of roots where $y'\in\mathrm{span}(y)$, and let $S''\supseteq S'$ be the set where $y'\in\mathrm{span}(y,s_1)$. We need $S''$ because $g_w$ itself depends on $As_1$, through $t_0$. For the zeroed and trimmed signers it does not, so there we put $S''=S'$ and omit $As_1$ below.

The matrices $A(\zeta)$ are independent and uniform. Condition on $Ay$ and $As_1$, which fix $u$, $t_0$ and $g_w$. Then $Ay'$ is fixed in the slots of $S''$ and uniform in the others, so $u'$ is uniform on a coset of $`I_{S''}^k`$. Since the boxes are disjoint, $\sum_w|g_w(u)|\le 1+p_0\le 2$. There are three cases.

- If $S''$ is empty, then $u'$ is uniform and the pair contributes 0.
- If $S''$ has size $s\le 4$, the pair contributes at most $2p_0\kappa_s$, by Lemma 5(c).
- Otherwise we use the bound $`|g_w|\le\mathbf{1}[\mathcal{B}_w]+\pi_0`$. This does not depend on $t_0$, so we can condition on $Ay$ alone. By Lemma 5(b), the pair contributes at most $`2p_0(1+\kappa_{|S'|}^0)`$.

Put $`P'_s=\Pr[|S'|\ge s]`$ and $`P''_s=\Pr[|S''|\ge s]`$, both of which are nonincreasing in $s$. Since $\kappa_s^0\le 1.05$ for $s\le 4$,

```math
\mathbb{E}_A\chi_c\le p_0\Big(2\sum_{s=1}^4P''_s\kappa_s+4.1P''_5+4\sum_{s=5}^{256}P'_s\kappa_s^0\Big).
```

*With $z$ hidden.* Fix $z$ and a set $S_0$ of $s$ roots. The event $S''\supseteq S_0$ puts $z'$ in one of at most $q^{2s}$ cosets of $`I_{S_0}^l`$, and $S'\supseteq S_0$ puts it in one of at most $q^s$. So

```math
P''_s\le\binom{256}{s}q^{2s}\,\mathrm{box}(L_z,s)^l,\qquad P'_s\le\binom{256}{s}q^{s}\,\mathrm{box}(L_z,s)^l.
```

*In the truncated view.* We first pass to an ideal distribution with no edges, in which $v_i$ is uniform on $[0,2^{20-b})$ and the hidden bits of both responses are uniform on $[0,2^b)$. A real pair of coefficients has probability $1/(L_z\cdot\text{cell size})$, against the ideal $2^{-20-b}$. So outside $\mathcal{E}$, the ratio of the two distributions is at most $(2^{20}/L_z)^{256l}(2^b/\text{least cell size})^J\le 2^{4.4}$ / $2^{51.1}$. Our bounds on the contributions are nonnegative functions of $(z,z')$, so the change costs at most this factor.

Now let $d=y'-y$. At a root where $y'\in\mathrm{span}(y)$, either $d=0$ or $y\in\mathrm{span}(d)$. So if $S'\supseteq S_0$, we can split $S_0=S_1\cup S_2$, with $`d\in I_{S_1}^l`$ and with $y\in\mathrm{span}(d)$ on $S_2$. In the ideal distribution $d$ depends only on the hidden bits, and Lemma 6 applies to it. Given those bits, $y$ is $-2^bv$ plus a constant, and $2^b$ is a unit, so Lemma 5(a) applies to $v$. Hence

```math
P'_s\le\binom{256}{s}\sum_{j=0}^s\binom{s}{j}\mathrm{tri}(2^b,j)^l\min_{i\le s-j}q^i\,\mathrm{box}(2^{20-b},i)^l.
```

[A script](../../code/zero-knowledge/lattice-signature-exposure/bounds.py) evaluates these sums in double precision, using the subrings of Lemma 6 for $s\le 8$ and only $d'=256$ beyond. That gives the table.

*Trimming.* The trimmed output is the zeroed output conditioned on $v\notin\mathcal{E}$. So their distance is $`M_{\mu}(\mathcal{E})/Z_{\mu}\le M_{\mu}(\mathcal{E})/Z_{\mu}^{\circ}`$, where $`Z_{\mu}^{\circ}`$ is the trimmed signer's total weight. By (L), $`\mathbb{E}M_{\mu}(\mathcal{E})\le\vartheta_0`$. By Theorem 1(i) with $\sigma=0$, we have $`Z_{\mu}^{\circ}\ge 0.99a`$ except with probability $10^4\Vert\varepsilon\Vert^2$. The sum $1.02\vartheta_0/p_0+10^4\Vert\varepsilon\Vert^2$ is below $2^{-204}$. $\square$

### Reading off the table of views

Theorems 1 and 2 together give a number $\varepsilon_V$ for each of the views $V$ below. It bounds the mean statistical distance from the view to a key-free distribution, so the views of two keys are within $2\varepsilon_V$. It also bounds $\Vert\mathsf{h}\Vert$, which is what Section E needs. For the truncated view, that last bound is for the trimmed signer.

**The zeroed signer** has $\sigma=0$. So Theorem 1(iii), with none of $w$ hidden, covers $(\mu,w,v)$ and every function of it, such as $w$ or $c$. For the truncated view we add the cost of trimming, and get $2^{-134.2}$ / $2^{-201.8}$. Hiding only five bits of each coefficient would give $2^{-121}$ for ML-DSA-65.

**The standard signer** with recount may show $w$ if it hides $\mu$. This is Theorem 1(iv) with $|\mathcal{M}|=2^{512}$ and $|\mathcal{W}|=16^n$. For ML-DSA-65, Lemma 1(a) then gives $`1.02\sqrt{2}\cdot 2^{-141.57}<2^{-141}`$.

It may instead show $\mu$ and a prefix of $w$. SHAKE256 absorbs $(\mu,w)$ at 136 bytes per permutation, and its state after the public blocks is a function of them, so only the last permutations need to be hidden. Hiding the last two hides 1,216 / 1,088 bits of $w$, and Theorem 1(iii) again gives $2^{-141}$ / $2^{-228}$. Hiding only the last guarantees much less. For ML-DSA-65 it hides 128 bits, which gives $2^{-61.6}$. For ML-DSA-87 the last permutation absorbs only padding, so the view is all of $(\mu,w)$ and shows the tilt.

## E. The linking game

So far we have studied one signature, made with a uniform digest and truly random masks. A wallet signs many times, and derives both by hashing. Its [privacy should also last](../../goals.md#r19), so we let the adversary hold even the signing keys. What stays secret is each signature's salt and its $\mathrm{rnd}$. Unless the adversary guesses one of these, the digests and masks are as good as random, and each view is a fresh sample from a distribution that Section D has bounded.

**The game.** Fix a parameter set, a signer, and a view $V$, either the digest alone or one for which Section D gives that signer an $\varepsilon_V$. There are $N$ keys, all independent of $H$. Each matrix $A_i$ is uniform, and independent of $H_1,H_2,H_3,H,G$ and of every $s_1,s_2$, but matrices may be equal. The adversary gets all matrices, all secret keys with their $K$ and $\mathrm{tr}$, and the whole tables of $H$ and $G$. It has unlimited computation, but makes at most $q_H$ queries to $H_1,H_2,H_3$.

The challenger has a secret bit $b$. Up to $Q$ times, the adversary sends a request $`(i_0,\mathsf{m}_0,i_1,\mathsf{m}_1)`$. The challenger draws a 256-bit salt, signs $`\mathsf{m}_b\Vert\mathrm{salt}`$ under key $i_b$, and returns the view. It calls Sign at most $R$ times for a request, with a fresh 256-bit $\mathrm{rnd}$ each time. The advantage is the difference between the probabilities that the adversary outputs 1 for $b=0$ and for $b=1$.

Let $r_s$ bound how often a pair $(\mathrm{tr},\mathsf{m})$ occurs on one side of the requests. Let $\pi_R$ bound the probability, with true randomness, that some request needs more than $R$ calls. A call that runs out of trials counts as failed.

**Theorem 3 (linking).** For $q_H,QR\le 2^{128}$ and classical queries, the advantage is at most

```math
2\varepsilon_V\sqrt{2QN}+2QN\eta_V+2\pi_R+2\big((q_H+Q)r_s+(q_H+QR)R+2\big)2^{-256},
```

where $\eta_V=2^{-204}$ for the truncated view and $\eta_V=0$ otherwise.

- *Fixed tables.* Except for a set of $(A,H,G)$ of probability $3\delta$, the bound holds for fixed matrices and tables, with its first term divided by $\sqrt{\delta}$ and its second and third by $\delta$.
- *Quantum queries.* Replace the terms $2q_Hr_s2^{-256}$ and $2q_HR2^{-256}$ by $4q_H(\sqrt{r_s}+\sqrt{R}+2^{-64})2^{-128}$.
- *The digest alone.* For $V=\mu$, classical queries and any signer that always answers, the advantage is at most $2(q_H+Q)r_s2^{-256}$.

*Proof.* We fix $b$ and change the game until it no longer depends on $b$. Each cost is therefore paid twice.

*Step 1.* Replace each digest $\mu_j$ by a fresh uniform value. The games agree unless a query or another request hits $`(\mathrm{tr},\mathsf{m}\Vert\mathrm{salt}_j)`$. In the new game the salts are independent of all that the adversary sees, and a query names one pair $(\mathrm{tr},\mathsf{m})$, which has at most $r_s$ salts. This costs $(q_H+Q)r_s2^{-256}$, and settles the case $V=\mu$.

*Step 2.* Replace each seed $\rho''$ by a fresh uniform value. The $\mu_j$ are distinct except with probability $Q^2/2^{513}$. Then a query names one request, which has at most $R$ values of $\mathrm{rnd}$, so the cost is $(q_H+QR)R2^{-256}$.

*Step 3.* Replace the masks by truly random ones, at a cost of $q_HQR/2^{512}+(QR)^2/2^{513}$. These terms and the $Q^2/2^{513}$ of step 2 sum to at most $2\cdot 2^{-256}$.

*Step 4.* Remove the limits on calls and trials, at a cost of $\pi_R$. Given the keys and tables, each answer is now an independent draw from a distribution $P_i$ that depends only on the key. For the truncated view, pass to the trimmed signer by Lemma 1(c), at a mean cost of $QN\eta_V$.

Finally, replace each $P_i$ by the key-free distribution $`P^{*}`$, in which $\mu$ is uniform. If the view shows $\mu$, then $\mathrm{BC}$ is the mean of its values given $\mu$. So in every case $`\mathbb{E}\mathsf{h}^2(P_i,P^{*})\le\varepsilon_V^2`$, and by Lemma 1(c) and Jensen's inequality the cost is $\varepsilon_V\sqrt{2QN}$. For fixed tables, steps 1 to 3 cost the same. Apply Markov's inequality to $`\sum_i\mathsf{h}^2(P_i,P^{*})`$, to the cost of trimming and to the probability of running out of calls.

*Quantum queries.* We use the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3). Changing an oracle on a set $\mathcal{S}$ moves the acceptance probability of a $q_H$-query algorithm by at most $2q_H\sqrt{P}$, where $P$ is the probability that a randomly chosen query of the changed game, when measured, lies in $\mathcal{S}$. The algorithm's input may be correlated in any way with the set and the oracles.

In step 1, draw $r_s$ distinct salts in advance for every pair $(\mathrm{tr},\mathsf{m})$, at a cost of $Qr_s2^{-256}$, and let $\mathcal{S}$ be these points. Give the challenger their hash values, and resample the adversary's oracle on $\mathcal{S}$. The salts are then independent of the run, so $P\le r_s2^{-256}$. In step 2, draw all pairs $(\mu_j,\mathrm{rnd})$ in advance and let $\mathcal{S}$ hold them under every $K$, so $P\le R2^{-256}$. In step 3, $\mathcal{S}$ holds the inputs that start with some $\rho''$, so $P\le QR2^{-512}\le 2^{-384}$. $\square$

### How many calls are enough

To bound $\pi_R$ we need a lower bound on a key's acceptance rate. Write $Z\le Z^s\le Z^0$ for its total weight $`Z_{\mu}`$ with recount, without recount, and zeroed. By Theorem 1(i), Theorem 2 and Chebyshev's inequality, $Z^0$ is within 1% of $p_0$ except with probability $2^{-345}$ / $2^{-532}$, and $`Z\ge 0.99a_{\mathrm{min}}`$ except with probability $2^{-269.8}$ / $2^{-444.6}$. Test (1) passes with probability above 0.61 / 0.66, and the standard's two-byte counter allows 13,107 / 9,362 trials per call. [A script](../../code/zero-knowledge/lattice-signature-exposure/linking.py) does the arithmetic, here and in Sections F and G.

Outside these rare events, the zeroed signer accepts a trial with probability above 0.19. So one call is enough, and a union bound over requests and keys gives $\pi_1\le QN2^{-344}$ / $QN2^{-531}$.

With recount, a call answers with probability above 0.997, and the host keeps the answer with probability $`Z/Z^s\ge 0.98a_{\mathrm{min}}/p_0`$. Then $R=2^{13}$ / $2^{17}$ calls all fail with probability below $2^{-440}$ / $2^{-470}$, and $\pi_R\le QN2^{-269}$ / $QN2^{-444}$. This $R$ is what we can prove for every $t_0$. At the drop rate of a typical key, eight calls already give $\pi_8\approx Q2^{-178}$ / $Q2^{-171}$.

### What the bound gives

Suppose that no message repeats, so that $r_s=1$, and that $`Q,N<2^{111}`$ and $q_H\le 2^{128}$. For the views in rows 2 to 4 of the opening table that have a bound, the proved values of $2\pi_R$ are below $(3-2\sqrt{2})\varepsilon_V\sqrt{QN}$. So for the zeroed signer and classical queries, Theorem 3 takes the simple form

```math
3\varepsilon_V\sqrt{QN}+(q_H+Q+1)2^{-254},
```

plus $QN2^{-203}$ for the truncated view. With recount, the larger $R$ turns $2^{-254}$ into $2^{-220}$.

In two cases $\pi_R$ must be kept as a term of its own. For the digest alone, a signer that can run out of trials retries on the same $\mu$, with $R$ as above. The proof then goes through with $\varepsilon_V=0$, and leaves the last term of Theorem 3 plus $2\pi_R\le QN2^{-268}$ / $QN2^{-443}$. And an implementation that stops after 814 trials, the fewest that the standard allows, adds $QN2^{-247}$ to the zeroed signer's $\pi_1$.

For $Q=2^{64}$ and $N=1$, the first two terms of Theorem 3 come to about the following.

| Signer and view | ML-DSA-65 | ML-DSA-87 |
| --- | --- | --- |
| Standard with recount: $w$ | $2^{-107}$ | $2^{-194}$ |
| Standard with recount: $\mu$ and all but the last 128 bits of $w$ | $2^{-28}$ | |
| Zeroed: $(\mu,w)$ | $2^{-145}$ | $2^{-238}$ |
| Zeroed: the truncated view | $2^{-100}$ | $2^{-139}$ |

The last term comes on top. With no queries it is already about $2^{-190}$ for the zeroed signer and $2^{-165}$ / $2^{-157}$ with recount, which exceeds the entries for ML-DSA-87 in the first and third rows. At $2^{128}$ classical queries these become $2^{-126}$ and $2^{-114}$ / $2^{-110}$, and at $2^{64}$ quantum ones $2^{-61}$ and $2^{-55}$ / $2^{-53}$.

Going to $N=2^{32}$ keys costs 16 bits in the first term and 32 in the second. The second is the cost of trimming, which a larger $J$ would lower. If all keys use one fixed matrix, only the claim for fixed tables applies, and $\delta=2^{-40}$ costs 20 bits in the first term and 40 in the second. The worst matrix, and keys chosen after seeing the matrix, are open.

Against quantum queries, the limit is the length of the salt and of $\mathrm{rnd}$. With $r_s=1$, the bound reaches 1 at about $2^{125}$ queries, or $2^{117}$ with recount at $R=2^{17}$. A longer salt does not help a view that shows $\mu$ together with part of $w$, since FIPS 204 fixes $\mathrm{rnd}$ at 256 bits.

The game gives every key the same parameter set and view. On a ledger, likewise, all wallets must use one parameter set, one view and one number of signatures, or those choices will tell them apart.

A request may also name an entry, the same for both sides, from a fixed list of signers and views that the game allows, each with its own $R$. Step 4 then compares each answer with the key-free distribution for its entry, and the proof of Lemma 1(c) gives sums over pairs of a key and an entry. So Theorem 3 holds with $\varepsilon_V^2$ and $\eta_V$ summed over the list, with $\pi_R$ for each request's own limit on calls, and with the largest $R$ in the last term. Proposition 4 below and its corollary hold for this game too.

### Wallets without state or good randomness

A wallet [should not depend on its files](../../goals.md#r39), which may be lost or copied. If its random source is also stuck, it can derive the salt and $\mathrm{rnd}$ from a secret and the message. If the message fixes everything else that the view depends on, then two copies that sign it produce the same view, which shows only that a request was repeated.

**Proposition 4 (derived randomness).** Let $\mathsf{m}$ contain the statement, the index of the spend, the name of the view (including which bits it hides), and the signer's rule (recount or none, $R$, the limit on trials, and the implementation). Let distinct keys have distinct $\mathrm{tr}$. Derive the salt ($j=0$) and the $j$-th $\mathrm{rnd}$ ($j\ge 1$) by a pseudorandom function of $(\mathrm{tr},\mathsf{m},j)$, under wallet keys that stay secret and are independent of the signing keys. Allow any number of copies and reruns, but require that two requests agree in $`(i_0,\mathsf{m}_0)`$ if and only if they agree in $`(i_1,\mathsf{m}_1)`$. Let the adversary run in bounded time, and query $H$ and $G$ in place of reading their tables. Then Theorem 3 holds with $r_s=1$, plus twice the multi-key advantage against the function of a distinguisher that runs the game.

*Proof.* On each side, replace the function by a random one. A repeated $(\mathrm{tr},\mathsf{m})$ has the same key, view, rule, salt and randomness, so its answer repeats and can be replayed on both sides. Other requests get fresh uniform values. $\square$

The distinguisher makes at most $Q(R+1)$ classical calls to the function and $QR$ calls of Sign, and it answers the adversary's oracle queries. To answer them in superposition it needs access to the oracles, or [a simulation](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) that takes about $4q_O^2$ multiplications for $q_O$ queries in all, those of Sign included. If the function is one more random oracle, with uniform 256-bit keys, then a query to it names one $\mathrm{tr}$, and so one wallet key. The argument of step 1 then bounds the distinguisher's advantage by $q_F2^{-256}$ for $q_F$ classical queries of the adversary to that oracle, or by $2q_F2^{-128}$ for quantum ones.

A wallet with one seed can derive the function's key and the signing keys from it under separate labels. That adds the advantage of telling those derived keys from independent ones.

Without the name of the view in $\mathsf{m}$, one signature could be shown once as $\mu$ and once as $w$, which reveals $(\mu,w)$. So does showing $w$ and later exposing the salt. Without the signer's rule, one standard key could run on the same randomness with and without recount, and whether the two outputs differ would depend on $t_0$.

The price of derived randomness is that privacy becomes computational. Anyone who later learns the wallet's seed, or can search for it, can recompute every view, and link them. So it is better to *hedge*, by mixing in fresh bits from the wallet's source. ML-DSA treats its masks in this way, and [Kosuge and Xagawa](https://eprint.iacr.org/2025/904) analyze that hedge against faults. Write $F_k$ for the function under a wallet key $k$, and call the fresh bits of a request its *tape*. There are two ways to mix, and in both the wallet keeps no state.

- *The short hedge* has a tape $u$ of 256 bits, and takes the $j$-th value to be $F_k(\mathrm{tr},\mathsf{m},u,j)$.
- *The exact hedge* is that of Theorem 8 on [the page on unlinkable re-proofs](unlinkable-reproofs.md). Its tape is $(\tau_0,\tau_1)$, with 256 bits in $\tau_0$ and $256(R+1)$ in $\tau_1$, all drawn before the first call. The salt and the $R$ values of $\mathrm{rnd}$ together are $\tau_1\oplus F_k(2,\mathrm{tr},\mathsf{m},\tau_0\oplus F_k(1,\mathrm{tr},\mathsf{m},\tau_1))$. For the zeroed signer $R=1$, and the tape has 96 bytes. With recount at $R=2^{13}$ / $2^{17}$ it has 262 kB / 4.2 MB.

**Corollary (hedged randomness).** Take $\mathsf{m}$ and $\mathrm{tr}$ as in Proposition 4.

- *Good source.* Let each tape be uniform given all keys, the request and the past, stay secret, and be used for nothing else. Give the adversary the wallet keys too. With the exact hedge, Theorem 3 holds as it stands, for every $F$. With the short hedge, let $F$ be one more random oracle, whose queries count in $q_H$. Then Theorem 3 holds with $2(q_H+Q)r_s2^{-256}$ added, or $2Qr_s2^{-256}+4q_H\sqrt{r_s}2^{-128}$ for quantum queries.
- *Bad source.* Let the adversary supply a tape for each side of each request. Take the hypotheses of Proposition 4, with the tape added to what two requests must agree in. Then its bound holds with $r_s$ bounding the number of distinct tapes that one pair $(\mathrm{tr},\mathsf{m})$ meets on one side, plus $Qr_s2^{-256}$ for the exact hedge.

*Proof.* *Good source.* In the exact hedge, the last argument of the outer call is uniform and independent of $\tau_1$, so $\tau_1$ masks that call's output, and the game is that of Theorem 3. In the short hedge, replace the values of each request by fresh uniform ones. This is step 1 of the proof of Theorem 3, with $u$ for the salt and the points $(k,\mathrm{tr},\mathsf{m},u,j)$ for all $j$, and it costs the same on each side.

*Bad source.* On each side, replace $F$ under each wallet key by a random function. In the short hedge, a new triple of $\mathrm{tr}$, $\mathsf{m}$ and tape now gets fresh values. In the exact hedge, answer the outer call afresh for each new triple. This matters only if two triples with the same $(\mathrm{tr},\mathsf{m})$ and different $\tau_1$ give the same last argument. There are at most $Qr_s/2$ such pairs on a side, and each collides with probability $2^{-256}$, since the answers no longer depend on the inner calls. A repeated triple repeats its answer, which is replayed on both sides. $\square$

So when its seed is exposed, a hedged wallet with a good source keeps a bound like that of Theorem 3, which limits the adversary's oracle queries but not its computation. The short hedge pays for this with one more random oracle, and the exact hedge with a tape that grows with $R$.

Nonstandard keys need one more precaution, because masks depend only on $(K,\mathrm{rnd},\mu)$. If two keys shared these three values and a matrix, they would have equal commitments and challenges in every trial. If they shared the three values and $s_1$, on different matrices, then acceptance at the same trial would give $z-z'=(c-c')s_1$, which reveals $s_1$. [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) reach this second case in deterministic Dilithium by faulting the matrix (their Section 3.4). Two separately generated standard keys meet neither case, since $\mathrm{tr}$ hashes the public key. But a standard key and a zeroed copy of it would meet the first, on the same message and $\mathrm{rnd}$. So we take $\mathrm{tr}$ to be a hash of (tag, parameter set, relation, $\rho$, $t$) and $K$ to be a hash of (seed, tag, parameter set, relation, $\rho$), both computed on the device. The tag separates domains, and the relation is the one by which signatures are verified.

## F. The zeroed signer as a signature scheme

Is the zeroed signer still unforgeable? Its signatures are those of a simplified Dilithium with the hints removed, and anyone who knows all of $t$ can put the hints back. Since the proof of Dilithium's security already gives the forger all of $t$, we can reuse it.

The zeroed scheme has public key $(A,t)$. A pair $(\tilde{c},z)$ is *valid* on $\mu$ if $`|z|_{\infty}<\gamma_1-\beta`$ and there is a $w\in[0,16)^n$ with

```math
Az-ct=2\gamma_2w+r,\qquad|r|_{\infty}\le\gamma_2,\qquad\tilde{c}=H(\mu,w).
```

A forger must name this $w$. Honest outputs are valid by Lemma 2(b).

Let $\Sigma$ be the Simplified Dilithium of [Barbosa et al.](https://eprint.iacr.org/2023/246) (their Figure 5 and Lemma 6). Its public key is $(A,t)$, and its oracle has values in $\mathcal{C}$. Its signer applies only tests (1) and (2), and outputs $c$, $z$ and the hints. Its verifier applies test (1), recovers a commitment with the routine UseHint, and checks that this gives the challenge.

**Proposition 5 (unforgeability).** (a) Use truly random masks, take $\mu$ as the message, and take $c$ itself as the oracle's value. Then a forger against the zeroed scheme gives a forger against $\Sigma$, with the same advantage and queries.

(b) An honest output under $t$ is also valid, on the same $\mu$, under every $t+x$ with $`|x|_{\infty}\le\eta`$.

*Proof.* (a) The reduction passes $(A,t)$ on, and strips the hints from signatures. Given the oracle, the two signers have the same distribution of $(c,z)$. Their tests agree, and accepted masks have $`|y|_{\infty}<\gamma_1`$, so their slightly different ranges of masks change the weights only by a constant.

Given a forgery, put $u^{+}=Az-2^{13}ct_1=2\gamma_2w+x$, where $x=r+ct_0$. By Lemma 2(c), $`|x|_{\infty}<2\gamma_2`$. Set hint $i$ if and only if the bucket of $u_i^{+}$ is not $w_i$. Without a hint, UseHint returns the bucket. With one, it adds 1 to the bucket if the low part is positive and subtracts 1 otherwise, modulo 16. Suppose that hint $i$ is set.

- If $x_i>\gamma_2$ and $`w_i<15`$, the bucket is $w_i+1$ and the low part is $`x_i-2\gamma_2<0`$. For $w_i=15$, they are 0 and $`x_i-2\gamma_2-1<0`$.
- If $x_i\le-\gamma_2$ and $w_i\ge 1$, the bucket is $w_i-1$ and the low part is $x_i+2\gamma_2>0$. For $w_i=0$ we must have $`x_i<-\gamma_2`$, and they are 15 and $x_i+2\gamma_2+1>0$.

In each case UseHint returns $w_i$, so $\Sigma$ accepts.

(b) We have $Az-c(t+x)=2\gamma_2w+r-cx$, and test (2) leaves enough room that $`|r-cx|_{\infty}<\gamma_2`$. $\square$

Barbosa et al. prove their bound by way of $\Sigma$, so under the conditions of (a) it carries over, times $N$ for $N$ keys. It rests on Module-LWE and on SelfTargetMSIS at their norm, with a statistical loss (their Theorem 4, and Theorem 2 for quantum queries). Proposition 5 does not cover hashing the message to $\mu$, passing through $\tilde{c}$, deriving the masks, or expanding $A$, $s_1$ and $s_2$ from a seed.

Their loss grows with a key's abort rate, which they estimate by a heuristic (their Section 7). Our Theorem 2 bounds it, through the zeroed signer. Its proof treats each $c$ separately, so its bound on $\varepsilon$ holds for uniform $c\in\mathcal{C}$, and Cauchy–Schwarz gives $`\mathbb{E}_c\sum m\ge p_0-\sqrt{\chi}`$. With Markov's inequality and the rate of test (1), the abort rate is below 0.81 / 0.75 except for a fraction $2^{-345}$ / $2^{-532}$ of keys. This is the form that their Theorems 2 and 3 ask for, and the fraction adds to their loss. Their Theorem 4, the machine-checked instance for Dilithium, asks for more than this: a bound on the rate of test (2) at every $c$ and $t$.

Part (b) is why $\mathrm{tr}$ must hash the full $t$, and why the verifier must check that it does. Then a signature that is valid under two keys needs a collision in $\mathrm{tr}$, $\mu$ or $\tilde{c}$.

The zeroed signer gives up compatibility. A device that checks imported keys may refuse this one, and the standard verifier rejects the raw output. For ML-DSA-65, the full $t$ takes 4,416 bytes, against 1,920 for $t_1$.

## G. Views that link

To test a view against a key, ask whether that key could have produced it at all. Say that a key *explains* a view if some $c'\in\mathcal{C}$ and some $z'$ with $`|z'|_{\infty}<\gamma_1-\beta`$ pass test (2) under that key, and yield that view. The signer's key always explains its own view. If the view hides too little, another key has too few candidates $(c',z')$ to explain it by luck.

Let keys 1 and 2 have independent uniform matrices, as standard keys do. Key 1 signs, as a standard signer with or without recount, or as a zeroed one. For a zeroed key the remainder is $r$.

**Proposition 6 (views that link).** The probability that key 2 explains the view is at most

- (a) $2^{-99}$ / $2^{-141}$ for $w$ together with $z$ less 4 low bits of each coefficient;
- (b) $2^{-76}$ / $2^{-118}$ for the remainder;
- (c) $p_0+2^{-99}$ for $(c,z)$;
- (d) $2^{-98}$ / $2^{-140}$ for $(\mu,\tilde{c},z)$.

So $(c,z)$ links with advantage at least 0.68 / 0.61, and the other three link almost surely. In (c) and (d) there is one candidate, and the test is efficient given $t$. In (a) and (b) it is a search with unlimited computation. That rules out a statistical bound, and says nothing about efficient observers.

*Proof.* We first pass from a signature to a single trial. For any event $\mathcal{X}$ on $(w,c,z)$ and the keys,

```math
\Pr[\mathcal{X}]\le\frac{2}{a_{\mathrm{min}}}\Pr_{A,c,z}[\text{test (2) and }\mathcal{X}]+2^{-280},
```

with $c$ and $z$ uniform on the right. Indeed, each signer's $`Z_{\mu}`$ is at least its value with recount. By Theorem 1(i), that is at least $\bar{a}/2$ except with probability $4(\Vert\min(1,\varepsilon)\Vert+\sigma_W)^2$. Now use (L). The factor $`2/a_{\mathrm{min}}`$ is at most $2^{7.4}$ / $2^{11.0}$.

Next we set aside degenerate responses, which account for nearly all of the stated powers of two. By Lemma 5, for any fixed $s$, the vector $z-cs$ vanishes at some root with probability at most $`256\,\mathrm{box}(L_z,1)^l\le 2^{-106.9}`$ / $2^{-152.9}$. The probability that $z\in\mathrm{span}(s_1)$ at some root is at most $q$ times that.

(a) Fix key 2. For each visible part of $z$, it explains at most $|\mathcal{C}|2^{1024l}$ values of $w$. If $y$ vanishes at no root, then $u$ is uniform over the choice of $A$, and each box has probability $\pi_0$. The product is $2^{-800}$ / $2^{-768}$.

(b) Key 2 explains at most $|\mathcal{C}|L_z^{256l}$ remainders. If $z\notin\mathrm{span}(s_1)$ at every root, then $u$ is uniform given $As_1$, and each remainder has probability at most $(16/q)^n$. The product is $2^{-3357}$ / $2^{-2812}$.

(c) Here we pass to a single trial only to bound the degenerate event. Mark key 2's values with primes, and fix the view, which is independent of $A'$. If $`y'=z-cs'_1`$ vanishes at no root, then $`A'y'-cs'_2`$ is uniform over the choice of $A'$, and passes test (2) with probability $p_0$.

(d) That vector must also fall in a box $`\mathcal{B}_{w'}`$ with $H(\mu,w')=\tilde{c}$. By Chebyshev's inequality and a union bound, every value of $H(\mu,\cdot)$ has at most $2\cdot 16^n2^{-\lambda}$ preimages, except with probability $2^{2\lambda-4n}$. These boxes then have total probability at most $2p_02^{-\lambda}$. $\square$

## H. The split-prover barrier

The second shortcut asks for what [Garg et al.](https://eprint.iacr.org/2025/373) call a *split prover*, which they build for Groth16 with Zcash payments in mind. An *early prover* holds a witness for a statement $\mathsf{x}$. It sends one message, the *hand-off*, which should not reveal that witness, and falls silent. A *finisher* adds a late witness, such as a signature, and completes a single proof. Anything else that the finisher is told in the clear counts as part of $\mathsf{x}$. Letters in this section are local to it.

In our hash-based proofs, the prover writes its witness into the rows of a *table*. It reads each row as a polynomial, and commits to the rows' values at many *positions*. Rounds of sumcheck reduce the statement to one linear *claim* about the *folded word* $f$, a random combination of the rows. The prover binds itself to $f$, by sending it or committing to it. Only then does the verifier pick a few positions. The prover *opens* the table there, and the verifier checks that the opened values combine to the values of $f$.

A finisher who lacks the table cannot open it. So suppose that the early prover opens some positions in advance, and leaves it to the finisher to bind $f$.

Take a small case, with $f=f_0+f_1Y+f_2Y^2$ and two openings. Each row keeps its witness in the top coefficient. Its other two coefficients are random, so that two openings reveal nothing. The claim is that $f_2=\Gamma$. A cheater whose table folds to the wrong top coefficient must bind some other quadratic, which fits the table in at most two positions, so random positions are likely to catch it. But a cheater who knows the two positions first just sets $f_2=\Gamma$, and solves for $f_0$ and $f_1$. Checking a third position would stop this, and would also reveal every row.

So the freedom that hides the witness is the same freedom that lets a forger fit the openings. The idea is folklore; here it is made exact for this kind of proof. Other ways of dividing a prover meet barriers in the random-oracle model too: [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) prove one for sharing the work among several parties, and [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) prove one for incrementally verifiable computation.

### The setting

Let $K\subset F$ be finite fields with $[F:K]=3$. Let $\chi_0=1,\chi_1,\ldots,\chi_D\in K[Y]$ have degrees $0,\ldots,D$, and call $`\mathrm{ten}(Y)=(\chi_p(Y))_{p\le D}`$ the *tensor* at $Y$. A vector $f$ stands for the polynomial $\hat{f}(Y)=\langle f,\mathrm{ten}(Y)\rangle$. The positions $`x<n_0`$ have distinct points $\omega_x\in K$.

A table is $n_r$ rows $W_j\in K^{D+1}$ and a masking row $G\in F^{D+1}$, all fixed before any challenge. Its *symbol* at position $x$ is $`u[x]=((\hat{W}_j(\omega_x))_j,\hat{G}(\omega_x))`$, an element of $\mathbb{A}=K^{n_r+3}$. To commit, the prover draws a uniform $\tau\in K^{n_r+2+n_s}$ and uniform salts $`\mathsf{s}_x\in K^{n_s}`$. It forms the matrix $`T[i,j]=\tau_{i+j}`$, and computes the digests

```math
d_x=h_x(u[x]+T\mathsf{s}_x,\ \mathsf{s}_x)\in\{0,1\}^{256}.
```

It then sends messages $m_i$, which are vectors over $F$ that depend on the table and on earlier challenges. The challenges are $`c_i=H_i(\tau,d,m_{\le i})`$. They fix weights $\epsilon_j,\lambda\in F$ and $\Omega\in F^{D+1}$. Together with the messages they fix $\Gamma\in F$. The challenges are *good* if they pass a fixed test that excludes degenerate cases, such as a zero weight on the masking row. All these functions may depend on $\mathsf{x}$, but $h_x$ reads nothing else beside its input.

The honest folded word is $f=\sum_j\epsilon_jW_j+\lambda G$, and the claim is $\langle f,\Omega\rangle=\Gamma$. At an opened position the verifier checks $\hat{f}(\omega_x)=\bar{u}[x]$, where $`\bar{u}[x]=\sum_j\epsilon_ju[x]_j+\lambda u[x]_G`$. For a set $U$ of positions, let $\mathrm{Acc}(c,U)$ be the set of triples $`(m,f,u|_U)`$ that satisfy the claim and the checks on $U$.

Two hypotheses describe a proof that hides its witness from $s\le D+1$ openings. In the small case $s$ was 2.

- (Z) *The claim ignores the first $s$ entries.* For good $c$, we have $\Omega\ne 0$ and $\Omega[p]=0$ for $`p<s`$.
- (S) *What the verifier sees is as random as its checks allow.* For the honest prover, each symbol is uniform on $\mathbb{A}$. For fixed good $c$ and fixed $U$ with $|U|\le s$, the triple $`(m,f,u|_U)`$ is uniform on $\mathrm{Acc}(c,U)$.

**Our instance** is steps 0 to 9 of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), with true randomness. It has $K=\mathrm{GF}(2^{64})$ and $s=64$. Each row $W_j$ is random at the entries $`p<256`$, and holds the witness above them. In its main shape, $D+1$ is 8,192, $n_0=48\cdot 2^{12}$ and $n_s=8$, and the verifier checks 48 positions. Uniform challenges fail to be good, or cause a later abort, with probability below $2^{-184}$ (Lemma 6 there).

Both hypotheses come from Appendix F of [the page on unlinkable re-proofs](unlinkable-reproofs.md). Our $\Omega$ is its $\lambda_3\Omega'+\Xi$, and its Lemma F.1 shows that $\Omega'$ and $\Xi$ vanish below entry 64, that $\Xi[96]=0$, and that $\lambda_3\Omega'[96]\ne 0$ for good challenges. This is (Z). The proof of its Theorem F.2 needs only that the at most 64 opened points are distinct. It shows that the triple is jointly uniform, apart from one message $e_0$ and the opened values of $G$, which the equations of $\mathrm{Acc}$ determine. This is (S).

### Imitating an honest hand-off

The forger has to solve the claim and the checks together, so we need these equations to be independent.

**Lemma 7 (independence).** (a) The tensors at up to $D+1$ distinct points of $F$ are linearly independent. (b) Under (Z), any way of writing $\Omega$ as a combination of tensors at distinct points has more than $s$ nonzero coefficients.

*Proof.* Let $\sum_ia_i\mathrm{ten}(Y_i)$ have $j\le D+1$ nonzero terms, and vanish at the entries $`p<j`$. The $\chi_p$ with $`p<j`$ span the polynomials of degree below $j$. So $\sum_ia_ig(Y_i)=0$ for each Lagrange polynomial $g$ of the $j$ points, which makes every $a_i$ zero. Hence $j=0$. This gives (a), and it gives (b) because $j\le s$ would force $\Omega=0$. $\square$

Hypothesis (S) speaks of fixed challenges and positions. In a real proof they are hashed from the digests, which depend on the table. Hashing a *coset leaf*, a shifted symbol paired with its salt, breaks this circle. Long enough salts make the digest of a uniform symbol nearly independent of that symbol, whatever the hash. We measure that by the Kullback–Leibler divergence $\mathrm{KL}$.

**Lemma 8 (coset leaf).** For any $h$ with 256-bit values, let $P$ be the distribution of $h$ on a uniform input, and let $`P_{T,u}`$ be that of $h(u+T\mathsf{s},\mathsf{s})$ for uniform $\mathsf{s}$. For independent uniform $\tau$ and $u$, we have $`\mathbb{E}\,\mathrm{KL}(P_{T,u}\Vert P)\le 2^{256}/|K|^{n_s}`$.

*Proof.* For $\mathsf{s}\ne\mathsf{s}'$, the vector $T(\mathsf{s}-\mathsf{s}')$ is uniform on $\mathbb{A}$: if $`j^{*}`$ is the last coordinate where the salts differ, its entry $i$ is a nonzero multiple of $`\tau_{i+j^{*}}`$ plus terms in earlier entries of $\tau$. So $u+T\mathsf{s}$ and $u+T\mathsf{s}'$ are independent and uniform. With $`P_{\mathsf{s}}`$ the distribution of $h(\cdot,\mathsf{s})$,

```math
\mathbb{E}P_{T,u}(z)^2\le|K|^{-2n_s}\Big(\sum_{\mathsf{s},\mathsf{s}'}P_{\mathsf{s}}(z)P_{\mathsf{s}'}(z)+\sum_{\mathsf{s}}P_{\mathsf{s}}(z)\Big)=P(z)^2+\frac{P(z)}{|K|^{n_s}}.
```

Since $\ln y\le y-1$, the divergence is at most $`\sum_zP_{T,u}(z)^2/P(z)-1`$, summed over the $z$ with $P(z)>0$. $\square$

[Lean checks](../../lean/zero-knowledge/statistical-unlinkability) the bound on the mean of that last expression, for every $h$. The theorem `leaf_hiding_sharp` covers any family of shifts whose differences are uniform, and `leaf_hiding_toeplitz` covers Toeplitz matrices, which are our $T$ with the columns reversed. The other proofs on this page are on paper.

Now let any rule $\mathrm{Sel}$ choose the opened set $U$ from $(\tau,d,m,c)$ and fresh randomness. The early prover's *record* is $`(\tau,d,m,U,f,u|_U,\mathsf{s}|_U)`$ if $c$ is good, and $(\tau,d,\bot)$ otherwise.

**Theorem 7 (any late protocol).** Assume (Z) and (S), and let $|U|\le s$. Put $\kappa=n_02^{256}/|K|^{n_s}$. For all functions $h_x,H_i,\mathrm{Sel}$ and every $\mathsf{x}$ that has a witness, an efficient algorithm with no witness outputs a record within statistical distance $\sqrt{2\kappa}$ of the honest one. So if the hand-off is any randomized function of $\mathsf{x}$ and the record, the final proof is accepted equally often from either record, up to $\sqrt{2\kappa}$, whatever the finisher and the verifier do.

*Proof.* The forger draws the whole table and all messages uniformly, commits honestly, and runs $\mathrm{Sel}$. It then draws $f$ uniformly among the solutions of the $|U|+1$ equations of $\mathrm{Acc}$. By Lemma 7 these are independent, so the number of solutions is the same for all $`(m,u|_U)`$. By Lemma 7(a), $`u|_U`$ is uniform. So the forger also satisfies (S).

Now take either prover. Drawing a salt and hashing is the same as drawing $d_x$ from $`P_{T,u[x]}`$, and then $`\mathsf{s}_x`$ from its conditional distribution given $(T,u[x],d_x)$, which we extend arbitrarily where it is undefined. In the *ideal* run, $d_x$ is drawn instead from the distribution $P$ for $h_x$. The log-ratio of the two runs' probabilities is a sum over $x$, and each $u[x]$ is uniform and independent of $\tau$. So by Lemma 8 the runs have $\mathrm{KL}\le\kappa$.

In the ideal run, $\tau$, $d$ and the randomness of $\mathrm{Sel}$ are independent of the prover's other randomness, so we may fix them. A value of $m$ then determines $c$ and $U$. By induction over the rounds, the run produces $m$ if and only if the prover outputs $m$ when fed that fixed $c$. So for both provers, a triple with good $c$ has probability $1/|\mathrm{Acc}(c,U)|$ if it is in $\mathrm{Acc}(c,U)$ and 0 otherwise, and $\bot$ has the remaining probability. The opened salts follow the same conditional distribution. The two ideal records are therefore identically distributed, and Pinsker's inequality puts each within $\sqrt{\kappa/2}$ of its real one. $\square$

In our instance $\sqrt{2\kappa}=2^{-118.7}$, and $n_s=9$ would make it $2^{-150.7}$. So a proof finished from such a hand-off does not show knowledge of the early witness. Anyone could make the hand-off for a true statement about another person's funds.

### Opening more positions

The early prover might try to escape by opening more than $s$ positions, of which the verifier later checks only a few. It might also fix some *pins*: values of $\hat{f}$ at further points, given early to single out one candidate for $f$. But as long as the openings and pins do not outnumber the entries of $f$, a forger can satisfy every equation except at most one check, and can choose at random which one to miss.

**Theorem 8 (any size of $U$).** (a) Assume (Z), and let challenges come from a random oracle. Let the early transcript fix $U$ and $e\le s$ pins $\hat{f}(\zeta_i)=y_i$, at distinct points outside $`\{\omega_x:x\in U\}`$, with $|U|+e\le D+1$. Let a set $\mathcal{Q}\subseteq U$ with $|\mathcal{Q}|\le t$ be a function of the early transcript and a fresh challenge. Suppose that the late phase, run honestly on any $f$ that meets the claim and the pins, is accepted whenever $\hat{f}(\omega_x)=\bar{u}[x]$ on $\mathcal{Q}$. Let $`p_{\mathrm{ab}}`$ bound the probability of bad challenges and aborts. Then for every $\mathsf{x}$, true or false, a prover without the early witness is accepted with probability at least

```math
1-\frac{t}{s+1-e}-p_{\mathrm{ab}},
```

and at least $`1-p_{\mathrm{ab}}`$ if $|U|+e\le s$.

(b) Let each row $W_j$ be random only at the entries $`p<s'`$. If $`s'<|U|\le D+1`$, the symbols on $U$ determine $|U|-s'$ independent $K$-linear functions of the remaining entries of every $W_j$. If $|U|\ge D+1$, they determine the table.

*Proof.* (a) Commit to any table, send any messages and pins, and suppose that $c$ is good. By Lemma 7(a), the tensors at $U$ and at the pins are independent. If $\Omega$ is outside their span, then some $f$ meets the claim, the pins and all the checks on $U$. By Lemma 7(b), this is always so when $|U|+e\le s$.

Otherwise $\Omega$ is a unique combination of these tensors, and by Lemma 7(b) the set $S\subseteq U$ of positions that it uses has $|S|\ge s+1-e$. Draw $x_0$ uniformly from $S$. By uniqueness, $\Omega$ is outside the span of the other tensors, so some $f$ meets everything except perhaps the check at $x_0$. The late challenge is an oracle value at a new input, so $\mathcal{Q}$ is independent of $x_0$, and contains it with probability at most $t/|S|$.

(b) The matrix $`(\chi_p(\omega_x))_{x\in U,p\le D}`$ has independent rows, and its first $s'$ columns have rank $s'$. The vectors $a\in K^U$ that annihilate these columns form a space of dimension $|U|-s'$, and they map injectively to linear functions of the other entries. The symbols give each such function of row $j$, as $`\sum_xa_xu[x]_j`$. $\square$

In our instance $t=48$, so with no pins the forger succeeds with probability at least $1-48/65-2^{-184}>0.26$. Fresh salts give it independent attempts. More generally, for $t\le 64-e$ there is no safe size for $U$. Part (a) applies up to $D+1-e$ positions, and (b) already applies past $s'=256$, though the functions that it reveals need not tell two given witnesses apart.

### Ways around it

Neither forger works if $f$ is bound before $U$ is known. The early prover can send $f$ in the clear, or commit to it, before the positions are drawn. It can stay online, and open positions on a return trip. Or it can finish its own proof, and leave the signature to a second proof that stands beside the first or verifies it recursively. The theorems give no lower bound on the trees, hash calls or bytes that these need.

Three cases are open: witnesses that are themselves masked at the entries $p\ge s'$, openings that are proved instead of shown, and, when $|U|+e>s$, verifiers that check $t>s-e$ positions.

## I. Open cases and costs

### Other views and signers

**The response alone.** We have neither a bound nor a link for $z$ alone, with either signer. For a standard key the acceptance of $z$ depends on $t_0$ through test (4), and we have no bound with recount or thinning either.

**Hints.** They are computed from $t_0$ and none of our bounds covers them, so every view hides them.

**A shared matrix.** Proposition 6 is proved only for independent matrices. But our variant in which all keys share a matrix cannot safely show $(w,c,z)$ either. Two signatures under one key, with low parts $r$ and $r'$, satisfy

```math
c'(Az-2\gamma_2w)-c(Az'-2\gamma_2w')=c'r-cr',
```

in which $t$ has canceled. Anyone can compute the left side. Each coefficient on the right has a standard deviation of only about $q/5$, and over $n$ coefficients that is easy to tell from uniform. In [a simulation](../../code/zero-knowledge/lattice-signature-exposure/linking.py), this test cleanly separates pairs under one key from pairs under two, without knowing any key.

**Thinning standard keys.** Is there a key-free rate $\alpha$ in Theorem 1(v) that serves all standard keys with few calls? Whoever thins needs $t_0$ and the recount. Errors in $\alpha/a$ add directly to the distance, so it needs 256-bit arithmetic. And a nonconstant $\alpha$ moves the challenge away from uniform, so every wallet must thin alike, which no proof enforces.

**Threshold signers.** We have no bound for any view beyond $\mu$ when several parties sign together. Co-signers can also recognize every view of a signature that they helped to make, $\mu$ included.

**A malicious device.** If the host chooses the salt, the device can influence $\mu$ only by refusing to sign. A view that depends on $w$ or $z$ lets it send bits of its choice, by trying many masks or planting one. This is a subliminal channel, of the kind that [Galteland and Gjøsteen](https://eprint.iacr.org/2019/574) describe for Dilithium, and we have no bound on how many bits it carries.

### Costs

The table gives the sizes of wallet proofs for two spends and two outputs, from Section H of [the hidden-signature proof](../signing/product-lane-signature-proof.md), which also has their times. [The signature circuits](../../code/shared/signature-rows) make the inline and wrapped proofs, and [a prover of its own](../../code/signing/product-lane-signature-proof/standalone/) makes the stand-alone one. Signatures are ML-DSA-87 on a shared matrix, except in the third row.

| Signatures | Proof (kB) |
| --- | --- |
| None | 66 |
| One, all hidden | 77 |
| One, all hidden, with a standard key | 88 |
| One, in a stand-alone proof with $\mu$ public | 66 + 29 |
| Two, all hidden | 82 |
| Two, *wrapped*: in a second proof that verifies the first | 90 |

A shared matrix departs from the standard's key generation, and a constant one needs an unforgeability assumption of its own (Section C of [the page on hiding standard signatures](../signing/hidden-stock-signatures.md)). If accounts that delegate, or that need two signers, are to look like all others, every proof must have room for two signatures.

The fourth row is the first shortcut in its mildest form, and it saves no bytes here. Its stand-alone proof is not merged, so all 29 kB stay on chain. Theorem 5(b) and Corollary 3 of the hidden-signature proof give its privacy, for true randomness and classical queries to a programmable random oracle, if $\mu$, taken under a fresh secret salt, hides the key. The wallet proof must also show that $\mu$ is the digest of the account's key and of this transaction, which adds three hash calls and one Keccak permutation to its circuit (Section F there). The row's 66 kB leave these checks out. How much the larger views would save is open.

The last row gets what the second shortcut was after: signing and proving in either order, with one proof at the end. It takes 8 kB more than checking the same two signatures directly. It also takes a level of recursion, so its soundness rests on [assumed extraction](../../07-recursion.md). That level is the first level of merging, so a block proof holds an eighth as many wrapped parts as inline ones, and moving the other levels up by one to restore the capacity is [a sketch](../keys/stock-signer-authorization.md). With standard ML-DSA-87 keys the second proof needs a longer code, and takes [91 kB and 1.2 s](../../code/shared/signature-rows/times.out).
