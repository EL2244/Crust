# Canonical merges of short overlapping proofs give witness encryption

A *batch argument* is one short proof that many NP statements are all true. Could such proofs merge canonically, so that the same single proofs give the same short string however they are grouped, even when the groups overlap?

That is a lot to ask. Suppose that, for statements of each polynomial size and some polynomial number $N$, two groupings of $N$ proofs agree with probability $p$, that a merged proof keeps $r$ bits for each single proof, and that the rest of it is so short that about $\log_2N$ of them fit in $pN$ bits. Let $2^r/p$ be below a polynomial in the security parameter $\lambda$ that does not depend on the size of the statements. With one-way functions, such a scheme gives *witness encryption* for NP, in which one encrypts to a statement and any witness decrypts (Theorem 11). So building it from hashes would mean building public-key encryption from hashes. If overlaps simply add up instead, without the verifier being told, the proof needs nearly a bit per statement (Proposition 12). Obfuscation and Module-LWE do give canonical merges (Proposition 13).

This page continues [the one on additive multi-signatures](additive-multisig-split.md) and its numbering. Sections 3 and 4 and Theorem 7 are there.

## The idea

Put six statements in numbered *slots*, and prove each one. These proofs are the *leaves* of the merge. Merge them into four *aggregates*, for the slots $`\{1,2,3\}`$, $`\{1,4,5\}`$, $`\{2,4,6\}`$ and $`\{3,5,6\}`$. To prove everything, we can now merge all four. Or we can merge the last two, which cover every slot but the first, with the first leaf. Canonical merging gives the same string $A$ both ways.

So the aggregates define a test on the first leaf: merged with the last two, does it give $A$? Every slot has such a test, and the original leaves pass. For $N$ slots, about $\log_2N$ aggregates suffice, and once $N$ is large they are too short to say much about a typical leaf. A fresh leaf, drawn as the original was, must then often pass as well.

Now pick one of the $N$ slots at random, and publish only the aggregates that leave it out. They are made without its leaf, so they exist even if its statement is false. Two people who each draw a leaf for that slot in the same way, and merge it in, often reach the same string. It is an accepted proof, which nobody could find if the statement were false, and we will use it as a key.

## The model

The scheme is for circuit satisfiability. Parameters $par\gets\mathsf{Setup}(N,m)$ serve for $N$ statements of $m$ bits, each of which includes its slot number in $\lambda$ bits. A leaf $\sigma\gets\mathsf{Leaf}(par,X,v)$ proves $X$ from any witness $v$, and may be randomized and of any length. The merge $\mathsf{Agg}$ is deterministic, and $\mathsf{Ver}(S,\sigma)$ checks an aggregate for a set $S$. An aggregate, even of one leaf, has $s$ bits, plus an $r$-bit *stub* $z(\sigma_j)$, such as a digest, for each of its leaves.

As in Section 3, take the least $\ell\ge2$ that lets each slot $i$ have its own set $J_i\subseteq[\ell]$ of size $\lfloor\ell/2\rfloor$. For each $l\in[\ell]$, merge the leaves of the slots $i$ with $l\in J_i$, if there are any. The list $w$ of these aggregates has at most $s'=\ell s$ bits besides its stubs, and its part $w^i$ over $l\notin J_i$ covers exactly the slots other than $i$. The two ways to prove everything are

```math
A=\mathsf{Agg}(w),\qquad f_i(\sigma)=\mathsf{Agg}(w^i,\sigma).
```

Let $i$ be uniform. We ask three things for every efficient non-uniform sampler of statements, and in (C) and (H) of witnesses, that does not see $par$ and whose randomness is public.

- **(C) Completeness.** Given witnesses for all statements, $f_i(\sigma_i)$ is accepted except with negligible probability.
- **(H) History independence.** In that case, $f_i(\sigma_i)=A$ with probability at least $p=p(\lambda,N,m)$.
- **(S) Soundness.** If one statement is false, an efficient attacker finds an accepted string with negligible probability.

Our reductions are non-uniform, and cover quantum attackers if the assumptions hold against them.

## Fresh leaves often agree

**Lemma 10 (agreement).** Assume (H), and let the leaves be independent given a variable $V$ that includes $par$, the statements and any random oracle. With $h$ the binary entropy in nats, put

```math
\kappa=\frac{s'\ln2}{N},\qquad\eta=\frac{\kappa+h(p)}{p},\qquad q=e^{-\eta}\ge\frac pe\,2^{-s'/(pN)}.
```

Let $\sigma'$ and $\sigma''$ be fresh draws of leaf $i$, given $V$.

- (a) $\Pr[f_i(\sigma')=f_i(\sigma'')]\ge2^{-r}q^2$.
- (b) If $r=0$, then $\Pr[f_i(\sigma')\ne A]\le\eta$.

*Proof.* Given $V$ and the stubs $z$, the leaves stay independent, so $\sum_iI(\sigma_i;w\mid V,z)\le s'$ bits. Let $P$ be the distribution of $(i,V,z,w,\sigma_i)$, and $Q$ the same with $\sigma_i$ redrawn given $(V,z_i)$. Then $\mathrm{KL}(P\Vert Q)\le\kappa$. The event $E$ that $f_i(\sigma_i)=A$ depends only on this tuple, so

```math
\kappa\ge P(E)\ln(1/Q(E))-h(P(E)).
```

Now $P(E)\ge p$, and $h(x)/x$ is decreasing and at most $1+\ln(1/x)$. This gives the bound on $q$, and $Q(E)\ge q\ge1-\eta$, which proves (b).

For (a), put $g=Q(E\mid i,V,z,w)$. Two draws with the stub $z_i$ agree with probability at least $g^2$. Fix $i$ and $V$, and let $\pi$ be the distribution of $z_i$. Since $w^i$ is independent of $\sigma_i$, two unconditioned draws agree with probability at least

```math
\sum_\zeta\pi(\zeta)^2\,\mathbb E[g^2\mid\zeta]\ge2^{-r}\Big(\sum_\zeta\pi(\zeta)\,\mathbb E[g\mid\zeta]\Big)^2.
```

Averaging over $i$ and $V$ with Jensen's inequality gives (a). ∎

With $p=1$ and no stubs, the bound in (a) is $4^{-s'/N}$, which reaches $1/4$ at one bit of $w$ per slot. For aggregates of, say, 80 kB, that [takes](../../code/signing/additive-multisig-split/sizes.out) $\ell=27$ and $N=27\cdot640{,}000\approx2^{24}$. At $N=8{,}191$, our [working limit](../../conventions.md#working-values) on the values under one proof, $\ell=16$ and $s'/N\approx1{,}250$, so for such aggregates the bound says nothing if $N$ is capped there. With 128-bit stubs the bound is below $2^{-128}$, and of no use at any $N$.

## From agreement to encryption

Someone who encrypts to "$`x\in L`$" may know no witness. So we let a slot say "$`x\in L`$, or $y$ is an output of $G$", for a length-doubling pseudorandom generator $G$. The sender proves this from the seed, and the receiver from a witness for $x$. But Lemma 10 needs their leaves to be drawn alike, and a leaf may reveal its witness. We hide the difference in a garbled circuit.

A *box* is a garbling of a circuit $C$, with the two labels of each input wire under [Naor](https://doi.org/10.1007/bf00196774) commitments, in random order. The garbling is projective, correct for all randomness and prv.ind-secure, in the terms of [Bellare, Hoang and Rogaway](https://eprint.iacr.org/2012/265). To *open it by* $v$ is to open the labels of $v$, which is a one-time proof that $C$ is satisfiable:

- **(B1)** Opening one label per wire of an honest box gives output 1 only if $C$ is satisfiable, except with probability $2^{-\lambda}$ over the commitments' uniform string $\varrho$.
- **(B2)** If $C(v)=C(v')=1$, a box opened by $v$ is indistinguishable from one opened by $v'$. This follows from hiding and then prv.ind.

**Theorem 11 (witness encryption).** Assume one-way functions and a scheme with (C), (H) and (S). Let $2^r/p$ be below one polynomial $D(\lambda)$ for all $N$ and $m$, and let each polynomial $m$ have a polynomial $N$ with $s'\le pN$.

- (a) NP has witness encryption with negligible errors. So public-key encryption exists, by [Garg, Gentry, Sahai and Waters](https://eprint.iacr.org/2013/258).
- (b) Let $n$ be polynomial, and let $m$ fit the statements in the proof. If $r=0$ and $`n\eta<1/2`$ at some polynomial $N$, then $n$ parties have a passively secure non-interactive exchange of one key bit, with public parameters, public keys $y=G(t)$ and error at most $n\eta$.

*Proof.* (a) Let $\alpha=(2eD)^{-2}\le2^{-r}(p/2e)^2$ and $M=\lceil2/\alpha\rceil$. Slot $j$ has $y_j=G(t_j)$. Its statement $X_j$ consists of $\varrho$ and $M$ boxes for "$`x\in L`$ or $y_j\in\operatorname{im}G$", and a witness is an opening of one box that gives 1. Raising $\lambda$ if necessary, let $|x|\le\lambda$. Then $L$ and $M$ fix one polynomial $m$, which fixes $N$.

To encrypt a bit $b$, the sender draws $par$, the statements, a slot $i$, two boxes $k\ne k'$ and a uniform string $\rho$. For each $j\ne i$ it makes a leaf from a uniform box opened by $t_j$. It makes a leaf $\sigma'$ for slot $i$ from box $k$ opened by $t_i$, and sets $A^\circ=f_i(\sigma')$.

The ciphertext holds $b+\langle\rho,A^\circ\rangle\bmod2$, along with $par$, $i$, $k'$, $\rho$ and the other slots' leaves. It also holds the statements and the randomness of their boxes, so that anyone can open a box by any input. It leaves out $t_i$, the leaf $\sigma'$ and the randomness of $\mathsf{Setup}$. The receiver opens box $k'$ by its witness $v$, and computes the mask from its own leaf.

For correctness, put all seeds and the boxes' randomness in $V$. By Lemma 10(a), two leaves from uniform boxes opened by $t_i$ give the same string with probability at least $\alpha$, and so at least $\alpha-1/M\ge\alpha/2$ on distinct boxes. Testing this needs only one opening of box $k'$, and not its randomness, so by (B2) the probability changes negligibly when $v$ replaces $t_i$ there. When the strings differ, the decrypted bit is uniform. We take the majority of $\lambda/\alpha^2$ independent copies.

For secrecy, let $x\notin L$. By a hybrid over the copies, a distinguisher predicts $\langle\rho,A^\circ\rangle$ from $\rho$ and classical data independent of $\rho$. Goldreich–Levin decoding lists $A^\circ$ with non-negligible probability, and by (C) we can pick an accepted string from the list. This search uses $y_i$ and not its seed, so it also succeeds for uniform $y_i$. But then (B1) makes $X_i$ false except with negligible probability, contradicting (S).

(b) Every slot says "one of these $n$ sorted strings is in $\operatorname{im}G$", and its leaf uses a uniform one of the $n$ seeds. Slot $i$ holds the public keys. The parameters hold $par$, $i$, $\rho$ and the randomness of the other slots. Each party makes a leaf $\sigma'$ from its seed, and outputs $\langle\rho,f_i(\sigma')\rangle$. By Lemma 10(b), the parties' probabilities of missing $A$ sum to at most $n\eta$. Secrecy follows as in (a), making the keys uniform one by one. ∎

Part (b) is for one group of parties. Fix polynomially many groups before the keys and parameters are drawn. If they share no key, a hybrid extends the secrecy of (b) to all of them under the same parameters. Otherwise each group that shares a key with the challenged one adds at most $n\eta$ to the advantage, since the reduction can make its bit only from the seed of a member outside the challenged group.

The scheme need not be zero knowledge or have an extractor. But $D$ must not depend on $m$, since a stub of $\log_2m$ bits could name the box, and then sender and receiver would never agree. A hash-based scheme would give witness encryption from a random oracle and the code of $G$. The boxes garble that code, so the black-box separation of [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012) does not turn this into an impossibility.

## Letting overlaps add up

If merging is addition, a leaf $x_j$ that is merged twice gets weight 2. Could a short certificate spare the verifier the list of weights? Not if the certificate adds too, for then the sum itself reveals the weights.

**Proposition 12 (hidden weights).** Let $\mathsf{Agg}$ be a commutative, associative and cancellative operation $+$ on $s$-bit strings, certificates included, defined at least on all sub-sums. Let $N\ge2$, let $i$ be uniform, and let $`a\in\{1,2\}^N`$ be uniform and independent of $par$, the statements and the leaves. Let the verifier for $[N]$ reject $\sum_ja_jx_j$, and accept $`\sum_{j\ne i}a_jx_j`$, each with probability at most $\varepsilon\le1/3$. Then $s\ge N(1-h_2(3\varepsilon/2))$, where $h_2$ is the binary entropy in bits.

*Proof.* Given $par$, the statements, the leaves and the sum $x$, exactly one $u$ has $u+x_i=x$. Guess $a_i=2$ if $u$ is accepted for $[N]$, and $a_i=1$ otherwise. The guess is wrong with probability at most $\varepsilon+\varepsilon/2$. The $a_i$ are independent and $h_2$ is concave, so Fano's inequality gives the bound. ∎

Rejecting a sum without $x_i$ is what unforgeability asks, or (S) for the statement "$`y_i\in\operatorname{im}G`$". The search for $u$ may take unlimited time, so making subtraction hard helps only if an element has many encodings.

## A scheme in the model

Section 4 commits to short vectors $k$, called *atoms*, with errors $e$, so that anyone can split a sum of atoms and so merge overlapping sums. We give each statement an atom, and let an obfuscated program hand it to whoever has a witness.

**Proposition 13 (canonical merges from obfuscation).** Assume polynomially secure indistinguishability obfuscation, a puncturable PRF $F$ and the hypotheses of Theorem 7. Write $(k,e)=F(X)$, and publish obfuscations of two programs. One maps $X$ to the commitment made from $(k,e)$. The other maps $(X,v)$ to the leaf $k$, if $v$ is a witness. With the merge and verifier of Section 4, this scheme has (C), (S), and (H) with $p=1-\mathrm{negl}(\lambda)$, at any depth. It has $r=0$ and $s=n\log_2(2N\beta+1)$, for atoms of $n$ coefficients bounded by $\beta$.

*Proof.* By Theorem 7(i) and (ii), a set has only one accepted sum and every merge is accepted, giving (C) and (H). For (S), fix the sampler's randomness and a false $X$ as advice. Puncture $F$ at $X$, where the second program never answers, and wire the commitment of $X$ into the first. Then make that commitment fresh, and apply Theorem 7(iv). ∎

Obfuscation gives witness encryption anyway, so what this shows is that the model can be met. The two programs follow the non-interactive zero-knowledge proofs of [Sahai and Waters](https://eprint.iacr.org/2013/454) (Section 5.5).

Module-LWE serves to keep the programs small, at one statement each. If they may read whole sets, an injective one-way function $\phi$ can replace it, with $r=0$, $s=\lambda$ and $p=1$. Keep the second program, with a leaf $F(X)$ of $\lambda$ bits, and let the aggregate for $S$ be $`\bigoplus_{X\in S}F(X)`$. One more program verifies an aggregate, and another outputs the aggregate for the union of two verified sets. Punctured at a false $X$, these two hold $\phi(F(X))$. For a set that contains $X$, they strip the other terms from the aggregate and test what is left, which is $F(X)$ if it passes. Once $F(X)$ is made uniform, an accepted string inverts $\phi$.

## Outside the model

[Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lies outside the model, since it merges disjoint sets and rerandomizes its proofs. Theorem 11 also leaves room for long stubs, for a cap on $N$, and for languages with one witness, as in Section 4. Nor does it cover merges whose output nearly always changes with the grouping or with fresh randomness, as in recursive proofs or [Goyal](https://eprint.iacr.org/2024/737)'s mutable batch arguments, or provers who first register a key, as in the unique proofs of [Quach, Tyner and Wichs](https://eprint.iacr.org/2025/1898).

We have treated idempotent merges, which forget a repeated leaf, and cancellative ones, which count it. What a commutative, associative merge of neither kind can do is open.

## Related work

Witness encryption is known to follow from proofs that are unique ([Chakraborty, Prabhakaran and Wichs](https://eprint.iacr.org/2020/090)), predictable ([Faonio, Nielsen and Venturi](https://eprint.iacr.org/2015/740)), or zero knowledge and either deterministic ([Bitansky and Choudhuri](https://eprint.iacr.org/2020/1160)) or very short ([Liu, Mazor and Pass](https://eprint.iacr.org/2024/1932)). From Chakraborty et al. (Section 4.1.2) we take the statement "$`x\in L`$, or $y$ is an output of $G$", the Goldreich–Levin mask and the secrecy argument. Liu et al. start from [Berman et al.](https://eprint.iacr.org/2018/548), who get public-key encryption from very short statistical zero-knowledge arguments for hard languages. Here leaves may be long and random, and agreement comes from merging and from the boxes.

Lemma 10 rests on the fact that a short output forgets most of its inputs. One form of it is Lemma 8 of [Dell](https://arxiv.org/abs/1405.4472), who streamlines [Drucker](https://doi.org/10.1109/focs.2012.71), and a closely related lemma appears earlier in [Di Crescenzo, Malkin and Ostrovsky](https://doi.org/10.1007/3-540-45539-6_10). [Ball et al.](https://eprint.iacr.org/2020/395) build cryptography on such loss. [Champion and Wu](https://eprint.iacr.org/2023/695), [Bitansky et al.](https://eprint.iacr.org/2023/754) and [Bradley, Waters and Wu](https://eprint.iacr.org/2023/1938) use it to get zero knowledge from batch arguments.
