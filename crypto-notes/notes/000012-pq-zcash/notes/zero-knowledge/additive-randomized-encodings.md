# Additive randomized encodings with no decoding error

Tachyon, Zcash's proposed next protocol, checks that a transaction balances by adding. Each *action*, one spend or one output, is proved separately and carries a Pedersen commitment to its value. The commitments hide the values, and their sum, with one signature, shows that the values balance ([Chapter 2](../../02-commitments.md)). How much of this can addition do by itself, with no hardness assumption at all?

A natural setting for the question is the *additive randomized encoding* (ARE) of [Halevi, Ishai, Kushilevitz and Rabin](https://eprint.iacr.org/2023/870). Each party, on its own, maps its input to a random element of a group, which we call its *upload*. A trusted mechanism adds the uploads and hands only the sum to an *evaluator*, who should learn a function of the inputs and nothing else. [Bitansky, Erabelli, Garg and Ishai](https://eprint.iacr.org/2025/1442) made the surprising discovery that every function on finite domains has a statistically secure ARE. Their decoder fails with a small probability, and they ask whether that can be avoided.

It can. We give every such function a statistically secure ARE that always decodes correctly. The parties contribute random roots of a polynomial, together with noise that this polynomial cancels. The same idea tests whether two parties' values balance, with uploads of 2.9 kB for a statistical error of $2^{-128}$ in privacy. The test hides the values from the evaluator, but it binds nobody to them, so it does not replace the commitments.

## The idea

Halevi et al. begin with an ARE for OR. A party uploads zero if its bit is 0, and a uniform group element if its bit is 1. The sum is then zero or uniform, which reveals only the OR. But a uniform element is sometimes zero, and then the decoder is wrong. To avoid such accidents we will make decoding an algebraic identity.

One function turns out to be enough. Party 1 holds elements $X$ and $\Gamma$ of a finite field, party 2 holds $\beta$, and the evaluator should learn $X+\beta\Gamma$.

Here is a first try, in a field of odd characteristic. Party 1 picks a random element $u$, and party 2 takes $v=-\beta$. They upload $(u,u^2)$ and $(v,v^2)$. From the sums $u+v$ and $u^2+v^2$ the evaluator can work out the polynomial with these two roots,

```math
P(Y)=(Y-u)(Y-v)=uv-(u+v)Y+Y^2.
```

Each party also uploads a vector of three elements. Party 2's is pure noise, a random multiple of $(1,v,v^2)$. Party 1's carries its inputs, under a random multiple of $(1,u,u^2)$. The two add up to

```math
U=(0,\ \Gamma,\ X+u\Gamma)+r\,(1,u,u^2)+r'\,(1,v,v^2).
```

The evaluator takes the inner product of $U$ with the coefficients of $P$. The noise contributes $rP(u)+r'P(v)$, which is zero, and what remains is

```math
-(u+v)\Gamma+X+u\Gamma=X+\beta\Gamma.
```

This holds whatever the random choices were. And if $u\ne v$, the noise fills a plane in three dimensions, so this one inner product is all that $U$ adds to what the roots show. Bad luck, in the form of a repeated root, costs privacy and never correctness.

The flaw in the first try is the roots themselves, since one of the two is $-\beta$. So let party 2 split $-\beta$ into $b$ random summands and contribute each as a root, with its own noise. Party 1 contributes $a$ random roots, whose sum takes the place of $u$, and the vectors grow to match the degree of $P$. The polynomial does not record who contributed which root. Once there are far more ways to choose $b$ of the roots than there are field elements, almost every field element will typically be the sum of about equally many choices, and the roots say almost nothing about $\beta$.

## What it gives

This *basic encoding* is the subject of Sections B and C (Theorem 4). Three further results grow from it.

- **Every function** (Section D). When $\beta$ is a bit, $X+\beta\Gamma$ selects one of two strings, which is what is needed to deliver the input labels of a garbled circuit. So every function on finite domains has an ARE with no decoding error, whose sum can be simulated from the output to within any chosen positive statistical distance (Theorem 6). The size is polynomial for formulas of logarithmic depth and for branching programs. With no decoding error, distance zero is impossible even for the OR of two bits.
- **Smaller uploads** (Section E). The basic encoding needs a large field and hundreds of roots. *Packing* shares the inputs among many small copies of it, each of which may leak (Theorem 7). With algebraic-geometry codes, it makes $m$ selections between pairs of bits cost $O(m)$ bits in all, at distance $2^{1-2m}$ (Corollary 9).
- **A balance test** (Section F). When all $k$ parties write in the same blocks, the encoding stays secure even if some of them collude with the evaluator. With the product of the roots in place of their sum, they can encode $\sum z_i+\prod x_i$ for nonzero $x_2,\ldots,x_k$ (Theorem 10), and with packing they can encode $X+\Gamma\sum\beta_i$. Either lets them test whether their values $v_i$ sum to a public $V$. An *outside* evaluator, who colludes with nobody, learns one bit, and a coalition learns only the honest parties' total.

We compute these sizes, in bytes per party, for one session. Section G has the parameters.

| Task | Distance $2^{-128}$ | Distance $2^{-256}$ |
| --- | --- | --- |
| Selecting one of two strings, basic | 14,772 | 54,554 |
| Selecting one of two strings, packed | 3,592 | 7,310 |
| Balance test, 2 parties, packed | 2,917 | 5,429 |
| Balance test, 3 parties, packed | 9,975 | 19,805 |
| Balance test, 8 parties, packed | 28,409 | 55,335 |

The strings have 128 bits at the first distance and 256 at the second.

## Why it does not replace commitments

An encoder takes a claimed value, and nothing ties that value to a *note*, Zcash's word for a coin. A dishonest party can encode whatever it likes, and party 1 can even force the test to accept without an outside evaluator noticing (Proposition 11). So the test does nothing for [supply integrity](../../goals.md#r1), the guarantee that no value is created. Tachyon's commitments do bind, under the discrete-logarithm assumption, for 32 bytes per action and one 64-byte signature. The [masked-sum balance check](../commitments/masked-sum-balance.md) binds values with hashes and proofs, at the price of pairwise keys and state.

Even for hiding, the gain is narrow. Given the same trusted sum, the parties could simply upload their values, in 8 bytes each. The evaluator would learn $\sum v_i$, which says more than our one bit only when the values fail to balance.

## A. The model

We follow Definitions 3.1 to 3.4 of Halevi et al., with no setup. Let $f(x_1,\ldots,x_k)$ be a function on finite domains and $G$ a finite abelian group. An ARE of $f$ over $G$ has a randomized encoder $`\mathrm{Enc}_i`$ for each party and a deterministic decoder $\mathrm{Dec}$. Party $i$ uploads $`y_i=\mathrm{Enc}_i(x_i)\in G`$, using its own independent randomness. We call the group operation the sum, even where a factor of $G$ is written multiplicatively. For a set $H$ of parties put $`y_H=\sum_{i\in H}y_i`$, and let $y$ be the full sum.

*Distance* means statistical (total variation) distance, written $\mathrm{SD}$. An ARE is:

- *perfectly correct* if $\mathrm{Dec}(y)=f(x)$ for all inputs and every choice of randomness;
- *$`\delta`$-secure* if there is a randomized map $\mathrm{Sim}$ with $\mathrm{SD}(y,\mathrm{Sim}(f(x)))\le\delta$ for all $x$;
- *computationally secure* if the same holds with an efficient $\mathrm{Sim}$, and with the advantage of efficient distinguishers in place of distance.

Security concerns an evaluator who colludes with nobody, as in Definition 2.1 of Bitansky et al. An evaluator who colludes with some of the parties necessarily learns more. It can subtract their uploads to get $y_H$, where $H$ is the set of honest parties, and then complete that sum with any inputs it likes. So it can evaluate the *residual function* $f(x_H,\cdot)$ wherever it wants, and the most we can ask is that it learns nothing else. An ARE is *$`\delta`$-robust* if, for every $H$ and all inputs $x_H$, the partial sum $y_H$ is within $\delta$ of the output of a simulator that has only oracle access to the residual function.

The *size* of an ARE is $\log_2|G|$, which bounds what each party sends. Bitansky et al. count party by party: their Definition 5.1 adds up, over the parties, the bit lengths of the factors of $G$ in which each one writes. That measure is at most twice ours in Sections C to E, and $k$ times ours in Section F.

### Who does the adding

An upload need not hide anything by itself, so we assume an *ideal sum*. It fixes $k$ roles, takes one upload for each, uses each upload in this one sum only, and releases the sum only when every role has uploaded. These rules matter: Proposition 11 shows what our balance test leaks if an upload is reused or a sum is released early. An *ideal shuffle* obeys the same rules, but takes a list of messages from each role and releases the multiset of all the messages.

The attacker is the evaluator together with a set of corrupt parties, fixed in advance, who upload arbitrary group elements. It knows those uploads, so its view is a randomized map of $y_H$. Applying one randomized map to two distributions never increases their distance. A bound on the distance of $y_H$ from a simulation therefore holds against every attacker, classical or quantum, of any running time.

If the honest parties draw fresh randomness in each of $Q$ sessions, we can replace the sessions by simulations one at a time, which multiplies the bound by $Q$. This allows adaptively chosen inputs, because each bound holds for all inputs.

All of this takes [true randomness](../../conventions.md#proofs), of which the 2,917-byte balance test [uses](../../code/zero-knowledge/additive-randomized-encodings/bounds.out) 1.6 kB at party 1 and 1.3 kB at party 2. A party may instead expand a fresh seed for each session. A bound then gains the generator's distinguishing advantage once for each honest party and session, and holds only against attackers who cannot tell the expansion from random. The only other computational claim on this page is in Theorem 6.

### Notation

Throughout, $`F=\mathbb{F}_q`$ is a finite field of characteristic $p$, with multiplicative group $`F^{*}`$. The bracket $[E]$ is 1 if the event $E$ holds and 0 otherwise. Letters such as $n,h,g,y,\sigma$ are local to each statement and its proof.

**Roots.** For a multiset $C$ in $F$, let $`P_C(Y)=\prod_{e\in C}(Y-e)`$ be the polynomial with these roots, and $`e_1(C)=\sum_{e\in C}e`$ their sum. Unions of multisets add multiplicities. We write $D$ for the total number of roots, and call a repeated root a *collision*. The probability that $D$ independent uniform elements of a set of size $h$ are not all distinct is

```math
\pi(D,h)=1-\prod_{i=0}^{D-1}(1-i/h)\le\binom{D}{2}/h.
```

**Vectors.** Party 1's inputs may be longer than one field element, so we let them lie in an $F$-space $V_0$ of dimension $d\ge 1$. Little is lost by picturing $V_0=F$. A vector $U\in V_0^{D+1}$ has coordinates $U_0,\ldots,U_D$, and $`w\,\epsilon_j`$ is the vector with $w\in V_0$ at coordinate $j$ and zero elsewhere. The *pairing* of $U$ with a polynomial $P=\sum_jP_jY^j$ of degree at most $D$ is the inner product $\langle P,U\rangle=\sum_jP_jU_j$.

**Noise.** For a multiset $A$, *noise on $A$* is the vector

```math
\sum_{e\in A}(r_e,\ e\,r_e,\ \ldots,\ e^Dr_e),
```

where the $r_e\in V_0$ are independent and uniform, one for each element counted with multiplicity. The sum of independent noises on $A$ and on $B$ is noise on $A\cup B$.

**Divergence.** For distributions $\mu$ and $\nu$, with the support of $\mu$ inside that of $\nu$, put $`\chi^2(\mu\Vert\nu)=\mathbb{E}_{\nu}(\mu/\nu-1)^2`$. We will be able to compute this exactly, and by Cauchy–Schwarz it bounds the distance:

```math
\mathrm{SD}(\mu,\nu)=\tfrac{1}{2}\mathbb{E}_{\nu}|\mu/\nu-1|\le\tfrac{1}{2}\sqrt{\chi^2}.
```

## B. Three lemmas

The idea rests on three facts: multisets can be added, their union hides who contributed what, and noise on distinct roots hides everything but one pairing.

### Adding multisets

The example added roots by adding their powers. [Ruffing, Moreno-Sanchez and Kate](https://eprint.iacr.org/2016/824) use such power sums to mix messages anonymously, as do [Das, Mangipudi and Kate](https://eprint.iacr.org/2022/488). The first $D$ power sums determine the roots when $p>D$, but we would like to use binary fields too. So we multiply the parties' polynomials directly. Written backward and truncated, they lie in a finite group.

**Lemma 1 (multisets as a group).** Let $S_D$ be the set of classes $1+c_1T+\ldots+c_DT^D$ in $F[T]/T^{D+1}$, under multiplication, and let $`g_A=\prod_{e\in A}(1-eT)`$.

1. $S_D$ is an abelian group of order $q^D$, and $`g_Ag_B=g_{A\cup B}`$. If $|C|=D$, the coefficient of $Y^{D-i}$ in $P_C$ is the coefficient of $T^i$ in $g_C$.
2. If $p>D$, then $S_D\cong(F^D,+)$, by a map that sends $g_A$ to the power sums $`(\sum_{e\in A}e^i)_{1\le i\le D}`$.
3. In general, let $\Omega$ be an $`\mathbb{F}_p`$-basis of $F$ and $\eta_j=1+\lfloor\log_p(D/j)\rfloor$. Then $S_D$ is the direct product of the cyclic groups generated by $1+\omega T^j$, of order $p^{\eta_j}$, over $\omega\in\Omega$ and $1\le j\le D$ with $p\nmid j$. An element's exponents are found by triangular elimination.

The encodings need only part 1. Parts 2 and 3 show that whoever forms the sum needs nothing more than modular addition.

*Proof.* (1) An element $1-u$ with $u$ divisible by $T$ has the inverse $1+u+\ldots+u^D$. For $|C|=D$ the product $g_C$ has degree at most $D$, so truncation loses nothing, and $P_C(Y)=Y^Dg_C(1/Y)$.

(2) The map $g\mapsto-Tg'/g$ is well defined modulo $T^{D+1}$, turns products into sums, and sends $1-eT$ to $`\sum_{i\ge 1}e^iT^i`$. Its kernel is defined by $ic_i=0$ for $1\le i\le D$, so it is trivial when $p>D$. Both groups have order $q^D$.

(3) We have $(1+\omega T^j)^{p^l}=1+\omega^{p^l}T^{jp^l}$. This is 1 exactly when $jp^l>D$, so the order is $p^{\eta_j}$. Each $i$ from 1 to $D$ is uniquely $jp^l$ with $p\nmid j$ and $`l<\eta_j`$. Hence $\sum_j\eta_j=D$, and the product of the orders is $q^D$.

A surjective homomorphism between groups of equal order is bijective, so it remains to show that these elements generate $S_D$. Let $g=1+cT^i+\ldots$ with $i=jp^l$. Raising to the power $p^l$ is an $`\mathbb{F}_p`$-linear bijection of $F$, so $`c=\sum_{\omega}c_{\omega}\omega^{p^l}`$ with integers $`0\le c_{\omega}<p`$. Dividing $g$ by $`\prod_{\omega}(1+\omega T^j)^{c_{\omega}p^l}=1+cT^i+\ldots`$ clears the coefficient of $T^i$. After $D$ such steps the quotient is 1. ∎

### Hiding a sum among the roots

Splitting a value into random summands and mixing them with other people's is how [Ishai, Kushilevitz, Ostrovsky and Sahai](https://eprint.iacr.org/2006/084) add numbers privately over an anonymous channel. They analyze it with the leftover hash lemma. Here we compute the divergence exactly, for each fixed value. Part 1 of the lemma serves the basic encoding, where party 1's roots are unconstrained. Part 2 serves Section F, where both multisets encode something.

**Lemma 2 (a union hides a subset sum).** Let $\mathcal{G}$ be a finite abelian group of order $h$, written additively. Let $a,b\ge 1$, $D=a+b$ and $M=\binom{D}{b}$. Let $A\in\mathcal{G}^a$ and $B\in\mathcal{G}^b$ be independent, and let $\mu$ be the distribution of the tuple $c\in\mathcal{G}^D$ that lists their $D$ elements in uniformly random order.

1. Suppose that $A$ is uniform and $B$ is uniform given that its sum is $\beta$. Let $\nu$ be uniform on $\mathcal{G}^D$. Then $\chi^2(\mu\Vert\nu)=(h-1)/M$ for every $\beta$.
2. Suppose that $A$ and $B$ are uniform given that their sums are $\alpha$ and $\beta$. Let $\nu$ be uniform given the sum $\alpha+\beta$. For $a\ne b$, again $\chi^2(\mu\Vert\nu)=(h-1)/M$. For $a=b$ it is $2(h-1)/M$ if $\alpha=\beta$, and $(h-2)/M$ otherwise.

The multiset is a function of $c$, so $\frac{1}{2}\sqrt{\chi^2}$ also bounds the distance between the two distributions of the multiset.

The proof uses the *characters* of $\mathcal{G}$, its $h$ homomorphisms to the complex unit circle, with 1 standing for the trivial one. Distinct characters are orthogonal under the uniform distribution, and the values of all the characters at $x$ add up to $h[x=0]$.

*Proof.* Let $S$ be the set of positions that came from $B$, which is uniform among the $M$ sets of size $b$, and let $`\sigma_S(c)=\sum_{i\in S}c_i`$. Given $S$, the tuple $c$ is distributed as $\nu$ conditioned on $\sigma_S(c)=\beta$. Under $\nu$ the value $\sigma_S(c)$ is uniform in both cases, since $a,b\ge 1$. So the density of $c$ given $S$, relative to $\nu$, is

```math
h[\sigma_S(c)=\beta]=\sum_y\overline{y(\beta)}\,y(\sigma_S(c)),
```

where $y$ runs over the characters of $\mathcal{G}$. Write $`\chi_{y,S}=y\circ\sigma_S`$. This is a character of $\mathcal{G}^D$, whose component at position $i$ is $y$ for $i\in S$ and trivial otherwise. Averaging over $S$ and then squaring gives

```math
\mu/\nu-1=\frac{1}{M}\sum_S\sum_{y\ne 1}\overline{y(\beta)}\,\chi_{y,S},\qquad\chi^2=\frac{1}{M^2}\sum_{(y,S),(y',S')}\overline{y(\beta)}\,y'(\beta)\,\mathbb{E}_{\nu}\big[\chi_{y,S}\overline{\chi_{y',S'}}\big],
```

with $y$ and $y'$ nontrivial. Each of the $(h-1)M$ diagonal terms equals 1, and together they contribute $(h-1)/M$. It remains to see which other terms survive.

(1) For $y\ne 1$ the character $`\chi_{y,S}`$ determines both $S$ and $y$. Distinct characters are orthogonal under $\nu$, so only the diagonal survives.

(2) Now $\nu$ is uniform on a coset of the subgroup of tuples with sum zero. A character has mean zero on the coset unless it is trivial on the subgroup. It is trivial there exactly when all its components equal one character $w$ of $\mathcal{G}$, and then it is the constant $w(\alpha+\beta)$ on the coset.

So let $(y,S)\ne(y',S')$, with all components of $`\chi_{y,S}\overline{\chi_{y',S'}}`$ equal to $w$. If $S=S'$, a position outside $S$ gives $w=1$, and a position inside then gives $y=y'$, a contradiction. Hence $S\ne S'$. The two sets have the same size, so each has a position that the other lacks, and these give $w=y$ and $w=\overline{y'}$. A position outside both sets would give $y=w=1$. A position in both would give $y^2=y\overline{y'}=w=y$, so again $y=1$.

Therefore $S'$ is the complement of $S$, which requires $a=b$, and $y'=\overline{y}$. Conversely, each such pair has all components equal to $y$, and its term is $\overline{y(\beta)}^2y(\alpha+\beta)=y(\alpha-\beta)$. For $a=b$ these terms add up to $`M\sum_{y\ne 1}y(\alpha-\beta)=M(h[\alpha=\beta]-1)`$. ∎

### Canceling the noise

Noise on $D$ distinct roots fills $D$ of the $D+1$ dimensions, and the pairing with $P_C$ reads off the one that is left.

**Lemma 3 (noise on the roots).** Let $|C|=D$. Noise on $C$ pairs to zero with every polynomial $Q$ of degree at most $D$ that vanishes on $C$, and in particular with $P_C$. If the elements of $C$ are distinct, then a fixed vector $U^0$ plus noise on $C$ is uniform on $`\{U:\langle P_C,U\rangle=\langle P_C,U^0\rangle\}`$.

*Proof.* The pairing of $Q$ with the noise is $\sum_eQ(e)r_e=0$. If the elements are distinct, take the Lagrange polynomial of degree $D-1$ that is 1 at $e$ and 0 on the rest of $C$. Pairing the noise with it returns $r_e$, so the map from $(r_e)\in V_0^D$ to the noise is injective. Its image lies in $`\{U:\langle P_C,U\rangle=0\}`$, which has $|V_0|^D$ elements because $P_C$ is monic of degree $D$. So the map is a bijection onto this set. ∎

## C. The basic encoding

The function is $f((X,\Gamma),\beta)=X+\beta\Gamma$, with $X,\Gamma\in V_0$ and $\beta\in F$. It is known as *oblivious linear evaluation* (OLE), or vector OLE when $d>1$. Fix $a,b\ge 1$, and put $D=a+b$, $M=\binom{D}{b}$ and $G=S_D\times V_0^{D+1}$.

- Party 1 draws a multiset $A$ of $a$ uniform elements of $F$. It uploads $g_A$, and the vector $`\Gamma\epsilon_{D-1}+(X+e_1(A)\Gamma)\epsilon_D`$ plus noise on $A$.
- Party 2 draws a multiset $B$ of $b-1$ uniform elements and one more that brings the sum to $-\beta$. It uploads $g_B$, and noise on $B$.
- The sum is $(g_C,U)$, with $C=A\cup B$. The decoder reads the coefficients of $P_C$ from $g_C$ and outputs $\langle P_C,U\rangle$. It never has to find the roots.

Party 1's inputs sit in the top two coordinates because the top two coefficients of $P_C$ are 1 and $-e_1(C)=\beta-e_1(A)$. The pairing multiplies $\Gamma$ by the second of these, and party 1 has added $e_1(A)\Gamma$ in advance to cancel its own share.

For the proof, and again in Section E, it helps to describe the sum without saying who drew which root. For a multiset $C$ of size $D$ and $z,\gamma\in V_0$, let $K(C;z,\gamma)$ be the randomized map that outputs $C$, and the vector $`\gamma\epsilon_{D-1}+(z+e_1(C)\gamma)\epsilon_D`$ plus noise on $C$.

**Theorem 4 (the basic encoding).** For every finite field and all $a,b\ge 1$, the basic encoding is perfectly correct and has size $(D+d(D+1))\log_2q$. It is $\delta$-secure, even if the evaluator is given $C$, with

```math
\delta=\pi(D,q)+\tfrac{1}{2}\sqrt{(q-1)/M}.
```

No simulator for it achieves a distance below $\pi(D-1,q)/2$ on all inputs.

The first term of $\delta$ pays for a repeated root, which exposes $\Gamma$, and the last sentence says that this cost is real. The second term pays for what the roots say about $\beta$.

*Proof.* Let $z=X+\beta\Gamma$. Since $e_1(B)=-\beta$, we have $X+e_1(A)\Gamma=z+e_1(C)\Gamma$. So $(C,U)$ is the output of $K(C;z,\Gamma)$ on the real $C$.

*Correctness.* By Lemma 3 the noise drops out of the pairing. So for every $C$ and $\gamma$, every output of $K(C;z,\gamma)$ satisfies $\langle P_C,U\rangle=z+e_1(C)\gamma-e_1(C)\gamma=z$.

*Security.* By Lemma 2(1) in $(F,+)$, replacing $C$ by $D$ independent uniform elements moves the evaluator's view by at most $\frac{1}{2}\sqrt{(q-1)/M}$. The simulator draws such a $C$, draws $`U_0,\ldots,U_{D-1}`$ uniformly, and sets $U_D$ so that $\langle P_C,U\rangle=z$. By Lemma 3, its output is distributed as $K(C;z,\Gamma)$ whenever the roots are distinct, which fails with probability $\pi(D,q)$.

*The lower bound.* Take two inputs with the same $\beta$ and $z$ but different $\Gamma$. They give the same distribution of $C$, which the evaluator can recover from $g_C$. If $e$ is repeated in $C$, then $Q=P_C/(Y-e)$ still vanishes on $C$. It is monic of degree $D-1$, so $\langle Q,U\rangle=\Gamma$, and the evaluator can tell the two inputs apart. Since $D-1$ of the roots are independent and uniform, the two views are at distance at least $\pi(D-1,q)$. One of them is at least half that far from any simulation. ∎

**Parameters.** To reach distance $2^{-\sigma}$, first make the field large enough that collisions are rare, and then take enough roots to hide an element of that field. With $b=\lfloor D/2\rfloor$ we have $M\ge 2^D/(D+1)$, so it suffices that

```math
q\ge 2^{\sigma}D^2\qquad\text{and}\qquad D-\log_2(D+1)\ge\log_2q+2\sigma.
```

Both the number of field elements and their length grow with $\sigma$, so the size is quadratic, at $O(d(\sigma+\log_2q)^2)$ bits. Evaluating $\delta$ exactly, we reach $2^{-128}$ with $q=2^{145}$ and $D=407$, which for $d=1$ is the 14,772 bytes of the table above. Inputs from a small field can be handled in an extension, because security holds for all inputs.

Many roots are needed in any case. They leave at most $M$ candidates for $\beta$, so $M$ must be about $q$ or more. The same count holds for other noise, if the evaluator learns the span that it has to cancel. Let each party hold a value and a subspace of noise, of dimensions $a$ and $b$, and let the span of two independent subspaces determine the sum of the values. Take independent pairs $(A_i,B_i)$ with one span and distinct values at party 1. If $A_i$ and $B_j$ were independent for some $i\ne j$, they would have that span too, and party 1's values in pairs $i$ and $j$ would be equal. So Lovász's subspace form of [Bollobás](https://doi.org/10.1007/bf01904851)'s theorem leaves at most $\binom{a+b}{b}$ such pairs.

When $q$ is a power of two, all the sampling in this section can be done exactly with random bits. The nonzero elements and the prime fields of Section F need rejection sampling. Correctness asks only that an element meant to be nonzero is nonzero. Any other inexactness costs security alone, and adds to $\delta$ at most the distance of each draw from uniform. That term can dominate: 57 random bits reduced modulo $2^{57}-13$, the prime of [our three-party sum test](../../code/zero-knowledge/additive-randomized-encodings/balance_sum.out) at $2^{-128}$, are [about $2^{-53}$](../../code/zero-knowledge/additive-randomized-encodings/bounds.out) from uniform.

**String transfer.** In *oblivious transfer*, party 1 holds two strings $s_0$ and $s_1$, party 2 holds a bit $\beta$, and the output, which here goes to the evaluator, is $`s_{\beta}`$. We call this *string transfer*, or *bit transfer* if the strings are single bits. To encode it, take any injective map $\iota$ from strings into $V_0$, and put $X=\iota(s_0)$ and $\Gamma=\iota(s_1)-\iota(s_0)$. Then $`X+\beta\Gamma=\iota(s_{\beta})`$.

## D. Every function

The route from string transfer to every function is due to Halevi et al. (Section 5.3), and we use it in the general form given by Bitansky et al. (Section 5.2). Party 1 garbles the function. That gives each input bit two labels, such that one label for each bit reveals the output and nothing else. Party 1 uploads the labels of its own bits, and for every other bit a string transfer lets the bit's owner select the right label. If neither the garbling nor the transfers ever err, then neither does the result.

The form of garbling that we need is a *decomposable randomized encoding* (DRE). A DRE of a function $f$ of bits $`x_1,\ldots,x_{\nu}`$ is a list of labels

```math
g(x;r)=(g_1(x_1;r),\ldots,g_{\nu}(x_{\nu};r)),\qquad g_j\in\{0,1\}^c,
```

each of which depends on one input bit and on common randomness $r$. It is perfectly correct if a decoder returns $f(x)$ for every $r$, and $\varepsilon$-secure if $g(x;r)$ is within $\varepsilon$ of a simulation from $f(x)$.

Formulas are known to have perfect DREs: see [Applebaum, Ishai and Kushilevitz](https://eprint.iacr.org/2012/255), and the primer by [Applebaum](https://eprint.iacr.org/2017/385). The construction is short enough to give here. It works down from the output, and each gate splits what it must reveal into one masked piece for each of its inputs.

**Lemma 5 (perfect DRE for formulas).** Consider a formula over $`\mathbb{F}_2`$ of depth $\Delta$, whose gates are $+$ and $\times$ with two inputs each, and whose leaves are variables or constants. It has a perfectly correct, 0-secure DRE whose labels have total length at most $4^{\Delta}$ before padding. Every function on bits has a perfectly correct, 0-secure DRE.

*Proof.* For a formula $\varphi$ and keys $`u,w\in\mathbb{F}_2^l`$, we define a list $E(\varphi;u,w)$ of labels, one for each leaf. We show by induction that a decoder returns $\varphi(x)u+w$, and that the distribution of the list depends only on this value. For a leaf, the label is its value times $u$, plus $w$, and the claim is immediate.

For a sum $\varphi=\varphi_1+\varphi_2$, draw a uniform $`r\in\mathbb{F}_2^l`$ and output $E(\varphi_1;u,r)$ and $E(\varphi_2;u,w-r)$. The two encoded values are a uniform pair with sum $\varphi(x)u+w$.

For a product $\varphi=\varphi_1\varphi_2$, draw uniform $`\rho\in\mathbb{F}_2`$ and $`s,t\in\mathbb{F}_2^l`$. Output $E(\varphi_1;(1,s),(-\rho,t))$ and $E(\varphi_2;(u,\rho u),(-s,w-\rho s-t))$. If the two factors have values $\xi_1$ and $\xi_2$, these lists encode

```math
(\alpha_1,\gamma_1)=(\xi_1-\rho,\ \xi_1s+t)\qquad\text{and}\qquad(\alpha_2,\gamma_2)=(\xi_2u-s,\ \xi_2\rho u+w-\rho s-t).
```

The decoder computes $\alpha_1\alpha_2+\gamma_1+\gamma_2$, which expands to $\xi_1\xi_2u+w$. The map $(\rho,s,t)\mapsto(\alpha_1,\alpha_2,\gamma_1)$ is a bijection, so this triple is uniform, and together with the decoded value it fixes $\gamma_2$.

At either kind of gate the two sublists use independent randomness, so they are independent given the gate's own draws. By induction their distributions depend only on the values that they encode, and we have seen that the joint distribution of those values depends only on $\varphi(x)u+w$.

The keys that reach a leaf depend on the randomness alone, so each label depends on at most one input bit. Take $E(\varphi;1,0)$, let $g_j$ collect the labels of the leaves $x_j$, and give the constant leaves to $g_1$. Keys at most double in length from one level to the next, and there are at most $2^{\Delta}$ leaves, which gives $4^{\Delta}$.

Finally, every output bit of a function is a polynomial over $`\mathbb{F}_2`$, and hence a formula. Encode each output bit with independent randomness, and pad the $g_j$ to one length. ∎

**Theorem 6 (every function).** Let $`f:(\{0,1\}^n)^k\to\{0,1\}^{m'}`$ have a perfectly correct, $\varepsilon$-secure DRE with labels of $c$ bits. Take a perfectly correct, $\delta$-secure ARE of $c$-bit string transfer, of size $L$, from Theorem 4 or Corollary 8. Then $f$ has a perfectly correct, $(\varepsilon+n(k-1)\delta)$-secure ARE of size $nc+n(k-1)L$. If the DRE is computationally secure, so is the ARE. Hence:

1. Every function on finite domains has, for every $\delta'>0$, a perfectly correct, $\delta'$-secure ARE. For formulas of depth $\Delta$, its size is polynomial in $4^{\Delta}$, $n$, $k$, $m'$ and $\log_2(1/\delta')$.
2. Branching programs have such AREs of polynomial size, because they have perfect DREs of polynomial size (Theorem 4.1 of Applebaum's primer).
3. Given a pseudorandom generator, every circuit has a perfectly correct, computationally secure ARE with no setup, which uses the generator as a black box. The DRE is a garbled circuit with permute bits, which tell the decoder which ciphertext to open (see Applebaum, Ishai and Kushilevitz).

These AREs are not robust in general, since party 1 and the evaluator together learn every input.

*Proof.* The group is $(\mathbb{Z}/2)^{nc}$ times one copy of the transfer's group for each of the $n(k-1)$ input bits of parties $2,\ldots,k$. We call a copy of an encoding, in its own factor of the group, a *block*.

Party 1 draws $r$ and writes the labels $g_j(x_j;r)$ of its own bits in the first factor. In the block of another party's bit $x_j$, party 1 encodes the strings $g_j(0;r)$ and $g_j(1;r)$, the bit's owner encodes $x_j$, and everyone else writes the neutral element. The decoder always obtains $g(x;r)$, and decodes that.

Given $r$, the blocks are independent, and replacing each by its simulation from $g_j(x_j;r)$ costs $\delta$. The result is a randomized map of $g(x;r)$, which we replace by the DRE's simulation at cost $\varepsilon$. The blocks' simulators are efficient, so in the computational case this last step is a reduction. It runs those simulators and then the distinguisher, once, so it holds for quantum distinguishers too.

For clause 1, write the domains injectively as bit strings and use Lemma 5 and Theorem 4. For clause 3, each wire has one key that the decoder does not get. Replace the expansions of these keys by random strings one at a time, working from the inputs to the outputs. This bounds $\varepsilon$ by the number of wires times the generator's advantage, against distinguishers of the same kind that know the inputs and also garble the circuit.

Finally, party 1 can subtract its own upload from the sum and read each $g_B$. Its coefficient of $T$ is $-e_1(B)$, the other party's input to that copy of the basic encoding. In the packed transfer these values determine $\beta$ by interpolation. ∎

Clause 1 answers the first question in Section 1.4 of Bitansky et al.: "Does every $f$ admit a perfectly correct and statistically secure ARE?" Their Appendix A gives a decoder that is never wrong but may declare failure. Ours always gives the answer. Perfect correctness was known for two parties if the sum may show one party's input: [Bitansky, Erabelli and Garg](https://eprint.iacr.org/2025/104) reach it for equality, at a small statistical loss of privacy (their Proposition 3.2), and from there for every Boolean function on finite domains (their Lemma 3.3, adapted from Halevi et al.).

With computational security, Remark 3.4 of Bitansky et al. notes that perfect correctness was already possible, from the bilinear groups that Halevi et al. use or, as Bitansky, Erabelli and Garg show, from public-key encryption. The same remark observes that it follows generically from a common random string, non-uniformity or a derandomization assumption. From a one-way function alone, Bitansky et al. reach every polynomial-time function, with a decoding error. Clause 3 removes that error, and needs only a pseudorandom generator, which a one-way function gives.

The work is uneven, since party 1 writes in every block and the others only in their own. [Wei, Singh, Agrawal and Zikas](https://eprint.iacr.org/2026/1239) show how to spread this kind of load among the parties of a computationally secure ARE.

### The distance cannot be zero as well

The OR encoding that we began with is perfectly secure and sometimes wrong, and Section 1.2 of Halevi et al. poses the problem of "ruling out an ARE for OR with perfect correctness". For two parties, the answer turns on the kind of security. With statistical security such an ARE exists: take $X=x_1$, $\Gamma=1-x_1$ and $\beta=x_2$ in Theorem 4. With perfect security it does not. Our proof uses the Fourier method of their Section 4.2. There it rules out distance zero, at any decoding error below $1/2$, for every two-party Boolean function that is not of the form $g(f_1(x_1),f_2(x_2))$ with Boolean $f_1$ and $f_2$ (their Theorem 4.14 and Corollary 4.17). OR has that form.

**Proposition (no perfect ARE for OR).** No ARE of two-party OR is both perfectly correct and 0-secure.

*Proof.* Let $p_0,p_1$ be the distributions of party 1's upload on its two inputs, and $q_0,q_1$ those of party 2's. The distribution of the sum is a convolution. It is $`u_0=p_0*q_0`$ when the output is 0, and by perfect security it is a single distribution $`u_1=p_1*q_0=p_0*q_1=p_1*q_1`$ when the output is 1. Perfect correctness needs $u_0$ and $u_1$ to have disjoint supports.

The Fourier transform turns convolutions into products. At a character where $`\hat{u}_1`$ is nonzero, $`\hat{p}_0\hat{q}_1=\hat{p}_1\hat{q}_1\ne 0`$ gives $`\hat{p}_0=\hat{p}_1`$, and so $`\hat{u}_0=\hat{p}_0\hat{q}_0=\hat{p}_1\hat{q}_0=\hat{u}_1`$. By Parseval's identity,

```math
\sum_gu_0(g)u_1(g)=|G|^{-1}\sum\hat{u}_0\overline{\hat{u}_1}=|G|^{-1}\sum|\hat{u}_1|^2>0.
```

The supports meet, so some sum decodes wrongly. ∎

## E. Packing

Over a small field, with only a few roots, the basic encoding is cheap and still always decodes. But it leaks in two ways. A collision shows $\Gamma$, and the multiset says something about $\beta$. Packing accepts both leaks, and arranges that they fall on secret shares of the inputs.

Take three blocks, each a copy of the basic encoding. Party 1 hides $\Gamma$ as the value at 0 of a random line $\hat{\Gamma}$, and $X$ as the value at 0 of a random polynomial $\hat{X}$ of degree at most two. Party 2 hides $\beta$ in a random line $\hat{\beta}$. The blocks' inputs are the values of these polynomials at three nonzero points. The evaluator gets three values of $\hat{X}+\hat{\beta}\hat{\Gamma}$, interpolates, and finds $X+\beta\Gamma$ at 0. The other two coefficients are masked by $\hat{X}$. A collision in one block now shows one point on a random line, which says nothing about $\Gamma$.

Higher degrees buy more. With $t$ random coefficients in $\hat{\Gamma}$ we can afford collisions in $t$ blocks, and $s$ random coefficients in $\hat{\beta}$ absorb what the multisets leak. One polynomial can also carry $m$ field elements of input at once, which gives packing its name.

This is the code-based combiner that [Bitansky et al.](https://eprint.iacr.org/2025/1442) sketch in their Section 5.4. Their blocks can decode wrongly, so their evaluator also corrects errors. Ours only has to interpolate.

### The packed encoding

We state the construction for anything that behaves enough like polynomials, because Corollary 9 will need more than polynomials. In the example, $\mathcal{A}$ is $F[x]$, the map $\mathrm{sec}$ reads the secret at 0, the map $\mathrm{ev}$ reads the three shares, and $s=t=1$.

A *sharing system* consists of a commutative $F$-algebra $\mathcal{A}$, a finite commutative $F$-algebra $R$, algebra homomorphisms $\mathrm{sec}:\mathcal{A}\to R$ and $`\mathrm{ev}=(\mathrm{ev}_1,\ldots,\mathrm{ev}_N):\mathcal{A}\to F^N`$, finite-dimensional subspaces $`L_{\Gamma},L_{\beta},L_X`$ of $\mathcal{A}$, and integers $0\le t,s\le N$, such that:

- (S1) $`L_{\Gamma}L_{\beta}\subseteq L_X`$, and $\mathrm{sec}$ maps each of the three spaces onto $R$.
- (S2) $\mathrm{ev}$ is injective on $L_X$.
- (S3) $`\mathrm{ev}(L_{\Gamma}\cap\ker\mathrm{sec})`$ projects onto $F^J$ for every set $J$ of at most $t$ coordinates, and $`\Lambda=\mathrm{ev}(L_{\beta}\cap\ker\mathrm{sec})`$ projects onto $F^J$ for every $J$ of at most $s$ coordinates.

In words, sharings can be multiplied, the $N$ shares determine the result, and any $t$ shares of $\Gamma$, or $s$ shares of $\beta$, are uniform.

The function is $X+\beta\Gamma$ with $X,\Gamma\in R^d$ and $\beta\in R$.

- Party 1 draws $`\hat{\Gamma}\in L_{\Gamma}^d`$ and $\hat{X}\in L_X^d$, uniformly among the vectors that $\mathrm{sec}$ maps entrywise to $\Gamma$ and $X$.
- Party 2 draws $`\hat{\beta}\in L_{\beta}`$ uniformly with $\mathrm{sec}(\hat{\beta})=\beta$.
- They run $N$ independent basic encodings over $F$ with $V_0=F^d$. Block $j$ has the inputs $`(\mathrm{ev}_j\hat{X},\mathrm{ev}_j\hat{\Gamma})`$ and $`\mathrm{ev}_j\hat{\beta}`$.
- The decoder decodes each block, inverts $\mathrm{ev}$ on $L_X$, and applies $\mathrm{sec}$.

The bound has one term for each leak. Write $\mathrm{Bin}$ for a binomial variable, $\mathrm{wt}(y)$ for the number of nonzero coordinates of $y$, and $\Lambda^{\perp}$ for the dual code of $\Lambda$. As before, a block has $D=a+b$ roots and $M=\binom{D}{b}$.

**Theorem 7 (packing).** The packed encoding is perfectly correct and has size $N(D+d(D+1))\log_2 q$. Even if all the multisets are revealed, it is $\delta$-secure with $\delta=\Pr[\mathrm{Bin}(N,\pi(D,q))>t]+\frac{1}{2}\sqrt{\chi^2}$, where

```math
\chi^2=\sum_{y\in\Lambda^{\perp},\,y\ne 0}M^{-\mathrm{wt}(y)}\le\sum_{w=s+1}^N\binom{N}{w}(q-1)^{w-s}M^{-w}\le(q-1)^{-s}\Big(1+\frac{q-1}{M}\Big)^N.
```

The last expression is a budget. Each block spends $\log_2(1+(q-1)/M)$ bits, each of the $s$ random coefficients supplies $\log_2(q-1)$, and the surplus drives $\chi^2$ down. No single block needs to hide well. One parameter set of Section G has $q=256$ and six roots per block, so $M=20$, and a multiset narrows its share of $\beta$ to at most 20 of the 256 values. Yet the 181 blocks spend about 684 bits, and $s=102$ supplies about 815. About ten of the blocks have a collision, against the $t=48$ that are allowed. The distance is below $2^{-64}$.

*Proof.* Put $z=X+\beta\Gamma$ and $\hat{z}=\hat{X}+\hat{\beta}\hat{\Gamma}$. By (S1), $\hat{z}\in L_X^d$ and $\mathrm{sec}(\hat{z})=z$. By Theorem 4, block $j$ always decodes to $`\mathrm{ev}_j\hat{z}`$, and (S2) gives correctness.

Given $(\hat{\Gamma},\hat{\beta})$, the vector $\hat{z}$ is a translate of $\hat{X}$, so it is uniform among the sharings of $z$ in $L_X^d$. Hence $\hat{z}$, $\hat{\Gamma}$ and $\hat{\beta}$ are independent. The multisets $C_1,\ldots,C_N$ depend only on $\hat{\beta}$ and fresh randomness, so $\hat{z}$, $\hat{\Gamma}$ and $`(C_j)_j`$ are independent too. As in Theorem 4, the view is $`(K(C_j;\mathrm{ev}_j\hat{z},\mathrm{ev}_j\hat{\Gamma}))_j`$ with independent noise, which is a randomized map applied to $`(C_j)_j`$. We first replace the multisets by uniform ones, and then remove $\hat{\Gamma}$.

*Step 1: the multisets.* Order each $C_j$ at random, as $c_j\in F^D$. We show that $\chi^2$ is the divergence of $`(c_j)_j`$ from uniform, so that the replacement costs at most $\frac{1}{2}\sqrt{\chi^2}$.

Fix a nontrivial additive character $\psi$ of $F$, so that the characters are $u\mapsto\psi(yu)$ for $y\in F$. Put $`f_y(c)=\mathbb{E}_S\,\psi(y\sigma_S(c))`$, with $S$ and $\sigma_S$ as in the proof of Lemma 2. That proof shows that the density of $c_j$, given the block's input $\beta_j$, is $\sum_y\psi(y\beta_j)f_y(c_j)$, and that the nontrivial characters involved are distinct. So the $f_y$ are orthogonal under the uniform distribution, with $f_0=1$ and $\mathbb{E}|f_y|^2=1/M$ for $y\ne 0$.

The vector $`(\beta_j)_j`$ is $\beta^0+\lambda$, with $\beta^0$ fixed and $\lambda$ uniform in $\Lambda$. Since $\Lambda$ is an $F$-space, $`\mathbb{E}_{\lambda}\psi(y\cdot\lambda)=[y\in\Lambda^{\perp}]`$ for $y\in F^N$. Averaging over $\lambda$ therefore leaves only the dual words, and the joint density is

```math
\sum_{y\in\Lambda^{\perp}}\psi(y\cdot\beta^0)\prod_jf_{y_j}(c_j).
```

The products are orthogonal with squared norms $M^{-\mathrm{wt}(y)}$, and $y=0$ gives the constant 1. This is the formula for $\chi^2$.

To count dual words, note that a nonzero $y$ of weight at most $s$ is not in $\Lambda^{\perp}$, because $\Lambda$ takes every value on its support. Suppose that two dual words have the same support of size $w$, and agree on $w-s$ fixed coordinates of it. They differ by a dual word of weight at most $s$, so they are equal. This leaves at most $(q-1)^{w-s}$ words per support. The last inequality is the binomial theorem.

*Step 2: collisions.* Now let all the $c_j$ be uniform. The set $J$ of blocks with a collision has binomial size, and is independent of $(\hat{z},\hat{\Gamma})$. The simulator draws a uniform sharing $\hat{z}$ of $z$, uniform $c_j$ and independent uniform $\gamma_j\in F^d$, and outputs $`(K(C_j;\mathrm{ev}_j\hat{z},\gamma_j))_j`$.

Condition on $\hat{z}$ and on $`(c_j)_j`$ with $|J|\le t$. Outside $J$, the distribution of $K$ does not depend on its last argument, by Lemma 3. On $J$, by (S3), the values $`\mathrm{ev}_j\hat{\Gamma}`$ are a fixed vector plus the image of a uniform kernel element under a surjective linear map. So they are independent and uniform, like the $\gamma_j$, and the two conditional distributions agree. ∎

### With polynomials

To carry $m$ field elements, we let the secret be the remainder modulo a polynomial $Z$ of degree $m$. The three-block example had $Z=x$.

**Corollary 8 (Reed–Solomon).** Let $Z\in F[x]$ be monic of degree $m\ge 1$, let $R=F[x]/Z$ and $s,t\ge 0$, and let $x_1,\ldots,x_N$ be $N=2m+t+s-1$ distinct points of $F$ with $Z(x_j)\ne 0$. Theorem 7 applies with the polynomials of degree below $m+t$, $m+s$ and $N$ as $`L_{\Gamma}`$, $`L_{\beta}`$ and $L_X$. An irreducible $Z$ gives OLE over $`\mathbb{F}_{q^m}`$, a $Z$ with $m$ distinct zeros in $F$ gives $m$ OLEs over $F$, and $`\beta\in\{0,1\}`$ gives string transfer.

In particular, take $q=2^{\kappa}\ge\max(4m,2^{16})$, an irreducible $Z$, $s=t=m$, $a=b=\kappa$ and $d=1$. Then the size is below $4m\kappa(4\kappa+1)$ bits, and

```math
\delta\le(32\kappa^2/q)^m+\frac{1}{2}\big(16/(q-1)\big)^{m/2}.
```

With $\kappa=O(\log m)$ and $l=m\kappa$, this is OLE over $`\mathbb{F}_{2^l}`$ in $O(l\log l)$ bits at distance $2^{-\Omega(l)}$.

*Proof.* Let $\mathrm{sec}$ be reduction modulo $Z$, and $`\mathrm{ev}_j`$ evaluation at $x_j$. Products have degree at most $(m+t-1)+(m+s-1)=N-1$, and each space contains all polynomials of degree below $m$, which gives (S1). Interpolation gives (S2). The kernel in $`L_{\Gamma}`$ is $`\{ZW:\deg W<t\}`$, which takes all values on any $t$ of the points since $Z(x_j)\ne 0$. The same holds for $s$, which gives (S3).

For the instance, there are enough points because $N=4m-1\le q-1$ and an irreducible $Z$ has at most one zero in $F$. Also $M=\binom{2\kappa}{\kappa}\ge q$, so $\chi^2\le(q-1)^{-m}2^{4m}$. The binomial term is at most $\binom{N}{m}\pi(D,q)^m\le(16\cdot 2\kappa^2/q)^m$. Finally, $32\kappa^2/q\le q^{-3/16}$ for $\kappa\ge 16$. ∎

For OLE over a given field, this size needs a subfield $F$ with polynomially many elements, yet enough to supply the $N$ points. So it does not cover prime fields, or $`\mathbb{F}_{2^l}`$ with $l$ prime.

The binomial term reflects a real leak. In the three-block case with $q=5$ and $a=b=1$, an [exact computation](../../code/zero-knowledge/additive-randomized-encodings/packed_ole.py) finds two inputs with the same output and the same $\beta$, but different $\Gamma$, whose views are at distance 13/125. That is exactly the binomial term.

### Constant rate

Polynomials need a field with at least as many elements as there are blocks. So the field grows with $m$, and that costs the factor $\log l$. Algebraic-geometry codes remove it, by offering as many evaluation points as we like over one fixed field. This is how Bitansky et al. reach constant rate, for batches of transfers and then for general functions. Corollary 9 follows them, and has no decoding error.

These codes come from function fields, whose *rational places* serve as the points. The space $\mathcal{L}(uO)$ holds the functions with a pole of order at most $u$ at one place $O$ and no other poles, and it stands in for the polynomials of degree at most $u$. It can have up to $g$ fewer dimensions than they do, where $g$ is the *genus*, so we want many places and a small genus. Asking also for zeros at $r$ other rational places gives a subspace $\mathcal{L}(E)$, where the *divisor* $E$ records the allowed pole and the required zeros, and has degree $u-r$. We use two known facts.

- The Riemann–Roch theorem gives $\dim\mathcal{L}(E)=\deg E+1-g$ for a divisor $E$ of degree at least $2g-1$, and $\mathcal{L}(E)=0$ for negative degree.
- Level $i\ge 1$ of the second Garcia–Stichtenoth tower over $`\mathbb{F}_{256^2}`$ is a function field of genus $`g<\theta=256^i`$, with a rational place $O$ and at least $255\theta$ others. [Kirshanova and Malygina](https://eprint.iacr.org/2023/1730) collect these counts in their Lemma 3, and level 1 is the rational function field. [Shum et al.](https://doi.org/10.1109/18.945244) (IEEE Transactions on Information Theory, 2001) compute bases of $\mathcal{L}(uO)$, with their values, in time polynomial in $\theta$.

**Corollary 9 (constant rate).** For every $m$, a batch of $m$ OLEs over $`\mathbb{F}_{2^{16}}`$, with every $(X,\Gamma)$ at party 1 and every $\beta$ at party 2, has an efficient perfectly correct ARE of $O(m)$ bits and distance at most $2^{1-2m}$. Hence so do $m$ bit transfers, or one $m$-bit string transfer.

So a function as in Theorem 6 has a perfectly correct ARE of size $O(cnk)$ and distance $\varepsilon+k2^{1-2cn}$. This size also holds if we add up, party by party, the lengths of the blocks that each writes in.

*Proof.* First let $m$ be even, with $4\theta\le m\le 51\theta$ at some level. Put $N=4m$, and take $5m\le 255\theta$ rational places $P_1,\ldots,P_N,Q_1,\ldots,Q_m$ other than $O$. Let $\mathcal{A}$ be the ring of functions with poles only at $O$. Let $\mathrm{sec}$ give the values at the $Q_i$, in $R=F^m$, and $`\mathrm{ev}_j`$ the value at $P_j$. Put

```math
u=2\theta-1+3m/2,\qquad L_{\Gamma}=L_{\beta}=\mathcal{L}(uO),\qquad L_X=\mathcal{L}(2uO),\qquad s=t=m/2.
```

Evaluate $\mathcal{L}(uO)$ at any $r\le 3m/2$ of these places. The kernel is the space of a divisor of degree $u-r\ge 2g-1$, so the dimensions differ by $r$ and evaluation is onto $F^r$. Applied to the $Q_i$ together with at most $m/2$ of the $P_j$, this gives (S3) and the surjectivity in (S1), also for $L_X\supseteq\mathcal{L}(uO)$. Pole orders add, which gives the product condition. And (S2) holds because $`2u=4\theta-2+3m<N`$.

Take $a=b=10$, so that $M=184{,}756$ and $\pi(D,q)\le 190/q$. Then $`\chi^2\le(q-1)^{-N/8}(1+(q-1)/M)^N\le 2^{-1.56N}<2^{-6m}`$. The binomial term is at most $`\binom{N}{N/8}(190/q)^{N/8}\le 2^{(0.544-1.053)N}<2^{-2m}`$. So $`\delta<2^{-2m}+2^{-3m-1}`$, and the size is $4m\cdot 41\cdot 16=2{,}624m$ bits. Any other $m$ is padded with zero inputs to the next admissible value, which is at most $\max(1024,21m)$.

For the last claim, run the proof of Theorem 6 with one batch of $cn$ bit transfers for each of the parties $2,\ldots,k$. Only party 1 and the owner write in a batch, so the count by party takes each batch twice. ∎

The constants make this a result for the asymptotics only: the smallest instance, $m=1024$, takes 336 kB. The packed sizes in Section G all use polynomials.

## F. A robust encoding and a balance test

In Section D, party 1 and the evaluator together learn every input, because party 1 is one of only two writers in each block. To resist a coalition we let all $k$ parties write in one block. When the corrupt parties subtract their uploads, the honest parties' roots still hide among one another.

The basic encoding used the coefficient of $P_C$ that holds the sum of the roots. Here we use the constant coefficient, which up to sign is their product. Each party $i>1$ hides a nonzero $x_i$ as the product of its roots. Party 1 divides $x_1$ by the product of its own roots, and puts the result at coordinate 0, where the decoder will multiply it by the product of everyone's. That leaves $x_1x_2\cdots x_k$. And since $P_C$ is monic, whatever the parties add at coordinate $D$ comes out unchanged. So for $k\ge 2$ we can encode

```math
f=\sum_{i=1}^kz_i+\prod_{i=1}^kx_i.
```

Party $i$ holds $`(x_i,z_i)\in\mathcal{X}_i\times\mathcal{Z}_i`$, where $`\mathcal{Z}_i\subseteq F`$ is nonempty, $`\mathcal{X}_1\subseteq F`$, $`\mathcal{X}_i\subseteq F^{*}`$ for $i>1$, and every $`|\mathcal{X}_i|\ge 2`$. Each party draws $n\ge 1$ roots, so $D=kn$, and we take $V_0=F$ and $G=S_D\times F^{D+1}$.

- Party $i>1$ draws $A_i$ uniformly in $`(F^{*})^n`$, given that its product is $x_i$. It uploads $`g_{A_i}`$, and $z_i\epsilon_D$ plus noise on $A_i$.
- Party 1 draws $A_1$ uniformly in $`(F^{*})^n`$, and calls its product $\rho$. It uploads $`g_{A_1}`$, and $z_1\epsilon_D+(-1)^D(x_1/\rho)\epsilon_0$ plus noise on $A_1$.
- Given the sum $(g_C,U)$, the decoder outputs $\langle P_C,U\rangle$.

Up to a small distance, a coalition sees only the product of the honest $x_i$ and the sum of the honest $z_i$, which the residual function would have told it anyway.

**Theorem 10 (a robust sum plus product).** This encoding is perfectly correct and has size $(2kn+1)\log_2 q$. Put $\tau_j=\frac{1}{2}\sqrt{(q-2)/\binom{jn}{n}}$, and for a nonempty set $H$ of $h$ parties put $`\Pi_H=\prod_{i\in H}x_i`$ and $`\Sigma_H=\sum_{i\in H}z_i`$. The partial sum $y_H$ can be simulated

1. from $(\Pi_H,\Sigma_H)$ within $\sqrt{2}\tau_2+\tau_3+\ldots+\tau_h$, if $1\notin H$;
2. from $(\Pi_H,\Sigma_H)$ within $\tau_2+\ldots+\tau_h$, if $1\in H$;
3. from $f(x)$ within $\tau_2+\ldots+\tau_k+\pi(kn,q-1)$, if $H$ is everyone.

The distance is zero for $h=1$. If $H$ is not everyone, two calls to the residual function give $(\Pi_H,\Sigma_H)$. So the encoding is $\delta$-robust, where $\delta$ is the larger of bound 1 at $h=k-1$ and bound 3. More simply,

```math
\delta\le(k-1)\tau_2+\binom{kn}{2}\Big/(q-1).
```

*Proof.* Let $C_H$ be the union of the $A_i$ for $i\in H$, and $\prod C_H$ the product of its elements. We merge the honest parties' roots one party at a time, using Lemma 2 in the group $`\mathcal{G}=F^{*}`$ of order $q-1$.

(1) The partial sum is $`g_{C_H}`$, with $\Sigma_H\epsilon_D$ plus noise on $C_H$. This is a randomized map applied to $C_H$, and the map depends only on $\Sigma_H$. List $H$ in any order. In hybrid $j$, the first $j$ multisets are replaced by $jn$ elements of $`F^{*}`$, uniform given that their product is that of the first $j$ values $x_i$. The other multisets are unchanged and independent. Hybrid 1 is real, and hybrid $h$ depends only on $\Pi_H$. Hybrids $j-1$ and $j$ differ as in Lemma 2(2), with sizes $(j-1)n$ and $n$. That costs at most $\sqrt{2}\tau_2$ for $j=2$, where the sizes are equal, and $\tau_j$ for $j\ge 3$.

(2) Here $`\prod C_H=\rho\prod_{i\in H,i>1}x_i`$, so $x_1/\rho=\Pi_H/\prod C_H$. Let $K'$ be the randomized map that sends a multiset $C'$ in $`F^{*}`$ to $`g_{C'}`$, with $\Sigma_H\epsilon_D+(-1)^D(\Pi_H/\prod C')\epsilon_0$ plus noise on $C'$. The partial sum is then $K'(C_H)$. List party 1 first, and in hybrid $j$ replace the first $j$ multisets by $jn$ uniform elements of $`F^{*}`$. Hybrid 1 is real, and Lemma 2(1) bounds step $j$ by $\tau_j$. The simulator applies $K'$ to $hn$ uniform elements.

(3) For every $C'$ of $D$ nonzero elements, $`P_{C'}`$ is monic with constant term $(-1)^D\prod C'$. By Lemma 3, the output of $K'$ pairs with $`P_{C'}`$ to give $\Sigma_H+\Pi_H=f(x)$. For the real $C$, this is perfect correctness. For the uniform $C'$ of (2), a collision has probability $\pi(kn,q-1)$, and without one $U$ is uniform given this pairing.

If $H$ is not everyone, pick a party $i$ outside it, taking party 1 if $1\notin H$. Fix all the other outside inputs. Their $x$-values have a product $\omega\ne 0$, and all the outside $z$-values can be fixed to a known sum $\zeta$. At two values $x\ne x'$ of $x_i$, the residual function returns $\Sigma_H+\zeta+\Pi_H\omega x$ and $\Sigma_H+\zeta+\Pi_H\omega x'$, which determine $\Pi_H$ and $\Sigma_H$. The simpler bound follows from $\tau_j\le\tau_2$. ∎

To hold the function fixed while $\delta$ tends to zero, keep the inputs in one subfield of at least three elements, and let the extension and $n$ grow.

[Halevi et al.](https://eprint.iacr.org/2023/870) give a robust encoding of the product alone, modulo a prime, in their Theorem 4.5. It has a decoding error, but it is perfectly secure, takes two integers per party and allows zeros anywhere. Ours allows a zero only at party 1, so it does not cover AND or OR for $k\ge 3$.

### Packing for many parties

The packed encoding also extends to $k$ parties, if all but the first act as party 2. Take a sharing system as in Section E. Party 1 holds $X,\Gamma\in R^d$, party $i>1$ holds $\beta_i\in R$, and

```math
f=X+\Gamma\sum_{i=2}^k\beta_i.
```

Each party draws $n\ge 1$ roots in each block, so $D=kn$. Party 1 encodes as in Section E. Each party $i>1$ draws a sharing $`\hat{\beta}_i`$ of its own, and encodes as party 2 does there. The decoder is unchanged.

**Theorem (packing for many parties).** This encoding is perfectly correct and has size $N(D+d(D+1))\log_2q$. Let $\tau(M)$ be $\frac{1}{2}\sqrt{\chi^2}$, for the $\chi^2$ of Theorem 7 at a real $M>0$, and put $M_j=\binom{jn}{n}$. For a nonempty set $H$ of $h$ parties put $`\beta_H=\sum_{i\in H,\,i>1}\beta_i`$. Even if all the multisets are revealed, the partial sum $y_H$ can be simulated

1. from $\beta_H$ within $\tau(M_2/2)+\tau(M_3)+\ldots+\tau(M_h)$, if $1\notin H$;
2. from $(X+\Gamma\beta_H,\Gamma)$ within $\tau(M_2)+\ldots+\tau(M_h)$, if $1\in H$;
3. from $f$ within $\tau(M_2)+\ldots+\tau(M_k)+\Pr[\mathrm{Bin}(N,\pi(kn,q))>t]$, if $H$ is everyone.

The distance is zero for $h=1$. The encoding is $\delta$-robust, where $\delta$ is the larger of bound 1 at $h=k-1$ and bound 3.

*Proof.* Let $C_j$ be the union of the multisets that the parties in $H$ draw in block $j$.

(2) Put $`\hat{z}=\hat{X}+\hat{\Gamma}\sum_{i\in H,\,i>1}\hat{\beta}_i`$, which lies in $L_X^d$ by (S1). The roots of party $i>1$ in block $j$ sum to $`-\mathrm{ev}_j\hat{\beta}_i`$. So block $j$ of $y_H$ is $`g_{C_j}`$, with the vector $`\gamma\epsilon_{D-1}+(\mathrm{ev}_j\hat{z}+e_1(C_j)\gamma)\epsilon_D`$ plus noise on $C_j$, where $`\gamma=\mathrm{ev}_j\hat{\Gamma}`$. As in Theorem 7, $\hat{z}$ is uniform among the sharings of $X+\Gamma\beta_H$, and $\hat{z}$, $\hat{\Gamma}$ and $`(C_j)_j`$ are independent. List party 1 first, and in hybrid $i$ replace the first $i$ multisets of every block by $in$ uniform elements. Hybrid 1 is real. The step to hybrid $i$ is Step 1 in the proof of Theorem 7, with $a=(i-1)n$ and $b=n$, and costs $\tau(M_i)$. The simulator draws $\hat{z}$, $\hat{\Gamma}$ and $hn$ uniform elements for each block.

(3) If $H$ is everyone, block $j$ is the output of $`K(C_j;\mathrm{ev}_j\hat{z},\mathrm{ev}_j\hat{\Gamma})`$, and $\hat{z}$ is a sharing of $f$. This gives correctness as in Theorem 7. After the hybrids of (2), Step 2 of that proof removes $\hat{\Gamma}$.

(1) The partial sum is a fixed randomized map of $`(C_j)_j`$. List $H$ in any order, and let $`\hat{w}_i`$ be the sum of the first $i$ sharings, which is uniform among the sharings of the sum of the first $i$ inputs. In hybrid $i$, the first $i$ multisets of block $j$ are replaced by $in$ elements, uniform given that their sum is $`-\mathrm{ev}_j\hat{w}_i`$. Hybrid 1 is real, and hybrid $h$ depends only on $\beta_H$.

For the step to hybrid $i$, condition on $`\hat{w}_i`$. The $i$-th sharing is still uniform among the sharings of its input, since $`\hat{w}_{i-1}`$ is uniform on its own coset and independent of it. Order the $in$ elements of each block at random, and let $\nu$ be their distribution in hybrid $i$. As in Step 1, the density in hybrid $i-1$ relative to $\nu$ is $`\sum_{y\in\Lambda^{\perp}}\psi(y\cdot\beta^0)\prod_jf_{y_j}(c_j)`$, now with $a=(i-1)n$, $b=n$ and $M=M_i$. Under $\nu$ the blocks are independent, and $f_y$ has mean zero for $y\ne 0$. The proof of Lemma 2(2) shows that for $y,y'\ne 0$ the mean of $`f_y\overline{f_{y'}}`$ is $[y'=y]/M$, plus a term of modulus $[y'=-y]/M$ if $a=b$. For $i\ge 3$ this is the $\chi^2$ of Theorem 7. For $i=2$, fix a nonzero dual word $y$. The terms that pair it with all other words add up to at most $(2/M)^{\mathrm{wt}(y)}$ in modulus, which gives $\tau(M_2/2)$.

For robustness, let $H$ not be everyone. If $1\notin H$, the residual function returns $\beta_H$ at $X=0$, $\Gamma=(1,\ldots,1)$ and other outside inputs 0. If $1\in H$, it returns $X+\Gamma\beta_H$ at outside inputs 0, and $\Gamma$ more when one of them is 1. Bound 2 is at most bound 3. ∎

### Do the values balance?

Suppose that each party holds a signed amount $v_i$, and we want to know whether the amounts sum to a public $V$. Party 1 scales the difference $\sum v_i-V$ by a random nonzero $\Gamma$, so that the output shows only whether it is zero. In a prime field large enough to hold the sum, this is the function that we have just encoded. Two parties need only test whether $v_2=V-v_1$, which one packed OLE over a small field can do. Theorem 10 gives a third test, with the amounts in an exponent. The exponent is there for the algebra alone, and nothing rests on logarithms being hard.

**Corollary (balance test).** Let $k\le 2^{12}$ parties hold integers $v_i$ with $`|v_i|<2^{51}`$, and let $V$ be public with $`|V|<k\,2^{51}`$, since no other $V$ can be their sum. In each of the following tests, the evaluator accepts if the output is 0.

1. *The sum test, for any $k$.* Let $`F=\mathbb{F}_p`$ for a prime $`p>k\,2^{52}`$. Pack for $k$ parties with the polynomials of Corollary 8, $Z=x$ and $d=1$. Party 1 draws $\Gamma$ uniformly in $`F^{*}`$ and uses $X=\Gamma(v_1-V)$. Party $i>1$ uses $\beta_i=v_i$.
2. *The two-party test.* Let $R$ be a field as in Corollary 8 with $|R|\ge 2^{52}$. Let $\iota$ map the $2^{52}-1$ admissible integers injectively into $R$, and all other integers to one further element. Party 1 draws $\Gamma$ uniformly in $`R^{*}`$ and uses $X=-\Gamma\iota(V-v_1)$. Party 2 uses $\beta=\iota(v_2)$.
3. *The product test, for any $k$.* Let $`\mathsf{g}\in F^{*}`$ have order at least $2^{64}$. In the encoding of Theorem 10, party 1 draws $\Gamma$ uniformly in $`F^{*}`$ and uses $x_1=\Gamma\mathsf{g}^{v_1}$ and $z_1=-\Gamma\mathsf{g}^V$. Party $i>1$ uses $x_i=\mathsf{g}^{v_i}$ and $z_i=0$.

With honest parties, and for every choice of randomness, each test accepts exactly when $\sum v_i=V$. The full sum can be simulated from this one bit, and the partial sum over a proper subset $H$ from $`\sum_{i\in H}v_i`$. The distance is at most the $\delta$ of the theorem that the test uses: packing for many parties, Theorem 7 or Theorem 10.

*Proof.* For a partial sum, put $`\sigma=\sum_{i\in H}v_i`$. The bounds of the theorems hold for each $\Gamma$, and hence on average.

(1) The output is $\Gamma(\sum v_i-V)$. As $`|\sum v_i-V|<k\,2^{52}<p`$, it is 0 if the values balance and uniform in $`F^{*}`$ otherwise, so it can be sampled from the bit. A partial sum is simulated from $\sigma$ if $1\notin H$, and otherwise from $(\Gamma(\sigma-V),\Gamma)$, where the simulator draws $\Gamma$ itself.

(2) The output is $\Gamma(\iota(v_2)-\iota(V-v_1))$, which is 0 exactly when $v_2=V-v_1$ and uniform in $`R^{*}`$ otherwise. A proper subset $H$ is one party, whose encoder is the simulator.

(3) The output is $\Gamma(\mathsf{g}^{\sum v_i}-\mathsf{g}^V)$. As $`|\sum v_i-V|<2^{64}`$, it is again 0 or uniform in $`F^{*}`$. The pair $(\Pi_H,\Sigma_H)$ is $(\mathsf{g}^{\sigma},0)$ if $1\notin H$, and otherwise $(\Gamma\mathsf{g}^{\sigma},-\Gamma\mathsf{g}^V)$. ∎

In the sum and product tests, a coalition learns the honest parties' total even when no corrupt values in range could balance it and the answer would always be no. So in general they are not robust encodings of the yes-or-no question on bounded values.

A coalition learns the same total from the *plain sum*, in which each party simply uploads $v_i$ in $\mathbb{Z}/2^{64}$. That takes 8 bytes, against kilobytes for the test. All that the test adds is to hide the imbalance of a failed session from an outside evaluator.

Parties who share a secret can have even that in 9 bytes. Let $\Gamma$ be known to all of them, fresh for each session and uniform in $`\mathbb{F}_p^{*}`$ for a prime $p$ just above $2^{64}$. The uploads $\Gamma(v_1-V),\Gamma v_2,\ldots,\Gamma v_k$ sum to $\Gamma(\sum v_i-V)$, which shows what our test shows, at distance zero. Two parties who realize the sum by a shared mask already hold such a secret. So the test matters only where no key is shared.

### What the test does not give

The encoders take a claimed value and know nothing about a note. Corrupt parties may encode any values that sum to $V$, so the test gives no supply integrity. Party 1 need not even find such values. The privacy, for its part, depends on the rules of the ideal sum: each upload is used once, and only a complete sum is released.

**Proposition 11 (what the test does not give).**

1. *No binding.* If party 1 uses $\Gamma=0$, each test accepts for all values, and the full sum is within $2\delta$ of the sum in any honest balanced session. This hides the cheat from an outside evaluator only.
2. *Replay.* In the product test with $n\ge 2$, let the upload of a party $i>1$ enter two full sums, whose other uploads are honest and use independent randomness. The evaluator can compute $\mathsf{g}^{v_i}$, and hence $v_i$, except with probability at most $(k-1)^2n^2/(q-1)$. In the two-party test, the same reuse of party 2's upload gives $v_2$, except with probability at most $\binom{N}{m+t}(a^2/q)^{m+t}$. This is below $2^{-183}$ for both packed two-party tests of Section G. In the sum test with $n\ge 2$, the bound is $\binom{N}{t+1}((k-1)^2n^2/q)^{t+1}$, which is below $2^{-71}$ for all those of Section G.
3. *Early release.* In the sum and product tests, a sum of honest uploads over any nonempty set $H$ that is not everyone determines $`\sum_{i\in H}v_i`$. In the two-party test, party 2's upload determines $v_2$, and party 1's determines $\iota(V-v_1)$.

*Proof.* (1) The inputs $x_1=z_1=0$ are admissible in Theorem 10, as are $X=\Gamma=0$ in the packed encodings, and they give the output 0. Both sums are within $\delta$ of the simulation from 0.

(2) The reused roots appear in both sums, and a gcd finds them. The two multisets are $A_i\cup E$ and $A_i\cup E'$, so the gcd of their polynomials is $`P_{A_i}\gcd(P_E,P_{E'})`$. For $n\ge 2$, each element of $E'$ is uniform in $`F^{*}`$ and independent of $E$, so a union bound over pairs bounds the probability that $E$ and $E'$ meet. The constant term of $`P_{A_i}`$ is $(-1)^n\mathsf{g}^{v_i}$. The amount has fewer than $2^{52}$ possible values, so a baby-step giant-step search finds it in about $2^{26}$ steps.

In the two-party test, call a block good if party 1's two multisets share no element. The blocks are independent, and each is bad with probability at most $a^2/q$. The evaluator can recognize a good block, since exactly then the gcd has degree $b$, and this gcd gives $`\mathrm{ev}_j\hat{\beta}`$. Any $m+s=N-(m+t-1)$ good blocks determine $\hat{\beta}$, so the evaluator fails only if at least $m+t$ blocks are bad. The sum test is the same with $m=1$. Given all the sharings, its blocks are independent, and for $n\ge 2$ each of the other parties' $(k-1)n$ roots in a block is uniform.

(3) Put $h=|H|$ and $`\sigma=\sum_{i\in H}v_i`$. If $1\notin H$, the coefficient of $T^{hn}$ in $`g_{C_H}`$ is $(-1)^{hn}\mathsf{g}^{\sigma}$ in the product test, and $`|\sigma|<2^{63}`$. In the sum test, the coefficients of $T$ in the blocks are the shares of $\sigma$ modulo $p$, and in the two-party test those of $\iota(v_2)$. If $1\in H$, the evaluator completes the sum twice with uploads of its own, as in Section A, changing one outside input. The two outputs give $(\Gamma(\sigma-V),\Gamma)$ in the sum test, $(-\Gamma\iota(V-v_1),\Gamma)$ in the two-party test and $(\Gamma\mathsf{g}^{\sigma},-\Gamma\mathsf{g}^V)$ in the product test. Since $\Gamma\ne 0$, the ratio gives the claim. ∎

Reusing party 1's upload leaks too. The same gcd finds its roots, and the roots that remain give the other parties' total in each session. That gives $v_1$ if either session balances. If the two totals differ, the two outputs give what clause 3 gives for party 1 alone. The failure bounds of clause 2 carry over, given $2\le b\le a$ in the two-party test.

Replay can happen in practice, since a summing server that is rolled back or cloned can use an upload twice. We leave open how to realize the sum without keeping state.

### The sum from a shuffle

One way to get a sum is from an ideal shuffle, by the method of [Ishai, Kushilevitz, Ostrovsky and Sahai](https://eprint.iacr.org/2006/084). Each party splits its value into many random additive shares. Once they are mixed with another party's, the shares show almost nothing but the total. Our roots need no splitting, because the evaluator may see the whole multiset.

**Proposition 12 (the sum from a shuffle).** Take a two-party packed encoding in characteristic 2, with the $\delta$ of Theorem 7. Each party sends its roots through an ideal shuffle, tagged with the index of their block. It cuts the vector part of its upload into $W$ words of $w$ bits, and sends each word as $n'$ shares, tagged with the word's index and uniform given that their exclusive or is the word. Decoding is perfectly correct, and the evaluator's view can be simulated from the output within

```math
\delta+\frac{W}{2}\sqrt{2^{w+1}\Big/\binom{2n'}{n'}}.
```

*Proof.* The view is the multisets $C_j$ and, for each word, a multiset of $2n'$ shares whose exclusive or is that word of the summed vector. Fix both uploads. By Lemma 2(2) in $`\mathbb{F}_2^w`$, each multiset of shares is within $\frac{1}{2}\sqrt{2^{w+1}/\binom{2n'}{n'}}$ of a distribution that depends only on the summed word, and the words use independent randomness. What remains is a randomized map applied to the multisets $C_j$ and the summed vectors, which Theorem 7 simulates. ∎

## G. Sizes, timings and Lean

### Two parties

We found the parameters below by a [bounded search](../../code/zero-knowledge/additive-randomized-encodings/search.py), so smaller ones may exist. Every row has $q=2^{\kappa}$ and $b=\lfloor D/2\rfloor$, and the packed encodings have $d=1$ and an irreducible $Z$. Each distance is an upper bound, [checked](../../code/zero-knowledge/additive-randomized-encodings/bounds.py) in exact rational arithmetic from Theorem 4, or from Theorem 7 with its middle bound on $\chi^2$. Sizes are bytes per party, rounded up. The two-party test can use either encoding, since the basic one is Corollary 8 with $m=1$ and $s=t=0$.

| Task | Distance | Basic | $(\kappa,D,d)$ | Packed | $(\kappa,m,D,N,t,s)$ |
| --- | --- | ---: | --- | ---: | --- |
| Bit transfer | $2^{-64}$ | 4,217 | (79, 213, 1) | 1,242 | (11, 1, 10, 43, 18, 24) |
| Bit transfer | $2^{-128}$ | 14,772 | (145, 407, 1) | 2,513 | (11, 1, 10, 87, 37, 49) |
| Two-party balance test | $2^{-128}$ | 14,772 | (145, 407, 1) | 2,917 | (11, 5, 10, 101, 39, 53) |
| Two-party balance test | $2^{-256}$ | 54,554 | (275, 793, 1) | 5,429 | (11, 5, 10, 188, 78, 101) |
| 128-bit transfer | $2^{-64}$ | 6,330 | (79, 213, 2) | 2,317 | (10, 13, 8, 109, 28, 56) |
| 128-bit transfer | $2^{-128}$ | 14,772 | (145, 407, 1) | 3,592 | (10, 13, 8, 169, 51, 93) |
| 256-bit transfer | $2^{-128}$ | 22,167 | (145, 407, 2) | 4,718 | (10, 26, 8, 222, 57, 114) |
| 256-bit transfer | $2^{-256}$ | 54,554 | (275, 793, 1) | 7,310 | (10, 26, 8, 344, 105, 188) |
| OLE over $`\mathbb{F}_{2^{128}}`$ | $2^{-64}$ | 8,304 | (128, 259, 1) | 2,353 | (8, 16, 6, 181, 48, 102) |
| OLE over $`\mathbb{F}_{2^{128}}`$ | $2^{-128}$ | 32,992 | (256, 515, 1) | 3,840 | (8, 16, 7, 256, 95, 130) |
| OLE over $`\mathbb{F}_{2^{256}}`$ | $2^{-128}$ | 32,992 | (256, 515, 1) | 5,332 | (16, 16, 15, 86, 20, 35) |
| OLE over $`\mathbb{F}_{2^{256}}`$ | $2^{-256}$ | 131,648 | (512, 1028, 1) | 8,118 | (16, 16, 16, 123, 40, 52) |

The two rows of the balance test show what packing changes. Going from $2^{-128}$ to $2^{-256}$ nearly quadruples the basic encoding, and less than doubles the packed one.

How does this compare with allowing a decoding error? The elementary construction of [Bitansky et al.](https://eprint.iacr.org/2025/1442) (their Theorem 3.3 and Lemma 4.2, with the choice bit at the first party) transfers a bit in $4\tau$ words of $w$ bits, at distance $2^{1-\tau}$ and with decoding error at most $4\tau/2^w$. With both at $2^{-128}$, [we compute](../../code/zero-knowledge/additive-randomized-encodings/bounds.py) 8,901 bytes. That is smaller than our basic encoding's 14,772, and larger than the packed 2,513. Repeated bit by bit, it takes 1.26 MB for a 128-bit string, and 9.3 MB for a 256-bit string at $2^{-256}$. For strings, though, the counterpart of packing is their constant-rate construction, so those two figures show only the price of repetition.

### More parties

The sum test takes $(t+s+1)(2kn+1)\kappa/8$ bytes per party, and the product test $(2kn+1)\kappa/8$. The tables give bytes and parameters. They use each theorem's $\delta$, with the middle bound on $\chi^2$ for the sum test, [evaluated exactly](../../code/zero-knowledge/additive-randomized-encodings/bounds.out) in a form that holds for every $q$ with $`2^{\kappa}(1-2^{-40})<q-1<2^{\kappa}`$.

| Sum test, $(\kappa,t,s,n)$ | Distance $2^{-64}$ | Distance $2^{-128}$ | Distance $2^{-256}$ |
| --- | --- | --- | --- |
| 3 parties | 5,299 (54, 1, 3, 26) | 9,975 (57, 2, 5, 29) | 19,805 (54, 6, 11, 27) |
| 5 | 8,972 (55, 1, 3, 26) | 16,878 (58, 2, 5, 29) | 33,537 (55, 6, 11, 27) |
| 8 | 14,595 (56, 1, 3, 26) | 28,409 (59, 2, 9, 20) | 55,335 (56, 6, 10, 29) |
| 64 | 127,477 (59, 1, 3, 27) | 254,947 (59, 3, 5, 30) | 483,975 (60, 6, 11, 28) |

| Product test, $(\kappa,n)$ | Distance $2^{-64}$ | Distance $2^{-128}$ | Distance $2^{-256}$ |
| --- | --- | --- | --- |
| 3 parties | 6,490 (80, 108) | 22,466 (146, 205) | 82,421 (276, 398) |
| 5 | 11,081 (82, 108) | 37,944 (148, 205) | 138,340 (278, 398) |
| 8 | 18,105 (83, 109) | 61,407 (149, 206) | 222,677 (279, 399) |
| 64 | 159,500 (89, 112) | 518,340 (155, 209) | 1,833,156 (285, 402) |

The second table prices the encoding of Theorem 10 for any inputs. As a balance test it is about twice as large as the sum test at $2^{-128}$, and four times at $2^{-256}$.

### Through a shuffle

The shuffle of Proposition 12 is expensive. It takes the packed two-party test from 2.9 kB to 0.29 MB, or from 5.4 kB to about 1 MB. [The choices below](../../code/zero-knowledge/additive-randomized-encodings/bounds.out), with 8-bit tags, make its added term at most $2^{-128}$ and $2^{-256}$, so the total distances are below $2^{-127}$ and $2^{-255}$.

| Per party | Test at $2^{-128}$ | Test at $2^{-256}$ |
| --- | ---: | ---: |
| Bits in the vector part | 12,221 | 22,748 |
| $(w,W,n')$ | (48, 255, 162) | (90, 253, 311) |
| Shares | 41,310 | 78,683 |
| Bytes of shares | 289,170 | 963,867 |
| The plain sum through the same shuffle | 162 shares, 1.3 kB | 290 shares, 2.3 kB |

The roots add 505 and 940 short messages, under 4 kB. At $2^{-256}$, the shares take 1.02 MB if each 98-bit message is rounded up to 13 bytes.

### Timings

With schoolbook arithmetic, a basic encoder makes about $D^2(d/2+1/8)$ field multiplications, the sum at most $D^2/2$ per upload, and the decoder $d(D+1)$. These counts, and the times below, are for a sum formed by multiplying in $S_D$. A mechanism that only adds integers needs one of the other forms in Lemma 1. Over $`\mathbb{F}_{2^{\kappa}}`$, part 3 costs each encoder and the decoder up to $\kappa D^2/4$ more multiplications per block. That is 275 in the packed two-party test, against about 63 for a block's basic encoder. For $p>D$, the power sums of part 2 cost an encoder $D$ for each root, and the decoder about $D^2/2$.

In Python, on one core of a Xeon Platinum 8375C, our [packed two-party test](../../code/zero-knowledge/additive-randomized-encodings/balance_two.py) and [sum test](../../code/zero-knowledge/additive-randomized-encodings/balance_sum.py) take [the following times](../../code/zero-knowledge/additive-randomized-encodings/times.out). For two parties we give the slower encoder, party 1's, and the interpolation weights are precomputed. For more parties we give the mean.

| Parties | Encode, $2^{-128}$ | Sum and decode, $2^{-128}$ | Encode, $2^{-256}$ | Sum and decode, $2^{-256}$ |
| --- | ---: | ---: | ---: | ---: |
| 2 | 5 ms | 1 ms | 10 ms | 2 ms |
| 3 | 5 ms | 4 ms | 9 ms | 8 ms |
| 8 | 8 ms | 28 ms | 22 ms | 82 ms |

[The code](../../code/zero-knowledge/additive-randomized-encodings) also decodes packed OLE with a collision forced in every block. At full size it runs the three attacks of Proposition 11 on our sum test, and the first two on [our product test](../../code/zero-knowledge/additive-randomized-encodings/balance_many.py).

### What Lean checks

[The Lean proofs](../../lean/zero-knowledge/additive-randomized-encodings) cover the correctness and security of the basic encoding, for an evaluator who is given the multiset $C$ and the vector $U$ (`correct`, `privacy`). The bound is that of Theorem 4, with $\binom{D}{2}/q$ in place of $\pi(D,q)$, and it is at most $2^{-128}$ at $(\kappa,D,b)=(145,407,203)$ (`privacy_128`). Two named tests show that a repeated root gives away $\Gamma$, and that a single root at party 2 does not hide $\beta$ (`collision_leak`, `single_root_leak`). On the way the proofs cover Lemma 3 for $Q=P_C$ and the distance bound of Lemma 2(1). They also show that power sums determine $P_C$ when $p>D$ (`newton`), and the count for other noise in Section C (`pair_values`).

For packing, Lean proves the security bound of Theorem 7 for $d=1$, with $q^{w-s}$ in place of $(q-1)^{w-s}$ in the middle bound on $\chi^2$ (`packed_privacy`). The polynomials of Corollary 8 meet the two conditions that this bound uses, (S3) and the rule for products in (S1), and they decode correctly (`rs_onto`, `rs_product`, `packed_correct`). The packed OLE of the 2,917-byte balance test has distance at most $2^{-128}$ (`packed_128`). For Section F, Lean checks the decoding identity of Theorem 10 (`robust_correct`), and Lemma 2(2) with the looser bound $\frac{1}{2}\sqrt{(h-1)/\binom{D-1}{b-1}}$ for a group of order $h$ (`robust_pair`). The rest is proved on paper, including the group of truncated products, Section D, Corollary 9 and the hybrids of Section F.
