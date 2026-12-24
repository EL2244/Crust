# Lower bounds for mergeable digests and addable commitments from a random oracle

Curves give [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, two very handy 32-byte objects. One is a [digest of a set](../../05-sets.md) that is *canonical*: it depends on the set alone, however the set was put together. The other is a [commitment that adds](../../02-commitments.md), so that a validator can check a payment's balance from the sum of its commitments. Could a hash function give us either, in a form that anyone can merge or add directly, outside any proof?

It cannot, if there are many elements or terms and only a modest number of hash queries for each. We prove lower bounds on the length of such objects. For example, take a canonical digest of 8,190 elements of 255 bits that needs no setup and makes one hash query for each element and each merge. For 128-bit security against an attacker with unlimited computation, it must be longer than 2.1 kB.

A hash function here is a random oracle and nothing more. All queries are classical, and the attacker pays only for its queries. So the bounds say what the oracle can provide by itself. They do not bear on schemes that rest on a computational assumption, such as Pedersen commitments or [our lattice commitment](../commitments/lattice-value-commitment.md).

## The idea

The obvious attempt is to hash each element and XOR the results. That digest is canonical and merges freely, but any 257 hashes of 256 bits are linearly dependent, which gives a collision. Against an attacker with unlimited computation, a cleverer operation than XOR does no better, as long as it makes no query. The hashes of 257 elements then determine the digests of all their subsets, and there are more subsets than digests.

So merging must itself query the oracle, to make the attacker pay for each digest that it tries. A Merkle tree does that, but its root depends on the order of the merges. A canonical digest has to reach the same value by every route, and we can turn that against it.

Fix a small pool of elements, say two candidates for each position in the set. Draw a set $G$ by choosing one candidate for each position, and split it at random into a small part and the rest. Compute the *state* $s$ of the small part, meaning whatever the scheme keeps in order to add more elements later. If $s$ is short, it has forgotten much about that part.

Now play an observer who sees $s$ and knows the pool and the split positions, but not our choices. The observer tries the scheme on many random sets from the pool, which teaches it the hash of every candidate and all the other common queries. It also asks every query that, given $s$, we are likely to have made. Then it imagines other choices for the small part that would have led to $s$, inventing answers to the queries that it has not asked. Let $G'$ be the imagined part together with the rest.

Under the real oracle, adding the rest to $s$ gives the digest of $G$. Under the imagined oracle, it gives the digest of $G'$. But the two oracles differ only on rare queries, such as a hash of many elements of a small part at once. Adding the rest is unlikely to repeat one of those. The same goes for computing the digest of $G'$ from scratch, since that algorithm does not know which elements we put in the small part. So both computations probably go the same way under either oracle, and then $G$ and $G'$ collide under the real one.

For commitments, a collision becomes a dilemma. Suppose that two lists of commitments have the same sum. If their values have different totals, an opening of one is a false opening of the other, and balance fails. If the totals are equal, we have an equation between hidden values, and hiding fails.

## The results

At Tachyon's scale, [our working values](../../conventions.md) allow a set of about 8,190 elements of 255 bits, and 4,095 actions in a bundle (the shielded part of a transaction). An action is one spend or one output, and has one commitment. An ordinary payment sums only 5 commitments: two inputs, two outputs, and a cap up to which [the fee can rise after signing](../../goals.md#r8).

A length is *ruled out* if an attacker with $T$ queries and unlimited computation has advantage above $T/2^{128}$. In this table the schemes are correct and need no setup, a commitment costs 256 queries and hardly ever repeats, and hiding is for one commitment. The opening of a sum can be tied to any message, as Zcash's binding signature can. Section F has the exact conditions, and [three scripts](../../code/sets/mergeable-digest-barriers/) compute the figures.

| Object | Queries that the scheme makes | Ruled out up to | Attack on 32 bytes | Argument |
| --- | --- | --- | --- | --- |
| Digest of 8,190 elements | one per element, none to merge | 198 kB | 257 queries | Theorem 1 |
| State for 8,190 elements | $N=2^{14}$ per digest, as with one per element and one per merge | 2,164 bytes | $2^{42.4}$ queries | Theorem 4 |
| Sum of 5 | none to add | 71 bytes | $2^{53.6}$ commitments | Theorem 1 |
| Sum of 5 | two to add each term | 21 bytes | open | Birthday search |
| Sum of 4,095 | two to add each term | 987 bytes | $2^{58}$ queries | Theorem 5 |

**Set digests.** The list of the elements can be written in 249 kB, and can itself serve as the state. So with one query per element, a merge that makes no query saves at most about a fifth of the list. When merging makes queries, the lengths between our bound and those 249 kB stay open. The bound weakens as the number $N$ of queries per digest grows, from 2,164 bytes at $N=2^{14}$ to 1,058 bytes at $2^{20}$ and 33 bytes at $2^{46}$.

Unless something checks that merged sets are disjoint, there is also a simpler attack (Theorem 2). For a correct scheme without setup, $70N^2$ queries find a merge whose digest is that of a set with an element that nobody inserted, with probability at least 0.2 for states of up to 1,022 bytes. So that length is ruled out at $N=2^{14}$, $2^{20}$ and $2^{46}$ alike.

There are also asymptotic bounds, for $\lambda$-bit security against unlimited computation, with $n$ elements from a large universe and no setup. A digest whose merge never fails needs $\Omega(n^{1/3}\lambda)$ bits if $N\le 2^{\lambda/4}$ (Theorem 3). If $4N\le 2^{\lambda/9}$, the state needs $\Omega(n\lambda/\log 4N)$ bits, even if adding the rest of a random set to a random eighth of it errs with probability $1/4$ (Corollary 4).

**Sums.** For the same 256-query commitments as in the table, and an attacker with unlimited computation, a 32-byte sum is ruled out from 48 terms on, if adding a term takes 2 queries. The threshold is 186 terms at 256 queries per term, and 639 at 65,536. Below these thresholds the question is open, but a scheme must be secure for the largest bundle that it allows. Near the limits the attacker's advantage is small. For 4,095 terms, our bound on its advantages against hiding and balance together is $2^{-16.3}$ at 987 bytes, against 0.2 at 32 bytes.

If hiding must hold for many commitments at once, the bounds rise (Sections E and F). With at most $2^{26}$ commitments, 987 bytes become 1,166 and 48 terms become 45. With $2^{51}$, the 21 bytes for a sum of 5 become 29.

**Reading every commitment.** Validators hold all the commitments, so nothing forces them to check only a sum. A different cost appears if the commitments come from parties who distrust each other, and who each contribute an additive share of the opening and then go offline. In a correct scheme with $\lambda$-bit security against unlimited computation, $n+1$ parties and fewer than $2^{\lambda/4}$ queries in all, some party must asymptotically make $\Omega(n\lambda/\log n)$ of them (Theorem 6). At 128 bits, if the verifier makes no more queries than all the parties together, the busiest party needs more than 104 when there are 2 parties, 254 when there are 16, and 23,020 when there are 4,095. That is no obstacle for a few parties, and one more message avoids it altogether. Proposition 7 gets by with 134 queries and 5.3 kB per party, apart from a proof that each commitment is well formed.

**Ways around.** The digest bounds are for a *blind* merge, which knows the earlier set only through its state. Tachyon's own merge takes a *hint*: a prover that holds both sets shows that the new digest is right. Such merges have [bounds of their own](canonical-set-digests.md). A design also leaves our model if it lets the digest depend on order or history, or computes the hash inside a circuit.

## Related work

Our observer is the learner with which [Barak and Mahmoody](https://eprint.iacr.org/2008/032), following [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012), bound key agreement from a random oracle. To control the rare queries that it misses we use hypercontractivity, as [Garg, Gunn and Wang](https://eprint.iacr.org/2025/1021) and [Döttling, Müller and Rajasree](https://eprint.iacr.org/2025/1020) do, over bits, in their barriers for pseudorandom codes.

Theorem 6 is a relative of the result of [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381), in which distributing a straight-line extractable proof makes the verifier's queries grow with the number of parties. [Kondi and Kumar](https://eprint.iacr.org/2026/2194) carry that result to hash-based signatures. For two parties with $q$ queries each and a verifier with $O(q)$, the attack of Theorem 6 costs $2^{(1+o(1))q}$ queries. [Barak and Mahmoody](https://eprint.iacr.org/2008/033) prove a bound of that form for one-time signatures from a random oracle. Proposition 7 is a standard watch-list argument, of the kind that [Cascudo et al.](https://eprint.iacr.org/2018/983) use to make commitments homomorphic.

Digests that merge without queries go back at least to [Nyberg](https://doi.org/10.1007/3-540-60865-6_45)'s hash-based accumulators ("Fast accumulated hashing", FSE 1996). Short ones rely on a computational assumption, as does Bellare and Micciancio's [LtHash](https://doi.org/10.1007/3-540-69053-0_13). [Lewi, Kim, Maykov and Weis](https://eprint.iacr.org/2019/227) instantiate it with a power-of-two modulus, and [Ding, Gong, Jiang and Tang](https://eprint.iacr.org/2026/2083) give faster collision attacks for such moduli. Lewi et al. trace incremental hashing to Bellare, Goldreich and Goldwasser (CRYPTO 1994), and its extension from indexed blocks to sets and multisets to Clarke et al. (ASIACRYPT 2003).

Among neighboring barriers, [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) treat incrementally verifiable computation from a random oracle, and [Christ and Bonneau](https://eprint.iacr.org/2022/1478) and [Bonneau, Chen, Christ and Karantaidou](https://eprint.iacr.org/2025/234) show that a short digest forces many updates of membership witnesses.

## A. Model and games

The oracle $H:\mathcal{X}\to\mathcal{Y}$ is a uniformly random function between finite sets. We call the elements of $\mathcal{X}$ *points*. A run of an algorithm *meets* a set of points if it asks one of them, and otherwise *avoids* it. A scheme has $\lambda$-bit security if every attacker with $T\ge 1$ queries has advantage at most $T/2^{\lambda}$. We write $`[m]=\{1,\ldots,m\}`$.

Theorem 1 holds for any oracle. Theorems 2 to 6 use only that the values at different points are independent, so each point may have a range of its own, as in Proposition 7. They do not cover a random permutation or an ideal cipher that the scheme calls directly.

### Blind set digests

We separate the state from the digest, because a short canonical digest alone is easy: hash the sorted list. The question is how much must be kept in order to extend it. Fix a universe $\mathcal{U}$ and a capacity $n$. A scheme has four algorithms.

- $\mathsf{Setup}^H(\rho)$ outputs public parameters $pp$ from secret randomness $\rho$, with at most $N_0$ queries.
- $\mathsf{St}^H(pp,S;\omega)$ outputs an $\ell$-bit state for a set $S$. It may use randomness $\omega$, so the state may depend on history.
- $\mathsf{D}^H(pp,S)$ outputs the digest, which may have any length. It is deterministic, and that makes the digest canonical.
- $\mathsf{Upd}^H(pp,s,S)$ adds a set $S$ to a state $s$, and outputs a digest. It is deterministic, and knows the earlier set only through $s$.

Each of the last three makes at most $N$ queries on sets of at most $n$ elements. We omit $pp$ where it is clear. Correctness means that $\mathsf{Upd}(\mathsf{St}(S_1),S_2)=\mathsf{D}(S_1\cup S_2)$. A theorem that allows a correctness error $\gamma$ names the distribution on which it is measured.

The attacker is given $pp$, and plays one of two games.

- *Collision.* Output sets $G\ne G'$ of at most $n$ elements with $\mathsf{D}^H(G)=\mathsf{D}^H(G')$.
- *Union forgery.* Output $S_1,\omega,S_2,G$, where $S_1\cup S_2$ and $G$ have at most $n$ elements, with $\mathsf{Upd}^H(\mathsf{St}^H(S_1;\omega),S_2)=\mathsf{D}^H(G)$ and $G\nsubseteq S_1\cup S_2$. The final list then holds an element that nobody inserted.

The main example is a *merge scheme*, whose state is the digest itself. It has algorithms $\mathsf{Sing}^H(a)$, for the digest of a singleton, and $\mathsf{Merge}^H(d,d')$, each with at most $q$ queries and an $\ell$-bit output. Define $\mathsf{D}(S)$ by merging the singleton digests of $S$ in one fixed order, and $\mathsf{D}(\emptyset)$ as a fixed string that merging ignores. Then take $\mathsf{St}=\mathsf{D}$, $\mathsf{Upd}(s,S)=\mathsf{Merge}(s,\mathsf{D}(S))$ and $N=2nq$. The scheme is *perfect* if $\mathsf{Merge}(\mathsf{D}(A),\mathsf{D}(A'))=\mathsf{D}(A\cup A')$ for every oracle and all disjoint nonempty $A,A'$ within the capacity.

An order-independent insertion $\mathsf{Ins}^H(d,a)$ with $q$ queries fits too. There $\mathsf{D}$ and $\mathsf{Upd}$ insert the elements one by one in a fixed order, and $N=(n+1)q$. A commitment to the polynomial whose roots are the set does not fit, if its merge takes the merged polynomial as a witness and proves that it is the product. Without that hint the state would be the polynomial itself, about 260 kB at $n=8190$.

### Sum-checked commitments

This model copies the way that Sapling and Orchard check balance. The verifier adds the commitments, and then checks a binding signature on the transaction hash, which shows that the sum opens to the public total.

Values lie in an abelian group with $0\ne 1$. A scheme has these parts, and no setup.

- $\mathsf{Com}^H(v;r)$ outputs a commitment $cv$ with at most $q$ queries.
- $\mathsf{St}$, $\mathsf{D}$ and $\mathsf{Upd}$ are as above, but act on multisets of commitments. They give a partial sum of $\ell$ bits, the canonical sum, and addition.
- $\mathsf{Msg}^H$ is a public function of the commitments and the claimed total $v$, which fixes a message $\mu$.
- $\mathsf{Open}^H$ takes all the pairs $(v_i,r_i)$ of a multiset and a message $\mu$, and outputs an opening $\sigma$. Together with $\mathsf{Msg}$ it makes $q_O$ queries.
- The verifier is $\mathsf{Vf}^H(d,v,\sigma,\mu)$, where $d$ is the sum.

The *opening error* of a list of pairs under $H$ is the largest probability, over all messages $\mu$, that $\mathsf{Vf}$ rejects the honest sum, the honest total and $\mathsf{Open}^H(\text{pairs},\mu)$ on $\mu$. For a binding signature it is 0, since an honest signature on any message verifies. The maximum over messages is what makes the verifier rely on the sum. Without it, $\sigma$ could list all the pairs and $\mathsf{Vf}$ could check them against a hash in $\mu$, with $\ell=0$.

Again there are two games.

- *Hiding.* For a uniform bit $b$, guess $b$ from $\mathsf{Com}^H(b;r)$. The advantage $`\varepsilon_{hide}`$ is the success probability minus $1/2$.
- *Balance.* Output pairs $(v_i,r_i)$ whose commitments $cv_i$ are distinct strings, a total $v\ne\sum_iv_i$, and $\sigma$ with $`\mathsf{Vf}^H(\mathsf{D}^H(\{cv_i\}),v,\sigma,\mathsf{Msg}^H(\{cv_i\},v))=1`$. The advantage $`\varepsilon_{bal}`$ is the success probability.

Our theorems bound the *advantage sum* $`\varepsilon_{hide}+\varepsilon_{bal}`$ from below. The balance attacker has to show the value and randomness behind every commitment. This models an *ideal well-formedness proof*, so proving that each commitment was made correctly does not stop the attacks.

The balance game differs from a ledger's check in two ways. First, it counts a false total in either direction, and for amounts of money only one direction creates any. If the opening error is 0 for every oracle and every list, the attackers of Theorems 1(c) and 5 and of the birthday search in Section F can choose the direction. They know both totals, and may open either list and present the other, which in Theorem 5 turns $\beta$ into $2\beta$.

Second, all terms are alike here, whereas in a ledger outputs count negatively. Theorem 5 and the birthday search give each position candidates of its own, so they hold as they stand if positions have signs or kinds. Theorem 1(c) needs a small change. Count the kind as part of the string. For two spends, two outputs and a cap, make $Q$ commitments of each kind with $\binom{Q/2}{2}^2Q/2>2^{\ell}$. The count in its proof then shows that in some kind half of the indices are dependent, so the advantage sum is at least $(1/6-\beta)/2$. At 256 queries per commitment this rules out 70 bytes, in place of the 71 of Section F.

Theorems 1(c) and 5 also hold with a setup, since both attackers get $pp$ and make their commitments under it. Theorem 5 then adds the setup's queries to $N_0$.

### Commitments with one-shot additive openings

Now the verifier reads every commitment, and the restriction falls on the parties. They distrust each other and go offline after committing, so nobody knows all the openings. (One party that knows them all, and opens the sum after the commitments are fixed, is outside this model.)

There is no setup, and the parties have *roles* $0,1,\ldots,n$. Role $i$ runs $`\mathsf{Com}_i^H(v;r)`$, which outputs a commitment $cv$ and a *share* $u$, and it sends nothing afterward. The share lies in an abelian group and does not depend on the other parties, like the blinding factor of a Pedersen commitment. Let $q$ be the largest number of queries that any role makes.

The verifier $\mathsf{V}^H(cv_0,\ldots,cv_n,v,U)$ sees the commitments, the claimed total and the sum $U$ of the shares. It is deterministic and makes at most $q_V$ queries, including any public step that turns $U$ into an opening. If it reads real proof strings, $q$ counts the prover's queries. The error $\gamma$ is the probability that it rejects $v=\sum v_i$ and $U=\sum u_i$ when $v_0=b$ is a uniform bit and $v_i=1-b$ for $i\ge 1$.

- *Pair hiding.* For uniform $j\in[n]$ and a uniform bit $b$, roles 0 and $j$ commit to $b$ and $1-b$. Guess $b$ from $(j,cv_0,cv_j,u_0+u_j)$, which is what the other $n-1$ parties see once they know $U$. The advantage is $\eta$.
- *Balance.* Output pairs $(v_i,r_i)$, a group element $U$ and a total $v\ne\sum v_i$ that $\mathsf{V}^H$ accepts. The advantage is again $`\varepsilon_{bal}`$, and the advantage sum is $`\varepsilon_{bal}+\eta`$.

## B. Four lemmas

These are the tools for Sections D and E. Section C needs none of them.

The first makes our observer precise. An algorithm has run on a hidden input $W$ and a public input $Z$, and has published $m$. Call a point *heavy* if, given what we know so far, the algorithm asked it with probability above a threshold $t$. A *learner* asks heavy points until none is left. We then sample a second explanation of everything that the learner saw, and *plant* that explanation's answers in a copy of the oracle. The lemma says that the imagined world is distributed exactly like the real one, and that a run in it seldom stumbles on a point which the real algorithm asked and the learner did not.

**Lemma 1 (planting).** Let $t,\zeta>0$, and let $(W,Z)$ be independent of $H$. A deterministic algorithm $A^H(W,Z)$ queries a set $Q$ of at most $N_A$ points, with transcript $`\tau=H|_Q`$, and outputs $m$. A deterministic learner on input $(Z,m)$ first makes any adaptive queries. In its second phase, while some unasked point $p$ has $\Pr[p\in Q\mid Z,m,\text{answers so far}]>t$, it asks the first such point. Let $L$ be the set of all its points, and $`c=(Z,m,H|_L)`$ its view.

With fresh randomness, sample $(W',\tau')$ from the conditional distribution of $(W,\tau)$ given $c$, and let $Q'$ be the points of $\tau'$. The *planted oracle* $`H^{*}`$ equals $\tau'$ on $Q'$, fresh uniform values on $Q\setminus(L\cup Q')$, and $H$ elsewhere. Let $E$ be further randomness, independent of everything. Then:

1. $`(c,W',H^{*},E)`$ has the distribution of $(c,W,H,E)$. Given $c$, $`(W',H^{*},E)`$ is independent of $(W,\tau)$. Outside $(Q\cup Q')\setminus L$, $`H^{*}=H`$.
2. The second phase asks more than $N_A/(t\zeta)$ points with probability at most $\zeta$.
3. A set of at most $z$ points that is a function of $`(c,W',H^{*},E)`$ meets $Q\setminus L$ with probability at most $zt$.
4. If $b$ is a bit determined by $W$, a $z$-query run $\Phi^H(c,E,b)$ meets $Q\setminus L$ with probability at most $2zt$.

*Proof.* (1) Both algorithms are deterministic. So, for consistent values, to fix $(c,W,\tau)$ is just to fix $Z$ and $W$ and require that $H$ extend $\tau$ and $`H|_L`$. Given $(c,W,\tau)$, the oracle $H$ is therefore uniform outside $Q\cup L$.

The pair $(W',\tau')$ depends only on $c$ and fresh randomness, and $\tau'$ agrees with $H$ on $L$. So given $(c,W,\tau,W',\tau')$, the oracle $`H^{*}`$ is fixed on $Q'\cup L$ and uniform elsewhere. This conditional distribution does not depend on $(W,\tau)$, and it is the distribution of $H$ given $c$ and $(W,\tau)=(W',\tau')$. The last claim holds by definition.

(2) The learner stops because $\mathcal{X}$ is finite. Let $p_k$ be the $k$-th point of the second phase. The points are distinct and each is heavy when asked, so

```math
N_A\ge\sum_k\Pr[p_k\text{ exists},\ p_k\in Q]\ge t\sum_k\Pr[p_k\text{ exists}].
```

The expected number of points is thus at most $N_A/t$, and Markov's inequality gives the claim.

(3) Given $c$, the set is independent of $Q$ by (1), and each point outside $L$ lies in $Q$ with probability at most $t$.

(4) Let $H^{\circ}$ be $H$ with fresh values on $Q\setminus L$. Given $(c,W,\tau)$ it is uniform outside $L$, so it is independent of $Q$ given $c$. The two runs $\Phi^{H^{\circ}}(c,E,0)$ and $\Phi^{H^{\circ}}(c,E,1)$ ask at most $2z$ points, which meet $Q\setminus L$ with probability at most $2zt$. If they do not, they are also the runs under $H$. ∎

We call the event of part (2) an *overrun*, and an attacker aborts when it happens.

To use the lemma, we show that a run under $`H^{*}`$ avoids $(Q\cup Q')\setminus L$, for then it is also the run under $H$. Part (3) bounds the probability that it meets $Q\setminus L$. For $Q'\setminus L$ we pass to the *honest experiment*, which has $W$ and $H$ in place of $W'$ and $`H^{*}`$. By part (1), the run meets $Q'\setminus L$ exactly as often as its honest counterpart meets $Q\setminus L$. The next two lemmas help to bound that probability.

The hard case comes in Theorem 4, where the state is computed from a random part of a vector $G$ and the digest from all of $G$. The two runs have related inputs, so they might share a rare query. Say that the first asks a given point with probability $\mu$, and the second with probability $\nu$. By Hölder's inequality both ask it with probability at most $\mu^{1-1/r}\nu^{1/r}$, for any $r>1$, and for two identical runs that is exact. Erasing enough of the first run's input gains a further factor $\nu^{\delta}$, which is small just when the point is rare.

**Lemma 2 (hypercontractivity of erasure).** Let $B\ge 2$ be an integer, and let $r>1$, $\delta>0$ and $`\alpha=1/r+\delta<1`$. Put $a_0=B^{\alpha-1}$ and $\kappa=(1-a_0^r)/(1-a_0)$. Let $\theta\in(0,1)$ satisfy

```math
\frac{\theta}{1-\theta}\le\frac{\kappa\,(\alpha(B-1)-B^{\alpha}+1)}{B^{r\alpha}-1-r\alpha(B-1)}.
```

Let $G$ be uniform on $[B]^n$, let $I\subseteq[n]$ keep each index independently with probability $\theta$, and let $Y=(I,G_I)$. For $f(Y)\in[0,1]$ with mean $\mu$ and $`g(G)\in\{0,1\}`$ with mean $\nu$,

```math
\mathbb{E}[f(Y)g(G)]\le\mu^{1-1/r}\,\nu^{1/r+\delta}.
```

For example, with $B=55$ and $r=2$ we may keep each index with probability $\theta=1/4$ and still gain $\nu^{1/8}$, however large $n$ is.

*Proof.* Put $s=1/\alpha$, so that $`1<s<r`$. The denominator in the hypothesis is positive by strict convexity of $x^{r\alpha}$, as $r\alpha>1$. We show that $\Vert\mathbb{E}[g\mid Y]\Vert_r\le\Vert g\Vert_s$ for all $g\ge 0$, first for one coordinate and then for products. Hölder's inequality then gives the claim, since $`\Vert f\Vert_{r/(r-1)}\le\mu^{1-1/r}`$ and $\Vert g\Vert_s=\nu^{\alpha}$.

*One coordinate.* Normalize $\mathbb{E}g^s=1$ and put $a=\mathbb{E}g$. The conditional expectation is $g$ if the coordinate is kept and $a$ if it is erased, so we need $`\theta\,\mathbb{E}g^r+(1-\theta)a^r\le 1`$.

The normalization gives $g\le x_1:=B^{\alpha}$. Also $a\le 1$ by Jensen's inequality, and $1=\mathbb{E}g^s\le x_1^{s-1}a$, so $a\ge a_0$. On $[a_0,1]$ the convex function $a^r$ lies below its chord, which is $1-\kappa(1-a)$. Let $k=(\theta r+(1-\theta)\kappa)/s$ and

```math
\varphi(x)=\theta(x^r-1)+(1-\theta)\kappa(x-1)-k(x^s-1).
```

It suffices to show that $\varphi\le 0$ on $[0,x_1]$, because $\mathbb{E}\varphi(g)\le 0$ reads $`\theta\,\mathbb{E}g^r+(1-\theta)(1-\kappa(1-a))\le 1`$.

We have $\varphi(1)=0$, the choice of $k$ makes $\varphi'(1)=0$, and $\varphi(x_1)\le 0$ is the hypothesis on $\theta$. The second derivative, $x^{s-2}(\theta r(r-1)x^{r-s}-ks(s-1))$, is negative below some $x_0>0$ and positive above it. If $x_0\le 1$, then $\varphi$ is strictly convex on $[1,\infty)$ with minimum 0 at 1, which contradicts $\varphi(x_1)\le 0$. So $x_0>1$. On $[0,x_0]$ the function $\varphi$ is concave and lies below its tangent at 1, which is 0. On $[x_0,x_1]$, if that interval is nonempty, it is convex and at most 0 at both ends.

*Products.* Induct on $n$. Split off the first coordinate, writing $G=(x,x')$ and $Y=(y,y')$, and let $h(x,y')=\mathbb{E}[g(x,x')\mid y']$. For each $y'$, the one-coordinate bound gives $`\Vert\mathbb{E}[h\mid y]\Vert_{L^r(y)}\le\Vert h\Vert_{L^s(x)}`$. Take the $L^r(y')$ norm of both sides. Minkowski's inequality in $L^{r/s}$, applied to $h^s$, lets us exchange the norms:

```math
\big\Vert\,\Vert h\Vert_{L^s(x)}\big\Vert_{L^r(y')}\le\big\Vert\,\Vert h\Vert_{L^r(y')}\big\Vert_{L^s(x)}.
```

The induction hypothesis bounds the inner norm on the right by $`\Vert g(x,\cdot)\Vert_{L^s(x')}`$. ∎

Points that are not rare can be found by trial. The learner's first phase runs an algorithm on $M$ random inputs, and the next lemma bounds the probability that a further run asks a given point which all those trials missed.

**Lemma 3 (missed points).** For $\pi\in[0,1]$, an integer $M\ge 1$ and $\delta>0$, we have $\pi(1-\pi)^M\le 1/(eM)$ and $\pi^{\delta}(1-\pi)^M\le(\delta/(eM))^{\delta}$. Hence, if $M+1$ random sets are independent and identically distributed, a fixed point lies in the first and in none of the others with probability at most $1/(eM)$.

*Proof.* Use $(1-\pi)^M\le e^{-M\pi}$. The function $\pi^{\delta}e^{-M\pi}$ is largest at $\pi=\delta/M$. The first bound is the case $\delta=1$. ∎

Finally, the imagined input has to differ from the real one. This is where the length of the state comes in: $\ell$ bits can improve a guess by a factor of at most $2^{\ell}$.

**Lemma 4 (short messages).** Let $X$ be independent of $R$, let $s$ be any random $\ell$-bit string, and let $X'=F(s,R)$. For any relation $\sim$, we have $\Pr[X\sim X']\le 2^{\ell}\max_x\Pr[X\sim x]$.

*Proof.* The event implies that $X\sim F(s_0,R)$ for some fixed $`s_0\in\{0,1\}^{\ell}`$, and each $F(s_0,R)$ is independent of $X$. ∎

## C. Combining without queries

If merging makes no query, an attacker who has paid for $Q$ singleton digests gets the digests of their subsets for free. The pigeonhole argument of part (a) below is folklore, and for very large $Q$ it forces about $\log_2 Q$ bits per element. Part (b) doubles that, as the birthday bound does for an ordinary hash. It takes some work, because the subsets overlap and their digests are far from independent. Part (c) is the dilemma for commitments.

**Theorem 1 (query-free combination).** In (a) and (b), a merge scheme has $\ell$-bit digests, $\ell\ge 1$, and $\mathsf{Merge}$ makes no query. Only the definition of $\mathsf{D}$ is used, so the scheme need not be correct.

(a) Let $Q\le|\mathcal{U}|$, and suppose that $\binom{Q}{n}>2^{\ell}$ or that $`\ell<Q\le n`$. Then $Q$ singleton digests give a collision with probability 1.

(b) Let $\kappa=(\ell+3)/n$, let $B\ge\max(2^{\kappa+6},16n2^{\kappa/2})$ be an integer, and let $|\mathcal{U}|\ge nB$. Then $17n^22^{\kappa/2}$ singleton digests give a collision with probability at least $0.6-16/(n^22^{\kappa/2})$. So on such a universe, $Q$ singleton digests suffice for this attack unless $\ell>2n\log_2(Q/(17n^2))-3$.

(c) Let a sum-checked commitment have an $\ell$-bit sum $\mathsf{D}$ of $k$ terms that makes no query, and opening error 0 for every oracle and every list. Let $`m^{*}`$ be the largest $m$ with $\binom{m}{k}\le 2^{\ell}$, let $Q\ge k$, and let $\beta$ be the probability that $k$ commitments to uniform bits are not distinct. Then there are attackers with $Qq+q_O$ queries for which

```math
\varepsilon_{hide}+\varepsilon_{bal}\ge\frac{1}{2}\Big(1-\frac{m^{*}}{Q}-\beta\Big).
```

For singletons that cost one query and a universe of at least $2^{2\lambda-2}$ elements, such as ours at $\lambda=128$, part (b) is tight up to $O(\log n)$ bits per element. At $Q=2^{\lambda-1}\ge 2^{12}$ it forces $\ell>n(2\lambda-4\log_2 n-O(1))$. The sorted list of the elements' $2\lambda$-bit hashes, with repeats, merges without queries and can be written in $n(2\lambda-\log_2 n+O(1))$ bits. A collision in it needs two asked elements with one hash, or an unasked element whose hash the others determine. That has probability at most $(\binom{T}{2}+1)2^{-2\lambda}\le T/2^{\lambda}$ for $1\le T\le 2^{\lambda}$.

*Proof of (a).* The digests of all subsets of size at most $n$ follow from the singleton digests with no query. There are $\binom{Q}{n}$ subsets of size $n$, and in the second case $2^Q-1>2^{\ell}$ nonempty subsets. So two have equal digests. ∎

For (b) we look for a distribution on colliding pairs that is *spread*, meaning that no set of elements appears in too many of the pairs. A random sample of elements is then likely to contain a whole pair. That principle comes from the work of [Alweiss, Lovett, Wu and Zhang](https://arxiv.org/abs/1908.08483) on sunflowers and of [Frankston, Kahn, Narayanan and Park](https://arxiv.org/abs/1910.13433) on thresholds. We find the distribution by cutting each digest's preimages into dense pieces, a technique of [Göös et al.](https://doi.org/10.1145/2746539.2746596) that [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) apply to random oracles.

*Proof of (b).* Fix distinct elements indexed by $[n]\times[B]$, and identify a vector $x\in[B]^n$ with the set $`\{(i,x_i)\}`$. The attacker keeps each element independently with probability $p=16n2^{\kappa/2}/B\le 1$, which gives a set $W$ of mean size $w=16n^22^{\kappa/2}$. It aborts if $|W|>17w/16$, which has probability at most $256/w$ by Chebyshev's inequality. Otherwise it computes the singleton digests of $W$, and uses its unlimited computation to search all the $n$-subsets.

Fix $(H,pp)$, which is independent of $W$. Then $\mathsf{D}$ splits $[B]^n$ into at most $2^{\ell}$ classes. We show that $W$ contains two distinct vectors of one class with probability at least 0.6.

*Pieces.* We cut each class into pieces, in which some coordinates are fixed and the others are hard to guess. Put $\varrho=2^{\kappa}/B\le 1/64$. While the remainder $C$ of a class has more than $\varrho^{-n}$ vectors, take a largest $J\subseteq[n]$ for which some $a$ has $`\Pr_{x\in C}[x_J=a]\ge\varrho^{|J|}`$, and remove the piece $`P=\{x\in C:x_J=a\}`$. The empty set qualifies, so $J$ exists, and $J\ne[n]$ because $`1/|C|<\varrho^n`$. For nonempty $J'$ disjoint from $J$ and any $a'$, maximality gives

```math
\Pr_{x\in P}[x_{J'}=a']<\varrho^{|J|+|J'|}/\varrho^{|J|}=\varrho^{|J'|}.
```

At most $2^{\ell}\varrho^{-n}=B^n/8$ vectors are left in no piece.

*Spread pairs.* Draw $x$ uniformly from the vectors in pieces, and $y$ uniformly from the piece of $x$. The pair is exchangeable, lies in one class, and has $`\Pr[x=y]<\varrho`$. Let $F=x\cup y$, so that $|F|\le 2n$, and fix a set $g$ of $j\ge 1$ elements. We bound the probability that $g\subseteq F$.

In that event $g\setminus x$ and $g\setminus y$ are disjoint, so one of them has $i\le j/2$ elements. By exchangeability we may take it to be $g'=g\setminus x$, at the cost of a factor 2. For a fixed $g'$, two things must happen. First $g\setminus g'\subseteq x$, which has probability at most $\frac{8}{7}B^{-(j-i)}$. Second, $y$ must contain $g'$, in coordinates where it differs from $x$. Those lie outside $J$, so given $x$ this has probability at most $\varrho^i$. Summing over $g'$,

```math
\Pr[g\subseteq F]\le 2\sum_{i\le j/2}\binom{j}{i}\frac{8}{7}B^{-j}2^{\kappa i}\le\frac{16}{7}\chi^j,\qquad\text{where }\chi=\frac{2^{1+\kappa/2}}{B}=\frac{p}{8n}.
```

From here on we condition on $x\ne y$, which raises the constant to at most $`c=\frac{16}{7}\cdot\frac{64}{63}<2.323`$.

*Second moment.* Count the pairs inside $W$ with weights, by $`X=\mathbb{E}_F[\mathbb{1}_{F\subseteq W}\,p^{-|F|}]`$. This is a function of $W$ with mean 1. For an independent copy $F'$ of $F$,

```math
\mathbb{E}X^2=\mathbb{E}\,p^{-|F\cap F'|}\le\mathbb{E}_{F'}\sum_{g\subseteq F'}p^{-|g|}\Pr[g\subseteq F]\le 1+c\big((1+\chi/p)^{2n}-1\big).
```

The right side is at most $`1+c(e^{1/4}-1)<1.66`$. By the Cauchy–Schwarz inequality, $\Pr[X>0]\ge 1/1.66>0.6$. If $X>0$, some pair $x\ne y$ of one class lies in $W$. ∎

*Proof of (c).* Take $Q$ commitments to independent uniform bits $b_1,\ldots,b_Q$, and an independent uniform index $i$. Call a $k$-subset of $[Q]$ *proper* if its commitments are distinct strings. Call an index *dependent* if it lies in the symmetric difference of two proper subsets with equal sums.

We first count the indices that are not dependent. Suppose that the first $k$ strings are distinct. Then an index whose string recurs is dependent: extend it to a proper subset, and swap in its twin. So all $k$-subsets of the indices that are not dependent are proper, and have distinct sums. Hence there are at most $`m^{*}`$ such indices, and the event $A$ that $i$ is dependent has probability at least $`1-m^{*}/Q-\beta`$.

On $A$, let $(J,J')$ be the first pair of subsets that makes $i$ dependent. It is computed from the strings alone. The balance attacker makes all the commitments itself. It takes the total $v$ of $J$ and the message for $J'$ and $v$, runs $\mathsf{Open}$ on the pairs of $J$ with that message, and presents the result for $J'$. The verifier's input is that of an honest opening of $J$, so the attacker wins whenever the two totals differ.

The hiding attacker puts its challenge at position $i$, which gives the same joint distribution. On $A$ it assumes that the totals are equal, and solves for $b_i$, which appears in just one of them. Otherwise it guesses at random. It is right with probability at least $`\Pr[A]-\varepsilon_{bal}+(1-\Pr[A])/2`$, so $`\varepsilon_{hide}+\varepsilon_{bal}\ge\Pr[A]/2`$. ∎

[Lean checks the counting](../../lean/sets/mergeable-digest-barriers/) in parts (a) and (c), for an arbitrary map to $\ell$-bit strings. The pigeonhole steps in the two cases of (a) are `capped_collision` and `small_collision`, and `indep_proper` is the count of indices in (c). For the first case of (a), `Barrier.table_attack`, in [a second folder](../../lean/recursion/foreign-object-absorption/), gives an attacker that reads only the singleton digests and succeeds for every oracle, provided that those digests determine the rest. For a merge scheme they do, by the definition of $\mathsf{D}$. `Barrier.queryfree_attack` derives the proviso under a stronger hypothesis, which a perfect scheme meets: merging in the digest of a new singleton, with no query, always gives the digest of the larger set. Part (b), probabilities and query counts are not formalized.

## D. Set digests with queries

Now merging may query the oracle, and we give three attacks. The first is the plainest use of Lemma 1, but it merges sets that overlap. The second finds a collision if merging is perfect. The third also tolerates errors, and gives our main figure. All three need the scheme to be correct when a set is split into interleaved parts, so they do not cover digests of sequences, or of sets that are only ever split by range.

### Forging a union

Let the learner know a set $G$ in full, and hide from it only which half of $G$ went into the state. There are nearly $2^n$ halves, so a state of well under $n$ bits cannot say which. The learner imagines a different half, and we add the complement of that one to the real state. For example, let $`G=\{a,b,c,d\}`$, and suppose that the state of $`\{a,b\}`$ could as well be that of $`\{a,c\}`$. Then adding $`\{b,d\}`$ gives the digest of $G$, although nobody inserted $c$.

**Theorem 2 (union forgery).** Let $n$ be even. Let $\gamma$ be the correctness error when $S_1,S_2$ are the sets of entries of two independent uniform tuples in $\mathcal{U}^{n/2}$, and let $\beta=\binom{n}{2}/|\mathcal{U}|$. For every integer $M\ge 1$ and all $t,\zeta>0$, an attacker with $(M+2)N+(N_0+N)/(t\zeta)$ queries wins the union-forgery game except with probability

```math
\gamma+\beta+\frac{N_0+N}{eM}+Nt+\zeta+\frac{2^{\ell}}{\binom{n}{n/2}}.
```

In particular, $70N(N_0+N)$ queries, or $70N^2$ without setup, succeed with probability at least $0.65-\gamma-\beta-2^{\ell}/\binom{n}{n/2}$.

*Proof.* The attacker draws uniform tuples $G\in\mathcal{U}^n$ and $S^{(1)},\ldots,S^{(M)}\in\mathcal{U}^{n/2}$, and a uniform $(n/2)$-subset $I$ of $[n]$, with complement $\bar{I}$. Apply Lemma 1 to the run of $\mathsf{Setup}$ followed by $s=\mathsf{St}(G_I;\omega)$, which makes $N_A=N_0+N$ queries and publishes $m=(pp,s)$. The hidden input is $W=(\rho,I,\omega)$, and the public input is $Z=(G,S^{(1)},\ldots,S^{(M)})$. In its first phase the learner runs $\mathsf{D}(G)$ and every $\mathsf{Upd}(s,S^{(i)})$. The attacker, who needs only $pp$ for all this, samples $W'=(\rho',I',\omega')$ and outputs $`G_I,\omega,G_{\bar{I}'},G`$. We want

```math
\mathsf{Upd}^H(s,G_{\bar{I}'})=\mathsf{Upd}^{H^{*}}(s,G_{\bar{I}'})=\mathsf{D}^{H^{*}}(G)=\mathsf{D}^H(G).
```

The last equality holds because the learner made that run. The middle one is correctness in the imagined world, so by Lemma 1(1) it fails with probability $\gamma$. The first holds unless the run under $`H^{*}`$ meets $Q\setminus L$, which costs $Nt$, or $Q'\setminus L$. For the latter, pass to the honest experiment and fix $(H,\rho,I,G_I,\omega)$. Then $Q$ and $s$ are fixed, while $`G_{\bar{I}},S^{(1)},\ldots,S^{(M)}`$ are independent and uniform, so Lemma 3 gives $1/(eM)$ for each point of $Q$. An overrun costs $\zeta$.

It remains to find the element that nobody inserted. The set $I'$ is a function of $s$ and of $R=(H,\rho,Z,\text{sampling randomness})$, and $R$ is independent of $I$. So $\Pr[I'=I]\le 2^{\ell}/\binom{n}{n/2}$ by Lemma 4. The entries of $G$ are distinct except with probability $\beta$, and then an entry indexed by $I'\setminus I$ is in neither $G_I$ nor $`G_{\bar{I}'}`$.

For the last claim take $M=4(N_0+N)$, $t=1/(8N)$ and $\zeta=1/8$. Then $`1/(4e)+1/4<0.35`$, and the cost is $(M+2)N+64N(N_0+N)\le 70N(N_0+N)$. ∎

The two merged sets overlap, as they do at $b$ in the example, so any outside check of disjointness stops this forgery. No such check stops a collision.

### A collision from perfect merging

If merging is perfect, every route gives the same digest under every oracle, even one that we have tampered with. We can use one route to create a collision, and another to show that it is real.

Arrange the set as a matrix, with a limited pool of candidates for each entry. Pick one column, learn the queries that its digest commonly makes, and imagine the rest of the oracle. Imagined queries are free, so we can find two choices for that column with the same imagined digest. Merging by columns shows that the two matrices collide once those answers are planted. Now merge by rows instead. A row holds only one entry of the special column, and the rows' digests are too short to say much about each of many columns. So this route is unlikely to meet an invented answer, and the collision survives under the real oracle.

**Theorem 3 (collision, perfect merging).** Let $w,k,a,b\ge 1$ be integers, $n=wk$ and $|\mathcal{U}|\ge n2^b$. Let a merge scheme without setup be perfect with capacity $n$. For all $t,\zeta>0$, an attacker with $2wq/(t\zeta)$ queries finds a collision except with probability

```math
\zeta+2^{\ell-wb}+\frac{4(w-1)\ell}{ka}+tq\,(8n2^b+4ew2^a).
```

So, asymptotically, $\lambda$-bit security against unlimited computation needs $\ell=\Omega(n^{1/3}\lambda)$ when $\log_2(nq)\le\lambda/4$ and $|\mathcal{U}|\ge n2^{\lambda/4}$.

*Proof.* Fix distinct elements $x[i,j,v]$ for rows $i\in[w]$, columns $j\in[k]$ and $`v\in\{0,1\}^b`$. A matrix $u$ of $b$-bit entries names the set $`S(u)=\{x[i,j,u_{ij}]\}`$, and $u_j$ is its column $j$. The attacker picks a uniform $J\in[k]$. For an oracle $O$ and a value $y$ of column $J$, let $d^O(y)$ be the digest of that column's $w$ elements, and let $P(O,y)$ be the at most $2wq$ points asked in computing it.

The attacker runs the learner of Lemma 1 with $Z=J$, a uniform column value as $W$, $Q=P(H,W)$ and an empty $m$, and gets $L$. With no further queries it samples a uniform oracle $H'$ that agrees with $H$ on $L$, a uniform matrix $u$, and a column $`u'_J`$ uniform among the $y$ with $d^{H'}(y)=d^{H'}(u_J)$. It lets $u'$ equal $u$ outside column $J$, and outputs $S(u)$ and $S(u')$. Given $H'$, the pair $`(u_J,u'_J)`$ is exchangeable, and $`\Pr[u'_J=u_J]`$ is the number of distinct column digests divided by $2^{wb}$, which is at most $2^{\ell-wb}$.

*By columns.* Let $`V=(P(H',u_J)\cup P(H',u'_J))\setminus L`$ be the points whose invented answers we used. Let $O$ equal $H'$ on $V$ and $H$ elsewhere. Then $`d^O(u_J)=d^O(u'_J)`$, and merging with the digest of the other columns gives $\mathsf{D}^O(S(u))=\mathsf{D}^O(S(u'))$. By exchangeability, it suffices to bound $\Pr[\mathsf{D}^H(S(u))\ne\mathsf{D}^O(S(u))]$ and double it.

*By rows.* Compute the $w$ row digests, with at most $2kq$ queries each, and join them in a chain of $w-1$ merges. If this run under $H$ avoids $V$, the digests under $H$ and $O$ agree.

Given $`(J,H|_L)`$, the pair $(u_J,V)$ is independent of $H$ and of the other columns. Each point lies in $V$ with probability at most $2t$, because $(H',u_J)$ and $`(H',u'_J)`$ are both distributed like $(H,W)$ given the learner's view. As $`u_{iJ}`$ ranges over its $2^b$ values, row $i$ asks at most $2^b\cdot 2kq$ points in all, and that set is fixed by $H$, $J$ and the other columns. So the rows together meet $V$ with probability at most $4n2^bqt$.

*The chain.* A merge in the chain has a $2\ell$-bit input $X$, which is a function of $(H,u)$ and not of $J$, and its queries are determined by $(H,X)$. The columns are independent given $H$, so the mutual informations $I_j=I(X;u_j\mid H)$ sum to at most $2\ell$ bits.

Fix $J=j$. Given $(H,u_j)$, the set $V$ is independent of $X$. So $I_j$ is the Kullback–Leibler divergence of the distribution of $(H,X,u_j,V)$ from the one that makes $X$ and $(u_j,V)$ independent given $H$. Under the latter, the merge meets $V$ with probability $p_0\le 2tq$. If $p$ is the true probability, the data-processing inequality gives

```math
I_j\ln 2\ge p\ln\frac{p}{p_0}+(1-p)\ln(1-p)\ge p\ln\frac{p}{ep_0}.
```

So either $p\le 2e2^atq$ or $I_j\ge pa$. Averaged over $J$, the probability is at most $2e2^atq+2\ell/(ka)$. Sum over the $w-1$ merges, add the rows, and double.

For the asymptotic bound let $n$ be the capacity, and take $a=b=\lfloor\lambda/4\rfloor$, $w=\lceil(\ell+3)/b\rceil$, $\zeta=1/8$ and $t=2^{-b}/(152nq)$. Let $k=32w^2$, or $k=1$ if $w=1$, and suppose that $wk\le n$. The scheme is also perfect with capacity $wk$, and the bound applies there. Each of the four terms is at most $1/8$, and the cost is $O(n^2q^22^{\lambda/4})=O(2^{3\lambda/4})$. So a secure scheme has $w\ge 2$ and $`n<32w^3`$, which gives $\ell+3>(w-1)b\ge wb/2>(b/2)(n/32)^{1/3}$. ∎

### A collision despite errors

This is the attack sketched under "The idea", with $B$ candidates for each position and about a fraction $\theta$ of the positions in the small part. In Theorem 2 the learner knew the final set, and could simply compute its digest. Here the final set $G'$ depends on the imagined choices, so computing its digest might meet an invented answer. Lemma 2 is what makes that unlikely.

Two features of the statement are there for commitments, in Theorem 5. It allows a setup with secret randomness, and it bounds how often $G'$ agrees with $G$ at a random position of the small part.

**Theorem 4 (collision, disjoint sets, imperfect correctness).** Let $(B,r,\delta,\theta)$ satisfy the hypotheses of Lemma 2, and let $|\mathcal{U}|\ge nB$. Fix distinct elements $x[i,v]$ for $i\in[n]$ and $v\in[B]$, and identify a vector, or a part of one, with the set of elements that it names. Draw $G$ and $I$ as in Lemma 2, and let $`\gamma=\Pr[\mathsf{Upd}(\mathsf{St}(G_I),G_{\bar{I}})\ne\mathsf{D}(G)]`$. For all integers $M_1,M_2\ge 1$ and all $t,\zeta>0$, an attacker that sees only $pp$ and makes

```math
T=(M_1+M_2+1)N+\frac{N_0+N}{t\zeta}
```

queries outputs $G$ and $G'\in[B]^n$, equal outside $I$, with $\mathsf{D}^H(G)=\mathsf{D}^H(G')$ except with probability

```math
\varepsilon_0=2\gamma+\frac{N_0+N}{eM_1}+\frac{N_0}{eM_2}+2Nt+\zeta+N\Big(\frac{\delta}{eM_2}\Big)^{\delta}.
```

Moreover $\Pr[G'=G]\le\varepsilon_1=\mathbb{E}\min(1,2^{\ell}B^{-|I|})$, so the output is a collision with probability at least $1-\varepsilon_0-\varepsilon_1$. For $i$ uniform in $I$, we have $`\Pr[I=\emptyset\text{ or }G'_i=G_i]\le\varepsilon_2=\mathbb{E}\,\psi(|I|)`$, where $\psi(0)=1$ and

```math
\psi(m)=\frac{1}{m}\sum_{j=1}^m\min\big(1,\ 2^{\ell}\Pr[\mathrm{Bin}(m,1/B)\ge j]\big).
```

Roughly, the attack works while the state is shorter than the $\theta n\log_2 B$ bits of choice in the small part, and its cost grows like $N^{1+1/\delta}$, since $M_2$ must be about $N^{1/\delta}$. For a fixed budget, a larger $N$ calls for a larger $\delta$, and then Lemma 2 allows fewer bits in the small part. That is why the bound weakens as the scheme makes more queries.

*Proof.* Let $S^{(1)},\ldots,S^{(M_1)}$ be uniform in $[B]^{\bar{I}}$, and $G^{(1)},\ldots,G^{(M_2)}$ uniform in $[B]^n$. Apply Lemma 1 to the run of $\mathsf{Setup}$ followed by $s=\mathsf{St}(G_I;\omega)$, which publishes $(pp,s)$. Write $Q=Q_0\cup Q_1$ for the points of these two algorithms. This time the hidden input is $W=(\rho,G_I,\omega)$, and the public input $Z$ holds $I$ and all the samples. In its first phase the learner runs every $\mathsf{Upd}(s,S^{(i)})$ and every $\mathsf{D}(G^{(j)})$.

The rest of the set, $`S_2=G_{\bar{I}}`$, is read from independent randomness $E\in[B]^n$. The attacker samples $`W'=(\rho',G'_I,\omega')`$ and puts $`G'=G'_I\cup S_2`$. We define $G'$ from the learner run to completion, so that $(pp,G')$ has the distribution of $(pp,G)$ by Lemma 1(1). The attacker outputs $(G,G')$ unless there is an overrun, which costs $\zeta$. We want

```math
\mathsf{D}^H(G)=\mathsf{Upd}^H(s,S_2)=\mathsf{Upd}^{H^{*}}(s,S_2)=\mathsf{D}^{H^{*}}(G')=\mathsf{D}^H(G').
```

The first and third equalities are correctness in the real and the imagined world, and fail with probability $\gamma$ each. The second and fourth hold unless the run under $`H^{*}`$ meets $Q\setminus L$, which costs $Nt$ each, or $Q'\setminus L$, which we now bound in the honest experiment.

*Second equality.* Given $(H,I,W)$, the set $Q$ and the state $s$ are fixed, and $S_2,S^{(1)},\ldots,S^{(M_1)}$ are independent and uniform. Lemma 3 gives $(N_0+N)/(eM_1)$.

*Fourth equality.* Fix $(H,\rho)$, and hence $pp$ and $Q_0$. The vectors $G,G^{(1)},\ldots,G^{(M_2)}$ are independent and uniform, so the points of $Q_0$ cost $N_0/(eM_2)$ in the same way.

The set $Q_1$ is harder, because it depends on $G$. For a point $p$, let $`f_p(Y)=\Pr_{\omega}[p\in Q_1\mid Y]`$ with $Y=(I,G_I)$, and let $g_p(G)$ indicate that $\mathsf{D}(G)$ asks $p$. Their means $\mu_p$ and $\nu_p$ satisfy $\sum_p\mu_p\le N$ and $\sum_p\nu_p\le N$. By Lemma 2, both runs ask $p$ with probability at most $\mu_p^{1-1/r}\nu_p^{1/r+\delta}$. The samples $G^{(j)}$ are independent of $(I,G,\omega)$, and all miss $p$ with probability $(1-\nu_p)^{M_2}$. So $\mathsf{D}(G)$ meets $Q_1\setminus L$ with probability at most

```math
\sum_p\mu_p^{1-1/r}\nu_p^{1/r}\cdot\nu_p^{\delta}(1-\nu_p)^{M_2}\le N\Big(\frac{\delta}{eM_2}\Big)^{\delta},
```

where Lemma 3 bounds each second factor, and Hölder's inequality the sum of the first factors.

*Distinctness.* Fix $I$, and let $m=|I|$. Then $G_I$ is uniform on $B^m$ values and independent of $R=(H,\rho,Z,\text{sampling randomness})$, while $`G'_I`$ is a function of $(s,R)$. By Lemma 4, the two agree in at least $j$ positions with probability at most $2^{\ell}\Pr[\mathrm{Bin}(m,1/B)\ge j]$. The case $j=m$ gives $\varepsilon_1$. Summing over $j$ bounds the expected number of agreements, which gives $\varepsilon_2$. ∎

One choice of parameters gives a closed form, in which the state grows linearly with the set.

**Corollary 4 (linear growth).** Let $N_0=0$, $n\ge 192$, $\lambda\ge 9\log_2(4N)$ and $|\mathcal{U}|\ge n2^{\lambda}$. If

```math
\ell\le 0.045\,n\Big(\frac{\lambda}{\log_2(4N)}-1\Big)-4,
```

then $2^{\lambda}/11$ queries give a collision with probability at least $0.6-2\gamma$, where $\gamma$ is the correctness error when a uniform $n$-subset of $\mathcal{U}$ is split by putting each element in $S_1$ independently with probability $1/8$. So, for $\gamma\le 1/4$, $\lambda$-bit security against unlimited computation needs $\ell=\Omega(n\lambda/\log 4N)$.

*Proof.* Take $1/\delta=\lambda/\log_2(4N)-1\ge 8$, $r=2$, $B=\lceil e^{1/(2\delta)}\rceil\ge 55$ and $\theta=1/8$. Then $`B^{2\delta}\le e(1+e^{-4})^{1/4}<2.74`$ and $\kappa\ge 1$. The numerator in Lemma 2 is at least $B/2-B^{1/2}B^{\delta}\ge 0.276B$, and the denominator is at most $2.74B-B$. So their ratio exceeds $1/7=\theta/(1-\theta)$, and the lemma applies. Since $1/\delta\le\lambda/2$, we have $B\le e^{\lambda/4}+1\le 2^{\lambda}$ and $|\mathcal{U}|\ge nB$. For a uniform choice of the distinct elements $x[i,v]$, the pair $`(G_I,G_{\bar{I}})`$ is a uniform $n$-subset, split as in the statement. So some fixed choice has error at most $\gamma$ in Theorem 4.

Take $M_1=37N$, $t=1/(200N)$, $\zeta=0.01$ and $M_2=\lceil(\delta/e)(4N)^{1/\delta}\rceil$. The last term of $\varepsilon_0$ is then at most $1/4$, and $\varepsilon_0\le 2\gamma+0.28$. Since $2^{\lambda}=(4N)^{1+1/\delta}\ge 4^9N^2$, the $M_2$ trial digests take at most $2^{\lambda}/(32e)+N$ queries, and $T\le 2^{\lambda}/(32e)+20039N^2\le 2^{\lambda}/11$.

The Chernoff bound gives $`\Pr[|I|<n/16]\le e^{-n/64}\le 0.05`$. Outside that event the small part holds at least $(n/16)\log_2 B\ge 0.045n/\delta\ge\ell+4$ bits, so $\varepsilon_1\le 0.05+1/16$. ∎

At $\lambda=128$ the corollary needs $N\le 2^{12.2}$, which is less than one query for each of 8,190 elements. The figures in Section F therefore use Theorem 4 itself.

## E. Addable commitments with queries

### Checking the sum

The dilemma of Theorem 1(c) needs two lists of commitments with the same sum, and Theorem 4 will find them if we take commitments as its candidates. One thing is new. The hiding attacker does not know the randomness of its challenge, or which points were asked in making it. So we treat all the candidates as the output of a setup, whose randomness Theorem 4 allows to be secret.

**Theorem 5 (sum-checked commitments).** Let a sum-checked commitment have capacity $n$ and $\ell$-bit partial sums, and choose parameters as in Theorem 4. For $n$ commitments to uniform bits, let $\gamma$ be the error of addition for a split as in that theorem, $\gamma_o$ the mean opening error, and $\beta$ the probability of a repeated string. Take $T,\varepsilon_0,\varepsilon_1,\varepsilon_2$ from Theorem 4 with $N_0=nBq$. Then there are attackers with $T+N_0+2N+q_O$ queries for which

```math
\varepsilon_{hide}+\varepsilon_{bal}\ge\frac{1}{2}\max\Big(1-\varepsilon_0-\varepsilon_2,\ \frac{1-\varepsilon_0-\varepsilon_1}{n}\Big)-\gamma_o-\beta.
```

The first bound in the maximum suits sums so short that the two lists differ in much of the small part. The second needs only one difference, and loses a factor $n$ in guessing where it will be.

*Proof.* Let $\mathsf{Setup}$ output an $n\times B$ array $pp$ of commitments to independent uniform bits. By acting on the commitments that a set of indices names, $(\mathsf{St},\mathsf{D},\mathsf{Upd})$ becomes a set digest on the universe $[n]\times[B]$. Run the attack of Theorem 4, which needs only the strings, and pick $i$ uniformly from $I$. Let $A$ be the event that there is no overrun, $\mathsf{D}^H(G)=\mathsf{D}^H(G')$ and $`G'_i\ne G_i`$. It can be tested with $2N$ queries, and $\Pr[A]\ge 1-\varepsilon_0-\varepsilon_2$. Also $\Pr[A]\ge(1-\varepsilon_0-\varepsilon_1)/n$, because $i$ is independent of everything else given $I$.

The balance attacker makes the whole array itself. It takes the total $v$ of $G$ and the message $\mu'$ for $G'$ and $v$, runs $\mathsf{Open}$ with fresh randomness on the pairs of $G$ and $\mu'$, and presents $v$ and the result $\sigma$ for $G'$. On $A$ the verifier runs $\mathsf{Vf}(\mathsf{D}(G),v,\sigma,\mu')$. Since $G$ is independent of the array, it names $n$ honest commitments, and this run rejects with probability at most $\gamma_o$. The pair $(pp,G')$ has the distribution of $(pp,G)$, so $G'$ has a repeated string with probability $\beta$. Hence $`\Pr[A\text{ and the totals differ}]\le\varepsilon_{bal}+\gamma_o+\beta`$.

The hiding attacker picks $G$, $I$ and $i$ first, puts its challenge at $(i,G_i)$, and makes the other entries, which gives the same joint distribution. On $A$ the challenge is in $G$ and not in $G'$, so the attacker assumes that the totals are equal and solves for the bit. Otherwise it guesses at random. It is right with probability at least $`\Pr[A]-\varepsilon_{bal}-\gamma_o-\beta+(1-\Pr[A])/2`$. ∎

**Many challenges.** The factor $n$ pays for guessing where to put the one challenge, but a ledger needs hiding for many commitments at once. So let the attacker submit pairs of bits, and receive a commitment to the first bit of every pair or to the second bit of every pair, as a uniform bit decides. It must guess which, and its count includes the queries made for it. The single pair $(0,1)$ is the game of Section A, so this game asks at least as much of a scheme. A hybrid argument derives it from that game only with a loss of the number of challenges. With the advantage in this game as $`\varepsilon_{hide}`$, the same number of queries and $nB$ challenges give advantage sum at least $(1-\varepsilon_0-\varepsilon_1)/4-(\gamma_o+\beta)/2$.

To see this, submit two independent arrays of $nB$ uniform bits, run the attack of Theorem 4 on the commitments, and let $A'$ be the event that there is no overrun, $G'\ne G$ and $\mathsf{D}^H(G)=\mathsf{D}^H(G')$. On $A'$, test under each array whether the two totals are equal, and guess the array that passes if just one does. In all other cases guess at random.

The unused array is independent of everything else, and a bit that enters just one total can make them equal for at most one of its values. So that array passes with probability at most $1/2$. On $A'$ the guess is therefore right with probability at least $3/4$ if the true totals are equal, and at least $1/4$ if they differ. As above, $`\Pr[A'\text{ and the totals differ}]\le\varepsilon_{bal}+\gamma_o+\beta`$, so $`\varepsilon_{hide}\ge\Pr[A']/4-(\varepsilon_{bal}+\gamma_o+\beta)/2`$.

### Reading every commitment

If the verifier reads every commitment, there is no short state. Hiding does the forgetting instead.

Let a party $x$ commit to a bit $b$, and a partner to $1-b$. By pair hiding, a learner who sees the two commitments and the sum of the two shares cannot tell $b$. So about half the time it imagines that the values were the other way around, and its explanation comes with a false share for $x$. The attacker uses that share with $n$ new partners. (The first partner has to go, or the two false values would cancel.) In the imagined world this payment is honest, so the verifier can catch the lie only if it, or a partner, asks a point at which the two oracles differ. The points that matter are the queries of the imagined $x$ that the learner missed, since their answers were invented.

Stay in the imagined world, and picture a learner for each of the $n$ new partners, watching that partner and $x$. Given $b$, any one of them could simulate the verifier, so the verifier seldom asks a query of $x$ that even one of them misses. The danger therefore lies in the queries that the attacker's learner missed, but that the learners for all the other roles find. A query can be of that kind for only one role, so a typical role has at most about $q/n$ of them. There are roughly $(en)^{q/n}$ ways to choose so few among $q$. So if the attacker tries about that many replacements for its first partner, it is likely to meet one whose learner would miss those same queries. The verifier then probably avoids them too, and accepts. For that search to cost $2^{\lambda}$, the number $q$ must be of order $n\lambda/\log_2 n$.

**Theorem 6 (one-shot additive openings).** Let $z=nq+q_V$, and fix an integer $M\ge 1$ and $t,\zeta>0$. For an integer $0\le s\le q$ and $\xi\in(0,1)$, let $`K=\sum_{i\le s}\binom{q}{i}`$ and $K'=\lceil(K/\xi)\ln(1/\xi)\rceil$. Then there are attackers with $(n+1+2M)q+2q/(t\zeta)+K'(q+q_V)$ queries for which

```math
\varepsilon_{bal}+\eta\ge\frac{1}{2}\Big(1-\frac{\lfloor q/(s+1)\rfloor}{n}-\gamma-2nzt-\frac{q+K'(q+q_V)}{eM}-2\xi-\zeta\Big)-zt.
```

So, asymptotically, $\lambda$-bit security against unlimited computation needs $q=\Omega(n\lambda/\log n)$ when $n\ge 2$, $\gamma\le 0.1$ and $\log_2 z\le\lambda/4$. Some role must make that many queries.

*Proof.* We identify a party with its value and randomness. Party $x$ has role 0 and a uniform bit $b$ as its value, and asks the points $Q_x$. A partner $y$ has a role $i\ge 1$, the value $1-b$ and fresh randomness, and asks the points $Q_y$.

*The learners.* Let $Z_i$ be the randomness for $M$ runs of $`\mathsf{Com}_i(0)`$ and $M$ runs of $`\mathsf{Com}_i(1)`$, which together ask the points $P_i$. Apply Lemma 1 with $Z=(i,Z_i)$, $W=(x,y)$, $m=(cv_x,cv_y,u_x+u_y)$ and $N_A=2q$, and with those $2M$ runs as the first phase. Write $\Lambda_i(y)\supseteq P_i$ for this learner's points, and $C_i(y)=Q_x\setminus\Lambda_i(y)$ for the points of $x$ that it misses.

*Fact.* In an honest tuple $(x,y_1,\ldots,y_n)$, for each $i$, the runs of the other partners and of $\mathsf{V}$ avoid $`(Q_x\cup Q_{y_i})\setminus\Lambda_i(y_i)`$ except with probability $2zt$. This is Lemma 1(4), since those runs are computed from $m$, $b$ and independent randomness.

*The attack.* The balance attacker picks a uniform $j\in[n]$, and runs $x$ and a partner $y_0$ of role $j$, so that $`Q=Q_x\cup Q_{y_0}`$. It learns $L=\Lambda_j(y_0)$ and samples $`W'=(x',y'_0)`$, in which $x'$ has value $b'$ and share $`u_{x'}`$. From the randomness $E$ it makes real partners of value $1-b'$: one $y_i$ for each role $i\ne j$, and $K'$ candidates $y^{(1)},\ldots,y^{(K')}$ for $y_j$. Each candidate gives a tuple $(x,y_1,\ldots,y_n)$, for which it claims $`U=u_{x'}+\sum u_{y_i}`$ and $v=b'+n(1-b')$. It runs $\mathsf{V}^H$ on each tuple, and submits one that is accepted. The true total is $b+n(1-b')$, so it wins if some tuple is accepted and $b'\ne b$.

Below we select one candidate, as a function of $`(c,W',H^{*},E)`$. Let OK be the event that its tuple's run under $`H^{*}`$, meaning the $z$ queries of the partners and of $\mathsf{V}$, accepts and avoids $Q'\setminus L$. That run meets $Q\setminus L$ with probability at most $zt$, and otherwise, on OK, it is also the run under $H$.

Let $\pi=\Pr[b=1\mid c]$. Given $c$, the bit $b$ is independent of OK and $b'$, so $`\Pr[\text{OK},\ b'\ne b\mid c]\ge\Pr[\text{OK}\mid c]\,(1/2-|\pi-1/2|)`$. The hiding attacker computes $c$ and outputs the likelier bit, or guesses at random after an overrun, so $`\eta=\mathbb{E}[\mathbb{1}_{\text{no overrun}}\,|\pi-1/2|]`$. Hence

```math
\varepsilon_{bal}\ge(\Pr[\text{OK}]-\zeta)/2-\eta-zt.
```

It remains to bound $\Pr[\text{OK}]$, which we do in the honest experiment.

*Types.* For the analysis, let $E$ also hold the $Z_i$ with $i\ne j$. Let $`\Gamma=(H,Z_1,\ldots,Z_n,x,j,(y_i)_{i\ne j})`$, which is everything but the parties of role $j$. Given $\Gamma$, the parties $y_0,y^{(1)},\ldots,y^{(K')}$ are independent and identically distributed. Put $`C_{-j}=\bigcup_{i\ne j}C_i(y_i)`$. The *type* of a party $y$ of role $j$ is $`\Delta(y)=C_j(y)\setminus C_{-j}`$, the points of $x$ that its learner alone misses. Call $y$ *good* if, with $y$ in role $j$, four things hold: $\mathsf{V}$ accepts, all $n$ events of the Fact occur, $Q_y\cap Q_x\subseteq P_j$, and $|\Delta(y)|\le s$.

With $y_0$ in role $j$, the tuple is honest and independent of $j$. Its $n$ sets $`C_i\setminus C_{-i}`$ are disjoint subsets of $Q_x$, so at most $\lfloor q/(s+1)\rfloor$ of them have more than $s$ points. With Lemma 3 for the third condition, $y_0$ is therefore good except with probability $\gamma+2nzt+q/(eM)+\lfloor q/(s+1)\rfloor/n$.

Given $\Gamma$, good parties have at most $K$ types. So the types $\Delta$ with $`\Pr[y\text{ good},\ \Delta(y)=\Delta]<\xi/K`$ have total mass below $\xi$. For any other type, some candidate is good and has that type except with probability $(1-\xi/K)^{K'}\le\xi$. We select the first good candidate $y$ with $\Delta(y)=\Delta(y_0)$.

*The selected run avoids $Q\setminus L$.* Since $y$ is good, its run of $\mathsf{V}$ accepts and avoids

```math
C_j(y)\cup C_{-j}=\Delta(y_0)\cup C_{-j}\supseteq Q_x\setminus L.
```

Its own commitment avoids $Q_x\setminus L$ too, as $P_j\subseteq L$. The other partners avoid all of $Q\setminus L$, because $y_0$ is good. That leaves the points of $y_0$. A fixed candidate's commitment and run of $\mathsf{V}$ do not depend on $y_0$ or $Z_j$, so by Lemma 3 they meet $`Q_{y_0}\setminus P_j`$ with probability at most $(q+q_V)/(eM)$. A union bound over the $K'$ candidates gives the theorem's inequality.

For the asymptotic bound take $s=\lceil 2q/n\rceil-1$, $\xi=\zeta=0.02$, $t=\xi/(2nz)$ and $M=\lceil K'(q+q_V)/(e\xi)\rceil$. The right side is at least 0.13, and the cost is $O(Kz^2)$. Also $K\le(en/2)^{2q/n}$, because $`\sum_{i\le s}\binom{q}{i}\le(eq/s')^{s'}`$ for real $s'\in[s,q]$. So security needs $(2q/n)\log_2(en/2)\ge\lambda/2-O(1)$. ∎

The attack claims a total that is off by 1, in either direction. If only one direction counts, the bound holds with $1/4$ in place of $1/2$, and with $\gamma$, $2nzt$ and $\zeta$ doubled. The proof then needs OK together with one value of $b'$, and it bounds the other terms in the bracket for each value of the bit. That costs about one bit of security, and leaves the asymptotic form as it is.

### One more message

Theorem 6 depends on the parties falling silent. If each can answer one challenge afterward, its queries need not grow with $n$. Each party hides its value in a random polynomial of degree at most $t$, and commits to many evaluations of it. Once the sum of the polynomials is public, a hash picks a *watch list* of $t$ positions at which everyone opens. Any $t$ evaluations reveal nothing about a value, and a false sum can agree with the true one on at most one such list.

**Proposition 7 (one more message evades Theorem 6).** Let $\mathbb{F}$ be a finite field that holds the values, let $[m]$ name distinct nonzero elements of it, and let $`t<m`$. Let $H_1,H_2,H_3$ be independent oracles, of which the first two output $h$ bits and the third a uniform $t$-subset of $[m]$. A long input to $H_2$ or $H_3$ counts as one query.

- $`\mathsf{Com}_i(v)`$ picks a uniform polynomial $f_i$ of degree at most $t$ with $f_i(0)=v$, and a salt $`s_{i,a}`$ of $\sigma$ bits for each $a\in[m]$. Its *leaves* are $`y_{i,a}=H_1(i,a,f_i(a),s_{i,a})`$. It outputs $`cv_i=H_2(i,y_{i,1},\ldots,y_{i,m})`$ and the share $u_i=f_i$. So $q=m+1$.
- Once $U=\sum u_i$ is public, the watch list is $A=H_3(cv_0,\ldots,cv_n,U)$. Party $i$ sends its second message, just once: $`(f_i(a),s_{i,a})`$ for $a\in A$, and $`y_{i,a}`$ for $a\notin A$.
- The verifier recomputes $A$ and every $cv_i$. It checks that $\deg U\le t$, that $U(0)$ is the claimed total, and that the opened values sum to $U(a)$ for each $a\in A$.

Honest runs are always accepted. In the balance game the attacker shows each role's polynomial and salts, and chooses $U$, the total and the second messages. An attacker with $T$ classical queries has

```math
\varepsilon_{bal}\le\frac{T+1}{\binom{m}{t}}+\frac{T^{\prime 2}}{2^{h+1}},\qquad\text{where }T'=T+(n+1)(m+t+2)+1.
```

In pair hiding it has $\eta\le T/2^{\sigma}$, even if it also sees both parties' second messages for one common $t$-subset $A$ of its choice.

*Proof.* For balance, let the game recompute the commitments from the randomness shown and then run the verifier, which makes $T'$ queries in all. Call a fresh answer a *hit* in two cases: if it comes from $H_1(i,a,\cdot)$ and equals an earlier such answer or the $a$-th leaf in an earlier query $H_2(i,\cdot)$; and if it comes from $H_2(i,\cdot)$ and equals an earlier such answer or the $i$-th commitment in an earlier query to $H_3$. Each earlier query offers at most one target, so a hit has probability at most $T^{\prime 2}/2^{h+1}$.

Suppose that there is no hit. When the verifier's point of $H_3$ is first asked, each $cv_i$ already has a unique preimage in the transcript, and so does each of its leaves. So the earlier transcript fixes $f_i$ on $[m]$, and the opened values are $f_i(a)$. If the total is false, $U-\sum f_i$ has degree at most $t$ and is nonzero at 0. It then has at most $t$ roots, so at most one watch list passes, and that list is fixed before $H_3$ answers. At most $T+1$ points of $H_3$ are asked.

For hiding, replace both parties' leaves by uniform strings, and define $H_1$ at a leaf's point only when the leaf is opened. The two games agree until the attacker asks $`H_1(i,a,\cdot,s_{i,a})`$ for an unopened leaf. In the new game that salt is independent of the view, so this has probability at most $T/2^{\sigma}$. There $S=f_0+f_j$ is uniform subject to $S(0)=1$ and independent of $(b,f_0)$, and $A$ depends only on $S$ and independent randomness. For either $b$, the values of $f_0$ on $A$ are uniform in $\mathbb{F}^t$, by interpolation, and $f_j=S-f_0$. So the view is independent of $b$. ∎

The parties must agree on $A$, since two different lists would reveal $f_0$ at more than $t$ positions, and hence $b$. As in Theorem 6, roles are fixed when committing, and $U$ has to be formed without revealing the shares. Balance relies on the ideal well-formedness proof for the degree of each $f_i$, and the cost of a real one is not counted in $q$.

Totals are compared in $\mathbb{F}$, so for amounts of money its characteristic must be large enough that a sum of range-checked amounts does not wrap. For 4,096 parties and signed amounts up to [$\mathsf{MAX}$](../../conventions.md#working-values), a prime just below $2^{64}$ is enough.

## F. The figures

In [our working values](../../conventions.md), one proof covers at most 8,191 published values, and an action publishes two. So we take $n=8190$ elements of 255 bits for a set, and $n=4095$ terms for the largest sum, leaving out the fee cap.

A length is *ruled out* at $\lambda$ bits if an attacker with $T$ queries and unlimited computation has advantage above $T/2^{\lambda}$. For commitments we use half the advantage sum, which one of the two attackers must reach. We take $\lambda=128$ unless we say otherwise, and treat the errors $\gamma,\gamma_o,\beta$ as negligible beside the advantage, and $q_O$ as negligible beside $T$. A quantum attacker can run the same attacks, so these lengths are ruled out for the same level of quantum security too. For digests of multisets, Theorem 4 of [our bounds for canonical set digests](canonical-set-digests.md) gives a minimum length against quantum queries and unlimited computation.

The script [bounds.py](../../code/sets/mergeable-digest-barriers/bounds.py) searches a grid of parameters, so a threshold is what our proofs give on that grid. A second script, [exact.py](../../code/sets/mergeable-digest-barriers/exact.py), repeats the figures for Theorems 4 to 6 in 60-digit arithmetic, and computes the birthday search below. A third, [variants.py](../../code/sets/mergeable-digest-barriers/variants.py), has the figures for many challenges, for terms of several kinds and for a false total in one direction, and the sizes and hash calls of Proposition 7.

### Set digests

Here the schemes have no setup, so $N_0=0$.

**Merging without queries.** By Theorem 1(a), 257 singleton digests and unlimited computation give a collision in a 32-byte digest. With one query per singleton, the pigeonhole argument reaches 119 kB just below $Q=2^{128}$. Part (b) reaches 198 kB at $Q=2^{127}$, with $\kappa=193.8$ and a universe of $2^{213}$ elements, and loses 2.05 kB for each doubling of $q$. The list itself takes $\log_2\binom{2^{255}}{8190}$ bits, or 249 kB.

**Theorems 2 and 3.** Since $\log_2\binom{8190}{4095}=8183.17$, the forged union succeeds with probability at least 0.2 for states of up to 8,182 bits, or 1,022 bytes. It takes about $2^{34}$ queries at $N=2^{14}$. Against a perfect 32-byte merge scheme, Theorem 3 succeeds with probability 0.47 in $2^{55.7}q^2$ queries, at $(w,k,a,b)=(9,910,37,29)$, $t=2^{-48.5}/q$ and $\zeta=1/8$. Both costs are only quadratic in the scheme's queries. At $N=2^{47}$, where our parameters for Theorem 4 no longer rule out 32 bytes, the forged union still does, with $2^{100.1}$ queries. So does the collision for a perfect merge scheme, with $q=N/2n\approx 2^{33}$ and $2^{121.7}$ queries.

**Theorem 4.** Let $N=2^{14}$, which is one query per singleton and merge. Against a 32-byte state, two candidates per position and a small part of about 283 elements are enough: $(B,r,\delta,\theta)=(2,3.4,0.57,0.0346)$. Take $M_2=\lceil(\delta/e)(2N)^{1/\delta}\rceil$, and $M_1,t,\zeta$ as in Corollary 4. Then $2^{42.4}$ queries and unlimited computation find a collision with probability at least 0.41.

To reach the longest state we spend the whole budget. Put $g=1-\varepsilon_1$, choose $M_2$ so that the last term of $\varepsilon_0$ is $g/(1+\delta)$, and make each of the terms in $M_1$, $t$ and $\zeta$ equal to $g\delta/50$. Then $(B,r,\delta,\theta)=(1125,1.39,0.1238,0.2159)$ rules out 17,317 bits, or 2,164 bytes, with $T=2^{124.636}$ and success probability 0.09718, just above $T/2^{128}$. The same search gives the longest state ruled out, in bytes, for other $N$ and for $\lambda=192$.

| $\log_2 N$ | 14 | 15 | 16 | 20 | 24 | 28 | 32 | 40 | 46 | 47 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $\lambda=128$ | 2,164 | 1,908 | 1,688 | 1,058 | 675 | 429 | 269 | 93 | 33 | 27 |
| $\lambda=192$ | 4,199 | 3,785 | 3,425 | 2,370 | 1,698 | 1,241 | 917 | 504 | 319 | 294 |

### Sums

Here a commitment costs $q=256$ queries, and partial and final sums have the same length $\ell$.

**Adding without queries.** With opening error 0, Theorem 1(c) gives advantage sum $1/4$ from $`Q=2m^{*}`$ commitments. For a 32-byte sum, $Q$ is $2^{129.5}$ at 2 terms, $2^{87.2}$ at 3 and $2^{53.6}$ at 5. So, against unlimited computation, 32 bytes are ruled out from 3 terms on. At 5 terms, $Q=2^{116.9}$ rules out 572 bits, or 71 bytes.

**Many terms.** For a 32-byte sum of 4,095 terms with $N=2^{13}$, the first bound of Theorem 5 gives advantage sum 0.20 from $2^{58}$ queries and unlimited computation. The parameters are $(B,r,\delta,\theta)=(32,1.9,0.341,0.0462)$, $M_1=37(N_0+N)$ and $M_2=\lceil(\delta/e)(10N)^{1/\delta}\rceil$, with $t,\zeta$ as in Corollary 4.

To rule out more bytes we use the second bound, and choose parameters as for the longest state. For 4,095 terms and two queries per term, $(B,r,\delta,\theta)=(801,1.4,0.1301,0.2095)$ rules out 7,899 bits, or 987 bytes, with $T=2^{110.7}$ and advantage sum $2^{-16.3}$. The same bound gives the number of terms from which a 32-byte sum is ruled out, against unlimited computation. A scheme of larger capacity can be used on fewer terms, so it is ruled out too, if its queries on those terms stay within the same number per term.

| Queries per term, $N/n$ | 2 | 16 | 256 | 4,096 | 65,536 |
| --- | --- | --- | --- | --- | --- |
| Terms $n$ | 48 | 94 | 186 | 345 | 639 |

These figures are for hiding with one challenge. Now allow many challenges (Section E), at two queries per term. For 4,095 terms, $(B,r,\delta,\theta)=(1771,1.37,0.1175,0.2201)$ rules out 9,330 bits, or 1,166 bytes, with $T=2^{121.5}$, advantage sum 0.022 and $2^{22.8}$ challenges. A 32-byte sum is then ruled out from 45 terms on, with $2^{25.5}$ challenges.

**Few terms.** At two queries per term, Theorem 5 rules out only 85 bits for 5 terms, and 131 bits for 16. A birthday search does better. Let $\ell\ge 12$ and let the opening error be 0. Make the array of Theorem 5 with $B=\lceil 2^{(\ell+3)/n}\rceil$, let $\beta'$ be the probability of a repeated string in it, and run $\mathsf{D}$ on $R=\lceil 2^{\ell/2+1}\rceil+1$ uniform vectors. Two of the sums agree with probability at least $1-e^{-2}$, and two of the vectors with probability at most $R^2/(2B^n)\le 0.26$. If the first colliding vectors are distinct, an independent uniform entry of the array lies in just one of them with probability at least $2/(nB)$. So the argument of Theorem 1(c) gives advantage sum $(0.6-\beta')/(nB)$ with $RN+nBq+q_O$ queries. For negligible $\beta'$, this rules out 170 bits, or 21 bytes, for 5 terms, and 206 bits for 16.

Guessing the entry costs a factor of about $2^{36}$ at 5 terms. With many challenges there is no guess, and the advantage sum is $(0.6-\beta')/4$. That rules out 239 bits, or 29 bytes, for 5 terms, with $2^{50.7}$ challenges. The search never reaches 256 bits, where $R$ alone exceeds $2^{128}$.

### Additive openings

**One message.** Let the verifier make as many queries as all the parties together, $q_V=(n+1)q$. In Theorem 6 put $g=1-\lfloor q/(s+1)\rfloor/n$, and take $\xi=g/6$, $\zeta=g/1000$, $t=g/(2000(n+1)z)$ and $M=\lceil 3(q+K'(q+q_V))/(eg)\rceil$. This rules out the following numbers of queries per party, with advantage sums from 0.006 to 0.17. For a few parties it excludes nothing practical.

| Parties, $n+1$ | 2 | 4 | 5 | 16 | 64 | 512 | 4,095 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Largest $q$ ruled out | 104 | 110 | 123 | 254 | 731 | 3,935 | 23,020 |
| Parameter $s$ | 104 | 36 | 30 | 16 | 11 | 7 | 5 |

If only one direction of a false total counts (Section E), each $q$ falls by less than 2%.

**Two messages.** Proposition 7 needs only $q=134$ for any of these numbers of parties, given the ideal well-formedness proof. Take $m=133$, $t=66$, $h=\sigma=256$ and a 128-bit field, so that $\binom{m}{t}\approx 2^{129.1}$. For $n\le 4095$ the balance bound is below $T/2^{128}$ at $T=1$ and at $T=2^{128}$, and it is convex in $T$, so the scheme has 128-bit security against classical queries. A commitment has 32 bytes, each party's second message 5,312 bytes, and the sum $U$ 1,072 bytes. The size of the field enters neither bound, and a 64-bit field gives 4,784 and 536 bytes.

The verifier makes 67 queries per party, and one to $H_3$. A party that computes the watch list itself also makes that query. In [hash calls](../../conventions.md#hashes) of BLAKE3, committing takes 204, and the verifier spends 137 per party. The input of $H_3$ holds every commitment, so in calls its cost does grow with $n$, to about 2,200 for 4,095 parties.

A hash gives bits, and $H_3$ must give a subset. Reducing an $h$-bit hash modulo $\binom{m}{t}$ adds $(T+1)2^{-h}$ to the balance bound, and the total stays below $T/2^{128}$. The hiding bound is for one pair. With $k$ commitments in each role a query can hit $k$ salts, so the bound becomes $kT/2^{\sigma}$, where $T$ also counts the honest leaves. The 256-bit salts leave room for that.

The proof covers classical queries only. The values above meet [profile P1](../../conventions.md#profiles-p1-and-p2), and a quantum search for a watch list that passes takes about $2^{64}$ queries. Profile P2 is met by $m=261$, $t=130$ and $h=384$, with the same salts and the 128-bit field. Then $q=262$, a commitment has 48 bytes, each second message 12,528 bytes and $U$ 2,096.

## G. Open questions

How long must the state really be when merging makes queries? For 8,190 elements and one query per singleton and merge, 128-bit security against unlimited computation needs more than 2,164 bytes, and the list's 249 kB are enough. At the $(B,r,\delta)$ behind the 2,164 bytes, Lemma 2 has little more to give. It allows $\theta=0.2159$, and [test functions with two values](../../code/sets/mergeable-digest-barriers/bounds.py) show that the one-coordinate inequality in its proof fails beyond $\theta=0.2484$.

And can a random oracle alone give a secure 32-byte sum of a few terms, if adding makes queries? At two queries per term our bound starts at 48 terms, or 45 with many challenges, and an ordinary payment has only 5.
