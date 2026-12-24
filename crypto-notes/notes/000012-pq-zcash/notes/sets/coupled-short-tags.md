# Coupled short tags: an existence proof for a set digest that opens in 65 hash calls

A proof in Tachyon has to show that a whole set of *tachygrams*, the values that payments publish, is the set behind a 32-byte digest that somebody else made. Its proof system, Ragu, does this by scaling curve points ([Chapter 5](../../05-sets.md) has the background). With hashes, the natural measure of cost is the number of hash calls that the circuit must prove. Rehashing a set of 8,192 elements takes 4,096 calls, at two elements per call beside the chaining value. Putting an error-correcting encoding of the set under a Merkle tree, and opening about twenty paths, takes roughly 200. Is a cost like that forced?

Not if hash calls are all that we count. We give a digest in the random-oracle model that, with a 16-bit proof of work, can be tied to its set in 65 calls, or in 72 against quantum queries. We also show that a natural class of verifiers, which includes ours, then needs at least 34.

This is an existence result. The digest relies on a random table with more than $2^{2^{21}}$ rows, which cannot be sampled, stored or evaluated, and we know no explicit replacement. The result shows that a lower bound which counts only these calls cannot justify the cost of trees, and it isolates one property that would make an explicit table safe to use.

## The idea

Start with one layer of hashes over an encoding, as [Maurer and Tessaro](https://eprint.iacr.org/2007/229) do to extend the domain of a random function. A public *code*, our random table, stretches the set into many 768-bit inputs, and each input is hashed to a *tag*. Different sets give mostly different inputs, so a verifier who knows the tags can test a claimed set by recomputing a few of them at random. Each check is a single call, with no path to climb. The tags can also be very short, since a wrong input matches a 10-bit tag only about once in a thousand tries.

There are far too many tags to serve as a digest. So we hash them in turn, in a series of layers that we call *strata*, and at the end the code maps the set and all the tags to one 768-bit value $v$. The 65-call digest has 63 strata, which shrink from 12,417 tags of 10 bits down to single long tags. The prover commits to the set and the tags, which together form a *transcript*. The verifier then checks that the transcript maps to $v$, and recomputes one random tag in each stratum.

One check per stratum seems much too little. If each stratum saw only the one before, and $v$ only the last, a forger could put the honest tags on top of another set, and only the first check would have a chance to catch it. So we *couple* the strata: every input depends on the set and on all earlier tags. A change anywhere now scrambles every later input, and a forger can never rejoin the honest computation.

Follow a forger who wants to reach $v$ from another set, with unlimited time but only $2^{128}$ hash queries. It has to search through some $2^{768}$ transcripts to hit $v$, and cannot afford to hash them all. What it can do is look for transcripts whose inputs happen to be among those that it has already hashed. Its search then works like a budget, kept in bits:

- A tag that it allows to be false can take any value, and so *earns* as many bits as it is long.
- A tag that it makes true by searching *costs* at least $768-128=640$ bits, because the input has to land on one of its queries.
- At the end it needs 768 bits in hand to hit $v$.

With 10-bit tags, it takes 64 lies to pay for one truth.

The forger may hash honestly for a while and begin its search at any stratum. Suppose that it begins at the one with 1,024 tags of 10 bits. Lying about all of them earns 10,240 bits, which buy at most 16 true tags, but the next stratum has 891. So that stratum is almost all false too, as are the strata of 776 and 676 tags after it, and so on until they become small enough to afford. In each of these the verifier's one check will very probably find a lie.

Beginning elsewhere is no better. Varying the set itself earns $2^{21}$ bits, which buy about 3,300 true tags out of 152,519. At the other end, the last four strata are single tags, so a lie there is always checked. We choose the sizes so that, wherever the forger begins, it passes all the checks with probability below $2^{-112}$. Sixteen bits of *grinding*, a proof of work that makes each draw of the positions cost $2^{16}$ queries on average, bring that to $2^{-128}$ per query.

A prover who makes the digest itself has more freedom, since it can prepare several sets together before it settles on $v$. The budget then confines it only to a list of candidates. We single one out with a *pin*: hash $v$ to a random point $z$, read the set as a polynomial, and hash its value at $z$ into the digest. Two sets on the list almost never agree at $z$. These two calls bring the 63 checks to 65.

## Results

We call a proof that a set belongs to a digest a *link*. An attacker has unlimited time and makes $T$ queries. It wins if it links one 256-bit digest to two sets, or links the honest digest of a set of its choice to another set. For 8,192 elements and 16 grinding bits, and for all but a $2^{-2^{63}}$ fraction of codes, it wins with probability at most

- $`0.69\,T/2^{128}+T^2/2^{257}`$ at 65 calls, if its queries are classical (Theorem 2);
- $6(T+1)^2/2^{128}$ at 72 calls, if they are quantum (Theorem 3).

If the set is fixed in advance and its digest is honest, then no pin is needed and a 128-bit digest is enough. In that case 59 calls give a classical bound of $`1.54\,T/2^{128}`$, averaged over codes (Theorem 1).

The table gives the calls per link with 16 grinding bits, and in parentheses with none. We compute them in floating point, for the parameters of Section G. The trees are chosen to take comparable work to build: they have 224,000 to 350,000 nodes, against about 153,000 tags in the 65-call digest. Their bounds are in Proposition 2, where those with 128-bit nodes have an extra term $T/2^{128}$, as our 128-bit digest does. Larger trees are cheaper to open (Section G).

| Setting | This digest, classical | This digest, quantum | Merkle trees, classical |
| --- | --- | --- | --- |
| Fixed set, honest 128-bit digest | 59 (66) | 67 | 111 (126) |
| Chosen set, honest digest | 65 (72) | 72 | 177 (201), or 148 (169) with a key and 128-bit nodes |
| Digest made by the prover | 65 (72) | 72 | 179 (203) with a random code, 212 (238) with an explicit one |

In the other direction, take any 256-bit digest of a random set of this size, made with calls that each have at most 768 bits of variable input and 512 of output. Suppose that its verifier, like ours, always accepts an honest link, and checks only one independent, uniformly random call in each of several fixed, disjoint strata. Classical security $T/2^{128}$ then needs at least 34 strata with 16 grinding bits, or 37 with none (Theorem 5). Sections F and G give the full conditions, which include limits on the honest parties' work and that a forger can try many nonces. The bound does not cover trees.

These counts include only the verifier's calls to the digest's own hashes. They leave out committing to the transcript and hashing it to choose the positions, because we presume that the link sits inside a larger proof, which commits to its witness anyway. The trees get the same allowance. Evaluating the code and the pin's polynomial is also left out. So are the calls outside the circuit, about 153,000 for whoever makes, links or recomputes the 65-call digest. Section G discusses these other costs.

## A. Construction and games

**Shape.** An *object* is a string $`S\in\{0,1\}^k`$. A set of $n$ elements becomes an object as its sorted list of 256-bit words, so that $k=256n$.

A *shape* fixes $k$, the length $b$ of a hash input, the length $\ell$ of the final value $v$, the number $g$ of grinding bits and the number $q$ of strata. Stratum $j=1,\ldots,q$ has $N_j$ *points*, and each point carries a tag of $\tau_j\ge 1$ bits. Put $N=\sum_jN_j$ and $`\tau_{\mathrm{max}}=\max_j\tau_j`$, and assume that $\ell\le\min(k,7N)$.

A *transcript* is $u=(S,y_1,\ldots,y_q)$, where $`y_j=(y_{j,i})_{i\le N_j}`$ lists the tags of stratum $j$. Its *prefixes* are $u_0=S$ and $`u_j=(u_{j-1},y_j)`$. A transcript has no other bits, so any padding must be forced to zero. A free bit would add to the forger's budget.

**Code.** The *code* is a public family of functions $`E_{j,i}`$ from prefixes $`u_{j-1}`$ to $b$ bits, together with a function $D$ from transcripts to $\ell$ bits. It is fixed independently of the oracles, and all parties evaluate it for free. In a *uniform code*, all values are independent and uniform, which makes it a table with more than $2^k$ rows.

**Oracles.** Every oracle below is an independent, uniformly random function. To get them from one hash function, each input carries an *address* that names the code, the shape, $n$ and the oracle. A *call* is one query with at most $b=768$ bits beside the address.

Point $(j,i)$ has its own *tag oracle* $`H_{j,i}`$ from $b$ to $\tau_j$ bits. The point, and its tag, are *true* in $u$ if

```math
H_{j,i}(E_{j,i}(u_{j-1}))=y_{j,i},
```

and *false* otherwise. Let $\mathrm{pass}(u)$ be the product over the strata of their fractions of true points. This is the probability that $u$ survives one random check in each stratum. The *honest transcript* $`u^{*}(S)`$ is the one in which every point is true, and it is computed stratum by stratum with $N$ calls.

**Two ways to finish.** Put $v=D(u)$. We turn it into a digest $\mathrm{dig}(u)$ in one of two ways.

- *Short digest.* Here $\ell=128+640M$, and a chain of $M$ oracles with 128-bit outputs absorbs $v$. The first takes 768 bits, and each of the others takes the previous output and 640 more. The last output is $\mathrm{dig}(u)$.
- *Pinned digest.* Here $\ell=768$ and 512 divides $k$. An oracle with 512-bit outputs gives $z=H^z(v)\in\mathrm{GF}(2^{512})$. Let $c$ be the first 256 bits of $z$, and let $S(z)$ be the value at $z$ of the polynomial whose coefficients are the $k/512$ blocks of $S$. Then $\mathrm{dig}(u)=H^d(c,S(z))$, which has 256 bits.

The digest of an object is $`\mathrm{Dig}(S)=\mathrm{dig}(u^{*}(S))`$.

**Link.** A link to $d$ for $S'$ consists of a transcript $u'$ that starts with $S'$, and a nonce. A challenge oracle $G$, asked at $(d,u',\text{nonce})$, returns a grinding test that passes with probability $2^{-g}$, and independent uniform positions $i_j\le N_j$. The verifier accepts if the test passes, the $q$ points $(j,i_j)$ are true in $u'$, and $\mathrm{dig}(u')=d$. The honest transcript is accepted under every nonce that passes the test.

The verifier makes $q+M$ calls for a short digest and $q+2$ for a pinned one. Its one query to $G$ contains the whole transcript and is not counted as a call. In a proof system, $u'$ would be part of the committed witness, and an online extractor would have to recover it before our theorems applied.

**Games.** The attacker knows the code, has unlimited time and is charged for its queries. Their number $T$ includes those that the verifier makes on the attacker's output.

- *Fixed game.* $S$ is fixed, or drawn independently of the code and the oracles. The attacker gets $S$ and $`u^{*}(S)`$, and wins with an accepted link to $\mathrm{Dig}(S)$ for some $S'\ne S$.
- *Binding game.* The attacker wins with accepted links to one $d$ for two different objects. It also wins with an object $S$ and an accepted link to $\mathrm{Dig}(S)$ for some $S'\ne S$, and then $T$ includes the evaluation of $\mathrm{Dig}(S)$.

## B. Few transcripts are tight

The proof sorts transcripts by whether the budget could pay for the points that the attacker knows to be true. If it could, the transcript is *loose*. There may be a vast number of these, but they rarely pass. If it could not, the transcript is *tight*, and we show here that few tight transcripts share any one value $v$. This is a property of the code alone, which holds whatever the oracles answer.

Fix a cap $\bar{T}$ on the number of queries, an integer with $N\le\bar{T}\le 2^b$. A *query log* is a set of at most $\bar{T}$ entries $(j,i,x,y)$, read as "$`H_{j,i}(x)=y`$", with at most one $y$ for each $(j,i,x)$. A *tally* is a vector $m=(m_j)$ with $0\le m_j\le N_j$, which will count the points of each stratum that the log shows to be true. Put

```math
e_j(m_j)=\min\left(N_j\tau_j,\ (N_j-m_j)\tau_j+\log_2\binom{N_j}{m_j}\right),\qquad f_j(m_j)=(N_j-m_j)\tau_j+\log_2\binom{\bar{T}}{m_j}-m_jb.
```

The first is what the forger earns in the stratum where its search begins. The inputs there are already fixed, so true tags cost nothing. The second is its net gain in a later stratum, where it earns the free tags and a choice of $m_j$ log entries, and pays $b$ bits to hit each entry's input. For each *level* $a=0,\ldots,q$ at which the search may begin, with $e_0=k$ and $N_0=0$, the final balance is

```math
\Phi_a(m)=e_a(m_a)+\sum_{j>a}f_j(m_j)+\sum_{j\ge a}\log_2(N_j+1)-\ell.
```

The third term allows for the choice of the tally itself.

Section C will stop the attacker at the moment when a transcript turns tight. To keep one lucky answer of 256 bits from carrying it far past that moment, we will reveal answers one bit at a time, and so we need states between tallies. A *state* is either a tally $m$, or a tally with a *partial point* $(j_0,i_0)$ and a length $`0\le r<\tau`$, where $`\tau=\tau_{j_0}`$ and $`m_{j_0}<N_{j_0}`$. Write $(m,r)$ for the latter, and $m^{+}$ for $m$ with $`m_{j_0}`$ raised by one. The balance $\Phi_a(m,r)$ is $\Phi_a(m)$ with this change:

- if $j_0>a$, the term $`f_{j_0}(m_{j_0})`$ becomes $`f_{j_0}(m_{j_0}+1)+\tau-r`$;
- if $j_0=a$, the term $e_a(m_a)$ becomes $\min(e_a(m_a),e_a(m_a+1)+\tau)-r$;
- if $`j_0<a`$, nothing changes.

A transcript *has* a state in a log if some $m_j$ of its points in each stratum $j$ appear in the log with their input and tag. The partial point, if there is one, must be a further point whose input appears in the log with an answer that agrees with its tag in the first $r$ bits.

A state is *loose at* $a$ if $\Phi_a>-60$. It is *loose* if it is loose at some level, and *tight* otherwise. The zero tally is loose at level 0, because $k\ge\ell$.

**Lemma 1 (monotonicity).** (a) $\Phi_a(m)$ does not increase with any $m_j$. Moreover, for $j_0\ge a$: (b) $\Phi_a(m)\ge\Phi_a(m,r)+r$; (c) $\Phi_a(m^{+})\ge\Phi_a(m,r)-(\tau-r)$; (d) $\Phi_a(m,r+1)=\Phi_a(m,r)-1$.

*Proof.* Since $\bar{T}\le 2^b$, we have $f_j(s+1)-f_j(s)=-\tau_j-b+\log_2\frac{\bar{T}-s}{s+1}\le-\tau_j$. The second argument of the minimum in $e_j$ is concave in $m_j$ and equals $N_j\tau_j$ at 0, so it decreases from the point where it falls below $N_j\tau_j$. This gives (a), and (b) for $j_0>a$. The other cases are read off the definitions. ∎

Put

```math
\eta=\log_2\Big((q+1)\Big(1+\sum_jN_j\tau_j\Big)\Big),\qquad\Lambda=\bar{T}\left\lceil\frac{b+\tau_{\mathrm{max}}+\log_2N+8}{60-\eta}\right\rceil,
```

and assume that $`\eta<60`$. A code is *good* on a set of objects if, for every $v$ and every query log, fewer than $\Lambda$ transcripts $u$ that start in the set have both $D(u)=v$ and a tight state in the log. For the 65-call shape, $\bar{T}=2^{128}$ and $\Lambda=32\bar{T}$. That is a long list, but a pin in a 512-bit field can tell its objects apart.

**Lemma 2 (list bound).** A uniform code is good on any given set of objects, except with probability $2^{-\bar{T}}$. Whether it is good there depends only on its values at prefixes that start in the set.

*Proof.* The plan is to show that each further tight transcript is so unlikely that $\Lambda$ of them are too rare to occur for any log at all. Extending a log keeps every state, so it suffices to consider logs of exactly $\bar{T}$ entries. There are at most $`2^{\ell+\bar{T}(b+\tau_{\mathrm{max}}+\log_2N)}`$ pairs of a value $v$ and such a log. Fix one, and call $u$ *listed* if it starts in the set, $D(u)=v$ and $u$ has a tight state. Fix distinct transcripts $u^1,\ldots,u^{s-1}$, and condition on the values of the code at all their prefixes. We claim that the expected number of other listed $u$ is at most $s2^{\eta-60}$.

Let $a$ be the level at which $u$ branches off, the least for which $u_a$ is not a prefix of an earlier transcript. There are at most $2^{\eta}$ choices of $a$ and of the partial point with its length (or of none), and at most $s$ choices of $`u_{a-1}`$. There are $`\prod_{j\ge a}(N_j+1)`$ choices of $`(m_j)_{j\ge a}`$, of which only those with $\Phi_a\le-60$ count. Fix all of these, and count the ways to continue.

- *At level $a$.* For $a=0$ there are at most $2^k$ objects. For $a\ge 1$ the conditioning fixes the inputs of stratum $a$, so the log fixes the tag of a logged point once the point is named, and $y_a$ has at most $2^{e_a(m_a)}$ values. If the partial point is in stratum $a$, then $y_a$ has at most $2^{-r}\min(2^{N_a\tau},\binom{N_a-1}{m_a}2^{(N_a-m_a)\tau})$ values, and $\binom{N_a-1}{m_a}\le\min(\binom{N_a}{m_a},\binom{N_a}{m_a+1})$ gives the changed term.
- *In a stratum $j>a$.* Choose $m_j$ log entries, which fix positions, tags and required inputs, and choose the other tags freely. The prefix $`u_{j-1}`$ is new, so the $m_j$ equations on $`E_{j,i}(u_{j-1})`$ hold with probability $2^{-bm_j}$. Together these give the factor $2^{f_j(m_j)}$. If the partial point is here, choose $m_j+1$ entries and leave $\tau-r$ more bits free.
- *At the end.* $D(u)=v$ holds with probability $2^{-\ell}$.

All these values of the code are at distinct and fresh places, so they are independent. Each choice of tally therefore contributes at most $`2^{\Phi_a}/\prod_{j\ge a}(N_j+1)`$, which proves the claim.

The conditioning also decides whether $u^1,\ldots,u^{s-1}$ are listed. So, by induction on $s$, the expected number of ordered $\Lambda$-tuples of distinct listed transcripts is at most $`\Lambda!\,2^{-(60-\eta)\Lambda}`$. Divide by $\Lambda!$ and take a union bound over the pairs. The result is at most $2^{\ell-8\bar{T}}\le 2^{-\bar{T}}$, as $\ell\le 7N\le 7\bar{T}$. ∎

## C. Loose transcripts rarely pass

A tally counts only the points that are known to be true. A point that nobody has asked about may still be true by luck, with probability $2^{-\tau_j}$, and with short tags this happens often. An attacker can also try a great many transcripts in the hope that one is unusually lucky. To bound the luckiest, we use a high moment of $\mathrm{pass}(u)$.

Let the $B_j$ be independent binomial variables, with $N_j-m_j$ trials of success probability $2^{-\tau_j}$. For $`0<\nu\le 3/4`$ and $\mu\ge 0$, put

```math
\mathcal{M}_a(m)=\prod_{j\ge\max(a,1)}\mathbb{E}\left[\left(\frac{m_j+B_j}{N_j}\right)^{1/\nu}\right],\qquad\Psi_a(\mu,\nu)=\min_m\left[-\nu\log_2\mathcal{M}_a(m)-\mu(\Phi_a(m)+61)\right].
```

Here $`\mathcal{M}_a`$ is the moment of order $1/\nu$ for the strata from level $a$ on, and $\mu$ is a Lagrange multiplier for the budget. Every tally with $\Phi_a(m)\ge-61$ has $`\mathcal{M}_a(m)\le 2^{-\Psi_a/\nu}`$. The multiplier makes this easy to compute, because the minimum over $m$ splits into one minimum per stratum. For any finite grid $\Gamma$ of pairs $(\mu,\nu)$, put

```math
\beta(L)=\min_a\max_{(\mu,\nu)\in\Gamma}\left[\Psi_a(\mu,\nu)-L\nu+\log_2(1-\nu)\right].
```

Roughly, this is the number of bits of security that the checks provide against the luckiest of $2^{L-1}$ loose transcripts. The 65-call shape has $\beta(263)=113.15$, as [classical.py](../../code/sets/coupled-short-tags/classical.py) computes.

To make that precise, fix the code and let an algorithm ask at most $\bar{T}$ distinct tag queries. Split each query into steps: first it is *asked*, and then the bits of its answer are revealed one by one. A query concerns at most one point of any transcript $u$. The *current state* of $u$ counts its true points whose answers are fully revealed. Its partial point is the point under way, if the query is at that point's input in $u$ and the $`r<\tau`$ bits revealed so far match its tag. Once the answer is complete, $u$ has each state that it passed through, in that log and in all later ones.

We will single out transcripts just as they stop being loose, or sooner. An *index* is a stopping time together with a transcript $u$ that the algorithm's view at that time determines. We require that the current state of $u$ was loose before the last step, or that it is loose and no query is under way.

**Lemma 3 (luck).** Given at most $2^{L-1}$ indices, let $X$ be the largest $\mathrm{pass}(u)$ of an indexed $u$, or 0 if there is none, and let $\beta=\beta(L)$. Then

```math
\Pr[X\ge x]\le\sup_{0<\nu\le 3/4}\left(\frac{(1-\nu)2^{-\beta}}{x}\right)^{1/\nu}\qquad\text{and}\qquad\mathbb{E}X\le\left(1+\frac{\ln 4}{\mathrm{e}}\right)2^{-\beta}<1.51\cdot 2^{-\beta}.
```

*Proof.* Condition on the view at an index, and let $a$ be a level at which the state was loose. If the last step asked a point of $u$, then nothing about its answer is known yet, so we drop the partial point, and the state $m$ has $\Phi_a>-60$. If the last step revealed a bit, the new state has $\Phi_a>-61$, by Lemma 1(d) or (c) for a match and by (b) for a mismatch. All unrevealed bits are uniform, and the tags of $u$ are fixed. Take the pair $(\mu,\nu)$ that attains the maximum for level $a$, write $\Psi=\Psi_a(\mu,\nu)$, and bound the factors of the strata below $a$ by 1.

Suppose that there is no partial point in a stratum $j_0\ge a$. Then the numbers of true points are independent and dominated by $m_j+B_j$, so $`\mathbb{E}\,\mathrm{pass}^{1/\nu}\le\mathcal{M}_a(m)\le 2^{-\Psi/\nu}`$.

If there is such a point, it is true with probability $2^{-(\tau-r)}$, and so

```math
\mathbb{E}\,\mathrm{pass}^{1/\nu}\le\mathcal{M}_a(m)+2^{-(\tau-r)}\mathcal{M}_a(m^{+}).
```

Each term is at most $2^{-\Psi/\nu}$. For the first, Lemma 1(b) gives $`-\nu\log_2\mathcal{M}_a(m)\ge\Psi+\mu r`$. For the second there are two cases.

- If $\nu\ge\mu$, Lemma 1(c) gives $`\nu(\tau-r)-\nu\log_2\mathcal{M}_a(m^{+})\ge\Psi+(\nu-\mu)(\tau-r)\ge\Psi`$.
- If $`\nu<\mu`$, we use $`\mathcal{M}_a(m)\ge 2^{-\tau}\mathcal{M}_a(m^{+})`$, which holds because one trial succeeds with probability $2^{-\tau}$. The second term is then at most $`2^r\mathcal{M}_a(m)`$, and $-\nu\log_2$ of this is at least $\Psi+(\mu-\nu)r\ge\Psi$.

In all cases $`\mathbb{E}\,\mathrm{pass}^{1/\nu}\le 2\cdot 2^{-\Psi/\nu}\le 2^{1-L}((1-\nu)2^{-\beta})^{1/\nu}`$. Markov's inequality and a union bound over the indices give the tail.

For the mean we integrate the tail. Put $x=s2^{-\beta}$, bound the tail by 1 for $s\le 1$, and let $h(s)$ be the supremum for $s>1$. In terms of $\theta=1/\nu\ge 4/3$, we maximize the concave function $\theta\ln(1-1/\theta)-\theta\ln s$. With $\kappa=1/(\theta-1)\in(0,3]$, it is stationary when $s=\mathrm{e}^{\kappa}/(1+\kappa)$, and there $h=\mathrm{e}^{-\kappa-1}$. So

```math
\int_1^{\mathrm{e}^3/4}h\,ds=\frac{1}{\mathrm{e}}\int_0^3\frac{\kappa\,d\kappa}{(1+\kappa)^{2}}=\frac{\ln 4-3/4}{\mathrm{e}}.
```

Beyond $\mathrm{e}^3/4$ we have $h=(4s)^{-4/3}$, whose integral is $3/(4\mathrm{e})$. ∎

A transcript that rarely passes is of little use however many nonces the attacker tries, since each try is a query to $G$.

**Lemma 4 (tries).** In the setting of Lemma 3, call a new query to $G$ *relevant* by any rule that depends only on the view before its answer, and that implies that its transcript is indexed by then. The probability that some relevant query gets an accepting answer is at most $T2^{-g}\mathbb{E}X$.

*Proof.* Given all the tag oracles and the view, the answer is uniform. So it accepts with probability at most $2^{-g}\mathrm{pass}(u')$, and $\mathrm{pass}(u')\le X$ however the run continues. Add over the at most $T$ queries. ∎

## D. Classical theorems

The two halves now fit together. Every transcript starts loose. One that is still loose when the attacker submits it rarely passes. One that we single out just as it turns tight is only one step from loose, so it too is unlikely to pass often. And for a value $v$ that is fixed in advance, there are few enough of those for a union bound.

In the fixed game there is one wrinkle. The target value $`v^{*}`$ is computed from the oracles, and to index the transcripts that hit it we need to know it from the start. With a uniform code we may simply draw it first.

**Lemma 5 (honest run first).** Fix $S$. The following procedure gives the joint distribution of the tag oracles and of the values of a uniform code at prefixes that start with $S$. Draw $`v^{*}`$ and inputs $`x_{j,i}^{*}`$ uniformly and independently of the oracles. Put $`y_{j,i}^{*}=H_{j,i}(x_{j,i}^{*})`$ and $`u^{*}=(S,y^{*})`$. Set $`E_{j,i}(u_{j-1}^{*})=x_{j,i}^{*}`$ and $`D(u^{*})=v^{*}`$, and draw all other values uniformly.

*Proof.* Fix the oracles, and sample the code lazily along the honest evaluation. Each value that is read is fresh and uniform, and the unread values stay uniform. ∎

**Theorem 1 (short digest, fixed game).** Let $T+N\le\bar{T}$ and $L\ge\log_2(2(\Lambda+T))$. Over a uniform code, a classical attacker wins with probability at most

```math
1.51\,T2^{-g-\beta(L)}+T/2^{128}+2^{-\bar{T}}.
```

*Proof.* Fix $S$, and fix the code on the other objects, where it is good except with probability $2^{-\bar{T}}$. Run the procedure of Lemma 5 and then the attacker, as one algorithm that makes at most $\bar{T}$ tag queries and knows $`v^{*}`$ from the start.

Consider the transcripts $u$ that start with some $S'\ne S$ and have $`D(u)=v^{*}`$. All of them start loose. Index each one when its state first turns tight or when it first enters a query to $G$, whichever is earlier. There are fewer than $\Lambda$ indices of the first kind and at most $T$ of the second. Call the queries to $G$ on these transcripts relevant. Then Lemmas 3 and 4 bound the probability of a win with $`D(u')=v^{*}`$ by the first term.

A win with $`D(u')\ne v^{*}`$ contains a query to an oracle of the chain that returns the honest output on another input. Each query does so with probability $2^{-128}$. ∎

The short digest depends on the set being fixed. If the attacker picks $S$, two honest digests collide after about $2^{64}$ evaluations of $N$ calls each. False tags make this cheaper. The last stratum of the 59-call shape has 8 tags of 32 bits. Changing three of them gives over $2^{100}$ transcripts of one set that pass with probability $5/8$, and each new digest costs only the 3 calls of the chain. Let an attacker make $A$ honest digests, at $N+3$ calls each, and $B$ of these, with $AB=2^{128}$. Some two then collide with probability about $1-1/\mathrm{e}$. The cost is least at $2\sqrt{3(N+3)}\cdot 2^{64}$, or [$2^{74.4}$ queries](../../code/sets/coupled-short-tags/false_tags.py). Between digests that the prover makes, $2^{64}$ for each of two sets cost $6\cdot 2^{64}$. So the short digest does not meet [our security profile P1](../../conventions.md), which asks for 256-bit digests. Its use is as a counterpart to the lower bound of Section F, which is also for the fixed game.

In the binding game the attacker chooses $v$, and it can make transcripts tight at will by hashing honestly. The query $H^z(v)$ divides its work in two. The transcripts that were tight before that query form a list, which the pin separates. For all the others, $v$ is a target fixed in advance, as in Theorem 1.

**Theorem 2 (pinned digest, binding game).** Let the code be good on all objects, and let $T\le\bar{T}$, $L\ge\log_2(2T(\Lambda+1))$ and $\beta=\beta(L)>0$. A classical attacker wins with probability at most

```math
1.51\,T2^{-g-\beta}+T^2/2^{257}+T\Lambda^2k/2^{522}+2^{-4\beta/3}.
```

*Proof.* A win gives transcripts $u,u'$ for objects $S\ne S'$ with equal digests, where $u'$ is an accepted link, and $u$ is either an accepted link or $`u^{*}(S)`$. The queries to $H^d$ and $H^z$ number at most $T$ together. So except with probability $T^2/2^{257}$, no two queries to $H^d$ collide and no two answers of $H^z$ share their first 256 bits. Then $D(u)=D(u')=v$ and $S(z)=S'(z)$.

Let $t_v$ be the time of the first query of $v$ to $H^z$. Call a transcript with value $v$ *early* if it has had a tight state before $t_v$. Fewer than $\Lambda$ are early, and two different objects agree at fewer than $k/512$ of the $2^{512}$ values of the fresh $z$. A union bound over at most $T$ values $v$ and $\Lambda^2/2$ pairs gives the third term. In any other win, one of $u,u'$ is not early.

Index a transcript when it enters a query to $G$ without ever having been tight, which gives at most $T$ indices. Also index a transcript when it first turns tight, if that is after the time $t_v$ of its value, which gives fewer than $T\Lambda$. Call a query to $G$ relevant if its transcript is indexed by then. The query of an accepted link that is not early is relevant: when it is made, the transcript either has never been tight or first turned tight after $t_v$. So Lemmas 3 and 4 give the first term.

The remaining case is that $`u=u^{*}(S)`$ is not early. The full tally $m_j=N_j$ has $`\mathcal{M}_a=1`$, so $\beta>0$ forces $`\Phi_a<-61`$ there for every $a$, and $u$ ends up tight. It is therefore indexed, with $\mathrm{pass}(u)=1$, and Lemma 3 gives $\Pr[X\ge 1]\le 2^{-4\beta/3}$. ∎

### One set can have many digests

Theorem 2 says that it is hard to link one digest to two sets. Linking one set to two digests is easy, because a spot check will hardly ever notice a single false tag in a large stratum.

**Proposition 1 (binding is not canonicity).** Fix an object $S$, a stratum $j$ and $s\ge 1$ of its points. Compute $u'$ like the honest transcript, but flip the first bit of those $s$ tags before going on to the next stratum. This takes $N$ calls, and $\mathrm{pass}(u')=1-s/N_j$. For the pinned digest with a uniform code, $\mathrm{dig}(u')\ne\mathrm{Dig}(S)$ except with probability $2^{-254}$.

*Proof.* Exactly the chosen points are false. The values $D(u')$ and $`D(u^{*})`$ are independent. So the probability that they coincide, or that the values $c$ or the digests do, is at most $2^{-768}+2\cdot 2^{-256}$. ∎

With one false tag in a stratum of 10,809 points, the new digest passes with probability 0.9999. So unequal digests do not show that two sets differ. The honest transcript does not link to the new digest either. Whoever links it later needs to be told the false tags, which cannot be read off the set on chain, and a digest's maker can use more of them to make every later link cost extra nonces.

A link also binds only a $k$-bit string. It does not check that the list is sorted or free of repeats, so a permuted list gives another digest with every tag true, and our counts include no such check. All of these problems disappear if validators recompute $\mathrm{Dig}(S)$ from the sorted set.

## E. Quantum theorems

A quantum attacker leaves no query log, and there is no moment at which a transcript turns tight. [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* supplies a substitute for the log: it simulates a random oracle with a superposition of small databases of queries. Goodness applies to each of these databases, because it holds for every log.

Two more pieces are needed. In place of Lemma 3, Lemma 8 shows that a transcript which is loose in the database has very little amplitude for passing often under the oracle itself. In place of the stopping times, Lemma 9 adds up over all queries the amplitude that crosses between loose and tight, using commutators as [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) do.

The attacker makes at most $T$ superposition queries to each of four interfaces: the tag oracles together, $H^z$, $H^d$ (or the oracles of the chain together), and $G$. An attacker with $T$ queries in all can be put in this form by using controlled queries. We bound each bad event separately, and fix the oracles that it does not mention as classical functions inside the attacker.

### Compressed oracles

Each input $x$ of an oracle has a register, its *cell*, with basis $`Y\cup\{\bot\}`$, where $Y$ is the set of answers. Let $\hat{0}$ be the uniform superposition over $Y$. Put $w=\bot-\hat{0}$ and $F=1-ww^{\dagger}$, the reflection that swaps $\bot$ and $\hat{0}$.

The usual purified oracle starts each cell in $\hat{0}$. A query at $x$ applies a unitary $O_x$ that is controlled by the basis state of cell $x$, and is the identity on $\bot$. To compress it, conjugate by $F$ on all cells. The initial state $\psi_0$ then has $\bot$ in every cell. A *step* is $U=\sum_x\Pi^x\otimes FO_xF$, where $\Pi^x$ projects the query register on $x$, followed by a unitary of the attacker. A basis state of the cells is a *database*. In each block $x$ a step changes only one cell, so the state $\psi_t$ after $t$ steps is supported on databases with at most $t$ entries.

There are now two kinds of question that we can ask. A *database projector* is diagonal in the databases, and asks what has been recorded. An *oracle projector* is the conjugate of a diagonal projector by $F$ on all cells. It asks about the oracle itself, and so it commutes with every step. The attacker's output projectors $\Pi_o$ are orthogonal to each other and commute with both kinds. For a rare event in one cell, the two kinds nearly agree.

**Lemma 6 (one cell).** Let $C'$ project on a subset of $Y$ of density at most $\delta$, and let $C=FC'F$. Then $\Vert C(1-C')\Vert\le\sqrt{2\delta}$ and $\Vert[C',FO_xF]\Vert\le 2\sqrt{2\delta}$.

*Proof.* Put $w_1=C'w$ and $w_2=(1-C')w$. They are orthogonal, with $\Vert w_1\Vert^2\le\delta$ and $\Vert w_2\Vert^2\le 2$. Then $C'F(1-C')=-w_1w_2^{\dagger}$ and $[C',F]=w_2w_1^{\dagger}-w_1w_2^{\dagger}$, and both have norm $\Vert w_1\Vert\Vert w_2\Vert$. As $C'$ commutes with $O_x$, we have $[C',FO_xF]=[C',F]O_xF+FO_x[C',F]$. ∎

The familiar bounds for search and collisions follow. [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) and [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) prove bounds of this kind, and we derive them with the constants that we use.

**Lemma 7 (search and collisions).** (a) If each input $x$ has a fixed set of marked answers, of density at most $\delta$, the attacker outputs an input with a marked answer with probability at most $8(T+1)^2\delta$. (b) It outputs two distinct inputs whose answers share their first 256 bits, together with those bits, with probability at most $8(T+1)^3/2^{256}$.

*Proof.* (a) Let $`C'_x`$ project cell $x$ on its marked answers, and let $R$ project on the databases with a marked entry. In block $x$, the operator $RU(1-R)$ is $`C'_xFO_xF(1-C'_x)`$ times a projector, so $`\Vert R\psi_t\Vert\le\Vert R\psi_{t-1}\Vert+2\sqrt{2\delta}`$. Writing $`C_x=C_xC'_x+C_x(1-C'_x)`$, we get

```math
\Big(\sum_x\Vert\Pi_xC_x\psi_T\Vert^2\Big)^{1/2}\le\Vert R\psi_T\Vert+\sqrt{2\delta}\le(2T+1)\sqrt{2\delta}.
```

(b) Let $\delta=2^{-256}$, and let $R$ project on the databases with a collision. Fix $x$ and the other cells, which hold at most $T$ entries. If they already collide, $1-R$ vanishes. Otherwise $R$ acts on cell $x$ as a $C'$ of density at most $T\delta$. So $\Vert R\psi_T\Vert\le 2T\sqrt{2T\delta}$. The output fixes a set of density $\delta$ in each of two cells, and $`\Vert C_xC_{x'}(1-C'_xC'_{x'})\Vert\le 2\sqrt{2\delta}`$. Add the two, square, and use $(T^{3/2}+1)^2\le(T+1)^3$. ∎

### From the database to the oracle

With tags this short, being true is not rare enough for Lemma 6, whose error would add up over some hundred thousand points. So we compare the two kinds of projector on a whole transcript at once, by an operator form of the Chernoff bound.

Fix the code and a threshold $`0<\zeta\le 1`$. The *recorded tally* of a transcript $u$ counts the points whose cell, at their input in $u$, holds their tag. No partial points are needed here. Define these projectors:

- $W_u$ is the oracle projector for $\mathrm{pass}(u)\ge\zeta$.
- $\Theta_u$ is the database projector for a tight recorded tally.
- $`\mathcal{L}_{u,a}`$ is the database projector for a recorded tally that is loose at $a$, or becomes so when one entry is lowered by one. Their union over $a$ is $`\mathcal{L}_u`$.

A step moves the tally by at most one in one entry. So, by Lemma 1(a), it maps the range of $1-\Theta_u$ into that of $`\mathcal{L}_u`$.

In the next lemma, each true point gets a weight $\xi_j$ and each recorded point a weight $\upsilon_j$. We are free to tune them, and Section G does so.

**Lemma 8 (oracle against database).** For each level $a$, fix reals $\xi_j\ge 1\ge\upsilon_j>0$ for $j\ge\max(a,1)$, and let products range over these $j$. Let $n_j^2$ be the larger root of

```math
t^2-\left(\xi_j^2+\upsilon_j^2+(\xi_j^2-1)(\upsilon_j^2-1)(1-2^{-\tau_j})^2\right)t+\xi_j^2\upsilon_j^2.
```

With the $s_j$ ranging over the integers from 0 to $N_j$, put

```math
\varepsilon_a=\Big(\max_{\prod s_j/N_j\ge\zeta}\prod\xi_j^{-s_j}\Big)\Big(\max_j\upsilon_j^{-1}\Big)\Big(\max_{m\text{ loose at }a}\prod\upsilon_j^{-m_j}\Big)\prod n_j^{N_j},\qquad\varepsilon^2=\sum_a\varepsilon_a^2,
```

where $\varepsilon_a=0$ if no tally is loose at $a$. Then $`\Vert W_u\mathcal{L}_u\Vert\le\varepsilon`$ for every $u$.

*Proof.* In the cell of point $(j,i)$, let $P'$ project on the tag $y$, and let $P=FP'F$. Their unit vectors have inner product $\langle y,Fy\rangle=1-2^{-\tau_j}$. Let $\Xi$ be the tensor product over the points of $1+(\xi_j-1)P$, and $\Upsilon$ that of $1+(\upsilon_j-1)P'$. Write

```math
W_u\mathcal{L}_{u,a}=(W_u\Xi^{-1})\,(\Xi\Upsilon)\,(\Upsilon^{-1}\mathcal{L}_{u,a}).
```

On the range of $W_u$, the numbers $s_j$ of true points satisfy $\prod s_j/N_j\ge\zeta$, so the first maximum in $\varepsilon_a$ bounds the first factor. The third factor is diagonal, and the next two maxima bound it.

The middle factor is a tensor product. In one cell it is an operator $A$ that is the identity off the plane of the two unit vectors. On that plane, $A^{\dagger}A$ has determinant $\xi_j^2\upsilon_j^2$ and the same trace as $(1+(\xi_j^2-1)P)(1+(\upsilon_j^2-1)P')$, so the quadratic above is its characteristic polynomial. The larger root is at least 1, as the vector orthogonal to $y$ shows. Hence $\Vert\Xi\Upsilon\Vert=\prod n_j^{N_j}$.

Finally, split $`\mathcal{L}_u`$ into orthogonal diagonal pieces, one below each $`\mathcal{L}_{u,a}`$, and use the Cauchy–Schwarz inequality. ∎

**Lemma 9 (telescoping).** For each output $o$, let $W_o$ be an oracle projector and $\Theta_o$ a database projector, with $\Theta_o\psi_0=0$ and $\Vert W_o(1-\Theta_o)\Vert\le\epsilon_0$. If $`\sum_o\Vert W_o[\Theta_o,U_t]\psi_{t-1}\Vert^2\le\epsilon_t^2`$ for each step $t$, then the final state $\psi$ has

```math
\sum_o\Vert\Pi_oW_o\psi\Vert^2\le\Big(\epsilon_0+\sum_t\epsilon_t\Big)^2.
```

Suppose further that, at a step $U$, each $\Theta_oU(1-\Theta_o)$ and $(1-\Theta_o)U\Theta_o$ has its range in a subspace on which $W_o$ has norm at most $\epsilon$, and that every reachable database satisfies at most $A$ of the $\Theta_o$. Then we may take $\epsilon_t=3\epsilon\sqrt{A}$ for that step.

*Proof.* We have $`\Theta_o\psi=\sum_tU_{>t}[\Theta_o,U_t]\psi_{t-1}`$, where $`U_{>t}`$ is the product of the later steps and commutes with $W_o$. Use the triangle inequality in the direct sum over $o$, and the orthogonality of the $\Pi_o$ for the part $W_o(1-\Theta_o)$.

For the second claim, write $[\Theta,U]=\Theta U(1-\Theta)-(1-\Theta)U\Theta$. Then $\Vert\Theta U(1-\Theta)\phi\Vert\le\Vert\Theta U\phi\Vert+\Vert\Theta\phi\Vert$ and $\Vert(1-\Theta)U\Theta\phi\Vert\le\Vert\Theta\phi\Vert$, while $\sum_o\Vert\Theta_o\phi\Vert^2\le A$ for $`\phi=\psi_{t-1}`$ and $\phi=\psi_t$. ∎

### The bounds

The threshold $\zeta$ splits the attacker's options. With a transcript below it, the attacker faces a search for a lucky nonce. Finding a cheating transcript above it is what Lemmas 8 and 9 bound, with goodness supplying $A$.

**Theorem 3 (pinned digest, binding game, quantum).** Let the code be good on all objects, and let $T\le\bar{T}$ and $\delta=k/2^{521}$. Take any $\zeta$, with $\varepsilon$ from Lemma 8. A quantum attacker wins with probability at most

```math
16(T+1)^3/2^{256}+16(T+1)^2\,2^{-g}\zeta+\left[(\sqrt{2}+3T^{3/2}\Lambda)\varepsilon+2T\Lambda\sqrt{\delta}+\sqrt{2\delta}\right]^2.
```

*Proof.* The attacker outputs $u,u'$ as in Theorem 2, with the hash values that it computed. Lemma 7(b) for $H^d$ and for $H^z$ gives the first term. Next, fix all the oracles but $G$, and mark the accepting answers at inputs whose transcript has $`\mathrm{pass}<\zeta`$. Lemma 7(a) for each of the two links gives the second term.

In any other win, the output is a pair $`o=\{u,u'\}`$ with $D(u)=D(u')=v$ and $S\ne S'$, in which both have $\mathrm{pass}\ge\zeta$ (an honest transcript has 1) and $H^z(v)$ is a root of $S-S'$. Compress the tag oracles and $H^z$. Let $C'$ project cell $v$ on these roots, which have density at most $\delta$, and put

```math
W_o=W_uW_{u'}C,\qquad\Theta_o=\Theta_u\Theta_{u'}C'.
```

Then $\Theta_o\psi_0=0$. A database has entries for at most $T$ values $v$, and its tag part is a query log, so we can take $A=T\Lambda^2/2$. On the range of $`\mathcal{L}_u+(1-\mathcal{L}_u)\mathcal{L}_{u'}`$, which is a sum of orthogonal projectors, $`W_uW_{u'}`$ has norm at most $\sqrt{2}\varepsilon$. The terms of Lemma 9 are as follows.

- *The end.* From $`1-\Theta_o=(1-\Theta_u\Theta_{u'})+\Theta_u\Theta_{u'}(1-C')`$ and Lemma 6, we get $\epsilon_0=\sqrt{2}\varepsilon+\sqrt{2\delta}$.
- *A step on the tag oracles* commutes with $C'$. So $`\Theta_oU(1-\Theta_o)=\Theta_oU(1-\Theta_u\Theta_{u'})`$ and $`(1-\Theta_o)U\Theta_o=(1-\Theta_u\Theta_{u'})U\Theta_o`$, and both have their range in the subspace above. Hence $\epsilon_t=3\sqrt{2}\varepsilon\sqrt{A}=3\sqrt{T}\Lambda\varepsilon$.
- *A step on $H^z$* fails to commute with $\Theta_o$ only in block $v$, and $`\Vert[\Theta_o,U]\phi\Vert\le 2\sqrt{2\delta}\,\Vert\Theta_u\Theta_{u'}\Pi^v\phi\Vert`$. The squares add up to at most $8\delta(\Lambda^2/2)\sum_v\Vert\Pi^v\phi\Vert^2$, so $\epsilon_t=2\Lambda\sqrt{\delta}$.

Adding $T$ steps of each kind gives the last term. ∎

**Theorem 4 (short digest, fixed game, quantum).** Let $T+N\le\bar{T}$, and take $\zeta$ and $\varepsilon$ as in Theorem 3. Over a uniform code, a quantum attacker wins with probability at most

```math
8(T+1)^2(2^{-g}\zeta+2^{-128})+\left(1+3(T+N)\sqrt{\Lambda}\right)^2\varepsilon^2+2^{-\bar{T}}.
```

*Proof.* Lemma 7(a) bounds second preimages in the chain, once we fix the honest cells and mark the honest output at the other inputs. If $`D(u')\ne v^{*}`$, the last of the verifier's queries to the chain that differs from the honest one has a marked answer. Applied to $G$, it also bounds links with $`\mathrm{pass}<\zeta`$.

For the rest, fix a good code on the other objects, and fix $`v^{*}`$, $`x^{*}`$ and the remaining randomness of Lemma 5. The combined algorithm makes the $N$ honest queries first, and controls its later unitaries by their answers. Apply Lemma 9 to the single transcripts $u$ with $S'\ne S$ and $`D(u)=v^{*}`$, using $W_u$ and $\Theta_u$, with $\epsilon_0=\epsilon=\varepsilon$, $A=\Lambda$ and $T+N$ steps. The zero tally is loose, so $\Theta_u\psi_0=0$. ∎

### What the theorems need

Theorems 2 and 3 use nothing about the code but its goodness, so they would apply unchanged to an explicit good code. Theorems 1 and 4 also use Lemma 5, and goodness alone would not do for them. Extend a good code by one bit of $S$ that $E$ and $D$ ignore. It is still good, with $2\Lambda$ in place of $\Lambda$, but flipping that bit wins the fixed game.

The pin asks for a 512-bit output. If outputs have only 256 bits, we read $z$ from two calls on $v$. A query to one half is a query to the 512-bit oracle that ignores the other half, in superposition too, so Theorems 2 and 3 hold with one more call.

**Several shapes (sketch).** Sets of different sizes need different shapes. The address of $H^d$ names the code, the shape and $n$, so links to one $d$ under two sets of parameters give a collision among the $T$ queries to all these oracles, which the collision terms already count. Otherwise the proofs of Theorems 2 and 3 run over all the allowed shapes at once, with each code good and with the worst $\beta$, $\Lambda$, $k$ and $\varepsilon$. An address must also say whether the digest is short or pinned, and name the point $(j,i)$. A BLAKE3 call takes 896 bits, which leaves at most 128 for the address, so codes and shapes must be named from a fixed list and not by hashing parameters that the prover chooses.

## F. A lower bound for stratified verifiers

Could a cleverer digest of our 8,192 elements get by with ten checks? Not if its verifier samples disjoint strata as ours does. To show this we describe a classical forger, with unlimited time, that works against any digest algorithm.

The forger knows the honest run. It imagines a second one, drawn at random from the runs, over all objects and all oracles, that end in the same digest. The hash answers in this run are imaginary. But a 256-bit digest says very little about thousands of answers, so most of them are nearly uniform, and the real oracle's answers will serve just as well. Only where the digest constrains an answer may the forger have to *plant* a false one. We call this *soft planting*. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) use a similar fact, that random answers can hit a distribution of nearly full entropy, in their lower bound on the length of succinct arguments.

The designer's defense is to concentrate the constraint on calls that are likely to be checked. In the extreme, the digest is the answer to one last call, which is always checked. The forger responds by *copying* that call, which means requiring the second run to have the same input there. The call is now true, but its 768 input bits are a new constraint, which the designer can steer onto other calls.

So the designer has a budget too. Take a stratum of 1,000 calls. Dictating one bit of each answer uses up 1,000 bits of constraint and makes the forger plant about half of the answers, which gives one bit of security. Ten bits of security would take 10,000. (The proof below charges a little less, about 280 and 8,600.) But if the forger copies ten of the calls, it passes this check with probability at least 1/100 whatever the designer does, at the price of 7,680 more bits for the designer to spend elsewhere. Theorem 5 does this accounting. At our parameters, 16 bits of grinding leave 112 bits to the checks, and these need at least 34 strata. That is an average of at most 3.3 bits from each. Our 59-call digest gets 1.9, with its three last calls counted as strata.

### The model

This section has its own symbols. In particular, $\ell$ is now the length of the digest.

Let $H$ be a random function on a finite set of inputs, addresses included, with $\sigma$-bit answers. Shorter answers are obtained by ignoring bits. The digest algorithm takes an object $S$, uniform among $2^k$, and randomness $\omega$. It asks $H$ at $N$ distinct inputs $x_1,\ldots,x_N$, each a function of $(S,\omega)$ and the earlier answers. Its *run* is $Z=(S,\omega,y_1,\ldots,y_N)$, the set of its inputs is $Q(Z)$, and the digest $d(Z)$ has $\ell$ bits.

An honest prover, given $(S,\omega)$, makes at most $T_P$ queries to all oracles. The verifier $V(d,S')$ reads $S'$ and all messages for free, and may freely query any other oracle that the digest does not use. As in the fixed game, an attacker is given $(S,\omega)$, and wins if $V$ accepts the honest $d$ with some $S'\ne S$.

The verifier is *stratified*, with sizes $N_1,\ldots,N_q$, if three conditions hold.

- *Strata.* There are distinct inputs $`p_{j,i}(Z)\in Q(Z)`$, for $i\le N_j$, each of which takes at most $2^{b'}$ values as $Z$ varies. If each $`p_{j,i}`$ has the same address in every run then $b'=b$, and otherwise $b'$ counts the address too.
- *Challenge.* The last challenge is $G(\mathsf{pre},\text{nonce})$, where $\mathsf{pre}$ is the conversation so far, and $G$ is independent of $H$ and used for nothing else. It consists of a test that passes with probability $2^{-g}$, independent uniform positions $\chi_j\le N_j$, and any further randomness.
- *Checks.* For every $Z$, all oracles consistent with $Z$ and every nonce that passes the test, $V$ accepts the honest prover's continuation. It asks $H$ at no more than $q'$ inputs, and those that lie in $Q(Z)$ are exactly the $q$ inputs $`p_{j,\chi_j}(Z)`$.

Such a verifier makes a call in every stratum, so a lower bound on $q$ is also a lower bound on its calls. The links of Section A are stratified, if we count each call after $v$ as a stratum of size 1. Trees are not, because the calls along a path are correlated.

### Soft planting

The forger copies the first $m_j$ calls of stratum $j$, for fixed integers $0\le m_j\le N_j$. The two runs must then share $`c_0(Z)=(d,(p_{j,i})_{i\le m_j})`$. This takes at most $2^I$ values, where $I=\ell+b'\sum_jm_j$ is the designer's budget.

A verifier may also ask $H$ outside the run that it is checking, and it could notice the forgery by stumbling on the honest run. So the forger first gathers the inputs that are likely to be in that run, with a *learner* like the one that [Barak and Mahmoody](https://eprint.iacr.org/2008/032) use against key agreement from random oracles. The learner gets $c_0$ and asks the inputs in it. Then, for as long as there is one, it asks a new input that lies in $Q(Z)$ with probability above $\vartheta=1/(2q')$, given $c_0$ and the answers so far.

Let $\mathcal{K}$ be the inputs that it learns, with their answers, and let $c=(c_0,\mathcal{K})$. For $x_i\notin\mathcal{K}$, the constraint that falls on the $i$-th answer is

```math
\iota_i(Z,c)=\log_2\left(2^{\sigma}\Pr[y_i\mid c,S,\omega,y_{<i}]\right)\le\sigma.
```

It is 0 if the answer is still uniform, and 1 if one bit of it is dictated. To add these up we use $\varphi(t)=t-(1-2^{-t})\log_2\mathrm{e}$, which is close to $t$ for large $t$. Unlike $\iota_i$ itself, $\varphi(\iota_i)$ is never negative. The function vanishes at 0, and is convex as a function of $2^{-t}$.

In the lemma, $Z'$ is the second run, $S'$ is its object, and a *mark* on an input says that its answer was not planted.

**Lemma 10 (soft planting).**

(a) The learner asks more than $512q'N$ inputs beyond those in $c_0$ with probability at most $2^{-128}$.

(b) From $Z$ and $c$, with $N$ more queries, one can sample a run $Z'$, an oracle $H''$ consistent with it, and marks on its inputs, so that the following hold given $c$.

- $Z'$ has the distribution of $Z$, and $(Z',H'',\text{marks})$ is independent of $Z$.
- Given $Z'$, the marks are independent. They have probability 1 on $\mathcal{K}$, and $w_i=\min(1,2^{-\iota_i(Z',c)})$ off it.
- $H''=H$, except on $Q(Z)\setminus\mathcal{K}$ and at the unmarked inputs of $Z'$.

(c) $\Pr[S'=S]\le 2^{I-k}$.

(d) $`\mathbb{E}\sum_{x_i\notin\mathcal{K}}\varphi(\iota_i)\le I`$.

*Proof.* (a) Let $\pi_s$ be the probability that an $s$-th further input is asked. Let $\rho_s\le N\pi_s$ be the expected number of inputs in $Q(Z)$ that are still unlearned at that time, counting 0 if the learner has stopped. The input that it asks is in $Q(Z)$ with conditional probability above $\vartheta$, so $`\rho_{s+1}\le\rho_s-\vartheta\pi_s`$. As $\pi_s$ does not increase, $`0\le N\pi_s-\vartheta J\pi_{s+J}`$, and $J=4q'N$ gives $`\pi_{s+J}\le\pi_s/2`$. Repeat 128 times.

(b) For fixed $c_0$, the learner is a decision tree on $H$, and $\mathcal{K}$ is a leaf. So when $c_0(z)=c_0$, the event that $Z=z$ and $c=(c_0,\mathcal{K})$ fixes $(S,\omega)$ and the values of $H$ on $Q(z)\cup\mathcal{K}$, and nothing else. Let $\tilde{H}$ be $H$ with fresh uniform values on $Q(Z)\setminus\mathcal{K}$. Given $c$, it is uniform off $\mathcal{K}$ and independent of $Z$.

Draw $(S',\omega')$ from the distribution of $(S,\omega)$ given $c$, and then draw $`y'_1,y'_2,\ldots`$ in order. On $\mathcal{K}$, take the learned answer. Off it, let $P$ be the distribution of the $i$-th answer given $c$ and the run so far, let $\varrho=2^{-\sigma}$, and look up the fresh value $`y=\tilde{H}(x'_i)`$. With probability $\min(1,P(y)/\varrho)$, keep $y$ and mark the input. Otherwise plant a value drawn from the normalized positive part of $P-\varrho$.

A value $y$ is kept with probability $\min(P(y),\varrho)$. It is planted with probability $\max(P(y)-\varrho,0)$, because the probability of planting and the mass of that positive part both equal the statistical distance of $P$ from uniform. So $`y'_i`$ has distribution $P$, and given its value it is marked with probability $`\min(1,\varrho/P(y'_i))`$. The answer and its mark depend on the past only through $`c,S',\omega',y'_{<i}`$, so the joint distribution factors. Let $H''$ be $\tilde{H}$, overwritten by $y'$ on $Q(Z')$.

(c) Given $c$, the objects $S$ and $S'$ are independent and identically distributed. By convexity, their collision probability can only grow if we condition instead on $(c_0,H)$, which determines $c$. For fixed $H$ it is then at most $`\sum_{c_0}\max_s\Pr[s,c_0]\le 2^{I-k}`$.

(d) Let $`\Pi_{\mathcal{K}}`$ be the distribution of $Z$ given only that $H$ extends $\mathcal{K}$. By the first step of (b), $`\Pr[z\mid c]/\Pi_{\mathcal{K}}(z)=2^{-\sigma|\mathcal{K}|}/\Pr[c]`$ on the support. By Jensen's inequality, the logarithm of this ratio has mean at most $\log_2\sum_c2^{-\sigma|\mathcal{K}|}\le I$, since the leaves of one tree have total weight at most 1. The same logarithm is the sum of $\log_2(\Pr[S,\omega\mid c]/\Pr[S,\omega])$, whose mean is nonnegative, and of the $\iota_i$ off $\mathcal{K}$. Given the past, $`\mathbb{E}\,2^{-\iota_i}\le 1`$, and so $`\mathbb{E}\,\varphi(\iota_i)\le\mathbb{E}\,\iota_i`$. ∎

### What a stratum is worth

The forger samples one second run, which is expensive, and then tries many nonces, which are cheap. So a good average probability of passing is not all that it needs. If the only call of some stratum was planted, no nonce will help.

We therefore give each stratum two scores, in bits: $\alpha_j$ for lowering the mean of that probability, and $\gamma_j$ for raising its variance. A Lagrange multiplier $\mu\ge 0$ prices the designer's budget. With $x=m_j/N_j$, $w=2^{-t}$ and $\bar{p}=x+(1-x)w$, put

```math
\alpha_j=\mu b'm_j+\max_{0\le t\le\sigma}\left[-\log_2\bar{p}-\mu(N_j-m_j)\varphi(t)\right],
```

```math
\gamma_j=\mu b'm_j+\max_{0\le t\le\sigma}\left[\log_2\left(1+\frac{(1-x)w(1-w)}{N_j\bar{p}^2}\right)-\mu(N_j-m_j)\varphi(t)\right].
```

**Theorem 5 (lower bound).** Let $V$ be stratified, and fix any $m_j$ with $I\le k-140$. Let $C\ge 512q'N+2N+T_P+q'$ and $\mu\ge 0$.

(a) Suppose that there are $4C$ nonces, and that every attacker with $5C$ queries wins with probability at most $5C/2^{128}$. Then, with $r=4C/2^g$,

```math
125.5-g\le\mu\ell+\max\Big(\sum_j\alpha_j,\ \log_2r+\sum_j\gamma_j\Big).
```

(b) Suppose that the honest prover takes the first nonce that passes the test, and finds one within its $T_P$ queries with probability at least 0.99, for every $Z$ and every $H$ consistent with it. If every attacker with $C$ queries wins with probability at most $C/2^{128}$, then

```math
126.9-\log_2C\le\mu\ell+\sum_j\alpha_j.
```

*Proof.* (a) The attacker computes $Z$ and runs the learner, giving up in the event of Lemma 10(a). It samples $Z'$, and runs the prover on $(S',\omega')$ with $H''$ as far as $\mathsf{pre}$. Among the $4C$ nonces it takes the first that passes the test and selects only marked inputs $`p_{j,\chi_j}(Z')`$. Then it continues honestly with $H''$. Apart from the nonces, it and the verifier make at most $C$ queries.

As $d(Z')=d$, a verifier with the oracle $H''$ would accept. Its execution depends only on $(Z',H'',\text{marks})$, fresh randomness and the other oracles, so it is independent of $Z$ given $c$. Its at most $q'$ queries therefore miss $Q(Z)\setminus\mathcal{K}$ with probability at least $1-q'\vartheta=1/2$. In that case it asks nothing on which $H''$ and $H$ differ, and the real verifier accepts too.

It remains to find the nonce. Let $p_j$ be the marked fraction of stratum $j$, and let $p=\prod_jp_j$. From $(1-s)^n\le 1/(1+ns)$, the search succeeds with probability at least $rp/(1+rp)$. Given $(Z',c)$, let $`P_1=\mathbb{E}\,p>0`$ and $`P_2=\mathbb{E}\,p^2`$. Jensen's inequality for $1/(1+rp)$, under the distribution weighted by $p/P_1$, gives

```math
\mathbb{E}\left[\frac{rp}{1+rp}\right]\ge\frac{rP_1}{1+rP_2/P_1}\ge\frac{r}{2}Y,\qquad\text{where }Y=\min\left(P_1,\frac{P_1^2}{rP_2}\right).
```

So $5C2^{-128}\ge\frac{r}{4}\mathbb{E}Y-2^{-140}-2^{-128}$, and $\mathbb{E}Y\le 2^{g-125.5}$ as $C\ge 512$. Take $-\log_2$, use Jensen's inequality again, and add $\mu(I-\mathbb{E}\sum\varphi(\iota_i))$, which is nonnegative by Lemma 10(d):

```math
125.5-g\le\mu I+\mathbb{E}\left[\max\left(-\log_2P_1,\ \log_2r+\log_2\frac{P_2}{P_1^2}\right)-\mu\sum\varphi(\iota_i)\right].
```

The $p_j$ are independent, so we can bound each branch of the maximum stratum by stratum. The first $m_j$ inputs of stratum $j$ lie in $\mathcal{K}$. Let $w=2^{-t}\ge 2^{-\sigma}$ be the mean probability of a mark on the others. Then $`\mathbb{E}\,p_j=\bar{p}`$, and by concavity the variance of $p_j$ is at most $(N_j-m_j)w(1-w)/N_j^2$. By convexity these inputs contribute at least $(N_j-m_j)\varphi(t)$ to the last sum, since one with $w_i=1$ contributes at least $\varphi(0)=0$. This gives $\alpha_j$ in the first branch and $\gamma_j$ in the second.

(b) The attacker continues with the honest prover's nonce. It wins with probability at least $`0.495\,\mathbb{E}P_1-2^{-140}-2^{-128}`$, so $\mathbb{E}P_1\le 2^{-126.9}C$. Finish as before. ∎

### Ruling out every shape

Theorem 5 tests one list of sizes. To test all lists at once with a linear program, we turn its maximum into a single sum over the strata.

**Corollary 1 (all shapes).** Let $q\le q_0$ and $`0\le\kappa<1`$, and suppose that $R_A=125.5-g-\mu\ell$ and $R_B=R_A-\log_2r$ are positive. Under the hypotheses of Theorem 5(a),

```math
\sum_j\max\left(\frac{\alpha_j}{R_A},\ \frac{\max(0,\gamma_j-\kappa R_B/q_0)}{(1-\kappa)R_B}\right)\ge 1.
```

*Proof.* All terms are nonnegative. Either $\sum_j\alpha_j\ge R_A$, or $\sum_j\gamma_j\ge R_B$ and then $\sum_j(\gamma_j-\kappa R_B/q_0)\ge(1-\kappa)R_B$. ∎

The forger may copy up to $K=(k-\ell-140)/b'$ calls. If $\sum_jN_j\le K$, it copies them all. Every score is then zero at $\mu=0$, which rules such a shape out at our parameters.

For the other shapes, split the sizes $1,\ldots,N$ into ranges $[\underline{N},\overline{N}]$ of ratio $2^{1/16}$, and let one variable count the strata in each range. To stay within $K$, the forger copies at most $M$ calls per stratum, with the cap $M$ taken from a grid that runs from $K/120$ to $K$. A shape with at most 120 strata has a largest cap with $`\sum_j\min(\underline{N}_j,M)\le K`$. Then $`\sum_j\min(\overline{N}_j,M^{+})>K`$ for the next cap $M^{+}$, which is infinite after the last, and every choice of $`m_j\le\min(\underline{N}_j,M)`$ is allowed.

The brackets in $\alpha_j$ and $\gamma_j$ decrease in $x$, in $N_j-m_j$ and in $N_j$, so their values at $x=m_j/\overline{N}$ and $N_j=\underline{N}$ bound them on a whole range. The first is concave in $t$, and its maximum is at a root of a quadratic in $w$. We bound the second on a grid of intervals, and also use $\gamma_j\le\alpha_j$, which holds because the second moment of a fraction is at most its mean.

For each cap, the linear program minimizes the number of strata. Its constraints are the two inequalities for that cap, $`\sum_j\underline{N}_j\le N`$, and Corollary 1 on a grid of pairs $(\mu,\kappa)$, or the inequality of Theorem 5(b) in its place. If every optimum exceeds $q_0$, then $q>q_0$. We bound each optimum from below by solving the dual and rescaling the solution until it is feasible.

## G. Parameters

We found the shapes by simulated annealing, so better ones may exist. They are listed in [shapes.txt](../../code/sets/coupled-short-tags/shapes.txt). Calls have $b=768$, and we compute in double precision unless we say otherwise. The *blow-up* $Nb/k$ is the factor by which the code stretches the object.

### Classical attackers

We take $\bar{T}=2^{128}$. The short digest (Theorem 1) has a 2,048-bit $v$ and $L=135$, and the pinned digest (Theorem 2) has $L=263$. The first term of either theorem is below $T/2^{128}$ once $\beta(L)\ge 128.6-g$.

To compute $\beta$, [classical.py](../../code/sets/coupled-short-tags/classical.py) uses $\log_2\binom{\bar{T}}{m}\le 128m-\log_2m!$ and exact binomial moments with a bounded tail. It puts $m$ on a grid and rounds in the attacker's favor, since $`\mathcal{M}_a`$ and $\Phi_a$ are monotone. The table gives the calls as $q$ checks plus those that finish the digest.

| Digest | $n$ | $g$ | Calls | $\beta(L)$ | $N$ | Blow-up | Tag bits | $\Lambda/\bar{T}$ | Position bits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Short | $2^{13}$ | 16 | 56 + 3 | 113.51 | 161,146 | 59 | 1,480,464 | 32 | 443 |
| Short | $2^{13}$ | 0 | 63 + 3 | 130.21 | 159,570 | 58 | 1,444,660 | 32 | 496 |
| Pinned | $2^{13}$ | 16 | 63 + 2 | 113.15 | 152,519 | 56 | 1,488,198 | 32 | 452 |
| Pinned | $2^{13}$ | 0 | 70 + 2 | 129.72 | 152,889 | 56 | 1,403,102 | 32 | 504 |
| Pinned | $2^{13}$ | 16 | 67 + 2 | 114.55 | 47,324 | 17 | 418,922 | 30 | 459 |
| Pinned | $2^{12}$ | 16 | 60 + 2 | 112.86 | 76,280 | 56 | 747,645 | 31 | 403 |
| Pinned | $2^{20}$ | 16 | 86 + 2 | 114.44 | 20,488,718 | 59 | 181,582,051 | 41 | 903 |

Rounded up, Theorem 1 then gives $`1.54\,T/2^{128}`$ at 59 calls and $`1.33\,T/2^{128}`$ at 66. Theorem 2 gives $`0.69\,T/2^{128}+T^2/2^{257}`$ at 65 calls and $`0.46\,T/2^{128}+T^2/2^{257}`$ at 72, where the constants absorb its other terms, $T2^{-235}$ and $2^{-150}$. The 65-call bound stays below $T/2^{128}$ up to $T=0.62\cdot 2^{128}$.

The fifth row shows how little the count depends on the blow-up: for four more calls in the link, the digest takes less than a third of the hashing to make. The last two rows show how slowly it grows with the set.

Here is the 65-call shape, as pairs $(N_j,\tau_j)$ from the first stratum to the last:

> (12417, 10), 8×(10809, 10), (9410, 9), (8192, 9), (6208, 9), (5405, 9), (4705, 9), (3566, 9), (2702, 10), (2353, 9), (2048, 9), (1552, 10), (1176, 10), (1024, 10), (891, 9), (776, 9), (676, 9), 2×(588, 9), (446, 10), (388, 10), (338, 10), (97, 10), (42, 18), (37, 20), 2×(28, 24), 2×(24, 24), (28, 24), (24, 24), 4×(21, 24), 4×(18, 24), (14, 24), 5×(8, 32), 2×(9, 28), 3×(7, 40), (6, 40), (7, 40), 3×(1, 256), (1, 192).

### Quantum attackers

We take $n=2^{13}$, $\bar{T}=2^{63}$, $g=16$ and $\zeta=2^{-113.5}$, and tune the weights of Lemma 8 as $\xi_j=2^{A_j}$ and $\upsilon_j=2^{-B_j}$. Its first and third maxima are constrained, by $\sum_j\log_2(s_j/N_j)\ge\log_2\zeta$ and by $\Phi_a(m)+60>0$. Relaxing these with multipliers $\nu>0$ and $\mu\ge 0$ gives

```math
\begin{aligned}-2\nu\log_2\varepsilon_a\ge{}&\log_2\zeta+\sum_j\min_{1\le s\le N_j}\left[2\nu A_js-\log_2\frac{s}{N_j}\right]-2\nu\max_jB_j\\&-\max_m\Big[2\nu\sum_jB_jm_j+\mu(\Phi_a(m)+60)\Big]-2\nu\sum_jN_j\log_2n_j.\end{aligned}
```

Once $\max_jB_j$ is capped, this splits over the strata. To evaluate it, [quantum.py](../../code/sets/coupled-short-tags/quantum.py) uses $\log_2\binom{\bar{T}}{m}\le 63m$, bounds the maximum over $m_a$ by a binomial sum, and computes $n_j$ with 900 bits of precision.

- *Pinned digest, 70 + 2 calls.* The shape has 131,110 points (blow-up 48) and 1,570,986 tag bits, with $\Lambda=29\cdot 2^{63}$, $\varepsilon^2\le 2^{-342.1}$ and $\delta=2^{-500}$. The last term of Theorem 3 is below $T^32^{-203}$ for $T\ge 1$, and the whole bound is below $6(T+1)^2/2^{128}$ for all $T\le 2^{63}$. The same shape has $\beta(263)=119.08$, so it serves classically too.
- *Short digest, 61 + 6 calls.* The shape has a 3,968-bit $v$ and 108,370 points, with $\Lambda=25\cdot 2^{63}$ and $\varepsilon^2\le 2^{-206}$. The bound of Theorem 4 is below $11(T+N)^2/2^{128}$. A shape with one stratum fewer gives $17(T+N)^2/2^{128}$ at $\zeta=2^{-112}$.

At $T=2^{62}$, these rounded forms give 0.38 for the 72-call digest and 0.69 for the 67-call one, and the theorems' own terms add up to 0.354 and 0.677. Up to the constants, that is what a Grover search over nonces achieves when each is accepted with probability $2^{-128}$.

All our bounds are in terms of the attacker's total queries. They are not round-by-round errors, which is how [our security profiles](../../conventions.md) are stated. The quantum counts are with grinding only, and none of the counts is for profile P2, which has error $2^{-256}$ and 384-bit digests.

### The lower bound

A scheme that meets the following conditions needs at least 34 strata with 16 grinding bits, or 37 with none.

- The object is a uniform set of 8,192 elements of 255 bits, so that $k=\log_2\binom{2^{255}}{8192}$, about 1,994,274.
- The digest has at most 256 bits. It is made by at most $2^{24}$ calls at fixed addresses, each from 768 bits to at most 512.
- The verifier is stratified, and so always accepts an honest link. It makes at most $2^{13}$ calls, and the honest prover makes at most $2^{45}$ queries.
- The strata are fixed: each $`p_{j,i}`$ has the same address in every run, so that $b'=768$.
- There are at least $2^{49}$ nonces.
- A classical attacker with $T$ queries and unlimited time wins with probability at most $T/2^{128}$.

These let us take $C=2^{47}$ in Theorem 5(a). The dual solutions from [floor.py](../../code/sets/coupled-short-tags/floor.py) have the values 33.09 and 36.77, which round up to 34 and 37. The table shows what happens when the conditions change.

| Conditions | Strata needed, with 16 grinding bits | With none |
| --- | --- | --- |
| As above | 34 | 37 |
| The strata have fixed sizes, but the run decides which calls they hold ($b'=768+24$) | 33 | 37 |
| All 896 input bits of a BLAKE3 call may vary | 32 | 36 |
| A 128-bit digest with the bounds of our short one, $`1.54\,T/2^{128}`$ and $`1.33\,T/2^{128}`$ | 34 | 37 |
| An 8,192-bit digest | 29 | 33 |
| $2^{12}$ elements | 31 | 34 |
| $2^{20}$ elements, with $N\le 2^{28}$ and $2^{53}$ nonces ($C=2^{51}$) | 50 | 56 |

For the 128-bit digest, the constant 125.5 in Theorem 5 becomes 125.04 and 125.25. A scheme may leave the attacker no spare nonces. If its prover takes the first nonce that passes the test, and finds one with probability at least 0.99, as in Theorem 5(b), it still needs 26 strata. None of these figures applies to a scheme that claims only a bound of order $T^2/2^{128}$.

Our digests limit how far any lower bound for this game can go. A win against the pinned digest in the game of Section F is a win in the binding game with $N+q+5$ more queries. So with 16 grinding bits, at security $T/2^{128}$ and $T$ near $2^{49}$, no lower bound can exceed 65 calls. By averaging Theorem 1 over codes and objects at a fixed $T$, none can exceed 59 with the same grinding at security $`1.54\,T/2^{128}`$.

### Trees

For comparison, encode the object as a word, put the word under a Merkle tree, and link by opening random paths. Each node has its own oracle. A link to $d$ for $S'$ has a nonce, and $G(d,S',\text{nonce})$ returns the grinding test and the paths. The verifier checks that the test passes, that the hashes along the paths lead up to one root that gives $d$, and that the leaves at their ends are those of the encoding of $S'$. Let $p(m)$ be the largest probability that all the paths end in a given set of $m$ leaves.

A call holds three 256-bit values, so take a ternary tree of height 11, and a Reed–Solomon code of dimension 8,192 over a 256-bit field with three symbols in each leaf. Two objects agree on at most 2,730 of the $3^{11}$ leaves, a fraction $2^{-6.02}$. So 19 independent paths give $p\le 2^{-112}$, which is enough with 16 grinding bits, and 22 give $p\le 2^{-128}$. The verifier hashes the top 13 nodes once and nine more on each path, which makes $13+9\cdot 19=184$ or $13+9\cdot 22=211$ calls.

A *clustered* sampler saves a little more. It draws distinct nodes of one upper level and sends one or two paths into the subtree of each, so that paths share those nodes. In the ternary tree, 19 paths through 12 of the 27 nodes at depth 3 save seven calls. The best that a forger can do against it is to spread its leaves evenly over some of the subtrees.

**Lemma 11 (clustered paths).** Let a level have $M$ nodes, with equally many leaves below each. Draw $c$ distinct nodes in random order, and send $`t_i\in\{1,2\}`$ independent uniform paths down from the $i$-th, $t$ in all. They all end in a given fraction $f$ of the leaves with probability at most

```math
\max_{c\le m\le M}\ \frac{m(m-1)\cdots(m-c+1)}{M(M-1)\cdots(M-c+1)}\Big(\frac{Mf}{m}\Big)^t.
```

*Proof.* Let $x_v$ be the fraction of the leaves below node $v$ that are in the set, so that $\sum_vx_v=Mf$. The probability is the mean $F(x)$ of $`\prod_ix_{v_i}^{t_i}`$ over the draws. Maximize $F$ over all $x\ge 0$ with that sum, and take a maximizer with the fewest nonzero coordinates. Vary two of them, $x$ and $y$, with fixed sum $s$, and put $\pi=xy\in[0,s^2/4]$. By symmetry, $F$ is a combination with nonnegative coefficients of $1$, $s$, $s^2-2\pi$, $\pi$, $s\pi$ and $\pi^2$, and so is convex in $\pi$. If $x\ne y$, the maximum is at an interior point, so $F$ is constant in $\pi$, and $\pi=0$ gives a maximizer with fewer nonzero coordinates. Hence the $m$ nonzero coordinates all equal $Mf/m$. ∎

We consider four kinds of tree. In the first three the root is the digest.

- *Plain.* The nodes have 256 bits.
- *Short.* The nodes have 128 bits, so that a call holds six children. Like our short digest, this tree is for a fixed set.
- *Keyed.* Every node hashes four 128-bit children, or two symbols, beside a 256-bit key $\kappa=H^{\kappa}(S)$. The root has 256 bits. A link supplies the key, and the verifier does not check it. Only the digest's maker hashes $S$.
- *Pinned.* The nodes have 256 bits. A root that the prover makes need not cover a codeword, so we pin it as we pinned $v$: put $z=H^z(\text{root})$ and finish as in the pinned digest, with two more calls.

**Proposition 2 (trees).** Let any two different objects agree on at most $a$ leaves, fewer than all. Let a classical attacker make $T$ queries, counted as in Section A.

(a) It links the honest digest of an object of its choice to another object with probability at most $T2^{-g}p(a)+T^2/2^{257}$ in the plain tree, and $T2^{-g}p(a)+T/2^{128}+T^2/2^{256}$ in the keyed one.

(b) It wins the fixed game in the short tree with probability at most $T2^{-g}p(a)+T/2^{128}$.

(c) Suppose that every word agrees on $m$ or more leaves with fewer than $\Lambda'$ objects. It wins the binding game in the pinned tree with probability at most $T2^{-g}p(m-1)+T^2/2^{257}+T\Lambda^{\prime 2}k/2^{522}$.

*Proof.* In the plain and pinned trees, order the oracles from the leaves to the root, then $H^z$ and $H^d$ if present, and then $G$. Each 256-bit output, or $c$ in the case of $H^z$, has a slot in the input of the next oracle. Call a fresh answer a *hit* if it equals an earlier answer of the same oracle, or the content of its slot in an earlier query to the next one. Each earlier query offers at most one target, so a hit has probability at most $T^2/2^{257}$. Without one, every value that has a preimage in the final record has just one, which was asked before the value was used in its slot.

(a) In the plain tree, suppose that there is no hit. When $G$ is asked on the winning link, the record already holds the whole honest tree under $d$, which determines $S$. The opened nodes are honest ones, so the paths must end where $S$ and $S'$ agree. A query to $G$ gets such an answer with probability at most $2^{-g}p(a)$.

In the keyed tree, let the game evaluate the honest tree of $S$ as soon as $H^{\kappa}(S)$ is first asked. Three events are bad. A key may equal an earlier key, or the key in an earlier query to a node. A fresh root may equal an earlier root, or the $d$ in an earlier query to $G$. Each of these has probability at most $T^2/2^{257}$. Last, a query under a key $H^{\kappa}(S)$, at an input other than the honest one, may return the honest value of its node. Outside the first event, the key determines $S$ and the honest tree is fixed before such a query, so each succeeds with probability $2^{-128}$. Outside all three, $d$ determines the key and $S$ when $G$ is asked, and the opened nodes are honest.

(b) The honest tree is fixed at the start, and only the last of these events remains.

(c) Suppose that there is no hit. The two links, or the link and the honest digest, then share the root $\rho$ and have $S(z)=S'(z)$. When $H^z(\rho)$ is first asked, the record determines a partial word below $\rho$, and every leaf that is opened later belongs to it. If both objects agree with it on $m$ or more leaves, they are on a list of fewer than $\Lambda'$ that is fixed before $z$, and the union bound of Theorem 2 gives the last term. Otherwise one of them, which is not the object of an honest digest, agrees on fewer than $m$. That set of leaves is fixed when $G$ is asked on its link, and the paths must end in it. ∎

[trees.py](../../code/sets/coupled-short-tags/trees.py) chooses the paths so that the first term is below $T/2^{128}$. Counts without grinding are in parentheses.

| Tree | Leaves | Symbols per leaf | Nodes | Calls, independent paths | Calls, clustered paths |
| --- | --- | --- | --- | --- | --- |
| Plain, fan-in 3 | $3^{11}$ | 3 | 265,720 | 184 (211) | 177 (201) |
| Short, fan-in 6 | $4\cdot 6^6$ | 3 | 223,949 | 119 (137) | 111 (126) |
| Keyed, fan-in 4 | $4^9$ | 2 | 349,525 | 154 (175) | 148 (169) |
| Pinned, fan-in 3, uniform code | $3^{11}$ | 1 | 265,720 | 186 (213) | 179 (203) |
| Pinned, fan-in 3, folded code | $3^{11}$ | 32 | 265,720 | 222 (249) | 212 (238) |

These encodings have blow-ups of 64 to 68, against 56 for the 65-call digest. The pinned trees need a bound on lists.

- A uniform code, with 768-bit symbols and evaluated for free, has $m=2758$ and $\Lambda'\le 2^{22}$ except with probability $2^{-200}$. For a fixed word, the expected number of objects that agree with it on $m$ leaves is at most $2^k\binom{3^{11}}{m}2^{-768m}\le 2^{-60}$. So $\Lambda'$ of them occur with probability at most $2^{-60\Lambda'}$, and there are $2^{768\cdot 3^{11}}$ words.
- A Reed–Solomon code over $\mathrm{GF}(2^{24})$, folded to 32 symbols per leaf, [has](../../code/sets/coupled-short-tags/trees.out) $m=5522$ and $\Lambda'\le 2^{168}$. This is the list-decoding bound of [Guruswami and Rudra](https://arxiv.org/abs/cs/0511072) ("Explicit codes achieving list decoding capacity", IEEE Transactions on Information Theory, 2008), with interpolation in 8 variables at multiplicity 2,000.

Larger trees [take](../../code/sets/coupled-short-tags/trees.out) fewer calls. With independent paths and 16 grinding bits, a plain tree of $3^{14}$ leaves, with 7.2 million nodes, needs 11 paths and $13+12\cdot 11=145$ calls. A short tree of $6^{19}$ leaves, with about $2^{49}$ nodes, needs 3 paths and $1+19\cdot 3=58$ calls, one fewer than our short digest and with an explicit code. One path is enough at about $2^{124}$ nodes, where a keyed tree of $4^{62}$ leaves opens in 63 calls and a plain one of $3^{78}$ leaves in 79. But $T$ in Proposition 2(a) counts the calls that make the honest digest, so for these two it starts at $2^{124}$.

By [our lower bounds for hash graphs](../recursion/foreign-object-absorption.md), a verifier that descends from the root in a fixed pattern, without grinding, needs 100 calls at fan-in 3 and 64 at fan-in 6, in graphs of about 89,000 and 56,000 nodes. These bounds do not apply to our digest, in which every input depends on all earlier tags.

### Costs outside the count

The transcript of the 65-call digest has 3.6 million bits. Hashing it directly to get the challenge would take at least 4,669 calls, more than the 4,096 that rehash the set. So the count is meaningful only inside an enclosing proof that commits to the transcript anyway, and the same holds for trees. The tags add 186 kB to that proof's witness, beside 262 kB for the set, and must be committed before the positions are drawn. The value $S(z)$ adds one linear claim over $\mathrm{GF}(2^{512})$, with 4,096 terms. A circuit that evaluated it by Horner's rule would make 4,095 products in that field, whose results take as many bits as the set.

For 8,192 elements the positions carry 443 to 504 bits of challenge, against 332 or 384 for 19 or 22 independent paths in the ternary tree. Most strata have sizes that are not powers of two. Reducing a number with 8 spare bits modulo $N_j$ raises the probability of a position by a factor of at most $1+2^{-8}$. For the 59 strata of the 65-call shape that have more than one point, this takes about 950 bits, after rounding each size up to whole bits. Deriving these bits would add two calls with 512-bit outputs, or four with 256-bit ones.

The bias multiplies the term in $2^{-g}$ of Theorems 1 to 4 by that factor for each such stratum, which comes to at most 1.26 for the 65-call shape. It raises the constants 0.69 and 1.54 of the 65- and 59-call bounds to 0.86 and 1.66. The 6 and 11 of the quantum bounds [still hold](../../code/sets/coupled-short-tags/quantum.out), at $\zeta=2^{-114}$.

Outside the circuit, [hashing all the points](../../code/sets/coupled-short-tags/hash_points.rs) of the 65-call shape with keyed BLAKE3, 16 at a time, takes 2.3 ms on one core of a Xeon 8375C, or 15 ns per call. Encoding would come on top of that, and a real code would have to be proved in the circuit as well. Even if some linear code over $\mathrm{GF}(2^{64})$ had a suitable list property, we expect that committing to the tags and proving the encoding would use up the gain over trees.

## H. Limits and open problems

**An explicit good code.** This is the main open problem. Goodness is a form of list recovery, which bounds the number of codewords that can be assembled from given lists of symbols, here with lists of size $2^{128}$. It ranges over more than $2^{600\bar{T}}$ query logs, and we know no way to test a published code for it. Three shortcuts suggest themselves.

- *Limited independence.* Lemma 2 reads the code at only $\Lambda(q+1)$ prefixes at a time, so that much independence is enough. But a random polynomial of that degree, over a field that holds the $2^{23}$ input bits of the largest stratum, still takes about $2^{162}$ bits to write down, or $2^{97}$ at the quantum parameters.
- *A code derived from a hash chain.* This costs at least $k/b$, or 2,731, calls and is not independent of the oracles. Nor is it good: about $2^{k-512}$ objects share a 512-bit state, and with it their tags and $v$.
- *Linear codes.* We conjecture that they are not good at these parameters. Sums of codewords that vanish on different blocks of positions give many words from few symbols, as in Proposition 3 of [binding with multiplicity codes](../short-proofs/multiplicity-code-binding.md). This would stop our proof, though it would not by itself give a forgery.

A property weaker than goodness might be enough classically, but it would need its own quantum proof. [Yamakawa and Zhandry](https://eprint.iacr.org/2022/434) hash each symbol of a list-recoverable code to one bit, and get a function that is one-way against classical queries and easy to invert with quantum ones.

**Two layers.** A more modest goal is an explicit digest with one layer of tags under a short tree. Can it link the honest digest of a fixed set in fewer calls than a tree of like size, once its code is paid for? The page on multiplicity codes builds a two-layer scheme at other parameters.

**The true count.** For a 128-bit digest under the conditions of Section G, with 16 grinding bits and security $`1.54\,T/2^{128}`$, the best stratified verifier makes between 34 and 59 calls. Theorem 5 does not cover other verifiers, strata whose sizes depend on the run, imperfect completeness, or several digests that share calls. For general verifiers, Theorem 1 of [the page on canonical set digests](canonical-set-digests.md) gives weaker bounds in a related game.

**Asymptotics.** We conjecture that at security level $\lambda$ the best stratified verifier makes $`(2+o(1))\,\lambda\log_2(k/\ell)/(\log_2b)^2`$ calls, when $b\ge(1+\epsilon)\lambda$ and $\log_2(k/\ell)\gg\log_2b$. The evidence is Theorem 6 and Corollary 1 of [binding by spot checks](../short-proofs/spot-check-binding-calls.md). That page uses the same construction to bind a prover to a list of objects, and proves this order of growth, up to constants, in a different range of parameters. We do not expect the formula to extend to correlated checks, since trees of very large blow-up should beat it.

**Use inside a proof.** We leave open the composition with a real commitment to the transcript, recursion, and extraction of $S$ from $d$. Hiding is open too. The digest is deterministic, so anyone can test a guess at the set, and the shape reveals $n$ unless the set is padded. Against many honest targets at once, the short digest also loses as many bits as the logarithm of their number.

## I. Programs and Lean

The [programs](../../code/sets/coupled-short-tags/) include a toy version of our digest, [linear_toy.py](../../code/sets/coupled-short-tags/linear_toy.py), with 768-bit objects, a random linear code and two or three checks in each of four strata. There a forger can spend its budget by solving linear equations. We test the simplest case, in which it makes one query for each true tag that it buys, and so pays for all 32 bits of the toy's input. Over the four levels at which this budget allows a forgery, 20 of 32 attempts within the budget found a transcript, against none of 32 that asked for one more true tag. Depending on the level, the transcripts found pass with probability between about $2^{-15}$ and $2^{-7}$, within 0.6 bits of the prediction.

The toy also shows why each rule is there. Put the honest tags on top of an object chosen to keep about a quarter of the first stratum's inputs, and they pass with probability about $2^{-5}$ without coupling, against $2^{-28}$ with it. Without $S(z)$, a prover links two objects to one digest. If the tags may be fixed after the positions, a forger simply makes the checked ones true.

The [Lean files](../../lean/sets/coupled-short-tags/) check three steps of Section F:

- the sampling step of Lemma 10(b), learned inputs included, for a fixed view $c$ and fixed objects and randomness of both runs, each of which asks distinct inputs, with the table refreshed between the runs as in the proof (`SoftPlant.path_joint`, `SoftPlant.glued_indep`, `SoftPlant.learned_kept`);
- the bound of Lemma 10(a), with the drop of $\rho_s$ at each step as a hypothesis (`PlantingBounds.learner_tail`);
- the chain of inequalities for the nonce search in Theorem 5 (`PlantingBounds.nonce_search`).

The games, query counts, quantum statements and numbers are not formalized.

## J. Related work

The closest constructions put one parallel layer of hashes over an encoding with a list-recovery property. [Maurer and Tessaro](https://eprint.iacr.org/2007/229) call such encodings input-restricting families, and use them to extend the domain of a public random function beyond the birthday bound. Dodis and Steinberger ("Domain extension for MACs beyond the birthday barrier", Eurocrypt 2011) use such encodings for MACs, and [Haitner, Ishai, Omri and Shaltiel](https://doi.org/10.1007/978-3-662-48000-7_9) hash the symbols of a list-recoverable code in parallel to get a collision-resistant function. [Komargodski, Naor and Yogev](https://eprint.iacr.org/2017/486) and [Bitansky, Kalai and Paneth](https://eprint.iacr.org/2017/488) use list-recoverable codes to commit to long strings from hashes that resist only multi-collisions. [Holmgren, Lombardi and Rothblum](https://eprint.iacr.org/2021/286) connect list recovery to Fiat–Shamir, and like us they need it for extremely large input lists. Our digest stacks many such layers, couples them, and checks each one only once. Its pin is the out-of-domain sampling of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), hashed into the digest.

The coded Merkle trees of [Yu et al.](https://eprint.iacr.org/2019/1139) also encode each layer of hashes as the data of the next. Their aim is data availability, and they use full-length hashes and open paths. [Chiesa and Yogev](https://eprint.iacr.org/2021/281) shorten succinct arguments by using trees with short labels.

The proofs of sequential work of [Mahmoody, Moran and Vadhan](https://eprint.iacr.org/2011/553) and of [Cohen and Pietrzak](https://eprint.iacr.org/2018/183) spot-check committed labels that depend on earlier labels. As in Proposition 1, the labels that pass are not unique. A link likewise stops short of proving that the digest was computed correctly, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that computations which query a random oracle have no succinct arguments in general.

Among lower bounds, [Chiesa and Yogev](https://eprint.iacr.org/2020/1427) give asymptotic barriers to succinct arguments whose verifiers make few oracle queries. [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178) build on these to bound the length of arguments with *salted soundness*, in which an attacker may resample oracle answers much as our forger retries nonces.
