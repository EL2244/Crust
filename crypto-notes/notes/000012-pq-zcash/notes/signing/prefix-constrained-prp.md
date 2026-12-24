# A one-key prefix-constrained PRP from ideal symmetric primitives

A pseudorandom permutation (PRP) is *prefix-constrained* if its owner can hand out a key that computes it on just the inputs with a given prefix. Everywhere else it should still look random to the key's holder. Such a key is like an address: a sender evaluates it, and one inversion tells the owner which address was used. [Boneh, Kim and Wu](https://eprint.iacr.org/2017/477) ask whether these permutations exist (their Remark 3.18).

We build one from a random oracle and an ideal cipher, for one key and one prefix length. The trick is to shuffle some of the owner's secrets with the holder's, so that the holder can use them without knowing which are which.

## The idea

Split the input into a prefix $d$ and a suffix $u$. It is natural to encrypt $u$ under a key that belongs to $d$, giving $t$, and then to encrypt $d$ under a key $m$ derived from $t$. But the holder has to compute $m$ too, and could then decrypt everyone's prefix.

So we let $m$ depend on a further part $w$ of the output. Take one bit first, with $+$ for xor. Compute a pseudorandom bit $\Gamma$ from $t$ with keys common to all prefixes, and another, $\Delta$, with keys that depend on the prefix. Publish $w=\Gamma+\Delta$, and put $m=\Gamma+kw$ for a secret bit $k$. The owner can find $m$ without knowing the prefix.

Now $m$ is $\Gamma$ if $k=0$, and $\Delta$ if $k=1$. The holder gets both lists of keys, unlabeled, with the one that yields $m$ first. It can compute its own values $w^0$ and $m^0$ at any $t$, yet the lists say nothing about $k$. With $b$ such bits side by side, and $`*`$ for bitwise and, any other output with the same $t$ has

```math
m=m^0+k*(w+w^0).
```

To decrypt it, the holder must guess a bit of $k$ wherever $w$ differs from $w^0$.

A permutation has no spare room, so $w$ must also carry part of the prefix. We encode the prefix as a polynomial $c$ of degree below $\kappa$, and add $c(0)$ into $w$. Under $m$ we encrypt only the values of $c$ on a set $J$ of $\kappa-1$ other points. These values select the keys for $\Delta$, so the owner who decrypts them can recover $c(0)$.

With a fixed $J$, our scheme would leak $k$. The holder flips bit $i$ of $w^0$, guesses $k_i$, encrypts its own values on $J$ under the resulting $m$, and asks for the inverse. A right guess leads to the polynomial that agrees with the holder's on $J$ and differs in bit $i$ at 0, while a wrong one leads somewhere random. So the guess is confirmed if two values of $t$ with the same $J$ give the same prefix.

We therefore hash $t$ to choose $J$. Two different sets cover at least $\kappa$ points, so no other polynomial agrees with the holder's on both. In a [toy version](../../code/signing/prefix-constrained-prp/prp.py), the test confirms every right guess when $J$ is fixed, and none when each $t$ has its own $J$.

## The construction

Let $H$ be a random oracle, and $E$ an ideal cipher whose key is written first. The prefix has $\kappa b$ bits, with $\kappa\le b/2$, and the suffix has $n$. Fix $`L<2^b`$ nonzero points of $F=\mathrm{GF}(2^b)$. A long hash of $t$ indexes a set $J(t)$ of $\kappa-1$ of them.

The owner holds a $\lambda$-bit seed. Hashed with all the sizes, it gives $`k,o\in\{0,1\}^b`$ and $\lambda$-bit keys $s$, $K_d$, $`G_{ij}`$ and $`D_{ijv}`$, for each prefix $d$, bit $i\le b$, point $j$ and value $v\in F$. Each use of $E$ or $H$ has its own domain, except that the two in step 3 share one. To compute $\pi(d,u)=(t,w,z)$:

1. Read $c=E(s;d)$ as a polynomial over $F$ of degree below $\kappa$.
2. Put $t=E(K_d;u)$ and $J=J(t)$.
3. Let $\Gamma_i$ be the xor over $j\in J$ of the bits $`H(i,j,G_{ij},t)`$, and $\Delta_i$ that of the bits $`H(i,j,D_{i,j,c(j)},t)`$.
4. Put $w=\Gamma+\Delta+c(0)$, then $`m=\Gamma+o+k*w`$, and $`z=E((m,t,w);c|_J)`$.

The three parts have $n$, $b$ and $(\kappa-1)b$ bits, so nothing expands. From any output the owner recovers in turn $m$, $`c|_J`$, $\Delta$, $c(0)$, $c$, $d$ and $u$.

The key for $d$ holds $d$, $K_d$, $c$ and, for each $i$, two lists in positions 0 and 1. Position $k_i$ has the keys $`G_{ij}`$ for all $L$ points, with the offset bit $o_i$. The other has the keys $`D_{i,j,c(j)}`$, with the offset $`o_i+c(0)_i`$. The holder hashes each list as in step 3 and adds its offset. The two results sum to $w_i$, and the one in position 0 is $m_i$. To invert, the holder decrypts $t$ with $K_d$.

For other prefix lengths, shorten $c(0)$, $k$ and $o$ to $b'\ge b-\kappa$ bits, and read $b'$ for $b$ in the bound below.

## Security

We use two games of Boneh, Kim and Wu, both of which allow evaluation and inversion queries. In their Definition 3.3, the adversary must tell $\pi$ from a random permutation. In Definition 3.12 it may also ask for keys, and must tell from random the value at a *challenge*, a new input of its choice that its keys do not cover. It may not evaluate that input or invert that value.

**Theorem (one key).** For every $H$, $E$ and seed, $\pi$ is a permutation, and the key for $d$ computes it exactly, in both directions, on the inputs with prefix $d$. In either game, a classical adaptive adversary with $Q$ queries to the game and the oracles, at most one of them for a key, has advantage

```math
O\left(Q2^{-b/8}+Q^2\left(2^{-0.188b}+2^{-n}+1/\binom{L}{\kappa-1}+b\kappa 2^{-\lambda}\right)\right).
```

This is negligible for polynomial $b,n=\omega(\log\lambda)$, $\kappa=\omega(1)$ and polynomial $L\ge\lambda\kappa$. The bound also holds for many challenges, if $Q$ counts them.

*Proof.* Correctness was shown above. For the bound we use [Patarin](https://doi.org/10.1007/978-3-642-04159-4_21)'s H-coefficient technique: the transcript of an ideal run is rarely bad, and each good transcript is nearly as likely in the real run. The superscript 0 marks the holder's prefix and values.

In the ideal run, answers are uniform. So is the key, apart from the sums of its offsets, and $H$ and $E$ are programmed to fit earlier answers at $d^0$. The string $k$ is drawn and shown last. A real challenge counts as an evaluation. A random one has the same ideal run, and in the real run it is a coin that the adversary could toss itself, so it is neither an entry nor an evaluation below. Many random challenges are coins up to a birthday term. We may assume that the adversary asks nothing that an earlier answer or its key tells it, takes a key at the end if it has none, and finishes by computing $w^0$ and $m^0$ at each $t$.

*Entries.* An *entry* is a query with its answer, $(d,u,t,w,z)$, where $d\ne d^0$. The *cipher key* of any answer is $(m,t,w)$. An entry is *near* if $w$ and $w^0$ differ in fewer than $b/8$ bits, and otherwise *far*. The entry and its prefix are *opened* if a cipher query shows that $E((m,t,w);y)=z$, which forces $`c|_J=y`$. Openings have three types, of which the first two make $c$ *known*.

- Type A: $`y=c^0|_J`$. Then $\Delta$ is the holder's, so $c(0)=c^0(0)+w+w^0$.
- Type B: $`y=c'|_J`$, where $t$ came from an evaluation at a known $c'$, with answer $w'$. Likewise $c(0)=c'(0)+w+w'$.
- Type C: any other $y$.

So a known $c(0)$ is $w+w^0$ plus a *center*, which is $c^0(0)$ or $c'(0)+w'+w^0$.

*Good transcripts.* We ask four things.

1. Each evaluation, even at $d^0$, returns a $t$ new to all queries, and each inversion returns a new prefix. Distinct $t$ have distinct $J$. No entry has the holder's own output.
2. No far entry's cipher key is queried, so opened entries are near. Before the holder's key is issued, none of its strings is queried, nor is the cipher key of any answer. The holder's paired lists differ throughout each $J(t)$ met. An opening made after its entry has type C.
3. Each prefix has at most one near entry. Each $t$ has at most one *link*, an unopened entry whose prefix is opened.
4. Each evaluation at a known $c'$ has $`c'|_J\ne c^0|_J`$. The centers of these evaluations and $c^0(0)$ are pairwise at least $b/4$ apart.

In the ideal run, 1 is a birthday bound. In 2, a query hits a far cipher key with probability at most $2^{-b/8}$, since $k$ is drawn last. The rest of 2 holds because the holder's key and new cipher values are fresh.

For 3, evaluations return a uniform $w$, and so are far. Thus only the inversion that introduced a prefix can be near, and only the evaluation that introduced $t$ can be a link. The exception is an evaluation at whose $t$ an inversion later introduces $d^0$, since the adversary then chooses $w^0$. Its prefix may be opened there, and the inversion that introduced that prefix is then a link. But all this precedes the key, so older entries at other $t$ are far. If an evaluation introduced the link's $t$, its prefix is older still and has no near entry, so 3 still holds.

For 4, take the first violation. Given $k$, condition 2 fixes $c'$ before the evaluation draws $J$ and $w'$, and $c'\ne c^0$ by 1 and the older centers. So $c'$ and $c^0$ agree on at most one set $J$. The new center is uniform, and falls within $b/4$ of a given one with probability at most $2^{-0.188b}$.

*The real run.* The key and oracles have the same distribution for every $k$, so the key, the oracle queries and the answers at $d^0$ are at least as likely as in the ideal run. It remains to give each entry its ideal probability, $2^{-n-\kappa b}$.

Draw the hidden keys when first needed. Up to the term in $\lambda$, they are distinct and never queried. Then each entry's $t$ has probability at least $2^{-n}$, and the vectors $`h(j,v,t)=(H(i,j,D_{ijv},t))_i`$ with $v\ne c^0(j)$ are uniform. An entry also needs (W) that the xor of $h(j,c(j),t)$ over $`S=\{j\in J:c(j)\ne c^0(j)\}`$ fits $w$, and (Z) that $E$ takes $`c|_J`$ to $z$.

By 1, the entries are the edges of a forest on the prefixes and the values $t$. Direct each opened entry from $t$ to its prefix, and each link from its prefix to $t$. By 2 and 3 no vertex has two parents, and we draw the vectors $h$ from the roots down.

- At a link, $S$ is not empty. A prefix of type A already agrees with $c^0$ on another $J$, and type B is covered by 4. For type C, $c(0)$ is uniform, and $c(j)$ at a point outside the opening's set is injective in $c(0)$. So $`c|_J`$ takes any given value with probability at most $2^{-b}$. Thus (W) has probability $2^{-b}$ whatever was drawn above, and biases none of it. The link is far, so (Z) has probability at least $2^{-(\kappa-1)b}$.
- At an opened entry, (W) and (Z) fix $c$. For type C, $c(0)$ is uniform given the vectors at all other $t$ not below, unless $y$ equals the values of the link at this $t$. That link's prefix would have type C too, so this has probability at most $2^{-b}$.

The polynomials so fixed differ from each other and from $c^0$. At one $t$, distinct outputs give distinct polynomials. At different $t$, two of type A agree with $c^0$ on different sets, any other two known ones have distant centers, and type C has a uniform $c(0)$. So $E(s;\cdot)$ yields each with probability at least $2^{-\kappa b}$.

Last, an unopened prefix has a uniform $c$. Each of its entries therefore has a vector $h$ of its own and a new cipher input, and counts like a link. The exceptions together cost $O(Q^22^{-b})$. $\square$

## Without the ideal cipher

In the range where the bound is negligible, $H$ alone suffices. On even lengths $E$ can be an 8-round Feistel network, by the indifferentiability theorem of [Dai and Steinberger](https://eprint.iacr.org/2015/1069). That replaces $Q$ by $O(Q^4)$ and adds their error term once for each key of $E$ that is used. The term is negligible but large, about $2^{23}Q^82^{-n/2}$ on the suffix.

An odd length $\ell$ takes two ciphers on $\ell-1$ bits. Encrypt all bits but the first, with that bit appended to the key, and then, in another domain, all bits but the last in the same way. The result is indifferentiable from an ideal cipher up to $O(Q^22^{-\ell})$, which the bound absorbs. To see this, note that the middle value shares its first bit with the input and its last with the output. Asked about an input or an output, the simulator reads the other from the ideal cipher and draws the inner $\ell-2$ bits of the middle value. Asked about a new middle value, it draws inputs with the right first bit until the output has the right last bit, in two tries on average. It errs only when a new value meets an earlier one.

## Sizes and limits

The sizes are large. With an ideal $E$ and constants dropped, each term is at most $2^{-60}$ at $Q=2^{64}$ if $b=1000$, $n=190$, $\lambda=205$, $\kappa=39$ and $L=500$. We [compute](../../code/signing/prefix-constrained-prp/sizes.py) a prefix of 39 kbit and a key of 26 MB. Taking $\kappa=81$ and $L=200$ gives 81 kbit and 10 MB. An evaluation hashes $2b(\kappa-1)$ keys, which is 76,000 or 160,000, and the owner first derives each from the seed. With a Feistel network for $E$ the bound gives nothing at these sizes, since a single error term reaches 1 at about $Q=2^9$ when $n=190$.

A holder who finds a collision $J(t)=J(t')$ in our scheme can still learn $k$ by confirming guesses, which is why the bound has a birthday term in the number of sets. Two keys also reveal $k$, since the lists that they share are those of the $`G_{ij}`$.

The theorem needs a long prefix and a long suffix, and the short cases are simple. A prefix of $O(\log\lambda)$ bits is impossible by Theorem 3.16 of Boneh, Kim and Wu, since its key covers a non-negligible fraction of the domain. With a longer prefix, a suffix of $O(\log\lambda)$ bits is easy for any number of keys: take a strong PRP on the whole input, and let the key be the table of its $2^n$ values at the prefix.

When both parts are long, two keys without obfuscation remain open. So do quantum queries, a prefix length not fixed in advance, and one key from one-way functions. For the last, the version from $H$ alone shows that there is no random-oracle separation.

## Related work

The two encryptions that we started from are the frame of Proposition 13 of [the page on stateless addresses](../delivery/blind-address-issue.md). With one-way functions and no ideal model, it gives many keys from indistinguishability obfuscation, or one from a suitable shift-hiding shiftable function. That one key is chosen before the parameters and is only computationally correct. [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) also ask for a prefix-constrained PRP, for quantum money. They need a puncturable key as well, which ours is not.

The relation between $m$ and $w$ is the correlation used in oblivious-transfer extension, as in [Roy](https://eprint.iacr.org/2022/192)'s SoftSpokenOT. The unlabeled lists recall the dummy keys of [Davidson, Katsumata, Nishimaki and Yamada](https://eprint.iacr.org/2018/982).
