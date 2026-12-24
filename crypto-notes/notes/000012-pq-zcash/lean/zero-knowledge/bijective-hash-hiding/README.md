# Lean for hiding commitments from a bijection

[FixedCoinRuns.lean](FixedCoinRuns.lean) proves freezing and Lemma 1(a) of [hiding commitments from a bijection and a random string](../../../notes/zero-knowledge/bijective-hash-hiding.md). The results are exact equalities and counts, and use no property of a concrete hash.

## Freezing

A prover, with its randomness fixed, maps the challenges so far to its next message. A verifier is any deterministic function `f` from the history and that message to the next challenge.

`AdaptiveViews.run_iff` says that the run against `f` produces a given view exactly when two things hold: the view's challenges are those that `f` picks, and the run with those challenges fixed in advance produces the view. This is the freezing argument of Section 2.

`AdaptiveViews.wi` compares two provers, each with a finite set of random choices. Its hypothesis is that they give the same probability to each view in a set `Good` when fed that view's challenges. It concludes that they give it the same probability against any `f`. Probabilities are sums of real weights, which may be arbitrary. Lemma 3 uses this step on its ideal attempts, with the good views that avoid $B_w$ and $`B_{w'}`$ as the set. The commitments, the tossed challenges and the failed attempts are treated on the page.

A two-round prover for a secret bit shows both sides. Its second message is masked only if the first challenge is set. On such views the two secrets look alike to every `f` (`AdaptiveViews.masked_wi`), and on another view a verifier tells them apart (`AdaptiveViews.masked_leak`).

## The collision count

`CommitCollisions.coll` takes a family `h` of functions from $U$ to $V$, indexed by $H$, in which any two distinct inputs are sent to any given pair of outputs by exactly $a$ members. It also takes a map `phi` from $U\times V$ to $Y$ under which every point has exactly $r$ preimages. The number of triples $(u,u',k)$ with `phi u' (h k u') = phi u (h k u)` is then at most

```math
|U|\,|H|+|U|\,|V|\,r\,a.
```

Since $a=|H|/|V|^2$ and $`r=|U|\,|V|/|Y|`$, dividing by $|U|^2|H|$ bounds the mean collision probability of a commitment by $1/|U|+1/|Y|$. With $|U|=M^2$ and $|Y|=M$, that is the mean chi-square divergence of at most $1/M$ in Lemma 1(a).

## Lemma 1(a)

`CommitCollisions.chiSq` is the chi-square divergence from uniform of a commitment's digest under a uniform salt, and `CommitCollisions.chiSq_eq` expresses it by the collision count.

`CommitCollisions.mean_chiSq_le` takes the salts in a finite field $F$, an additive map $\pi$ from $F$ onto a group $V$, any bijection $P$ from $F\times V$ to $V\times W$ and any $c\in V$. The key is $h(u)=\pi(au+b)$ and the digest is the first part of $P(u,c+h(u))$. The mean divergence over all $(a,b)$ is at most $|V|/|F|$. `CommitCollisions.page_chiSq_le` is the page's case, for a bijection of $K^{24}$ and any coordinates on the field of $p^{16}$ elements, with the bound $1/p^8=1/M$. `CommitCollisions.page_field` shows that such coordinates exist, and that $2^{31}-2^{24}+1$ is prime.

`CommitCollisions.no_key` shows what the key is for. Without it, the bijection that swaps its inputs has divergence $|V|-1$, the largest possible (`CommitCollisions.chiSq_le`).
