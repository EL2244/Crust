# A mixing bound for separately checked shuffles

Two parties hold secret shares of a list of $n$ items, and want to shuffle it by a permutation that only one of them knows. A check afterward catches tampering, but the check itself can leak. The other party adds an error at position $i$ before the shuffle, and subtracts it at position $j$ after. If the permutation sends $i$ to $j$, the errors cancel, the check passes, and the cheater knows where that item went. This is *selective failure*: the attacker bets on a fact about the secret, and is caught only if it loses the bet.

[Song et al.](https://eprint.iacr.org/2023/1794) describe such attacks, and defend against them by shuffling $B$ times in a row, with a fresh permutation and a check for each stage. The secret is then the product of $B$ permutations, and the attacker can bet only on the factors, one at a time. If it may bet on anything about each factor, how large must $B$ be?

Over all permutations of the list, each stage buys only one bit. The attacker bets that every factor is an even permutation. It wins all its bets with probability $2^{-B}$, and then knows that the product is even, however long the list.

Among bets at even odds, parity is the only one that survives multiplication intact, and without it each stage buys much more. Bolder bets reveal more but are rarely won, so we weigh what the attacker learns by its probability of passing every check. Let the factors be even permutations of $n\ge 6$ items. Whatever the bets, the attacker's weighted advantage in telling the product from a fresh even permutation is then at most

```math
2^{-B-1}(n-1)^{-(B-1)/2}.
```

Each further stage divides the bound by $2\sqrt{n-1}$, rather than by 2. With $2^{10}$ items, 8 stages reach $2^{-40}$, where the bets on parity would force 39. If two of the items are indistinguishable dummies, the same bound holds against a uniform arrangement of the real ones.

For even $n$ and odd $B$, bets that follow the first item meet the bound. Bet that the first stage sends position 1 into the front half of the list, that the second fills position 1 from the front half, and that the third again sends position 1 into the front half. These bets link up only if the second stage happens to pick our item out of the $n/2$ in that half. When all three are won, the item ends in the front half with probability $\frac{1}{2}+\frac{1}{2(n-1)}$, which is hardly better than a guess.

The proof applies a mixing inequality for groups, due to [Gowers](https://arxiv.org/abs/0710.3877) and to Babai, Nikolov and Pyber. The bound is statistical, so it holds however much computation, classical or quantum, goes into choosing the bets and examining the result. It is a theorem about a game, and a protocol that wants to use it must show that a cheater can do no more than play that game.

## 1. The game

The argument works in any finite group $G$, such as $S_n$, the group of all permutations of $n$ items, or $A_n$, the group of even ones. We write $\mathbb{E}$ for the mean over $G$.

**The product.** Draw the *factors* $s_1,\ldots,s_B$ independently and uniformly from $G$. Put

```math
x_1=s_1,\qquad x_t=s_t\,e_t(x_{t-1}),
```

where $e_2,\ldots,e_B$ are fixed bijections of the set $G$. When these are all the identity, $x_B$ is the plain product $s_B\cdots s_1$. They are there to allow a fixed rearrangement between stages.

**The tests.** The attacker's bet on stage $t$ is a *test*, a function $f_t:G\to[0,1]$. It passes with probability $f_t(s_t)$, using randomness of its own. So test $t$ passes with overall probability $p_t=\mathbb{E}f_t$, and all of them pass with probability $P=\prod_t p_t$.

**The outcome.** We compare two versions of the game. If any test fails, the run aborts, and both versions output every factor and the result of every test. If all tests pass, *Real* outputs $x_B$, and *Ideal* outputs a fresh uniform element of $G$. We write $\Delta$ for the statistical distance between the two outputs.

Fixing the tests in advance loses nothing. An attacker may choose each test after seeing the earlier ones pass, but only one sequence of choices leads to a run in which all pass. The tests and the maps $e_t$ may also be random, provided that their randomness is independent of the factors: we condition on it, and take the $p_t$ for each of its values.

## 2. The bound

How well a fact can survive multiplication is measured by the group's representations. A *representation* assigns a matrix to each group element so that products go to products, and its *degree* is the dimension of the matrices. Let $D$ be the least degree of a nontrivial complex irreducible representation of $G$.

Parity, written as a sign $\pm 1$, is a representation of $S_n$ of degree 1, so there $D=1$. In $A_n$ the sign is trivial. For $n\ge 6$, the best that remains is to track where each item goes, with permutation matrices acting on the $(n-1)$-dimensional space of vectors whose entries sum to zero.

**Theorem 1 (separate tests).** For any tests $f_1,\ldots,f_B$ and bijections $e_2,\ldots,e_B$,

```math
\Delta\le\frac{1}{2}D^{-(B-1)/2}\prod_t\sqrt{p_t(1-p_t)}\le\varepsilon:=2^{-B-1}D^{-(B-1)/2}.
```

For $G=A_n$ with $n\ge 6$, we have $D=n-1$.

The distance $\Delta$ is taken over the whole outcome, aborts included. Given that all tests pass, the product is at distance $\Delta/P$ from uniform, which can be large: an attacker who guesses every factor outright almost always aborts, but knows the product when it does not.

### Each multiplication mixes

For real functions on $G$, write $\Vert f\Vert^2=\mathbb{E}f^2$, and define the convolution $`(f*g)(x)=\mathbb{E}_y\,f(xy^{-1})g(y)`$. If $f$ and $g$ are the densities of two independent group elements, relative to the uniform distribution, then $`f*g`$ is the density of their product.

**Lemma 2 (mixing; Gowers, and Babai, Nikolov and Pyber).** If $\mathbb{E}f=0$, then $`\Vert f*g\Vert^2\le\Vert f\Vert^2\Vert g\Vert^2/D`$.

The reason is that convolution by $f$ has only a fixed amount of stretching to share among all directions. By symmetry, a direction that it stretches comes with at least $D-1$ others that it stretches equally, so none can get more than a $1/D$ share.

*Proof.* We may assume that $f\ne 0$. On complex functions, the map $`T:g\mapsto f*g`$ has matrix entries $f(xy^{-1})/|G|$, so $`T^{*}T`$ has trace $\Vert f\Vert^2$. Let $\theta>0$ be the largest eigenvalue of $`T^{*}T`$, and $W$ its eigenspace. No eigenvalue is negative, so $\theta\dim W\le\Vert f\Vert^2$.

Both $T$ and $`T^{*}`$ commute with right translations, so $W$ is a representation of $G$. Since $\mathbb{E}f=0$, the map $T$ kills the constant functions. So $W$ is orthogonal to them, and has no nonzero fixed vector. Hence $\dim W\ge D$, and $\Vert Tg\Vert^2\le\theta\Vert g\Vert^2\le\Vert f\Vert^2\Vert g\Vert^2/D$. ∎

*Proof of Theorem 1.* We follow the density of the partial product over the runs that have not aborted,

```math
F_t(x)=|G|\cdot\Pr[\text{tests }1,\ldots,t\text{ pass and }x_t=x].
```

Then $F_1=f_1$. To reach $x_t=x$ from a given $`x_{t-1}`$, the factor must be $`s_t=x\,e_t(x_{t-1})^{-1}`$. Summing over $`x_{t-1}`$ gives

```math
F_t=f_t*(F_{t-1}\circ e_t^{-1}).
```

For any $f$ and $g$, we have $`\mathbb{E}(f*g)=\mathbb{E}f\cdot\mathbb{E}g`$ and $`f*g-\mathbb{E}(f*g)=(f-\mathbb{E}f)*(g-\mathbb{E}g)`$. Composing with a bijection changes neither the mean nor the variance. So $\mathbb{E}F_B=P$, and Lemma 2 gives

```math
\mathrm{Var}\,F_t\le\mathrm{Var}\,f_t\cdot\mathrm{Var}\,F_{t-1}/D.
```

Because $f_t^2\le f_t$, each test has $`\mathrm{Var}\,f_t\le p_t(1-p_t)\le 1/4`$. Real and Ideal agree on aborts, so

```math
\Delta=\frac{1}{2}\mathbb{E}|F_B-P|\le\frac{1}{2}\sqrt{\mathrm{Var}\,F_B},
```

and both bounds follow. For $A_n$, Lemma 3 gives $D\ge n-1$, and the $(n-1)$-dimensional representation above, which has no nonzero fixed vector, gives $D\le n-1$. ∎

**Lemma 3 (least degrees).** For $n\ge 6$, the irreducible representations of $S_n$ other than the trivial one and the sign, and the nontrivial irreducible representations of $A_n$, have degree at least $n-1$.

*Proof.* The irreducible representations of $S_n$ correspond to the Young diagrams $\lambda$ with $n$ cells, and we write $f^{\lambda}$ for their degrees. We use three facts from [Fulton and Harris](https://doi.org/10.1007/978-1-4612-0979-9)'s *Representation Theory* (Lectures 4 and 5). The single row is the trivial representation, and the single column is the sign. Restriction to $`S_{n-1}`$ gives one summand for each *child* of $\lambda$, a diagram left by removing one corner cell, so $f^{\lambda}$ is the sum of the degrees of the children. And every irreducible representation of $A_n$ is the restriction of a diagram that differs from its transpose, or one of two halves of equal degree of the restriction of a symmetric diagram.

*The group $S_n$.* We prove the claim for $n\ge 5$, by induction. At $n=5$ the degrees other than 1 are 4, 5 and 6. Let $n\ge 6$, and let $\lambda$ be neither a row nor a column. If one of its children is, then $\lambda$ is $(n-1,1)$ or its transpose, and its other child has degree at least $n-2$, so $f^{\lambda}\ge n-1$. Otherwise every child has degree at least $n-2$, and two children give $2(n-2)\ge n-1$. A diagram with one child is a rectangle with at least two rows and two columns. At $n=6$ its child is $(3,2)$ or the transpose, of degree 5. For larger $n$ its child has two children, neither a row nor a column, so $f^{\lambda}\ge 2(n-3)\ge n-1$.

*The group $A_n$.* It remains to show that $f^{\lambda}\ge 2(n-1)$ for symmetric $\lambda$ and $n\ge 6$. Such a diagram has at least $(n-1)/2$ cells outside its first row, and as many outside its first column. So removing fewer cells than that leaves neither a row nor a column. With three or more corners, $f^{\lambda}\ge 3(n-2)\ge 2(n-1)$. This covers $n=6$, where $(3,2,1)$ is the only symmetric diagram. With two corners and $n\ge 7$, each child keeps the other corner and gains a new one, so there are at least four grandchildren, and $f^{\lambda}\ge 4(n-3)$. With one corner the diagram is a square and $n\ge 9$. Its child is symmetric with two corners, so $f^{\lambda}\ge 4(n-4)\ge 2(n-1)$. ∎

The lemma fails for $A_5$, which has a representation of degree 3. [A script](../../code/zero-knowledge/shuffle-mixing-bound/degrees.py) lists the least degrees up to $n=40$, by the hook length formula.

### Two dummies hide the parity

An application usually wants every arrangement of its items to be equally likely, and not just the even ones. Two dummy items provide this. Swapping the dummies flips the parity and moves no real item, so every placement of the real items comes from exactly one even permutation and one odd one.

**Corollary 4 (two dummies).** Let $n\ge 6$, fix $`c_1,\ldots,c_{B-1}\in S_n`$, and let $`x=s_Bc_{B-1}s_{B-1}\cdots c_1s_1`$. Items $n-1$ and $n$ are dummies. When all tests pass, Real outputs the positions $x(1),\ldots,x(n-2)$ of the real items, and Ideal outputs a uniform injection of these items into the $n$ positions. Then

```math
\Delta\le 2^{-B-1}(n-1)^{-(B-1)/2}
```

if the factors $s_t$ are uniform (i) in $A_n$, or (ii) in $S_n$.

*Proof.* (i) Take $e_t$ to be conjugation by $`c_{t-1}`$, which is a bijection of $A_n$. Then $`x=x_Bc_{B-1}\cdots c_1`$, so a uniform $x_B$ makes $x$ uniform in a coset of $A_n$. Restriction to the $n-2$ real items maps that coset bijectively onto the injections, and Theorem 1 applies.

(ii) Take $`e_t(y)=c_{t-1}y`$, so that $x=x_B$, and let $\tau$ swap the dummies. The output amounts to the unordered pair $`\{x,x\tau\}`$. Replacing $s_1$ by $s_1\tau$ leaves that pair alone, so its distribution on a pass is unchanged if we replace $f_1(s)$ by $(f_1(s)+f_1(s\tau))/2$.

After this change, every $`F_t\circ e_{t+1}^{-1}`$ is invariant under $x\mapsto x\tau$, and so is orthogonal to the sign. We therefore need Lemma 2 only for functions $g$ orthogonal to both the constants and the sign. The map $`T^{*}T`$ preserves that space, so we can run the lemma's proof inside it. There $W$ contains neither the trivial representation nor the sign, and Lemma 3 gives $\dim W\ge n-1$. The proof of Theorem 1 now goes through with $n-1$ in place of $D$. ∎

The dummies must not be told apart afterward. Their order shows the parity of the arrangement of the real items, always in case (i), and after bets on parity in case (ii).

### Many runs

Over many runs, the distances add. But if the honest party stops at the first abort, the total stays close to the bound for a single run, because every bet that could teach the attacker something also risks ending the game.

**Proposition 5 (many runs).** Play runs one after another, each with fresh factors, and with tests chosen from the attacker's view so far. Compare the view when every run is Real with the view when every run is Ideal.

(i) After $q$ runs, their statistical distance is at most $q\varepsilon$.

(ii) If play ends at the first abort, then after any number of runs it is at most $\kappa_B\varepsilon$, where

```math
\kappa_B=\sup_{0\le p<1}\frac{(4p(1-p))^{B/2}}{1-p^B}.
```

We [compute](../../code/zero-knowledge/shuffle-mixing-bound/bounds.py) that $\kappa_B$ is at most 2, 1.21 and 1.08 for $B=2$, 3 and 4.

*Proof.* Make the runs ideal one at a time, from first to last. Given the earlier view, the tests of run $k$ are fixed, so Theorem 1 applies to that step. This gives (i).

For (ii), let $\varepsilon_k$ be the first bound of Theorem 1 for the tests of run $k$, and $P_k$ the probability that they all pass. Step $k$ costs at most the mean of $[k\text{ reached}]\cdot\varepsilon_k$ in the ideal game, where the bracket is 1 if play reaches run $k$ and 0 otherwise. The mean of $[k\text{ reached}]\cdot(1-P_k)$ is the probability of aborting in run $k$, so these means sum to at most 1. Since $\varepsilon_k=0$ when $P_k=1$, the total cost is at most $\sup\varepsilon_k/(1-P_k)$, taken over tests with $`P_k<1`$.

For fixed $P_k$, the product $\prod_t(1-p_t)$ is largest when the $p_t$ are equal, because $\ln(1-p)$ is concave in $\ln p$. With every $p_t=p$, the ratio $\varepsilon_k/(1-P_k)$ is $\varepsilon$ times the fraction that defines $\kappa_B$. ∎

## 3. Numbers, limits and use

Longer lists need fewer stages. With $D=n-1$, we [compute](../../code/zero-knowledge/shuffle-mixing-bound/bounds.py) that 8 stages reach $\varepsilon\le 2^{-40}$ once $n-1\ge 464$, and 4 stages once $n-1\ge 2^{70/3}$, which is about 10.6 million. Ten stages reach $2^{-128}$ once $n-1\ge 2^{26}$.

These counts take each factor uniform over the whole list. Song et al. split a long shuffle into layers of small blocks, since preparing a stage takes work quadratic in its length, and repeat the stages within each block (their Appendix D). There the block's length is what counts. A factor drawn over the whole list may still be split into such layers, because the checks on its layers together form one test.

For even $n\ge 6$ and odd $B$, the bets that follow the first item, continued in alternation, meet the bound exactly. Suppose that the item is in the front half with probability $\frac{1}{2}+\beta$, and uniform within each half. The next stage fills position 1 from the front half, so it puts the item there with probability $u=(1+2\beta)/n$. The stage after that sends position 1 into the front half, and sends each other position there with probability $\frac{n/2-1}{n-1}$. The item is then in the front half with probability

```math
u+(1-u)\,\frac{n-2}{2(n-1)}=\frac{1}{2}+\frac{\beta}{n-1},
```

and again uniform within each half. The first stage gives $\beta=1/2$, and all the bets are won with probability $2^{-B}$, so $\Delta\ge 2^{-B-1}(n-1)^{-(B-1)/2}$.

For even $B$, still with even $n$, put one more bet in front: that the first stage fills position 1 from the front half. The item placed there is uniform in that half, and the other $B-1$ stages send it to the front half with probability $\frac{1}{2}+\beta$, where $\beta=\frac{1}{2}(n-1)^{-(B-2)/2}$. Given the item and where it lands, the product is otherwise uniform. So when all bets are won, $x_B$ has density $1+(8\beta/n)(K-n/4)$, where $K$ counts the items that start and end in the front half. Swapping two items of one half leaves $K$ alone, so it has the same distribution on $A_n$ as on $S_n$, with variance $n^2/(16(n-1))$. Hence $\Delta/\varepsilon$ is the ratio of the mean absolute deviation of $K$ to its standard deviation, which tends to $\sqrt{2/\pi}$. We [compute](../../code/zero-knowledge/shuffle-mixing-bound/bounds.py) 0.80 at $n=2^{10}$.

For odd $n$, take a front half of $(n-1)/2$ positions. The same computations then lose a further factor of $(1-n^{-2})^{\lceil B/2\rceil}$. On $A_6$ and $A_7$, at $B=2$ to 4, these bets reach at least $0.8\varepsilon$, and a [numerical search](../../code/zero-knowledge/shuffle-mixing-bound/search.py) finds none better.

Each stage needs its own check. If only the final list is checked, the attacker can test the product itself. The single test $x_B(i)=j$ gives $\Delta=(1-1/n)/n$, however many stages there are. The game has no place for a test that reads two factors, or for one that comes after the product has been used. Nor does it cover factors drawn to have a chosen product, since these are not independent.

A party that wants a chosen $\pi\in G$ can instead draw the factors freely and, once all tests pass, publish $\pi x_B^{-1}$ as a last, public rearrangement. This is a function of the outcome, and Ideal makes it uniform, so the attacker's view is within $\varepsilon$ of one that does not depend on $\pi$.

For long lists, Theorem 1 would let a protocol use fewer stages, once its security proof reduces every way of cheating to one test per factor. Each protocol needs such a reduction of its own. It is an open problem for the ledger of accounts held in secret shares, among [our smaller ideas](../../smaller-ideas.md#keepers-and-reshuffles), where such shuffles would arise.

## 4. Lean and related work

[The Lean development](../../lean/zero-knowledge/shuffle-mixing-bound/) defines the two games with fixed tests, and proves both bounds of Theorem 1 in squared form for any finite group (`game_bound_means` and `game_bound`). In place of the least degree, it takes as a hypothesis that every nonzero space of mean-zero real functions that is invariant under right translation has dimension at least $D$. From this it proves Lemma 2 (`mix_of_quasi`).

For $A_n$ with $n\ge 10$, Lean proves the hypothesis with $D=\lfloor n/2\rfloor$ (`quasi_alternating`). Pair up the items, and take the products of two swaps within pairs. These commute, so an invariant space has a common eigenvector for them, and exchanging pairs turns it into $\lfloor n/2\rfloor$ orthogonal ones. This weaker $D$ costs about half a bit for each stage after the first, and still gives $2^{-40}$ for 8 stages on $2^{10}$ items, with no hypothesis (`eight_stages`). Lean also reduces Corollary 4(i) to Theorem 1 (`dummies_bound`), so the same figure holds when two of those items are dummies (`eight_stages_dummies`). In the group of signs, bets on parity meet the bound for $D=1$ (`parity_meets_bound`). The value $D=n-1$, Corollary 4(ii) and Proposition 5 are proved on paper.

The mixing inequality comes from Gowers's *Quasirandom groups* and from Babai, Nikolov and Pyber's *Product growth and mixing in finite groups* (SODA 2008). With one test per factor, it appears in [Gowers and Viola](https://doi.org/10.1145/2746539.2746560)'s work on group products as a bound on *number-in-hand* communication, where each party sees just one factor. Here it is applied to selective failure in shuffles.

The closest work is that of [Song et al.](https://eprint.iacr.org/2023/1794), who build a complete shuffle protocol from a cascade of checked stages over $S_n$. Each stage is the semi-honest shuffle of [Chase, Ghosh and Poburinnaya](https://eprint.iacr.org/2019/1340) with checks added. For statistical error $2^{-\lambda}$, Song et al. give $B=\lambda+\lceil\lambda/\log_2 n\rceil$, which is 44 at $\lambda=40$ and $n=2^{10}$. The second term, 4 here, answers attacks like the canceling errors in our first paragraph, which pass with probability at most $1/n$. The first answers leaks in preparing the stages. By preparing many shuffles together, they bring $B$ down to between 7 and 20 (their Table V). Corollary 4 needs 8 stages at that length, though this is not like for like: their counts are for a whole protocol with no dummies, and ours is for the game. [Chang, Navot, Ozdemir and Tyagi](https://eprint.iacr.org/2026/672) take another route, and stop selective failure with extra authentication in place of repetition.

The factors can also be seen as secret shares of their product, and the tests as leakage from each share. [Benhamouda, Degwekar, Ishai and Rabin](https://eprint.iacr.org/2019/653) study such leakage from additive shares, and [Miles and Viola](https://eprint.iacr.org/2013/001) study leakage from long products in alternating groups.
