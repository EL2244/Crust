# Sharing a point function among many parties, over any finite field

Several servers hold a table of balances in additive shares, and a user wants to add an amount to one entry without showing which. The user could send each server a share of the whole update, a vector that is zero everywhere but at that entry. A *distributed point function* replaces those long shares with short keys, which the servers expand for themselves. The same tool lets a wallet [read a table privately](../../09-delivery.md).

We want the keys to hide the update even if all servers but one collude, and we want to assume only a pseudorandom generator. Boyle, Gilboa and Ishai showed how to do this when shares are combined by XOR. Amounts, though, are added modulo a large prime, and the cost of their method grows with the prime. [Goel, Wang and Wang](https://eprint.iacr.org/2025/1074) give a randomized variant that extends to any field. It leaks a little, so they add a step that amplifies its privacy, and the cost of that step again grows with the prime.

Here we give a variant that works in any field and needs no amplification. Our scheme lays the table out in a grid and gives each row a set of seeds for the generator. For $n$ servers it needs $n!$ seeds per row, one for each permutation of the servers, whatever the field. With three servers and $2^{24}$ entries modulo $2^{61}-1$, the keys total 415 kB if their common part is broadcast, against 134 MB for one explicit share, and each server expands its key in 0.11 s on one core. The proofs assume that the keys are made honestly and that the colluding servers are fixed in advance. They cover quantum attackers if the generator resists them.

A factorial suits only a few servers: with six, each expands 600 seeds per row. So we also ask how few seeds a scheme of this shape can use. With negligible errors, polynomially many suffice only for logarithmically many servers, which answers a question of Goel, Wang and Wang. For three and four servers and a large prime, no such scheme that is perfectly correct, with its other errors negligible, uses fewer than our 6 and 24.

## 1. The idea

Call the user the *dealer* and the servers the *parties*. The grid has $N$ entries. One row, the *target row*, contains the entry to be changed, and the others are *ordinary*.

For each row, the dealer picks a few seeds and gives each seed to some of the parties, with a coefficient for each. A party expands each of its seeds to the length of a row, multiplies by the coefficient and adds up the results. In an ordinary row, the coefficients of every seed sum to zero, so the parties hold shares of zero. In the target row they hold shares of a pseudorandom vector, and one *correction vector*, known to everyone, turns that into the update. A key is a few seeds per row and one row's worth of correction, so for fixed $n$ its size is of order $\sqrt N$.

Privacy asks for two things. In the target row, each party must have a seed of its own, so that whoever is honest masks the correction vector. And to any $n-1$ parties, the target row must look like an ordinary one.

Try to meet both with three parties. In the target row, parties 1 and 2 see a seed that the first has and the second lacks. They must see one in an ordinary row too, where it has to cancel, so party 3 holds it with the opposite coefficient. By the same reasoning, in an ordinary row every pair of parties shares a seed with opposite coefficients.

Now the target row must show each pair such a seed. In characteristic 2, one seed held by all three does it. In any other characteristic, three nonzero numbers cannot be pairwise opposite. So we give each pair its own seed with opposite coefficients, and hand that seed to the third party as well, with a random coefficient. Each pair now sees two extra seeds with unrelated coefficients. An ordinary row can imitate those, because two entries of a random triple with sum zero are also unrelated.

Here is the outcome. Each triple gives the three parties' coefficients for one seed. A dot means that the party does not get the seed, and $a$ and $b$ are uniform and fresh for every seed.

| Ordinary row | Target row | What parties 1 and 2 see, in either case |
|-|-|-|
| $`(a,\ \cdot,\ -a)`$ | $`(a,\ \cdot,\ \cdot)`$ | A seed that only party 1 has |
| $`(\cdot,\ a,\ -a)`$ | $`(\cdot,\ a,\ \cdot)`$ | A seed that only party 2 has |
| $`(a,\ -a,\ \cdot)`$ | $`(a,\ -a,\ b)`$ | A common seed with opposite coefficients |
| $`(a,\ b,\ -a-b)`$ | $`(a,\ b,\ -a)`$ | A common seed with independent coefficients |
| $`(a,\ b,\ -a-b)`$ | $`(a,\ b,\ -b)`$ | Another such seed |
| No seed | $`(\cdot,\ \cdot,\ a)`$ | Nothing |

Both lists are symmetric in the parties, so the other two pairs see no difference either. The last line is the seed that masks the correction vector.

The first column has three pairs, two triples and one empty entry. Those are the three transpositions, the two 3-cycles and the identity among the permutations of three things. The pattern continues: for $n$ parties, an ordinary row has a seed for each permutation, with coefficients that sum to zero on each of its cycles.

**Result.** Let $n\ge2$, let $K$ be a field with $q$ elements, and let $G$ be a pseudorandom generator with distinguishing advantage $\varepsilon_G$. There is a perfectly correct $n$-party distributed point function with additive outputs in $K$, in which each party expands $n!-(n-1)!$ seeds per row. With an honest dealer, the keys of any fixed $n-1$ parties can be simulated without the point or its value, up to advantage $\varepsilon_G+1/q$. If $K$ has degree at least $n-1$ over its prime field, another choice of coefficients lowers this to $\varepsilon_G$.

This follows from the simulation lemma of Section 2, with Theorems 1 and 2. For outputs in a smaller field, take $K$ to be an extension of it and read each element of $K$ as several outputs.

In characteristic $p$, the method of Boyle, Gilboa and Ishai uses a seed for each of the $p^{n-1}$ coefficient vectors with sum zero. It remains the better choice when $`p^{n-1}<n!`$, and in particular for XOR outputs with three or more parties. For two parties, [their later scheme](https://eprint.iacr.org/2018/707) has keys logarithmic in $N$, with outputs in any finite abelian group.

## 2. Designs, and the scheme that a design gives

We first separate the two lists from the scheme around them, following Goel, Wang and Wang. Where they give a seed a sign, we allow any coefficient. The parties are $`[n]=\{1,\dots,n\}`$, with $n\ge2$.

A *slot* says how one seed is handed out. Over an abelian group $A$, it is a pair $(S,c)$, where $S\subseteq[n]$ is the set of *holders* and the coefficient vector $c\in A^n$ is zero outside $S$. A slot is *lone at* $i$ if $c_i$ is its only nonzero coefficient.

A *design* is a pair of random lists of at most $L$ slots each: $D_0$ for ordinary rows and $D_1$ for the target row. When party $h$ is honest, the others see the *view off* $h$ of a list. This is the multiset of pairs $`(S\setminus h,\ c\text{ without }c_h)`$, over the slots with $S\setminus h\ne\emptyset$. A design is

- *$`\delta`$-correct* if, except with probability $\delta$, every slot of $D_0$ has $\sum_i c_i=0$;
- *$`\varepsilon`$-private* if, for each $h$, the views off $h$ of $D_0$ and $D_1$ are within statistical distance $\varepsilon$;
- *perfect* if $\delta=\varepsilon=0$ and $D_1$ always has a lone slot at every $i$.

**The scheme.** Let $A=K$ be a finite commutative ring. The domain is a grid $[\nu]\times[\mu]$ of $N=\nu\mu$ points, and the function to be shared is $v$ at $(r,y)$ and 0 elsewhere. The generator $G$ maps seeds to $K^\mu$, and $e_y$ is the $`y`$th unit vector.

1. For each row $u$, the dealer draws the list $D_1$ if $u=r$, and $D_0$ otherwise. It picks a fresh seed $s$ for each slot and gives $(s,c_i)$ to each holder $i$. A party gets its pairs for the row in random order.
2. For each row, the dealer picks uniform $\tau_1,\dots,\tau_n\in K$ whose sum is 1 if $u=r$ and 0 otherwise, and gives $\tau_i$ to party $i$. These let the parties correct the target row without knowing which it is.
3. Every party gets the correction vector $w=ve_y-\sum\bigl(\sum_i c_i\bigr)G(s)$, where the outer sum is over the slots of row $r$.
4. For each row, party $i$ outputs $\tau_iw+\sum c_iG(s)$, summed over its pairs for that row.

**Lemma (simulation).** If $\delta=0$, the scheme is perfectly correct. Suppose that the design is $\varepsilon$-private and that, except with probability $\rho_h$, the list $D_1$ has a slot with $`S=\{h\}`$ and $c_h$ a unit. Then the keys of $[n]\setminus h$ can be simulated up to advantage $\varepsilon_G+\rho_h+\varepsilon$.

*Proof.* In an ordinary row the $\tau_i$ and the coefficients of every seed sum to zero, and in row $r$ the outputs sum to $ve_y$ by the choice of $w$.

For privacy, take the first slot of row $r$ that $h$ alone holds with a unit coefficient, and replace its $G(s)$ by a uniform vector. Then $w$ is uniform given everything else that the other parties have. Seeds are uniform and orders are random, so their keys are a randomized function of the views off $h$, of $n-1$ uniform values $\tau_i$ per row, and of $w$. The simulator draws $D_0$ in every row and a uniform $w$. This changes the view in row $r$ only, at a cost of $\varepsilon$. ∎

## 3. Constructions

### One slot for each permutation

For a permutation $\sigma$ of $[n]$, let $`V_\sigma\subseteq K^n`$ be the space of vectors that sum to zero on each cycle of $\sigma$. Such a vector is zero at the fixed points, and the holders are the points that $\sigma$ moves. If $f$ is a fixed point, let $`V_{\sigma,f}=V_\sigma+Ke_f`$ be the same space with coordinate $f$ set free, and add $f$ to the holders.

The list $D_0$ has one slot for each $\sigma$, and $D_1$ has one for each pair $(\sigma,f)$. Each slot's vector $c$ is uniform in its space, independently of the others. A holder gets the seed even if its coefficient happens to be zero.

The design also works for machine integers. A *Galois ring* extends $`\mathbb Z_{p^k}`$ as a finite field extends $\mathbb F_p$. Reducing it modulo $p$ gives a field, its residue field, and its units are the elements that are nonzero modulo $p$.

**Theorem 1 (the permutation design).** Let $K$ be a field with $q$ elements, or a Galois ring whose residue field has $q$ elements. The design has $L=n!$ slots, of which each party holds $n!-(n-1)!$. It has $\delta=\varepsilon=0$, and $\rho_h=1/q$ for every $h$.

*Proof.* Vectors in $`V_\sigma`$ sum to zero, so $\delta=0$. For privacy, fix $h$. We match the slots of $D_0$ with those of $D_1$, as the table did for $h=3$.

If $\sigma$ fixes $h$, match it with $(\sigma,h)$. Otherwise let $f=\sigma(h)$, cut $f$ out of its cycle to get a permutation $\sigma'$ that fixes $f$, and match $\sigma$ with $(\sigma',f)$. Inserting $f$ after $h$ undoes the cut, so this is a bijection.

Matched spaces have the same image when coordinate $h$ is deleted. In the first case they differ only in that coordinate. In the second, let $B$ be the cycle of $\sigma$ that contains $h$. Deleting a coordinate from a zero-sum vector leaves the others free, so $`V_\sigma`$ leaves free coordinates on $B\setminus h$. In $`V_{\sigma',f}`$, the cycle $B\setminus f$ leaves free coordinates on $`B\setminus\{f,h\}`$, and $f$ is free by definition. The other cycles agree, and so do the holders other than $h$. A uniform vector has a uniform image, so $\varepsilon=0$.

The slot $(\mathrm{id},h)$ is held by $h$ alone, and its coefficient is a unit except with probability $1/q$. Finally, $(n-1)!$ permutations fix a given party, which holds the remaining slots of $D_0$ and, by the matching, as many of $D_1$. ∎

The error $1/q$ is real. If the honest party's lone coefficient is zero, then $w-ve_y$ lies in the span of the vectors $G(s)$ that the others know in row $r$, and they can test for that. Over a small field we need a large extension, or one of the next two designs.

### Removing the error

Simply forbidding zero coefficients spoils the matching. In a zero-sum triple with no zero entry, the first two entries are never opposite, while in $(a,b,-a)$ they can be. A stronger demand does work: let $a$ and $b$ be linearly independent over the prime field. Then any two entries of $(a,b,-a-b)$ are again a uniform independent pair.

To say this for any slot, write $`V^*`$ for the linear forms on its space $V$, and $`x_i\in V^*`$ for the $`i`$th coordinate.

**Theorem 2 (a perfect design).** Let $`R=\mathbb Z_{p^k}`$, and let $K$ be the Galois ring of degree $d\ge n-1$ over $R$. Take the slots of Theorem 1 with their spaces defined over $R$, so that each space $V\subseteq R^n$ is free of rank at most $n-1$. For each slot independently, draw $\varphi$ exactly uniformly from the $R$-linear maps $`V^*\to K`$ that are injective modulo $p$, and put $c_i=\varphi(x_i)$. This design is perfect, and every holder's coefficient is a unit, so $\rho_h=0$.

*Proof.* In $D_0$ the forms $x_i$ sum to zero, so the $c_i$ do too. Deleting coordinate $h$ maps $V$ onto a free module $V'$, so $`(V')^*`$ is a direct summand of $`V^*`$. Every map on $`(V')^*`$ that is injective modulo $p$ has equally many such extensions to $`V^*`$. The restriction of $\varphi$ is therefore uniform among those maps, and what the other parties see of $c$ has a distribution that depends only on $V'$. The proof of Theorem 1 matches the spaces $V'$ of the two lists. Last, a holder's form $x_i$ is nonzero modulo $p$, so its image is a unit. ∎

For three parties, we can often do without the extension.

**Proposition 3 (three parties, no extension).** For $n=3$, there is a perfect design with six slots and $\rho_h=0$ over $\mathbb F_q$ for odd $q\ge9$, and over $`\mathbb Z_{2^k}`$.

*Proof.* Over $`\mathbb Z_{2^k}`$, restrict the slots of Theorem 1 by parity. Lone coefficients and opposite pairs are odd. The two zero-sum triples are (odd, even, odd) and (odd, odd, even). The free entry beside an opposite pair is odd if it is party 1's, and even otherwise. In either list, two parties then see an opposite pair and two *singles*, seeds that only one of the two holds. Their other two seeds fall in the same two parity classes in both lists, and the coefficients are uniform within each class.

Over $\mathbb F_q$, every holder's coefficient will be nonzero, and each slot is scaled by its own uniform nonzero factor. So a triple is described by its ratios $`(a,b,g)=(c_2/c_1,\ c_3/c_2,\ c_1/c_3)`$, with $abg=1$, and each pair of parties sees one of the three. Let $`U=\mathbb F_q\setminus\{0,1,-1\}`$.

The list $D_0$ has the three opposite pairs and two uniform zero-sum triples. A view consists of two singles and three ratios $`\{-1,X,Y\}`$, with $X$ and $Y$ independent and uniform on $`U\cup\{1\}`$. At least one of $X$ and $Y$ is 1 with probability $\beta=(2q-5)/(q-2)^2$. Given that, the other is 1 with weight 1, and each element of $U$ with weight 2. Otherwise $(X,Y)$ is uniform on $U^2$.

The list $D_1$ has three lone slots and three triples. With probability $\beta$ the triples have ratios

```math
(-1,-1,1),\qquad(z,-1/z,-1),\qquad(a,b,g).
```

Here $z$ is uniform on $U$, the ratio $g$ has the weights just given, and $a$ is uniform on $`U\setminus\{\pm1/g\}`$. Each of the other two rotations of this arrangement also has probability $\beta$. With the remaining probability $1-3\beta$, which is nonnegative for $q\ge8$, the triples are the three rotations of $(z,-1/z,-1)$, each with its own $z$.

In the displayed arrangement, the third ratios have the distribution that $D_0$ shows when a 1 occurs. The first ratios are $-1$ and a uniform pair from $U^2$, and so are the second, because the set $`\{abg=1\}\cap U^3`$ is symmetric and has fibers of equal size. The last arrangement shows $-1$ and a uniform pair in every view. So each view has a 1 with probability $\beta$ and a uniform pair with probability $2\beta+(1-3\beta)$, as in $D_0$. ∎

### Compressing the keys

In each row of Theorem 1's design, a party has $\ell=n!-(n-1)!$ seeds and as many coefficients. Call one of these entries *free* if the entries of earlier parties in its slot do not determine it. Free entries are random, so we would like a party to derive them from a short key.

For party 1 that is easy, since all its entries are free. But party 2 must not learn which of its entries are free, because that would show which seeds party 1 holds. So if $k$ of its entries are free, it derives $k$ linear combinations of all its entries, chosen so that any $k$ entries could be adjusted to fit them. That takes a $k\times\ell$ matrix in which every $k$ columns are independent, called an *MDS* matrix. One exists over any field with at least $\ell-1$ elements.

**Proposition 4 (compression).** Take the design of Theorem 1 over a field with $q$ elements, read seeds as elements of $`\mathbb F_{2^\lambda}`$, and suppose that $q$ and $2^\lambda$ are at least $\ell-1$. Give each party $`i<n`$ a short key, to be expanded by a generator with advantage $\varepsilon_G$. In each row:

- Party 1 derives $\tau_1$ and all its entries.
- Party $i$, for $`1<i<n`$, derives $\tau_i$ and $H_ix_i$, where $x_i$ lists its seeds and $H_i$ is an MDS matrix with one row for each free entry. If there are $k$ of those, it is sent the first $\ell-k$ entries of $x_i$ and solves for the rest. Its coefficients are treated in the same way.
- Party $n$ is sent $\tau_n$ and all its entries.

This adds at most $2\varepsilon_G$ to the advantage, for a total of $3\varepsilon_G+1/q$. Over all parties, it leaves 7 seeds and 5 coefficients to be sent per row at $n=3$, 49 and 26 at $n=4$, and 361 and 154 at $n=5$.

*Proof.* The number of free entries of a party $`i<n`$ depends only on the spaces and holders with coordinate $n$ deleted, so it is the same in both lists. Given the earlier parties' entries, the map from party $i$'s free entries to its derived values is a bijection. So in the uncompressed scheme the derived values would be uniform. The dealer, who solves for the free entries party by party, samples the uncompressed scheme conditioned on those values.

If the honest party has derived values, replace them by uniform ones, at a cost of $\varepsilon_G$. The remaining conditions are on functions of what the corrupt parties see. They keep the views of the two lists equally distributed, and leave the honest party's lone slot uniform, so the proof of the simulation lemma applies. Restoring the honest party's derived values costs another $\varepsilon_G$. ∎

The proof needs only that the derived values are uniform, are functions of one party's entries, and can be met by the dealer. So it extends to rings and to the perfect design.

**Proposition 4' (compression over Galois rings).** Let $2^\lambda\ge\ell-1$.

(a) Proposition 4 holds over a Galois ring whose residue field has $q\ge\ell-1$ elements, if the matrices for the coefficients are MDS modulo $p$.

(b) Take the design of Theorem 2. Treat the seeds and the $\tau_i$ as in Proposition 4, let party 1 derive its coefficients as uniform units, and send the other parties theirs. Then the advantage is at most $3\varepsilon_G$, and $(n-1)\ell$ coefficients are sent per row.

*Proof.* (a) Given the earlier entries of its slot, a coefficient is either determined or uniform in $K$, as over a field. A square matrix over $K$ is invertible if it is invertible modulo $p$, so the map from free entries to derived values is again a bijection.

(b) The slots and their holders are those of Theorem 1, so nothing changes for the seeds. In a slot that party 1 holds, the form $x_1$ is nonzero modulo $p$ and spans a direct summand of $`V^*`$. As in the proof of Theorem 2, $\varphi(x_1)$ is then uniform among the units of $K$. The dealer draws $\varphi$ conditioned on the derived value, and the second half of the proof of Proposition 4 applies with $\rho_h=0$. ∎

### Any threshold

Suppose now that at most $t$ parties collude, and that any $t+1$ should be able to reconstruct the outputs, as in Shamir's secret sharing. A sharing is then a word of a linear code $C$ on coordinates $0,\dots,n$, with the secret at coordinate 0. We take $C$ to be an $[n+1,t+1]$ MDS code, meaning that any $t+1$ coordinates determine a codeword. A Reed–Solomon code will do if $q>n$.

Let $C_0$ be the subcode with $x_0=0$, which holds the sharings of zero. For a set $T\subseteq[n]$ of $t$ parties, let $P_T$ be the line of codewords that vanish on $T$. The parties in $T$ see a codeword only modulo $P_T$. So a slot drawn from $P_T$ is invisible to them, and can play the part of the honest party's own seed.

**Theorem 5 (any threshold).** Let $`1\le t<n`$, let $C$ be an $[n+1,t+1]$ MDS code over a field $K$ with $q$ elements, and let $m=\binom nt$. There are multisets $D_0$ of subspaces of $C_0$ and $D_1$ of subspaces of $C$, each of size at most $2m^{2t-1}$, such that for every $T$, the multiset $D_1$ contains $P_T$ and the map $V\mapsto(V+P_T)\cap C_0$ takes $D_1$ bijectively onto $D_0$.

Run the scheme with a slot for each subspace $V$, whose vector $c$ is uniform in $V$ and whose holders are the parties whose coordinate is not identically zero on $V$. Use $c_0$ in place of $\sum_ic_i$, and let $\tau$ be a uniform codeword with $\tau_0=1$ in the target row and $\tau_0=0$ elsewhere. Then the outputs are sharings under $C$ of the function's values. With an honest dealer, the keys of any fixed $t$ parties can be simulated up to advantage $\varepsilon_G+1/q$.

*Proof.* Since $C=C_0\oplus P_T$, the map is the projection onto $C_0$ along $P_T$, and $T$ sees the same of $V$ as of its projection. So the bijection makes the two views equally distributed. The slot $P_T$ has no holder in $T$, and has $c_0\ne0$ except with probability $1/q$. The proof of the simulation lemma now applies.

We build the multisets by repairing mismatches one dimension at a time, as in Section 1. Start with $`\{0\}`$ in $D_0$ and every $P_T$ in $D_1$. At level $k=1,\dots,t$, for each $k$-dimensional $Y\subseteq C_0$, let $d_T(Y)$ count the $k$-dimensional members of $D_1$ that project to $Y$ along $P_T$. Put $d=\max_Td_T(Y)$ copies of $Y$ in $D_0$. Then, for each distinct space $Z=Y+P_T$, put the missing $d-d_T(Y)$ copies of $Z$ in $D_1$.

Several sets $T$ may give the same $Z$, and they must agree on how many copies are missing. The lower levels are already matched. So $d_T(Y)$ is the number of members of $D_1$ of dimension at most $k$ inside $Z$, less the number of members of $D_0$ strictly inside $Y=Z\cap C_0$, and this depends only on $Z$. At $k=t$ every $T$ gives $Z=C$, so nothing is missing and the process ends.

Each addition to either multiset is at most $m$ times as large as the addition before it. So $D_1$ has at most $m+m^3+\dots+m^{2t-1}\le2m^{2t-1}$ members. ∎

For Reed–Solomon codes with random evaluation points in a large field, we [compute](../../code/delivery/distributed-point-functions/sizes.py) that this gives 42 slots at $(t,n)=(2,4)$ and 220 at $(2,5)$. Running Theorem 1 once for every set of $t+1$ parties, as in Goel, Wang and Wang's Theorem 5, takes only 24 and 60. But that has a correction vector, an error term and an output for each set, where this scheme has one. Whether that is ever a gain in practice is open.

### Quantum attackers

**Remark (quantum distinguishers).** The Result, the simulation lemma, Propositions 4 and 4' and Theorem 5 hold against any class of distinguishers, classical or quantum, that is closed under classical randomized preprocessing as costly as the dealer. Here $\varepsilon_G$ is the generator's advantage against that class.

*Proof.* The corrupt keys are one classical string. Each computational step replaces one output of a generator by a uniform string, and that output's seed is uniform and enters the corrupt keys in no other way. The reduction samples the rest classically and runs the distinguisher once, with no oracle and no rewinding, so one copy of any advice state is enough. Every other step bounds a statistical distance between classical strings, which no distinguisher can exceed. ∎

## 4. How many slots a design needs

The bounds in this section are on designs as defined in Section 2. They do not bound the key size of point functions built in other ways. Throughout, the design is $\delta$-correct and $\varepsilon$-private, and except with probability $\rho$, the list $D_1$ has a lone slot at every $i$. In the terms of the simulation lemma, $\rho\le\sum_h\rho_h$.

### Exponentially many, over any group

In Section 1, lone slots in the target row forced pairs in ordinary rows, and those forced triples in the target row. The imbalance keeps spreading until it has reached every nonempty set of parties. Goel, Wang and Wang use such a chain to prove that deterministic designs over $\mathbb F_2$ need $2^{n-1}$ slots. By following mean counts, we can carry it over to random designs.

**Theorem 6 (an exponential lower bound).** Every design satisfies

```math
2L\ge(2^n-1)\bigl(1-\rho-L\delta-(n-1)L\varepsilon\bigr).
```

This also holds if $\varepsilon$ bounds only the advantage of efficient non-uniform tests.

*Proof.* The *support* of a slot is the set of parties with a nonzero coefficient. Let $\Delta(S)$ be the mean number of slots with support $S$ in $D_0$, less that in $D_1$. A lone slot does not sum to zero, so $`\Delta(\{i\})\le L\delta-(1-\rho)`$.

For nonempty $S$ and $h\notin S$, the view off $h$ shows how many slots have support $S$ or $S\cup h$. So $|\Delta(S)+\Delta(S\cup h)|\le L\varepsilon$. An efficient test suffices for this: pad the view to $L$ entries, pick one at random, and accept if its support is $S$.

Adding one party at a time gives $|\Delta(S)|\ge1-\rho-L\delta-(|S|-1)L\varepsilon$ for each of the $2^n-1$ nonempty sets. But $\sum_S|\Delta(S)|\le2L$. ∎

Goel, Wang and Wang build random designs of polynomial size with inverse-polynomial error, and then amplify their privacy. They ask: "Do there exist randomized special combinatorial designs with negligible error and polynomial size?" Those are designs in our sense, with $A=\mathbb F_2$. Let $n$ and the cap $L$ be polynomial in the security parameter $\lambda$, and let $\delta$, $\rho$ and $\varepsilon$ be negligible. Then Theorem 6 gives $L\ge2^n/4$ for large $\lambda$. So the answer is no unless $n=O(\log\lambda)$, where the known $2^{n-1}$ is already polynomial.

They also ask whether a computational assumption on the two lists could help. At negligible error and polynomial size the answer is the same, because the test in the proof is efficient. It is also classical, so this holds whether the assumption concerns classical or quantum non-uniform tests. In the remaining bounds, $\varepsilon$ is a statistical distance.

### Six for three parties

Supports alone cannot explain why large characteristic costs more than XOR. For that we give each slot a score that depends on its coefficients. If the score is a sum of terms that each ignore some party, then privacy forces its total to have nearly the same mean in both lists. Here is the simplest example.

**Proposition 7 (bounded integer coefficients).** For $n\ge3$, no perfect design over $\mathbb Z$ has bounded coefficients.

*Proof.* Score a slot by $(\sum_ic_i)^2$. Each term $c_ic_j$ reads at most two coordinates, so the total has the same mean in both lists. But it is 0 on $D_0$ and positive on $D_1$. ∎

**Theorem 8 (three parties).** Let $n=3$.

(i) If $A$ has no elements of order 2, 3 or 5, a perfect design has $L\ge6$.

(ii) If $A=\mathbb F_p$ and $\delta=0$, then $L\ge6p(1-\rho)/(p+1)-120L\varepsilon$. If $A$ is a finite extension of $\mathbb F_p$, the same holds with $6(p-1)$ in place of $6p$.

So over a field of characteristic 7 or more, a perfect design needs six slots. Proposition 3 meets this bound over every such finite field but $`\mathbb F_7`$.

*Proof.* (i) As in Section 1, the lone slots force $D_0$ to contain all three opposite pairs. So for each $h$, the list $D_1$ has a slot whose entries off $h$ are nonzero and opposite. One slot cannot serve all three $h$, since that needs $2c=0$. Suppose that $L\le5$. Then, up to rotation, $D_1$ consists of three lone slots, $(c,-c,c)$ and $(x,z,-x)$, with $c$ and $x$ nonzero. Each view shows four nonzero slots, so $D_0$ has exactly one nonzero slot $E$ besides its pairs.

Count the equal nonzero pairs in all three views together. In $D_1$ there is always at least one, from $(c,-c,c)$. In $D_0$ there is at most one, since two would make $E=(a,a,a)$ with $3a=0$. The means agree, so both counts are always exactly one, and $E$ is always a rotation of $(a,a,-2a)$.

Off party 3, $D_0$ shows two singles, one opposite pair and a pair from $E$. In $D_1$ the lone slots give the singles and $(c,-c,c)$ gives the opposite pair, so $(x,z)$ must be a pair that $E$ can show. The same holds for $(z,-x)$ off party 1. Both are unequal, since the one equal pair is already counted, so in each of them one entry is $-2$ times the other. The four cases give $4x=0$, $5x=0$, $4z=0$ or $5z=0$, with $x$ and $z$ nonzero, and $A$ allows none of these.

(ii) Pad both lists to $L$ with zero slots, and scale each slot by its own uniform unit. Let $\theta$ be the sum of the fractional parts of the $c_i/p$, and score a slot by $F=(\theta-1)(\theta-2)$. Expanded, $F$ is a constant and 18 signed terms in $[0,1]$, each reading at most two coordinates. So the mean totals of the two lists differ by at most $18L\varepsilon$.

The score is 2 on a zero slot and 0 on any other slot with sum zero. On a lone slot its mean is $(5p-1)/(6p)$. On any other slot its mean is at least $-(p+1)/(6p)$, because $`F\ge\{\theta\}(\{\theta\}-1)`$, where $`\{\theta\}`$ is the fractional part.

Let $\ell_h$ be the mean number of slots of $D_1$ that are lone at $h$. Off $h$ these look like zero slots, so on average $D_0$ has $\ell_h$ more zero slots than $D_1$, to within $L\varepsilon$. Put $\Lambda=\sum_h\ell_h\ge3(1-\rho)$, and let $\Gamma$ be the mean number of slots of $D_1$ that are neither zero nor lone. Comparing totals gives

```math
\frac{5p-1}{6p}\Lambda-\frac{p+1}{6p}\Gamma\le\frac23\Lambda+20L\varepsilon.
```

So $\Gamma\ge\Lambda(p-1)/(p+1)-120L\varepsilon$, and the claim follows from $L\ge\Lambda+\Gamma$. Over an extension, first apply to each slot's coefficients its own uniform $\mathbb F_p$-linear map to $\mathbb F_p$, and keep the holders. Sums of zero stay zero, the views grow no further apart, and a lone slot stays lone with probability $1-1/p$. So the same argument applies with $\Lambda\ge3(1-\rho)(1-1/p)$. ∎

### The factorial, as the characteristic grows

Could a cleverer perfect design use fewer than $n!$ slots in every characteristic? It cannot: for each $n$, the factorial is necessary once the characteristic is large enough. At $n=4$ this proof needs it to exceed $2^{2^{2944}-1}$, far beyond any field in use, and Theorem 10 will do better.

**Theorem 9 (a factorial lower bound).** Let $B_j=2^{2^j-1}$, and let $`M=n!\sum_{1\le k<n}2^k/k!`$, which is less than $`6.4\,n!`$. Let $J\ge1$. If $\delta=0$ and the coefficient of every lone slot has additive order above $`B_{J-1}`$, then

```math
L\ge n!\,(1-\rho)-LM(1/J+\varepsilon).
```

*Proof.* We want a score that is 0 on slots with sum zero, at most 1 on every slot, and at most $1-(n-1)!$ on lone slots. The $n$ lone slots then pull the total of $D_1$ so far down that it takes $n!$ slots in all to bring it back to zero. The score will depend only on the space of integer relations among a slot's coefficients, so we first define it on subspaces.

*A score on subspaces.* Let $W$ be a subspace of $\mathbb Q^I$, with $|I|\ge2$. Call $W$ *positive* if it contains a vector with all entries positive. For $h\in I$, a *witness* is a vector of $W$ with $x_h=0$ and all other entries positive. Let $\pi_h$ be 1 if there is a witness, and 0 otherwise. Let $Q$ be the polyhedron of vectors in $W$ with $x_h=-1$ and all other entries nonnegative. With brackets for indicators, put

```math
\chi_h=\sum_{\emptyset\ne Z\subseteq I\setminus h}(-1)^{|Z|-1}\bigl[Q\cap\{x_Z=0\}\ne\emptyset\bigr].
```

By inclusion and exclusion, this is the Euler characteristic of the union of the faces $`Q\cap\{x_k=0\}`$. We need four facts.

- (a) Always $\chi_h\ge0$. The union is empty, or all of $Q$, or the boundary of an unbounded pointed polyhedron, or a sphere. These give 0, 1, 1, and 0 or 2.
- (b) If $e_h\in W$, then $\chi_h=1$, because $-e_h$ lies in every one of the faces.
- (c) If $W$ contains a positive vector $\omega$, then $\chi_h=\pi_h$. For any $x\in Q$, the vector $\omega+\omega_hx$ is a witness, and a direction in which $Q$ is unbounded. Conversely, a witness less a small multiple of $\omega$ scales to a point of $Q$.
- (d) If $W$ is not positive, then $\sum_h\pi_h\le1$, because witnesses for two different $h$ add to a positive vector.

Write $W/e_h$ for $W$ with coordinate $h$ deleted. Let $\Psi_I=0$ when $|I|=1$, and otherwise

```math
\Psi_I(W)=\sum_h(\pi_h-\chi_h)+\sum_h[e_h\in W]\,\Psi_{I\setminus h}(W/e_h).
```

By induction, (c) gives $\Psi=0$ on positive spaces, and then (a), (b) and (d) give $\Psi\le1$ on all spaces. On the hyperplane $`e_i^\perp=\{x_i=0\}`$ we get $\Psi\le1-(|I|-1)!$, since each $h\ne i$ contributes at most $-(|I|-2)!$.

Unrolled, $`\Psi_{[n]}`$ is a signed sum of $M$ indicators. Each depends on just one section $`W\cap\{x_k=0\}`$, and can only rise as that section grows.

*From subspaces to slots.* For a slot with vector $c$, let $W_j$ be the span of the integer vectors $\xi$ with $\sum_i\xi_ic_i=0$ and all $|\xi_i|\le B_j$. Pad both lists to $L$ with zero slots, and score a slot by the average of $`\Psi_{[n]}(W_j)`$ over $`0\le j<J`$. In $D_0$, every $W_j$ contains the all-ones vector, so the total is 0. A slot that is lone at $i$ has $W_j=e_i^\perp$, by the hypothesis on its order. So the mean total of $D_1$ is at most $`L-n!\,(1-\rho)`$.

It remains to compare the two means. The view off $k$ need not determine the section $`W_j\cap\{x_k=0\}`$, but it does determine $`W'_j`$, the span of those bounded relations that have $\xi_k=0$. Eliminating coordinate $k$ between two relations gives entries of size at most $`2B_j^2=B_{j+1}`$, so

```math
W'_j\subseteq W_j\cap\{x_k=0\}\subseteq W'_{j+1}.
```

An indicator rises at most once along this chain, so it differs on the first two spaces for at most one $j$. Evaluating it on $`W'_j`$ therefore lowers its averaged total over either list by between 0 and $L/J$, and makes that total a function of the view. So for each of the $M$ indicators, the two means differ by at most $L(1/J+\varepsilon)$. ∎

### Four parties

For four parties, the factorial is already necessary in fields of ordinary size. The score is now a table found by computer.

**Theorem 10 (four parties).** Let $n=4$, and let $A$ have no element whose order is a prime below 4,356. Then $L\ge23.03\,(1-\rho)-15.2L\varepsilon-8.8L\delta$. In particular, a perfect design has $L\ge24$.

The proof rests on a finite check in integers, which is made by [two programs](../../code/delivery/distributed-point-functions/) and not by a proof assistant.

*Proof.* Call a vector of $\mathbb Z^3$ a *relation* if its entries have no common factor and, together with 0, fit in an interval of length 5. There are 289 up to sign. The *type* of a triple in $A^3$ is the set of relations $\xi$ with $\sum_i\xi_ic_i=0$. We give each type a score, unchanged by permuting the coordinates, and score a slot by the sum $F$ of the scores of its four triples $(c\text{ without }c_h)$. Pad both lists to $L$ with zero slots. The total score of the triples off $h$ is then a function of the view off $h$.

Place the relations in $\mathbb Z^4$, once for each $h$, and add the all-ones vector. That gives 981 vectors of squared length at most 66, whose minors are at most $66^2=4356$ by Hadamard's inequality. Take the vectors of this family that a slot satisfies. If another vector $\xi$ of the family lies in their rational span, then $\Delta\xi$ is an integer combination of them for some nonzero minor $\Delta$. Multiplication by $\Delta$ is injective on $A$, so the slot satisfies $\xi$ too. The satisfied vectors are therefore all those in some subspace of $\mathbb Q^4$ that the family spans. That subspace fixes the four types, and tells whether the slot sums to zero.

[The first program](../../code/delivery/distributed-point-functions/slot_types.cpp) visits every such subspace, up to permutations. It finds 2,029 types of triple and 375,454 types of slot. [The second](../../code/delivery/distributed-point-functions/four_parties.py) finds [a table of scores](../../code/delivery/distributed-point-functions/scores.txt) by linear programming, rounds it to multiples of $10^{-4}$, and [checks exactly](../../code/delivery/distributed-point-functions/four_parties.out) that $F\le1$ on every slot, $F\ge0$ on every slot with sum zero, and $F=-4.7592$ on a lone slot. The scores lie between $-2.1913$ and $1.5865$.

So the total of $D_0$ is at least 0 except with probability $\delta$, and always at least $-4\cdot2.1913L$. The mean total of $D_1$ is at most $L-4\cdot5.7592\,(1-\rho)$. For each $h$, the means of the two lists differ by at most $3.7778L\varepsilon$. ∎

Both $2^{61}-1$ and its extensions meet the hypothesis. For smaller primes we have numerical bounds. Over $A=\mathbb F_p$, asking only that each view of a slot occur equally often on average in both lists gives a [linear program](../../code/delivery/distributed-point-functions/lower_bound_lp.py), whose value is a lower bound on $L$. In floating point, [that value](../../code/delivery/distributed-point-functions/lower_bound_lp.out) is 15.75 for $p=7$, 21.25 for $p=31$ and 23.05 for $p=113$, which suggests that 24 slots are needed from about there on.

The least number of slots is open for four parties in small odd characteristic and over $`\mathbb Z_{2^k}`$ with $k\ge2$, and for five or more parties at odd primes of practical size.

## 5. Sizes, times and use

Take outputs modulo $p=2^{61}-1$, stored in 8 bytes each, and 256-bit seeds. Let $`K=\mathbb F_{p^2}`$ act on pairs of outputs, so that the error $1/q$ is about $2^{-122}$. In this section $N$ counts outputs.

With Proposition 4, a row costs 320 bytes for three parties: 7 seeds, 5 coefficients and one $\tau$. For four parties it costs 2,000 bytes. Using more rows makes $w$ shorter. If a row costs $b$ bytes, the best grid gives keys that total about $2\sqrt{8Nb}$ bytes, counting $w$ once.

[Our program](../../code/delivery/distributed-point-functions/dpf.c) implements Theorem 1 with Proposition 4 for two to five parties. The dealer writes the keys, each party adds its share to a table of $N$ outputs, and the sum is compared with the point function. The generator is AES-256 in counter mode. These are the [bytes that the dealer writes](../../code/delivery/distributed-point-functions/dpf.out), and the time that a party takes on one core of an Intel Xeon 8375C at 2.9 GHz.

| Parties | $N=2^{16}$ | $N=2^{24}$ | $N=2^{27}$ |
|-|-|-|-|
| 3 | 26 kB, under 1 ms | 415 kB, 0.11 s | 1.2 MB, 0.9 s |
| 4 | 65 kB, 2 ms | 1.0 MB, 0.40 s | 2.9 MB, 3.3 s |

The time is that of $\ell$ AES blocks and $\ell+1$ products in $K$ for every two outputs. The dealer expands one row only. At $N=2^{24}$ it takes 3 ms for three parties and 14 ms for four, and five parties have 2.7 MB of keys and take 2.0 s each.

The remaining figures are also for $N=2^{24}$ unless another size is named, and we [compute](../../code/delivery/distributed-point-functions/sizes.out) them from the formula. If $w$ must be sent to each of three parties separately, the best grid changes and the keys total 718 kB.

**Against listing all vectors.** Boyle, Gilboa and Ishai's method is out of reach for this $p$. It can give outputs of about the same width through the Chinese remainder theorem, by working modulo each of the 16 primes up to 53. For three parties that takes 19 MB against our 415 kB, counting for each prime only one correction vector and the seeds, compressed as in Proposition 4. For 64-bit XOR outputs their method is the smaller, at 230 kB with compression and 320 kB without.

**Where the perfect design pays.** Over $`\mathbb Z_{2^{64}}`$, Theorem 1 needs an extension of degree 128 for an error of $2^{-128}$, while Theorem 2 needs only degree $n-1$. With the compression of Proposition 4', this cuts four parties' keys from 4.0 MB to 1.2 MB.

**The generator.** Over $`\mathbb F_{p^2}`$, the term $\varepsilon_G$ can easily outweigh $1/q$. A three-party row has about 26,000 outputs. If $G$ is a 128-bit block cipher in counter mode, the generic term for treating a permutation as a random function is about $13{,}000^2/2^{129}$, or $2^{-102}$. The short keys of Proposition 4 add two more such terms. Party 1 draws the most, 13 blocks in each of 648 rows, and this brings the total to about $2^{-101}$. For four parties at $N=2^{27}$ the total is about $2^{-96}$. With AES-256 as an ideal cipher, key search adds a term of order $T/2^{256}$ for $T$ classical evaluations, or $T^2/2^{256}$ for quantum ones.

The generator should draw its field elements by rejection sampling, as ours does. Simply reducing 61-bit strings modulo $p$ biases each by $2^{-61}$, which would add about $2^{-46}$ to the bound.

These bounds compare one write with its simulation. Telling two points apart doubles them, and $Q$ writes with independent keys multiply them by $Q$. So over $2^{30}$ three-party writes, the total of $2^{-101}$ grows to about $2^{-71}$.

**In a ledger.** The scheme lowers no cost in our ledger designs. Its place would be in another kind of shielded pool, whose table of accounts is held in secret shares by a few servers, as in [this sketch](../../smaller-ideas.md). With three servers, a write stays private as long as one is honest. At $2^{24}$ accounts, though, each write adds 415 kB to an upload, against 81 or 128 kB for a wallet's proof in [the recursive design](../systems/recursive-design.md), which checks payments inside hash-based proofs. Every server must also pass over the whole table for each write. Small tables fit better.

Such a system would need three things beyond what we prove and count here.

- **Private, authenticated delivery.** Each party's key must be encrypted to it, using a KEM or a shared key. The entries and $w$ are malleable, so they must be authenticated too.
- **Fresh keys for each write.** Reusing the short keys of Proposition 4 with new randomness can reveal the target row. With three parties, all four of party 1's seeds would recur in the others' keys in an ordinary row, but at most three in the target row. We suggest deriving the short keys and all other randomness by one PRF under the dealer's secret key, from a write identifier and every input of the dealer.
- **A check on the dealer.** A malicious dealer can hand out keys that change many entries, so the parties must check that they hold shares of a point function.

## 6. Related work

The grid of seeds with a correction vector comes from the multiparty scheme of [Boyle, Gilboa and Ishai](https://doi.org/10.1007/978-3-662-46803-6_12). [Bunn, Katz, Kushilevitz and Ostrovsky](https://eprint.iacr.org/2018/706) give a simpler and more efficient scheme for three parties, two of them corrupt, with XOR outputs. [Abram and Scholl](https://eprint.iacr.org/2022/315) extend it to other output groups. They meet the obstacle with signs that we met in Section 1, and let one pair of parties learn the target row, which their application can tolerate.

[Goel, Wang and Wang](https://eprint.iacr.org/2025/1074) introduce the view of these schemes as combinatorial designs, and observe in their Section 4.1 that a sign on each seed extends their scheme to any field. By amplifying weakly private designs in constant characteristic, they get keys that are polynomial in $n$ and grow as $N^{1/2+\epsilon}$, for any constant $\epsilon>0$. [Shi et al.](https://eprint.iacr.org/2026/1970) report a gap in the proof of the earlier amplification theorem that this relies on. For outputs in $\mathbb F_2$, they prove such a theorem for a changed construction, recover the result from it, and improve the dependence on $n$. Both papers also give threshold schemes. Our designs suit only a few parties, but they need no amplification, so their keys grow as $\sqrt N$ in any characteristic. [Ishai, Krawczyk and Rabin](https://eprint.iacr.org/2026/1355) use hidden patterns of holders to compress VOLE-style correlations whose scalars come from small domains.

Allowing fewer corruptions can give smaller keys. [Bunn, Kushilevitz and Ostrovsky](https://eprint.iacr.org/2021/163) build threshold schemes in characteristic 2, and remark on small primes and the Chinese remainder theorem. [Zyskind, Yanai and Pentland](https://eprint.iacr.org/2024/1658) treat one corruption among three parties, and [Damie, Hahn, Peter and Ramon](https://arxiv.org/abs/2509.22022) treat an honest majority. Damie et al. keep the grid and give each set of $t+1$ parties one seed per row, with additive shares in the field as coefficients. So their number of seeds does not depend on the field either. At $(t,n)=(2,5)$ it is 10 per row, against 220 for Theorem 5. But all five parties must add their outputs, where Theorem 5 lets any three reconstruct.

Stronger assumptions help too. In Riposte, [Corrigan-Gibbs, Boneh and Mazières](https://doi.org/10.1109/SP.2015.27) get keys of order $\sqrt N$ against all parties but one, from a seed-homomorphic generator in a discrete-logarithm group. [Cong, Orsini and Pohle](https://eprint.iacr.org/2026/1942) get keys polylogarithmic in $N$ from LWE, and [Krips and Pullonen-Raudvere](https://eprint.iacr.org/2025/978) get them from new assumptions. The first and last of these schemes give their outputs as elements of a Diffie–Hellman group, not as additive shares in a field.
