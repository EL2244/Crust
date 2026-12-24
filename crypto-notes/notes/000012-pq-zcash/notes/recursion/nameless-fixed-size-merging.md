# Fixed-size merging without names, steered by hidden coins

[Our scheme for fixed-size merging](capped-fixed-size-merging.md) lets anyone merge two proofs into one of the same size, up to a depth $D$. It assumes Ring-LWE and the soundness of single proofs, where [the usual argument](../../07-recursion.md) assumes extraction. Its reduction follows one payment down to that payment's own proof, and finds the way by a short *name* that each payment carries. We call it *the named scheme*. But short names clash, and a clash blocks a merge. With $2^{16}$ names, two lists of 512 payments clash 98% of the time. Can we do without the names, at about the same price?

Here the reduction hides a coin toss in the keys of each level, and goes wherever the coins send it. Each statement has a public *weight*, and the circuits ensure that the coins reach each of its payments with probability at least one over that weight. Theorem A, whose proof is a sketch, loses a factor of the largest weight where the named scheme loses the number of names.

With fair coins the weights never block a merge, but the reduction loses one bit per level. Biased coins buy several levels per bit, but then dropping payments or merging overlapping lists uses levels up quickly. Like the named scheme, this is a design on paper. At depth 24 we estimate 1.44 to 1.47 MB for a merged proof and 3.7 to 5.0 GB of keys, against 1.41 MB and 2.9 GB with names, and 109 to 113 bits of classical security for the merge proofs after the reduction's loss. The bits assume correct circuits, and the random-oracle heuristic for the proof of a single level.

## The idea

**A switch made of one key.** In the named scheme a proof travels with a lattice digest $E$ of the proofs below it. Ignoring noise and rounding, a parent at level $l$ whose only child has proof $\pi$ and digest $E$ gets the digest $`E+K_l\,\mathrm{In}`$, where $\mathrm{In}=(E,\pi)$ and $K_l$ is a public uniform matrix. Under Ring-LWE the reduction can *plant* the keys: unnoticed, it arranges that a short secret vector $\xi$, the *reader*, sees a chosen value $\xi^\top K_l$. It chooses these values so that $\xi$ decrypts one level's $\pi$ from the top digest.

With two children, the reader can follow only one. So add a second uniform key $`K'_l`$, and put

```math
E=E_1+K_l\,\mathrm{In}_1+K'_l\,(\mathrm{In}_2-\mathrm{In}_1).
```

The reduction tosses a coin. On tails it plants $`\xi^\top K'_l\approx0`$, and the reader sees only the first child. On heads it plants $`\xi^\top K'_l\approx\xi^\top((I,0)+K_l)`$. The first child then cancels, and the reader sees $`E_2+K_l\,\mathrm{In}_2`$. The merger cannot tell which happened. This switch is linear, where the named scheme's *selector* compares names under encryption. Both act like a *somewhere statistically binding* hash, whose key binds the digest to one hidden position of its input. [Hubáček and Wichs](https://eprint.iacr.org/2014/669) introduced the notion, and [Okamoto, Pietrzak, Waters and Wichs](https://eprint.iacr.org/2015/869) build such hashes without fully homomorphic encryption.

**Weights.** Suppose that payments $a$ and $b$ are merged, and the result is merged with $c$. Fair coins reach $c$ with probability $1/2$, but $a$ only with probability $1/4$, and each further level halves that. If the upper coin favored the pair by $2/3$ to $1/3$, each payment would be reached with probability $1/3$.

So we let the merger choose the odds. The coin gets several faces, with a key for each, and the merger adds up the keys of the faces that should lead to the second child. Call the probability that the coin picks a child its *width*. A wallet's proof has weight 1, and the circuit checks that

```math
\text{child's weight}\le\text{width}\times\text{parent's weight}.
```

Multiplying along a path shows that the coins follow it with probability at least one over the weight at its top. In the example, weights of 2 for the pair and 3 for the triple pass these checks.

The coin at each level, the choice of a child by weight, and the averaging of inverse weights in our proof all come from Section 1.2 of [Paneth and Pass](https://eprint.iacr.org/2026/662). They build mergeable proofs from LWE, in which the children's weights are a public tag and the size grows linearly with the depth. We want a fixed size, and a merge that hides how its list was split. So the merger's choices go into the digest, under a key that only the reduction can read.

## 1. The scheme

We keep the notation of the named scheme. An *object* is a statement, a proof and a digest, $(\mathrm{st},\mathrm{pf},E)$. The statement holds a level $l\le D$, a list $L$ of at most $n$ *items*, the ledger state (or *anchor*) that they refer to, and a short *fingerprint* $F=\mathrm{An}(E)$. An item identifies what one wallet proved, and wallet proofs are the *leaves*, at level 0. A parent takes each child as a *payload* $\pi_c$ and verifies it by the local checks Loc. A *move* is one proof of the circuit $C_l$. It can merge two objects, *cut* items from a list, change to a newer anchor, or just rerandomize.

**Faces.** The coin has faces $0,\ldots,n_k$, with public rational probabilities. The merger gives a set $`\mathrm{Cs}\subseteq\{1,\ldots,n_k\}`$ of faces to child 2. Its width $`\mathrm{wd}_2`$ is their total probability, and $`\mathrm{wd}_1=1-\mathrm{wd}_2`$. Let $\mathrm{dm}$ be the least nonzero width.

**Weights.** A *rule* fixes the faces, the legal pairs $(l_c,l)$ of a child's and a parent's levels, and the weight $\mathrm{wf}(\mathrm{st})$, which is a field of the statement or an exact function of a few fields, all in one unit of the payload. Legal pairs have $`l_c<l`$. Leaves have weight 1 and enter only at level 1. The rule also fixes a largest weight $\mathrm{Wt}$, and a least weight $\mathrm{fm}(l)$ that is nondecreasing in $l$. We put $f_0=\mathrm{fm}(1)$.

The statement gains a field for the length of $L$. The test Parse, which checks a statement's format, now also checks that field, the rule for $\mathrm{wf}$, and $\mathrm{fm}(l)\le\mathrm{wf}(\mathrm{st})\le\mathrm{Wt}$. Loc also checks that $(l_c,l)$ is legal.

**Digests and keys.** A digest has a header row, two groups of rows for two readers, and $2u$ narrow rows called *lanes*. We add a lane mp for the merger's choices (Cs, and a child for each item), and a matching lane $v^{\mathrm{mp}}$ in the fingerprint. Lane mp carries $d'\log_2p$ bits, where $d'$ is the degree of a lane and $p$ the modulus of a payload. So we require $n+n_k\le d'\log_2p$, and likewise for the choices at level 1. In Section 5 that is at most 1,026 bits, out of 4,992. As before, $`\mathrm{In}_c`$ is $E_c$ without its lanes and with its group rows divided by the coarse step $C$, followed by $\pi_c$. Write $`\mathrm{In}_c^+`$ for $`\mathrm{In}_c`$ followed by the $2u$ old lanes, packed into one ring element, and $E_c^-$ for $E_c$ with lane mp set to zero.

All keys are uniform, and their identifier binds the rule, $\mathrm{Wt}$ and the number $n_s$ of slots below. The named scheme's selector and its key $`K_{\mathrm{sig}}`$ are gone.

**The circuit $C_l$ for $l\ge2$.** A witness holds two children $(\pi_c,E_c)$, the set Cs, a function $`\mathrm{map}:L\to\{1,2\}`$, a mask $\mathbf r$, and $E$. The circuit checks that all values are in range, and that:

1. Both children pass Loc, with $l_c\ge1$ and $F_c=\mathrm{An}(E_c)$.
2. Each item $w\in L$ is in the list of child $\mathrm{map}(w)$.
3. $`\mathrm{wf}(\mathrm{st}_c)\le\mathrm{wd}_c\,\mathrm{wf}(\mathrm{st})`$ for each $c$ in the image of map. So if Cs is empty, every item comes from child 1.
4. $F=\mathrm{An}(E)$, where

```math
E=\mathrm{Proj}\,\mathrm{rnd}\Big(PE_1^-+\kappa_l+K_l\mathrm{In}_1+\sum_{h\in\mathrm{Cs}}K'_{l,h}(\mathrm{In}_2^+-\mathrm{In}_1^+)+K_{\mathrm{mp}}(\mathrm{map},\mathrm{Cs})+A_0\mathbf r\Big).
```

As in the named scheme, rnd divides by $P$ and rounds, from the keys' modulus $Q$ to the digest's $q$, Proj narrows the lanes, and the column $\kappa_l$ marks the level.

**The circuit $C_1$.** Leaves enter through $n_s$ slots, and the coin of level 1 picks a slot uniformly. Now map sends each slot to an item or marks it empty. A slot that is not empty must pass Loc and hold its item. The width of an item is the fraction of slots sent to it, $\mathrm{wd}(w)=|\mathrm{map}^{-1}(w)|/n_s$. The circuit checks that all values are in range, that $`1\le\mathrm{wd}(w)\,\mathrm{wf}(\mathrm{st})`$ for each $w\in L$, and that $F=\mathrm{An}(E)$ for

```math
E=\mathrm{Proj}\,\mathrm{rnd}\Big(\kappa_1+\sum_sK_{1,s}\pi_s+K_{\mathrm{mp}}\,\mathrm{map}+A_0\mathbf r\Big).
```

**Check** accepts an object if Parse and the proof's verifier accept, $E$ is in range, and $F=\mathrm{An}(E)$.

## 2. Planting the keys

The named scheme's proof passes through *worlds* $(G;j,i)$, for $`1\le j<i\le D+1`$. Each has a reader $\xi$ for level $j$ in the group of rows $G$, and $u$ *sentinels* $\omega$, which certify that the higher levels passed the reader's value up unchanged. These secret vectors are *duals*. A dual $\psi$ has *message* $f$ on a key if $\psi^\top K\approx f$, and is *free* on the key if its row there is left uniform.

We keep these worlds, and add an independent secret coin $`\mathrm{co}_l`$ for each level. Messages on $K_l$ and $\kappa_l$ are unchanged, and the message on $K_l$ determines those on the new keys. In the table, $(I,0,\mathrm{Un})$ is the matrix that copies the header and group rows of $E_c$ out of $`\mathrm{In}_c^+`$ and unpacks its lanes. LOAD is the message that makes a reader load a payload, extended by 0 on the packed lanes.

| Message on $K_l$ in the named scheme | On $`K'_{l,h}`$, if $l\ge2$ | On $`K_{1,s}`$, if $l=1$ |
|-|-|-|
| 0 | $`[\mathrm{co}_l=h]\,P\psi^\top(I,0,\mathrm{Un})`$ | 0 |
| LOAD | $`[\mathrm{co}_l=h]\,\big(P\xi^\top(I,0,\mathrm{Un})+\mathrm{LOAD}\big)`$ | $`[\mathrm{co}_1=s]\,P\,\mathrm{enc}`$ |
| free | free | free |
| ph, a known uniform message | an independent ph for each $h$ | an independent ph for each $s$ |

All of these have message 0 on $`K_{\mathrm{mp}}`$ and $A_0$, and coefficient 0 on lane mp. That lane has a dual of its own, also called mp, which is planted in every world along with $v^{\mathrm{mp}}$. Its message is $`P\,\mathrm{enc}`$ on $`K_{\mathrm{mp}}`$. On the header column of $K_l$, for $l\ge2$, its message is $-P$ times its own header coefficient, which cancels what it sees of $E_1^-$. Elsewhere its message is 0. So no message of mp depends on a coin.

Lemma N′, in the appendix, proves that these keys work as intended on every witness, provided that the planted secrets and noises pass a *norm test*. The duals follow child 2 exactly when $`\mathrm{co}_l\in\mathrm{Cs}`$, and follow slot $`\mathrm{co}_1`$ at level 1. And the value $`\mathrm{Ph}_{\mathrm{mp}}F`$ that $v^{\mathrm{mp}}$ reads from the fingerprint decodes to $(\mathrm{map},\mathrm{Cs})$. So a true statement by itself tells the reduction which faces lead to its target.

The noise budget matches the one in the named scheme's Section 2, except that the terms for the selector and for Df drop out. Each $`K'_{l,h}`$ has a difference as its input, so it brings noise of roughly double that on $K_l$, in addition to the noise on $K_l$ itself. [A script](../../code/recursion/nameless-fixed-size-merging) evaluates the budget for every row of Section 5. It takes the margins of the norm test wide enough that planted duals fail it with probability below $2^{-147}$, by the bound in the second appendix of the named scheme.

## 3. Following an item by chance

The proof scores a payload by the inverse of its weight. Since weights are large at high levels, errors there count for little. To use this we put $\mathrm{fm}(D+1)=\mathrm{Wt}/\mathrm{dm}$, and cap the score in world $(G;j,i)$ at

```math
\mathrm{cp}_{1i}=\min\Big(1,\frac{n_s}{\mathrm{dm}\cdot\mathrm{fm}(i)}\Big),\qquad\mathrm{cp}_{ji}=\min\Big(\frac1{f_0},\frac1{\mathrm{dm}\cdot\mathrm{fm}(j)},\frac1{\mathrm{dm}^2\cdot\mathrm{fm}(i)}\Big)\quad(j\ge2).
```

The bound depends on these sums, over $`j<i\le D+1`$:

```math
S_p=\sum_{j,i}\mathrm{cp}_{ji},\qquad S_3=\sum_{j\ge2,\,i}j\,\mathrm{cp}_{ji},\qquad S_x=\sum_{j\ge3}\mathrm{cp}_{j,j+1}.
```

A rule has an *adapter* if an object at level 1 may have a parent only at level 2. Then $S_p$ omits the pairs $(1,i)$ with $3\le i\le D$. The named scheme plays $\nu$ soundness games in each step, and reads a fingerprint in $\nu_F$ pieces. Put $\nu'=\nu+2$ and $`S_w=\mathrm{cp}_{23}+(1+u\nu_F)S_x`$, and choose the errors of its random walk (Lemma W there) so that

```math
\delta+3\varepsilon=\frac1{8\,\mathrm{Wt}\,(S_p-\mathrm{cp}_{12}+S_x+\mathrm{cp}_{23})},\qquad\delta_3=\frac1{8\,\mathrm{Wt}\,S_w},\qquad\varepsilon S_w\le\delta\,(S_x+\mathrm{cp}_{23}).
```

**Theorem A (a listed item has a leaf).** As in Theorem 1 of the named scheme, assume that the verifier has a local form (LF), that one size serves all levels (CL), and that the parameters meet the conditions there and those of Section 1 and the appendix here, with these $\delta$, $\delta_3$ and $\varepsilon$. Let an attacker, given uniform keys, output with probability $p_0$ an accepted object at a level $l\ge1$, whose claim is Good and lists an item $`w^*`$. Here $`w^*`$ is picked by any efficient procedure that reads no secret of these keys. Then there is a way to plant the keys, with one reader, such that

```math
\frac{p_0}{\mathrm{Wt}}\le2(1+\delta)\,p_1+(2\nu'S_p+2S_3)\,\mathrm{CS}+2S_p\big((\nu'+1)e_h+e_C\big),
```

where $p_1$ is the probability that the reader decodes, from the attacker's digest, an accepted leaf for $`w^*`$ with a Good claim.

Good is any efficient test on lists and anchors that passes from parent to child, except with the probability $e_C$ of a hash collision. The term $e_h$ is that of the named scheme. It collects the Ring-LWE advantages of one round of planting, 440 to 540 at our parameters, and the probability that the norm test fails. CS is the error of *culpable soundness*: the probability, at the worst level, of proving a statement that the planted secrets show to be false. A level's setup now draws each game in proportion to its coefficient in the bound. The reductions run the attacker once, so the argument covers quantum attackers if the assumptions hold against them.

*Proof sketch.* We give the changes to the sketch of that Theorem 1. The event $`A^*`$ is now just the attacker's success, so its probability is $a_0=p_0$, up to $e_h$. A payload $`\pi^*`$ at level $`l^*`$ is $`\mathrm{valid}_j`$ as before, except that it lists $`w^*`$ under no name and $`(l^*,j)`$ must be legal. At $j=1$ we take $`\mathrm{Ph}_vF^*=0`$. The score $\Phi^\sigma(G;j,i)$ gains, inside its expectation, the factor

```math
\mathrm{wt}_{ji}(\pi^*)=\min\big(1/\mathrm{wf}(\pi^*),\ \mathrm{cp}_{ji}\big).
```

*Guilt.* Take a statement $\mathrm{st}'$ at level $j$, with weight $\mathrm{wf}'$ and fingerprint $F'$, that lists $`w^*`$. Decoding $`\mathrm{Ph}_{\mathrm{mp}}F'`$ gives the child, or the slots, that should hold $`w^*`$. Let $\mathrm{wd}$ be their width, and On the indicator that $`\mathrm{co}_j`$ picks them. The tests Gu2 to Gu5 ask for On in place of the target name. At $j=1$, Gu4 is simply $`|\mathrm{Ph}_vF'-\varphi_\omega(\hat\kappa_1)|>B_K+B_J`$, and needs no chain of partial sums. Two new tests account for the 2 in $\nu'$.

- (Gu0) $`\mathrm{Ph}_{\mathrm{mp}}F'`$ is not near a codeword, or it decodes to a malformed $(\mathrm{map},\mathrm{Cs})$, or $\mathrm{wd}\cdot\mathrm{wf}'$ is below $f_0$ (below 1 at $j=1$).
- (Gu6) On holds, and the window $`\mathrm{Dec}\,\mathrm{Ph}_\theta`$ shows a child whose weight exceeds $\mathrm{wd}\cdot\mathrm{wf}'$.

No true statement is guilty of either, by Lemma N′ and the circuits' tests on weights. For Gu0 at $j\ge2$, the child passes Parse and so has weight at least $f_0$.

*Stay.* The two worlds have the same reader, and $`\mathrm{cp}_{j,i+1}\le\mathrm{cp}_{ji}`$. So the old argument applies, with its errors multiplied by $`\mathrm{cp}_{j,i+1}`$.

*Exit.* Start in the upper world $(G';i,i+1)$, whose reader finds a payload $\pi'$ at level $j$, with factor $`\mathrm{wt}'=\mathrm{wt}_{i,i+1}(\pi')`$. Set aside Gu0, at the cost of one game. The reader and sentinels of this world are free at level $j$, so $`\mathrm{co}_j`$ is independent of the keys, and hence of whatever the attacker did. Thus $\mathrm{On}/\mathrm{wd}$ has mean 1 given everything else, and multiplying by it leaves the score unchanged.

The new factor $\mathrm{wt}'/\mathrm{wd}$ is at most $`\mathrm{cp}_{ji}`$. Indeed $\mathrm{wt}'$ is at most $1/\mathrm{wf}'$ and at most $1/(\mathrm{dm}\cdot\mathrm{fm}(i))$, while $\mathrm{wd}\cdot\mathrm{wf}'\ge f_0$, $\mathrm{wf}'\ge\mathrm{fm}(j)$ and $\mathrm{wd}\ge\mathrm{dm}$. At $j=1$ use $\mathrm{wd}\cdot\mathrm{wf}'\ge1$ and $\mathrm{wd}\ge1/n_s$. So when we undo the changes of keys, back to the world with both readers, the cost of each change and each game is multiplied by $`\mathrm{cp}_{ji}`$. The appendix checks that step H, which frees a dual, allows for the coins.

Add On to the event $U^\sigma$, and say that the handover also fails if $`\mathrm{wf}(\pi^*)>\mathrm{wd}\cdot\mathrm{wf}'`$. This adds one event to the disjoint events of case (a). It reads only $\xi$, $\xi'$ and $v^{\mathrm{mp}}$, and in it Gu2 or Gu6 holds or the window differs. Given On, Lemma N′ follows the child that holds $`w^*`$, so cases (a) and (b) go through. If the handover does not fail, then $`\mathrm{wt}'/\mathrm{wd}\le1/\mathrm{wf}(\pi^*)`$, and so $`\mathrm{wt}'/\mathrm{wd}\le\mathrm{wt}_{ji}(\pi^*)`$, as we need. The walk's errors multiply $`\mathbb{E}[A^*\cdot\mathrm{valid}_i\cdot[l'=j]\cdot\mathrm{On}\cdot\mathrm{wt}'/\mathrm{wd}]`$. Freeing level $j$ and averaging over its coin bounds this by $`\mathrm{cp}_{i,i+1}\,a_{ij}`$.

*Top.* Plant mp alone, and set aside Gu0. Start from the factor $1/\mathrm{Wt}$ and multiply it by $\mathrm{On}/\mathrm{wd}$. Then plant the rest. As in Exit, the product is at most $`\mathrm{wt}_{j,D+1}(\pi^*)`$ unless the handover fails. With an adapter, a top object at level 1 goes straight to $\Phi^0(G;1,2)$.

*The sum.* Sum over $j\ge2$ and both groups as before, and then add the exits to level 1. This gives $\sum_G\Phi(G;1,2)\ge2a_0/\mathrm{Wt}$, up to errors. The walk's errors total at most $a_0/\mathrm{Wt}$. Indeed, put $`S_y=S_x+\mathrm{cp}_{23}`$. For each group, the caps of the Stay steps sum to at most $`S_p-\mathrm{cp}_{12}-S_y`$, since these steps use no pair $(j,j+1)$, and those of the Exit steps sum to $S_y$. Each step has an error of at most $2(\delta+3\varepsilon)$, so both groups together have $`4(\delta+3\varepsilon)(S_p-\mathrm{cp}_{12})a_0`$, which is $`a_0/(2\,\mathrm{Wt})-4(\delta+3\varepsilon)S_ya_0`$. The uses of W3 add $4(\delta_3+\varepsilon)S_wa_0$, which is at most $`a_0/(2\,\mathrm{Wt})+4\delta S_ya_0`$ by the condition on $\varepsilon$. Finally, $\Phi(G;1,2)$ is at most $1+\delta$ times the probability that the reader finds a valid leaf. ∎

Theorem A is what Theorem U of [the one-proof ledger](../systems/one-proof-ledger.md) needs from merging, with loss $`W=2\,\mathrm{Wt}\,(1+\delta)`$. We do not know whether a reduction with such a reader can lose less than $\mathrm{Wt}$.

**Hiding.** Theorem 2 of the named scheme holds with the same hypotheses and proof, since the mask $A_0\mathbf r$ also covers lane mp. Under those hypotheses, which include a witness-indistinguishable proof system, the outputs of two moves on accepted inputs with the same list, anchor, level and weight are indistinguishable. Leaves and the outputs of levels 1 and 2 can be recognized as such.

## 4. Choosing the weights

Ideally an object's weight would be the length of its list. But a cut does not make the remaining items any easier to reach, so it cannot lower the weight. A weight carried as a free field could therefore show how long the list once was. The rules here compute it from the level and the length alone, and let it grow at each level to make room. We take $n_s=16$ and $n=1{,}024$, and [a short script](../../code/recursion/nameless-fixed-size-merging) computes the losses and the levels used.

### Fair coins

The *coin rule* has two equally likely faces, $`\mathrm{Cs}=\{1\}`$, an adapter, and $\mathrm{wf}=2^{l+3}$. A move on one object takes it as both children. The weights then never refuse a move: every merge, overlapping or not, and every cut is legal one level above its higher input. Only the limits $D$ and $n$ and the test on anchors remain, and an object at level 1 must go through level 2. Levels then act like the ranks of [our scheme with growing digests](lattice-digest-link.md), but at a fixed size.

The price is $\mathrm{Wt}=2^{D+3}$, which is paid even if no honest object is that deep. In return the caps fall geometrically, with $`\mathrm{cp}_{ji}\le2^{-(i+1)}`$ for $j\ge2$. For $D\ge7$ this gives $S_p\le1.25$ and $S_3\le0.75$, so the loss on CS is at most $`\mathrm{Wt}\,(2.5\nu'+1.5)`$, without the named scheme's factor $D^2$.

The walk's errors must shrink as $\mathrm{Wt}$ grows, and that limits the depth. With lanes of degree $d'=64$ and $\nu_F=10$, the conditions of Lemma W on these errors allow $D\le24$ with four sentinels and $D\le32$ with five. More sentinels do not help.

### Weights that follow the length

The *size rules* let the weight per item grow by a small factor $\mathrm{gw}$ at each level. Suppose that a merge takes fractions $r_1\ge r_2$ of its list from two disjoint children at the same level, and keeps all their items. The weights allow it one level up if

```math
r_2/\mathrm{gw}\le\mathrm{wd}_2\le1-r_1/\mathrm{gw}.
```

This interval has length $d=1-1/\mathrm{gw}$, so it holds a multiple of $d$. Give faces $1,\ldots,n_k$ the probabilities $d,2d,4d,\ldots$, so that Cs is that multiple in binary. This serves every $r_2\le1/2$ if $\mathrm{gw}=1+1/(2^{n_k+1}-2)$. With two keys $`K'_{l,h}`$ per level, faces 1 and 2 have probabilities $1/7$ and $2/7$, face 0 has $4/7$, and $\mathrm{gw}=7/6$. So the weight per item doubles every 4.5 levels. With three keys, $\mathrm{gw}=15/14$. At the parameters of Section 5 for $D=24$, one more key at every level takes about 1.4 GB.

The two rules differ in how they treat short lists.

- **Rule A** has an adapter, and $`\mathrm{wf}=\max(|L|,n_s)\,\mathrm{gw}^{l-1}`$.
- **Rule B** repeats leaves to fill the slots, so that $\mathrm{wf}=n_s/\lfloor n_s/|L|\rfloor$ at level 1, and $f_0=1$. Above that, $`\mathrm{wf}=\frac{16}9|L|\,\mathrm{gw}^{l-1}`$. It needs no adapter.

With $n_k=\lceil\log_2D\rceil$, either rule has $`\mathrm{Wt}<2.94\,n`$ at any depth. But the weight per item then grows by less than a factor of 2 from level 2 to the top, so a full list can never be cut in half.

That is the trouble with slow growth. A move that needs more room than one level gives must skip levels until the weight catches up. The table shows how many levels a move uses, when its children share a level of 2 or more.

| Move | $\mathrm{gw}=7/6$ | $\mathrm{gw}=15/14$ |
|-|-|-|
| Merge disjoint lists (under A, of at least 16 items each) | 1 | 1 |
| Under A, merge one item with 64 | 3 | 4 |
| Under A, merge one item with one | 6 | 12 |
| Merge two lists of 512 that share one item | 2 | 2 |
| Merge two lists of 512 that share all but one | 6 | 12 |
| Cut a long list to a half; a quarter; a tenth | 5; 9; 15 | 11; 21; 34 |

Room that a move does not use is lost. And cuts are not optional, since all the items of a transaction must go when it expires or a rival spends one of its notes. Letting a large transaction expire costs nothing, so an attacker can use up an object's levels under our size rules for free. A full list is at level 7 at best, so at $D=24$ and $\mathrm{gw}=7/6$ it can be halved only three times. Overlaps are to be expected too, when mergers draw on the same pending transactions. The way out is to start again from the leaves, which takes about twenty core-minutes for a full list, at the 1.2 s per item of [the cost model](../../code/recursion/local-merge-verifier/cost.out) of Section 5. It also takes the leaves themselves, at least 410 MB, so someone who holds only the object cannot do it.

Under any rule, a prover who picks $l=D$ makes an object that can never be merged, and one who picks the lowest legal level may reveal a cut by it. So levels need a policy outside the theorem, such as the clock in Section 4 of the named scheme. That clock sets aside eight levels and lets an object live for between half and all of the others, so it leaves little at $D=24$. The figures on this page include no such policy.

## 5. What it costs

We use the ring degrees of Section 7 of the named scheme. They come from the 192-bit classical parameters of [Bossuat et al.](https://eprint.iacr.org/2024/463), which allow $Q$ up to 299 bits. The proof is the hash-based one of [the local verifier](local-merge-verifier.md), a design on paper that assumes correct circuits of these sizes. We take $\nu_V=300$ local checks and $\nu_F=10$, and assume the same counts for leaves. Then $\nu'$ is 347 with four sentinels and 358 with five.

A slot holds the two leaves that the one-proof ledger needs for a group of four actions, of 259 and 142 kB by [that ledger's count](../../code/systems/one-proof-ledger/price.out), and LOAD picks one of them. The named scheme reads a large leaf in halves. That argument needs each half to be found in most of the runs that reach the target, so that some run finds both. Here the coins reach the target in only about one run in $\mathrm{Wt}$, and the two groups' bounds need not concern the same runs. So a payload must hold a whole leaf. It must also hold a list, since the named scheme's way to move the list out of the statement (Ad1) uses names. A modulus $p$ of 78 bits does both. For comparison we price that scheme without Ad1 or its clock, with $2^{16}$ names, leaves in halves and $p$ of 76 bits.

[The script](../../code/recursion/nameless-fixed-size-merging) chooses the other parameters as the named scheme does, and [computes](../../code/recursion/nameless-fixed-size-merging/rules.out) the digests, keys and losses. Without names, $q$ has 129 to 132 bits and $Q$ has 260 to 265. Proof sizes and times are estimates from [the local verifier's cost model](../../code/recursion/local-merge-verifier/cost.out). An object includes its list. Moves and Checks read the keys of all levels up to their own, and we give their times at level 8 and at level $D$. Rules A and B have $\mathrm{gw}=7/6$.

| Rule | $D$ | $u$ | Object (MB) | Keys (GB) | Move (s) | Check (s) | $\log_2\mathrm{Wt}$ | Loss on CS (bits) | Bits left |
|-|-|-|-|-|-|-|-|-|-|
| Coin | 24 | 4 | 1.47 | 3.7 | 4.7–5.4 | 0.7–1.2 | 27 | 36.8 | 109 |
| A | 24 | 4 | 1.44 | 5.0 | 4.5–5.2 | 0.6–1.1 | 15.1 | 28.5 | 113 |
| B | 24 | 4 | 1.46 | 5.0 | 5.0–6.0 | 0.8–1.5 | 15.9 | 33.2 | 111 |
| Names | 24 | 3 | 1.41 | 2.9 | 5.5–5.7 | 0.7–0.9 | | 34.7 | 110 |
| A | 38 | 4 | 1.47 | 7.6 | 4.9–6.9 | 0.8–2.1 | 18.2 | 32.4 | 111 |
| B | 38 | 5 | 1.46 | 8.7 | 5.2–7.5 | 0.9–2.4 | 19.1 | 36.9 | 109 |
| Names | 38 | 3 | 1.43 | 3.7 | 5.5–5.9 | 0.7–1.0 | | 36.0 | 110 |

By these estimates, dropping the names adds a few per cent to an object and makes moves at low levels faster, since there is no selector. But it takes more keys, so Checks at level $D$ are slower in every row, and so are moves under rule B or at $D=38$. It also gives up Ad1, with which the named scheme's object and list take 1.33 MB even at $D=72$. Ours are 8 to 11% larger than that. A merger must also Check both inputs, and a proof at level 1 takes 12 s. Under rule B the circuit must also verify children at level 1, which the times omit.

The last column is $\log_2$ of the number of queries at which the term in CS of our bound on a classical attacker reaches 1, under the random-oracle heuristic for one level. With a loss of $\ell$ bits on CS, it is, to within a bit, the smaller of $147-\ell$, since Theorem $`\mathrm{X}_Q`$ of the local verifier gives every round an error of at most $2^{-147}$, and $(256-\ell)/2$, for collisions in the proof's own 256-bit hash, which are part of CS. After these losses, no row keeps the round error of $2^{-128}$ that [profile P1](../../conventions.md#security-bounds) asks for. At the rates of generic quantum search, counted as in [the one-proof ledger](../systems/one-proof-ledger.md), the two terms would give $(147-\ell)/2$ and $(256-\ell)/3$. The first is the smaller, at 55 to 59 bits, where P1 aims at about 64.

The column leaves out the other terms of Theorem A. Of the two parts of $e_h$, the norm test fails with probability below $2^{-147}$ before the loss, and the loss on Ring-LWE is about 9 bits more than that on CS, so at most 46 bits. That leaves 146 of the 192 bits at which Bossuat et al. rate the parameters, or about 122 of the 168 that the named scheme's core-SVP estimate gives the fingerprint, which is the weaker instance here too. The loss on $e_C$ is 20 to 29 bits, less than that on CS in every row, so with a 256-bit hash this term leaves more bits than the column shows.

The term in $p_1$ falls on the leaves. A ledger multiplies the errors of its wallet proofs by $W$, which is $2^{28}$ under the coin rule and at most $2^{20.1}$ in the rows for A and B. The [wallet proofs](../short-proofs/recursive-inner-proofs.md) whose sizes we take have a round error of $2^{-136}$, and the proofs that the cost model verifies in their place have $2^{-132}$. Under the coin rule this leaves 108 or 104 bits, which makes it the weakest term there. For A and B it leaves at least 115 or 111, and more than the column in each row. At the rates of generic quantum search these figures halve.

## Appendix. Lemma N′ and the uses of step H

The notation is that of the second appendix of [the named scheme](capped-fixed-size-merging.md), and letters defined here are local. Recall that $R=\mathbb{Z}[X]/(X^N+1)$, that Tr takes component 0 over the subring $R'$ of degree $d'$, and that $Q=Pq+c_Q$.

The $2u$ lanes are packed as $`\sum_cX^c\,\mathrm{lane}_c`$, $0\le c\le2u-1$, with $2u\le N/d'$. The column Un has $X^{-c}$ in lane $c$ and 0 elsewhere, and $I$ copies the header and group entries of $`\mathrm{In}_c`$ to their rows, multiplying the latter by $C$ again. One element $M\in R'$, of $d'\log_2p$ bits, holds $(\mathrm{map},\mathrm{Cs})$, or map at level 1. Coefficients of $M$ and of payloads are centered residues modulo $p$. Each $E_c$ has one integer lift throughout $C_l$, and the lifts of $E$, $E_c$ and $\hat\kappa_l=\mathrm{round}(\kappa_l/P)$ have coefficients at most $q$ in absolute value.

For a vector $c$ over $R$, write each entry as $\sum_kX^{-k}c_k$, with $0\le k\le N/d'-1$ and $c_k\in R'$. Let $`\Vert c\Vert_*^2`$ be the maximum, over the roots $\zeta'$ of $X'^{d'}+1$, of the sum of $|c_k(\zeta')|^2$ over all $k$ and all entries. By Parseval's identity this is the norm of Section 2 of the named scheme.

**Lemma (division).** (a) $`|\mathrm{Tr}(c\cdot y)|\le\Vert c\Vert_*|y|`$. (b) If $Y$ and $Z$ are integral and $PY=Z\bmod Q$, then $Y$ is congruent modulo $q$ to the integral element $(qZ+c_QY)/Q$, whose size in any norm is at most $\Vert Z\Vert/P+c_Q\Vert Y\Vert/(Pq)$.

*Proof.* (a) Write each entry of $y$ as $\sum_kX^ky_k$. Then $\mathrm{Tr}(c\cdot y)=\sum c_ky_k$. Use $`|w|^2=\sum_{\zeta'}|w(\zeta')|^2/d'`$ on $R'$, and the Cauchy–Schwarz inequality at each $\zeta'$. (b) Let $PY=Z+kQ$. Then $Q(Y-kq)=c_QY+qZ$, and $Q\ge Pq$. ∎

**The norm test.** The *blocks* of $C_l$, for $l\ge2$, are the keys $K_l$, every $`K'_{l,h}`$, $`K_{\mathrm{mp}}`$ and $A_0$, with inputs $`\mathrm{In}_1`$, $`\mathrm{In}_2^+-\mathrm{In}_1^+`$, $M$ and $\mathbf r$. Those of $C_1$ are every $`K_{1,s}`$, $`K_{\mathrm{mp}}`$ and $A_0$, with inputs $\pi_s$, $M$ and $\mathbf r$. We split the keys $K_l$ and $`K'_{l,h}`$ further, into their columns for the header, the groups, the payload and the lanes. For block $g$, let $I_g$ and $I_g^\infty$ bound $|\cdot|$ and $`|\cdot|_\infty`$ of inputs in range, and let $e_g$ be the noise of a dual $\psi$ on it. Let $`e_\kappa`$ be its noise on $\kappa_l$, and let $`\Lambda_\iota`$ bound the sup norm of the rounding error of rnd in rows $\iota$. Here $\iota$ runs over the header, the $2t$ group rows taken together, and each lane, and $`N_\iota=N`$, $2tN$ or $d'$ is the number of coefficients that Proj keeps. Put

```math
n_2(\psi)=\sum_\iota\sqrt{N_\iota}\,\Vert\psi_\iota\Vert_*(\Lambda_\iota+P/2+3c_Q)+\sum_g\Vert e_g\Vert_*I_g,
```

```math
n_\infty(\psi)=\sum_\iota|\psi_\iota|_1(\Lambda_\iota+c_Q)+|e_\kappa|_\infty+\sum_g|e_g|_1I_g^\infty+c_Qp/2.
```

The norm test asks $n_2\le PB_K$ of the duals in (ii) below, and $`n_\infty\le PB_x`$ of mp and of each row of a reader. The rows of $v^{\mathrm{mp}}$ must pass the test of An1. The coins change only messages, so the secrets, noises and coefficients are distributed as in the named scheme, and its Lemma (the norm test passes) bounds the probability of failure, with a union over the blocks here. The secret and noises of mp have width $2s_0$, like those of a reader's row, and their 1-norms are bounded as in An1(c).

**Lemma N′ (one move).** Let the duals be planted as in Section 2 and pass the norm test. Take any witness of $C_l$. For $l\ge2$, let $`c^*=2`$ if $`\mathrm{co}_l\in\mathrm{Cs}`$, and $`c^*=1`$ otherwise. For $l=1$, let $`\pi_{c^*}`$ be the payload in slot $`\mathrm{co}_1`$, and $`E_{c^*}=0`$.

- (i) $`|\mathrm{Ph}_{\mathrm{mp}}F-\mathrm{enc}\,M|_\infty\le B_x+B_J`$, and $`\mathrm{Dec}\,\mathrm{Ph}_{\mathrm{mp}}F=M`$.
- (ii) A dual $\psi$ other than mp, with message 0 on $K_l$ (on all $`K_{1,s}`$ for $l=1$), and planted or free on $\kappa_l$, has $`|\varphi_\psi(E-E_{c^*}-\hat\kappa_l)|\le B_K`$.
- (iii) A reader with LOAD at level $l$ and message 0 on $\kappa_l$ has $`|\xi^\top E-\mathrm{enc}\,\pi_{c^*}|_\infty\le B_x`$.

*Proof.* Let $W$ be the argument of rnd in $C_l$, so that $W=P\hat E+\mathrm{low}\bmod Q$ and $`E=\mathrm{Proj}\,\hat E`$. Lane coefficients lie in $R'$ and Tr is $R'$-linear, so $\mathrm{Tr}(\psi^\top\hat E)=\mathrm{Tr}(\psi^\top E)$. For each of these duals, $\psi^\top W$ is $P\psi^\top E_1^-$ (absent at $l=1$), plus $\psi^\top\kappa_l$, plus message times input and noise times input over the blocks in use. Let $Z_0$ be the sum of the noise terms, less $\psi^\top\mathrm{low}$. Since Cs is a set, $`\sum_{h\in\mathrm{Cs}}[\mathrm{co}_l=h]=[c^*=2]`$.

(ii) For $l\ge2$, the only message term is $`[c^*=2]\,P\psi^\top(I,0,\mathrm{Un})(\mathrm{In}_2^+-\mathrm{In}_1^+)`$. We have $`\mathrm{Tr}\,X^{c'-c}=[c=c']`$ for two lane indices, and $\psi$ is 0 on lane mp. So $`\mathrm{Tr}(\psi^\top(I,0,\mathrm{Un})\mathrm{In}_c^+)=\mathrm{Tr}(\psi^\top E_c)`$ and $\psi^\top E_1^-=\psi^\top E_1$. Write $\kappa_l=P\hat\kappa_l+\ell$ with $`|\ell|_\infty\le P/2`$. Then $`Y=\mathrm{Tr}(\psi^\top(E-E_{c^*}-\hat\kappa_l))`$ has $PY=\mathrm{Tr}(Z_0+\psi^\top\ell)\bmod Q$ and $`|Y|\le3q\sum_\iota\sqrt{N_\iota}\,\Vert\psi_\iota\Vert_*`$. The lemma on division bounds $Y\bmod q$ by $n_2(\psi)/P$. For $l=1$ there is no message term, and the same lines apply.

(iii) A reader's row $\xi_r$ is 0 on the lanes, and has message 0 on $\kappa_l$. For $l\ge2$, LOAD on $K_l$ gives $`-P\xi_r^\top E_1+P\,\mathrm{enc}\,\pi_{1,r}`$, whose first term cancels $P\xi_r^\top E_1^-$. On $`K'_{l,h}`$ the terms $P\xi_r$ and $-P\xi_r$ cancel, and leave $`[c^*=2]\,P(\mathrm{enc}\,\pi_{2,r}-\mathrm{enc}\,\pi_{1,r})`$ in the sum. For $l=1$ only slot $`\mathrm{co}_1`$ has a message. So $`Y=\xi_r^\top E-\mathrm{enc}\,\pi_{c^*,r}`$ has $`PY=Z_0+e_\kappa\bmod Q`$ and $`|Y|_\infty\le q|\xi_r|_1+qp/2`$, which gives the bound $`n_\infty(\xi_r)/P`$.

(i) The dual mp has a header coefficient, and 1 on its lane. That lane of $E_1^-$ is 0, and the message on the header column of $K_l$ cancels the header term. The only other message term is $`P\,\mathrm{enc}\,M`$, with $M\in R'$. Taking Tr and arguing as in (iii) gives $`|\varphi_{\mathrm{mp}}(E)-\mathrm{enc}\,M|_\infty\le B_x`$. An1 and An2 give $`|\mathrm{Ph}_{\mathrm{mp}}F-\varphi_{\mathrm{mp}}(E)|\le B_J`$. Dec multiplies by $2^{o+1}$, which turns $`\mathrm{enc}\,M`$ into $M(q-1)/p$. The $p$ codewords are at least $(q-1)/p$ apart modulo $q$, and the error $2^{o+1}(B_x+B_J)$ is less than $q/4p\le(q-1)/2p$. ∎

**Lemma (step H with coins).** The named scheme's lemmas on two small phases, on freeing the duals and on the tail clause hold for the worlds of Section 2, with $m$ the number of key columns here. Their tests read all coins, mp and $v^{\mathrm{mp}}$ in place of the target name and the selector's secret.

*Proof.* Draw the coins first, and work with $`U_{l,h}=K'_{l,h}-[\mathrm{co}_l=h]\,P(I,0,\mathrm{Un})`$. Given the coins this is a fixed shift, so an entry of $U$ is uniform, given the earlier rows, exactly when that of $K'$ is. A message on $U$ is the message on $K'$ less $`[\mathrm{co}_l=h]\,P\psi^\top(I,0,\mathrm{Un})`$. A dual with 0 or LOAD on $K_l$ thus has $`[\mathrm{co}_l=h]`$ times that message on $`U_{l,h}`$, and 0 on the column of packed lanes. An independent uniform message on $K'$ is one on $U$ too, independent of secrets and coins, and no test reads it.

So the columns of $`U_{l,h}`$ join those of $K_l$ in every list of columns in those proofs, the $`K_{1,s}`$ stand for $K_1$, and $`K_{\mathrm{mp}}`$ stands for $A_s$. The coins are side data. Corollary H4 needs $\lambda_k$, the multiple of a dual's secret in its message on column $k$, to be independent of the header. For $\xi_r$ it is $`[\mathrm{co}_j=h]\,P`$ on the header column of $`U_{j,h}`$, a function of the coins and so independent of the header of $U$. At $j=1$ all $\lambda_k$ are 0. The row of mp and the rows of $v^{\mathrm{mp}}$ are computed from their own secrets and noises and the headers of the keys, that of $K'$ being the header of $U$ shifted by the coins. No other dual uses lane mp. ∎

*Use.* The weighted tests of Theorem A take values in $[0,1]$ once divided by their caps, which are $`\mathrm{cp}_{j,i+1}`$ in Stay and, with Gu0 set aside, $`\mathrm{cp}_{ji}`$ in Exit. For the $T$ of the tail clause, take such a test without its factor $`g_{i+1}`$. It reads only the reader of the upper world, $v^{\mathrm{mp}}$ and $`\mathrm{co}_j`$. Freeing the duals of one step then costs $\varepsilon$ times the weighted mean in the upper world, plus the cap times $e_h$. At our parameters, Lemma (norm tail) of the named scheme bounds the tail by $2^{-47}$ for $u=4$ and $2^{-62}$ for $u=5$, so the tail clause's condition on $\varepsilon$ holds.
