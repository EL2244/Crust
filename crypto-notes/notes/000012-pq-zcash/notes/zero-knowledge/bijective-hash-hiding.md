# Hiding commitments from a bijection and a random string

A salted hash is the usual way to hide a value, and the usual proof that it hides treats the hash as a random oracle. A recursive proof evaluates its hash inside a circuit, and then that argument no longer applies, whichever hash is chosen. So we ask here, as we do for [unlinkable re-proofs](unlinkable-reproofs.md), how much hiding can be proved with no oracle to program. We build a commitment from a permutation, and prove that it hides using only that the permutation is a bijection and that everyone shares one public random string.

Write the last call of the hash as $\varphi(u,c)$, where $u$ is the salt and $c$ stands for the message. Let $c$ and the output take $M$ values each, and the salt $M^2$. Picture $\varphi$ as a table with a row for each salt and a column for each $c$. If $\varphi$ is a bijection cut down to part of its output, every possible output fills exactly $M^2$ cells. But an ordinary salted commitment draws from just one column, and nothing makes a column balanced. The bijection might simply copy $c$ to the output, and then the salt hides nothing.

So we let the random string name a function $h$, drawn after the table is fixed, and commit with $\varphi(u,c+h(u))$. Now each row is read at its own random offset. That gives a random sample of the table, one cell from each row. Each output appears in it $M$ times on average, with a standard deviation of at most $\sqrt M$. The commitment is nearly uniform, even to someone who knows $h$.

With 248-bit outputs and a 14-wise independent $h$, its expected statistical distance from uniform is below $2^{-105}$, even for a message chosen after $h$ (Lemma 1). Used for the leaves of Merkle trees, it makes suitably masked proofs statistically witness indistinguishable (Lemma 3), and zero knowledge once the statement gains a second branch (Lemma 5). We then sketch a shielded ledger whose privacy asks nothing more of the permutation (Theorem 6). Binding still comes from an ideal model, and the results say nothing about the soundness of recursion. [A script](../../code/zero-knowledge/bijective-hash-hiding/) computes the figures.

Section 4 can be read alone. It proves a one-way-to-hiding lemma for quantum random oracles, in which the attacker must hit $k$ hidden points together (Lemma 7).

## 1. The commitment

Let $K$ be a field of order $p$, with $\log_2 p=30.99$, and put $M=p^8$. Let $P$ be a bijection of $K^{24}$. These sizes are an example, on the prime $p=2^{31}-2^{24}+1$, as in our [Poseidon2 prototype](circuit-masks-hiding.md#the-prototype). The commitment has three parts.

- For $u\in K^{16}$ and $c\in K^8$, let $\varphi(u,c)$ be the first 8 coordinates of $P(u\Vert c)$.
- The function $g$ compresses the message $m$. Encode a domain tag and $m$ injectively, as one or more blocks of 16 elements. Each call of $P$ takes a block and the last 8 coordinates of the previous output, starting from a fixed IV. Then $g(m)$ is the last 8 coordinates of the final output.
- The key $h:K^{16}\to K^8$ is a $t$-wise independent function. It is drawn after $P$, as part of the common random string, which we call *the string*. A uniform polynomial of degree below $t$ over the field of $p^{16}$ elements, cut to its first 8 coordinates, is such a function. It takes $16t$ elements of $K$.

The commitment to $m$ under a uniform salt $u$ is the *digest*

```math
\mathrm{Com}(m;u)=\varphi\big(u,\ g(m)+h(u)\big).
```

Let $Z(c,y)$ count the salts $u$ with $\varphi(u,c+h(u))=y$. When $g(m)=c$, the digest is $y$ with probability $Z(c,y)/M^2$. Its chi-square divergence from uniform is therefore $\chi(c)^2=\mathbb E_y(Z(c,y)/M-1)^2$, for uniform $y$.

Pairwise independence controls the variance of $Z$, which is enough for a message fixed in advance. But $h$ is public, so a message may be chosen to suit it. We then need all $M$ values of $c$ to behave at once, and higher moments pay for that union bound.

**Lemma 1 (hiding).**

(a) For $t=2$ and each $c$ fixed before $h$, we have $`\mathbb E_h\,\chi(c)^2\le 1/M`$.

(b) Let $t$ be even, and put $C_t=(t-1)!!+\mathrm{Bell}(t)/M$, where $\mathrm{Bell}(t)$ counts the partitions of $t$ points. Then

```math
\mathbb E_h\max_c\chi(c)\le\varepsilon=\big(C_tM^{1-t/2}\big)^{1/t}.
```

At $t=14$ this is $2^{-105.0}$.

(c) Make $n$ commitments on fresh salts that are never opened, to messages chosen adaptively after $h$. On average over $h$, the digests are within statistical distance $`\sqrt{n/2}\,\varepsilon`$ of uniform.

(d) Replace $\varphi$ by any function with the same domain and range, and let $\mu$ be its output distribution on uniform inputs. Then (a) holds for the divergence from $\mu$. The statistical distance of the digest from $\mu$, maximized over $c$, has mean at most $\varepsilon$, and $n$ commitments as in (c) are within $n\varepsilon$ of independent samples of $\mu$.

*Proof.* $Z$ is a sum of $t$-wise independent indicators, one for each salt. As $P$ is a bijection, its mean is $M$.

(a) The variance of such a sum is at most its mean.

(b) The $t$-th central moment of $Z$ is the same as for fully independent indicators. Replacing each indicator by a Poisson variable of the same mean does not lower it (convex order). For a Poisson variable of mean $M$, this moment is the sum of $M^{\text{number of blocks}}$ over the partitions of $t$ points without singletons. The $(t-1)!!$ pairings dominate, and the sum is at most $C_tM^{t/2}$. By Jensen's inequality, $\chi(c)^t\le\mathbb E_y(Z/M-1)^t$. Sum over $c$ and take $t$-th roots.

(c) Fix $h$. Each digest's relative entropy (KL) from uniform is at most $\chi^2$. Apply the chain rule and Pinsker's inequality.

(d) Now $\mathbb EZ=M^2\mu_y$, and the variance bound gives (a) again. Put $w_y=(\mu_y+1/M)/2$, which sum to 1, and $L_y=2M^2w_y\ge\max(M,\mathbb EZ)$. The statistical distance is $\sum_yw_y|Z-\mathbb EZ|/L_y$. Continue as in (b), with Jensen's inequality for the weights $w_y$ and the moment bound $C_tL_y^{t/2}$. ∎

What the bijection adds is that the digests are nearly uniform, which Lemma 5 and Theorem 6 need. Part (d) gives hiding for any hash $H$, in the *hash form* $H(\mathrm{tag},u,g(m)\oplus h(u))$. With a 512-bit salt, $M=2^{256}$ and $t=14$, it has $\varepsilon=2^{-108.5}$. In the hash form a pairwise independent $h$ is enough, if a fresh uniform shift is added to $g(m)$ and published beside the digest (compare Lemma 2 of [unlinkable re-proofs](unlinkable-reproofs.md)).

For binding, the worry is that a permutation runs backward. From any digest, one inverse call gives a pair $(u,c)$ that produces it. But that pair opens to $m$ only if $c-h(u)=g(m)$, and making those two meet is a birthday problem.

**Lemma 2 (binding, for classical attackers in an ideal model).** Let $P$ be a random permutation. An attacker who makes $q$ calls to $P$ and $P^{-1}$, counting those that evaluate its openings, finds two openings of one digest with probability at most $2q^2/M$. This bound reaches 1 at $q=2^{123.4}$. In the hash form, two openings give a collision of $H$ or of $g$.

*Proof.* Write a call as $(u,c)\mapsto(y,\ldots,z)$, where $y$ and $z$ are the first and last 8 coordinates. These events are bad: two forward calls share $y$ or $z$; a forward call's $z$ equals an inverse call's $c$ or $c-h(u)$; a forward call's $z$ or an inverse call's $c$ is the IV. There are at most $q^2$ of them, each of probability at most $p^{16}/(p^{24}-q)$. Without them, the first call of an opening was made forward, and hence so was each next one. Equal digests then mean the same last call, so the same $u$ and $g(m)$, and one chain of calls back to the IV. ∎

## 2. Proofs

In a public-coin interactive oracle proof (IOP), the prover sends some messages in the clear and commits to others as the leaves of Merkle trees, of which a few are opened. Our commitment hides the unopened leaves. Masks in the IOP hide what is sent in the clear, provided that the challenges are fixed in advance. Under Fiat–Shamir, though, the challenges come from a hash about which we assume nothing.

A short argument, *freezing*, bridges that gap. A *view* lists the challenges and the clear messages, opened leaves included. The prover is *fed* a list of challenges if it receives them whatever it sends. Now let any function $f$ of the view so far pick the challenges. By induction on rounds, a run shows a given view exactly when its challenges are those that $f$ picks, and the prover fed those challenges sends its messages. The first condition does not involve the witness. So two provers that behave alike when fed also behave alike against $f$. A Fiat–Shamir hash also reads the digests, so we will first use the commitment to replace them by samples independent of the leaves.

Some provers, however, fail on a small set of challenges that depends on the witness, and an arbitrary $f$ could land in that set. We *toss* such a challenge, by replacing $f$ with $f+s$. Here $s$ is a uniform leaf that the prover committed to earlier, uses nowhere else, and now opens.

### Witness indistinguishability

Let the IOP have trees $j=1,2,\ldots$ of $N_j$ leaves, over alphabets fixed before $h$. Write $\Pr_w(\mathrm{view})$ for the probability that the prover with witness $w$, fed the view's challenges, sends its messages. We ask two things of the IOP.

- **(W)** There is a public predicate Good on views, and for each witness a set $B_w$ that holds at most a fraction $\beta$ of the values of the tossed challenges. For any witnesses $w,w'$ of one statement, $`\Pr_w=\Pr_{w'}`$ on the good views that avoid $B_w$ and $`B_{w'}`$.
- **(U)** Whatever challenges are fed, each leaf is uniform given the view so far.

A uniform leaf cannot have been chosen to suit $h$, so under (U) a pairwise independent $h$ suffices, and $\varphi$ may be any function. The prover commits to the leaf $l$ as $\mathrm{Com}((\mathrm{tree},\mathrm{position},l);u)$. The challenges and the final output are arbitrary functions $f$ of the statement $x$, the string, and the digests, clear messages and opened salts so far. Merkle nodes and transcript hashes are part of $f$.

The prover makes at most $T$ attempts, each with fresh uniform randomness, and does not show those that fail. An attempt fails if its view is not good. Otherwise it may fail only on $B_w$, or because $f$ says so.

**Lemma 3 (witness indistinguishability).** Assume (W) and (U). Let an attacker with unlimited computation see the string, adaptively pick $n$ statements, each with two valid witnesses, and receive proofs made with all the first witnesses or with all the second. For all $\varphi$, $g$ and $f$ fixed before $h$, it tells which with advantage at most

```math
\varepsilon_3=2\sqrt{nT}\sum_j\sqrt{N_j/M}+2nT\beta.
```

For four trees of $2^{23}$ leaves and $\beta=2^{23}/p^5$, this is $\sqrt{nT}\cdot2^{-109.4}+nT\cdot2^{-130.9}$.

*Proof.* Hybrid $j$ draws the digests of the trees up to $j$ from $\mu$, and draws each opened salt uniformly among those that fit its leaf and digest (among all salts, if none fits). Hybrid 0 is a real attempt, and we call the last hybrid ideal.

Fix $h$. Once the earlier digests are ideal, freezing and (U) make each leaf of tree $j$ uniform. So hybrids $j-1$ and $j$ are at relative entropy at most $D_j(h)$, the sum over the tree's positions of $`\mathbb E_l\,\chi^2`$ for a uniform leaf $l$. This does not depend on $x$, $w$ or earlier attempts, and by Lemma 1(d) its mean over $h$ is at most $N_j/M$.

To combine the hybrids we use the Hellinger distance $\mathrm{He}$, which is a metric with $\mathrm{He}^2\le\mathrm{KL}/2$. Lower bounds on $1-\mathrm{He}^2$ multiply over adaptive attempts, and statistical distance is at most $`\sqrt2\,\mathrm{He}`$. So for either choice of witnesses, the real and ideal games are within $\sqrt{nT}\sum_j\sqrt{D_j}$.

In an ideal attempt $f$ has seen nothing of $s$, so the tossed challenges are uniform. They fall in $`B_w\cup B_{w'}`$ with probability at most $2\beta$. Off that event, freezing and (W) give the attempt's outcome the same distribution under both witnesses. Add over attempts and average over $h$. ∎

### IOPs that meet the conditions

Condition (U) is cheap to arrange when the leaf alphabets are finite abelian groups. To *shift* a tree, draw a fresh uniform $k$ for each alphabet in it and commit to $l+k$ in place of each leaf $l$. Send the $k$ in the clear after the tree and before the next challenge, as in Section 2 of [unlinkable re-proofs](unlinkable-reproofs.md). A prover that would stop goes on with leaves $l=0$.

Our example for (W) is Protocol U, from Sections 3 and 4 of [hiding by masks in the circuit](circuit-masks-hiding.md). It is DEEP-FRI with masked logarithmic-derivative lookups, and we borrow its mask rules (U1) to (U5), its challenge field $E$ and its predicate *Good for U*. A witness must give a valid trace for all choices of the masks.

A lookup in Protocol U adds up fractions. Each numerator is a count, and each denominator depends on a bus (the lookup's label), a tuple of trace values and two challenges. A zero denominator under a nonzero count is a *pole*, and stops the prover. That page makes poles unlikely with a random tag $\tau$ in the tuples. Here we set $\tau=0$ and toss the two challenges instead.

**Lemma 4 (instances).**

(a) Let an IOP have $`\Pr_w=\Pr_{w'}`$ on all good views, for a public predicate Good, and fail only on views that are not good. With every tree shifted it meets (W) and (U), with no toss and $\beta=0$.

(b) Take Protocol U with $\tau=0$, on tables whose heights and widths are fixed before $h$, with the sizes of Theorem 5 of [hiding by masks](circuit-masks-hiding.md). Shift the trees of steps 1 to 3. Toss the pair of lookup challenges of step 1 by one leaf $s\in E^2$, in a tree of its own beside the first. Let $n_1$ bound, for all statements and witnesses, the number of pairs (bus, data tuple) with a nonzero count in some row. Then (W) and (U) hold with four trees and $\beta=n_1/|E|$, and an attempt fails only if its view is not good or falls in $B_w$.

(c) The shifts and the toss keep the IOP's round-by-round errors.

*Proof.* When a tree is committed, $k$ is independent of $l$ and of the view, so $l+k$ is uniform given that view, whatever challenges are fed. The leaf $s$ is uniform and is committed in the first round. This gives (U).

(a) A shifted view is an old view together with its shifts, whose probability does not depend on $w$. Take $B_w$ empty.

(b) Write $(c_1,c_2)=f+s$ for the tossed pair. By (U1), (U3) and (U4), a data term with a nonzero count reads no mask cell, so at $\tau=0$ the pairs (bus, tuple) are fixed by $(x,w)$. Let $B_w$ hold the $(c_1,c_2)$ at which the denominator of such a pair is 0. That denominator is $c_1$ plus a function of $c_2$, so each $c_2$ has at most $n_1$ bad values of $c_1$.

Call a view good if Good for U holds at $(c_1,c_2)$ and the later challenges. Then the denominators reserved for the masks are not 0, so off $B_w$ there is no pole and the prover does not stop. Both $s$ and the shifts are independent of the masks. So for a good view off $B_w$, $\Pr_w$ is $|E|^{-2}$, times the probability of the shifts, times the probability of the view of Protocol U fed these challenges. By the cited Theorem 5, the last factor does not depend on $w$. That view holds the batched polynomials whole, so FRI's folding trees are part of $f$.

(c) Subtract the shifts and read $f+s$ as the challenge. This maps each prefix of a transcript to a prefix of the old protocol, compatibly with extension, because $k$ and $s$ are fixed before the challenge that follows. Also $f+s$ is uniform if $f$ is. Pull the bad sets and the extractor back along this map. ∎

With base field $K$, an extension $E$ of degree 5, at most $2^{23}$ leaves per tree and $n_1\le2^{23}$, part (b) gives the figures after Lemma 3.

### Zero knowledge

Witness indistinguishability becomes zero knowledge when the simulator has a witness of its own, which is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Add a uniform $y_0\in K^8$ to the string, and prove the relation

```math
w\text{ is a witness for }x,\quad\text{or}\quad\mathrm{Com}(0;u)=y_0.
```

An opening $u$ of $y_0$ is the *simulation trapdoor*, and whoever found one could forge proofs. Nobody generates a secret, since $y_0$ is a public constant. But digests are nearly uniform, so a simulator can substitute one that it knows how to open.

**Lemma 5 (zero knowledge).** Take $\varphi$ from the bijection $P$, and let the IOP for this relation meet (W) and (U). The simulator draws a uniform $u_0$, sets $y_0=\mathrm{Com}(0;u_0)$ and proves every statement with $u_0$. It is efficient and needs no advice, and its string and proofs of $n$ adaptively chosen statements are within statistical distance $\varepsilon_3+2^{-124.9}$ of real ones. An algorithm that opens a uniform $y_0$ with probability $\delta$ yields two openings of one digest with probability at least $\delta-2^{-124.9}-1/M$.

*Proof.* Statistical distance is at most $\chi/2$, so by Lemma 1(a) the simulated string is within $1/(2\sqrt M)\le2^{-124.9}$ of the real one. Given $u_0$, Lemma 3 switches the witnesses. For the last claim, run the algorithm on the simulated string. Given that string, $u_0$ is uniform among $Z$ salts, so the algorithm returns $u_0$ itself with probability at most $\mathbb E[1/Z]\le1/M$. ∎

About $M$ openings of $y_0$ exist, so every statement has a witness, and soundness has to come from extraction. Whoever makes the string could set $y_0$ as the simulator does. It could also plant two openings of one digest, by inverting $P$ twice at a random digest and fitting $h$ to the two salts, and by Lemma 1(a) such an $h$ is within about $1/M$ of uniform. So soundness and Lemma 2 need a string that nobody steers. Deriving it from a hash is a heuristic step. That hash must be modeled as an oracle that $P$ cannot call, and the simulator, which can no longer choose $y_0$, needs $u_0$ as 62 bytes of advice.

Lemma 4(b) supplies (W) and (U) for Lemma 5, and for the ledger below, once the two-branch relation is written as a masked circuit. One table with a row for each gate is enough. Let $K$ be a prime field. A *circuit* here has input wires and gates $c=q_La+q_Rb+q_Mab+q_C$ on earlier wires $a$ and $b$. Its wiring is fixed before the string, and its coefficients in $K$ may depend on $x$ and the string.

**Lemma (circuit).** Let one circuit compute from $w$ some values $z_i$ that all vanish exactly when $w$ is a witness for $x$, and another compute $z'=\mathrm{Com}(0;u)-y_0$ from $u$. Let $s$ count their inputs, gates and outputs, plus 2, and let $`2s<p`$. Take $E$ of degree $D$ and $r$ queries. Let $N$ be an even divisor of $p-1$ with $N\ge s+4r+10D+1$ and $N/2\ge(3D+1)(r+3D)$. Then the two-branch relation has a masked circuit for Protocol U, with one table of $N$ rows and $5D+4$ main columns.

- (a) It meets (U1) to (U5), with four quotient chunks and the sizes of the cited Theorem 5, and $n_1\le s$.
- (b) Either kind of witness gives a trace that is valid for all choices of the masks.
- (c) Every valid trace holds a witness of one kind or the other.

*Proof.* Add an input $e$, and the *checks* $e^2-e=0$, $ez_i=0$ and $(1-e)z'_j=0$. Give each input, gate and check a row, numbered from 1 to $s$, with three cells $a$, $b$ and $c$. These are the real rows, and the gate column is 1 on them. The one real constraint is the gate column times $q_La+q_Rb+q_Mab+q_C-q_Oc$, with public columns $q$. They have $q_O=1$ for a gate and $q_O=0$ for a check, and they all vanish on an input's row.

One bus carries tuples (value, address, tag), in one group with three data terms, each with $D$ tag columns of its own. Row $i$ has the term $(c,i)$, whose count is the number of times that its wire is read. It has the terms $(a,i_a)$ and $(b,i_b)$ for the rows that it reads, each with count $-1$, or 0 if it reads none. Addresses and counts are public columns, and are 0 off the real rows. Among the other rows put disjoint sets $A$ and $B$, with $B$ an interval, of sizes $2r+5D$ and $2r+5D+1$. Add the columns of (U2) to (U4), with $H_0$ the subgroup of index 2 and $\ell=r+3D$, and open the main columns at both points.

(a) The gate column and the data counts vanish on $A\cup B$, and no constraint reads a next row, which gives (U1). The other rules hold by construction. With denominators cleared, the group's constraint has degree 5 in the columns, through a reserved count times three data denominators. The real constraint has degree 4. So $\deg q<4N$, and (U3) needs $3D$ values of $j$, which the bound on $N/2$ allows. On a valid trace a tuple with a nonzero count is a wire's value with its address, so there are at most $s$.

(b) Given $w$, take $e=1$ and $u=0$. Given $u$, take $e=0$ and $w=0$. Gates are defined on all inputs, so fill every row by evaluating them. The checks hold, each wire is read as often as its count says, and on the real rows the data columns hold no mask: their tag cells are 0, since $\tau=0$. So the witness fixes every data tuple with a nonzero count.

(c) Condition (C0) of the page on masks holds, since a data tuple with a nonzero count has a nonzero address and a reserved tuple has 0 there. By its Proposition 11 the real rows meet the constraint, and their counts balance in $K$ for each value and address. An address is read fewer than $p$ times and written once. So no read of address $i$ has a value other than row $i$'s cell $c$, and the rows evaluate both circuits. The first check makes $e$ a bit, and the others make all $z_i$ or all $z'_j$ vanish. ∎

Since the message is 0, $g(0)$ is a constant, and the second branch takes one call of $P$ and one evaluation of $h$. [A program](../../code/zero-knowledge/bijective-hash-hiding/circuit.py) builds the table for a permutation with the shape of Poseidon2, where the branch takes 8,539 rows at $t=14$, and tests it on both kinds of witness and on false ones. The call of $P$ takes 2,555 of those rows, and $h$ nearly all the rest.

Each of the first three trees has one leaf per point of the code domain. So the figures after Lemma 3 cover tables of up to $2^{22}$ rows at rate 1/2, or $2^{20}$ at rate 1/8. At $2^{23}$ leaves a tree, the 62-byte salts of these three trees take 1.6 GB of true randomness per attempt. A prover that expands a seed instead, as the wallet of Section 3 does, hides only computationally.

## 3. A sketch of a private ledger

A shielded ledger publishes commitments, nullifiers, ciphertexts and proofs. We arrange that every shown output of $P$ on private data is one of our commitments. Privacy then rests on a PRF $F$ with unbiased outputs and on the encryption, and $P$ need only be a bijection.

**Keys and notes.** From its seed, a wallet derives by $F$ a randomness key, a nullifier key $\mathsf{nk}$, an authority key $\mathsf{ak}$, salts for its addresses, and delivery keys for receiving notes. An address holds $\mathsf{pk}=\mathrm{Com}(\mathsf{ak},\mathsf{nk})$, with the salt left implicit. A note $(\mathsf{pk},v,\psi)$ of value $v$ has a commitment $\mathsf{cm}$. Its salt and its nonce $\psi\in K^8$ come from $F$ under a note seed $\mathsf{rseed}$. A ciphertext labeled with $\mathsf{cm}$ carries $(\mathsf{rseed},v)$ to the payee, who recomputes $\mathsf{cm}$ and keeps one note per $(\mathsf{pk},\psi)$.

**Nullifiers.** As in [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, the nullifier that marks a note as spent changes with each epoch, or period of the chain. Put $`\mathsf{mk}=F_{\mathsf{nk}}(\mathsf{pk},\psi)`$. For each block of three epochs, $`F_{\mathsf{mk}}`$ gives 1024 bits, and a universal hash $L$ turns them into three nullifiers in $K^8$, one per epoch. Sync services, which watch the chain for a wallet, see the nullifiers for ranges of epochs.

**Transactions.** One wallet makes the whole transaction. It shows nullifiers, commitments and ciphertexts, and it balances by [masked sums](../commitments/masked-sum-balance.md) in a field. Each value $v_i$, negated for an output, gets a mask $r_i$, and the wallet shows $\sum r_i$, $\sum v_i$ and each $`\mathrm{Com}(\mathsf{cm}_i,v_i,r_i)`$. It then shows each $av_i+r_i$, where $a$ is any function of what came before. One proof by Lemma 5, whose statement is the shown data, covers the transaction and its spend authority. It may be recursive, with a witness that holds *inner proofs* that the wallet made earlier and perhaps cached.

The ledger follows four rules.

1. Apart from proof leaves, every shown output of $P$ on private data is a $\mathrm{Com}$ under one 14-wise independent $h$. Its domain tag is inside $m$, and no salt enters $m$.
2. **(S)** Whether a wallet's step succeeds depends only on public data and checks, and on which of its own notes and nullifiers have reached the chain. When it succeeds, the witness is valid. So inner proofs must be complete for all challenges and randomness, and the wallet's check must be the circuit's.
3. The randomness of the prover and of the encryption, the remaining salts, $\mathsf{rseed}$ and the $r_i$ are outputs of $F$ under the randomness key, on the parameters, a label and the *plan*. The plan is the payment and everything else that the wallet reads, with a cached proof represented by its own plan. Distinct plans must give distinct inputs to $F$, so they are not first compressed with $P$. Neither the seed nor the randomness key is in any witness.
4. The string is uniform and holds $L$.

Without rule 1, a shown bare value $\varphi(u,c)$ with a freely chosen $u$ could also open as $\mathrm{Com}(m;u)$: choose $m$ first, and solve $h(u)=c-g(m)$. Without (S), $f$ could block an inner proof for one witness, while it never blocks the simulator.

We also assume that the encryption hides both contents and recipients.

**(D)** At a cost of $\varepsilon_D$ in advantage, the ciphertexts between honest parties can be replaced by samples independent of payee and content. Those are then opened by looking them up in a table, and every other pair of a ciphertext and a label by real decryption.

In the privacy game, the attacker corrupts parties at the start, and then names payments, builds chains, runs sync services and forges proofs. On the ideal side, a table keeps the honest notes. The simulator holds the delivery keys and tells the table what has reached the chain. It learns only:

- the shapes, times, anchors (the chain states referred to) and public values of transactions;
- the payments that involve corrupt parties;
- which plans are equal, and which triples $(\mathsf{pk},\psi,\text{epoch})$ repeat;
- the ranges given to sync services, and whether each step succeeded.

**Theorem 6 (ledger privacy; sketch).** Assume rules 1 to 4, (D), (W) and (U), and let $P$ be any bijection fixed before the string. Let the game use $k_F$ keys of $F$ and at most $n$ each of proofs, commitments and computed nullifiers, and let the attacker post $q$ values. With $`\mathrm{Adv}_F`$ the advantage against $F$, the attacker tells its real view from the simulated one with advantage at most

```math
k_F\,\mathrm{Adv}_F+\varepsilon_D+\varepsilon_3+2^{-124.9}+\sqrt{n/2}\,(\varepsilon+2^{-140})+2(q+n)n/M.
```

The last four terms are statistical. With the figures after Lemma 3, they sum to $2^{-85}$ at $n=2^{40}$, $T=4$ and $q=2^{100}$. The first two terms are taken against attackers that run the whole game, honest provers included. Each note brings two keys, $\mathsf{rseed}$ and $\mathsf{mk}$, so $k_F$ grows with $n$. At $k_F=2^{40}$ and the budgets of [profile P1](../../conventions.md#profiles-p1-and-p2), key search alone makes the first term about $2^{-88}$ for keys of 256 bits, and $2^{-80}$ for keys of 8 elements.

*Proof sketch.* Stop every game if two honest $\mathsf{pk}$ coincide, if a $\psi$ sent between honest parties equals another under its $\mathsf{pk}$, or if another value hits a nullifier that has been shown to no one. Each reduction below can test for these events, so each step also bounds the change in the probability of "the attacker outputs $b$, or the game stops". The stops therefore cost only their probability in the last game, which is the last term.

Replace $F$ by a random function under each seed, and then under each randomness key. A new plan now gets true randomness, and a repeated plan repeats its bytes. Apply Lemma 5. By (S) the witnesses are now unused, and the game stays efficient. Apply (D), and replace $F$ under each $\mathsf{rseed}$ that it has hidden. Then Lemma 1(c) makes the unopened commitments uniform, in the order of their creation.

Now $\mathsf{nk}$ serves only as a key, so replace $F$ under it and then under each $\mathsf{mk}$. The output of $L$ has mean $\chi^2\le p^{24}/2^{1024}$, which chains as in Lemma 1(c) and gives the $2^{-140}$. Finally, the masked values are uniform given their sum. ∎

The sketch never uses soundness. It never rewinds either, so it applies to quantum attackers if $F$ and (D) withstand them. If the string comes from a hash, the steps after Lemma 5 hold $u_0$ as advice, so $F$ and (D) must withstand attackers who are given it (compare Appendix E of [unlinkable re-proofs](unlinkable-reproofs.md#using-the-theorem)).

The success bits are real leakage: an attacker who gets part of a pending transaction onto the chain learns from them whether the published items in that part were nullifiers or note commitments.

Rule (S) and assumption (D) are hypotheses on the wallet and the encryption. Protocol U does not meet (S) as an inner proof: it stops at a pole, and fails on a view that is not good. The toss makes the first rare, but the second has no bound that holds for every hash (compare Section 8 of [hiding by masks](circuit-masks-hiding.md#8-rerandomizing-by-a-recursive-step)). The [Ligero variant](unlinkable-reproofs.md#6-a-small-instance) of unlinkable re-proofs never stops, but by the estimate there a circuit that holds two of its own verifiers has billions of gates.

The ledger's circuit also evaluates $F$ to derive nullifiers, and an $F$ built from $P$ would ask more of $P$ than bijectivity. Supply integrity, that no value is created, is open for this ledger, and would also need $F$ to be ideal under keys that the attacker chooses.

## 4. One-way to hiding for several planted points

Suppose that we hide data by adding to its $j$-th symbol a pad $G(j,s_j)$, where $G$ is a quantum random oracle and $s_j$ is a secret seed. One-way to hiding (K1 of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md)) bounds an attacker's advantage in terms of its probability of querying any one padding point. But if the data are symbols of a masked codeword, any few of them are uniform, and learning one pad reveals nothing. The bound ought to depend on the probability of hitting several points together.

Letters in this section are local. We model the padded data as a uniform string $z$, with values planted in the oracle to make the pads fit. In general, let $S=(x_j)$ be distinct points, $c=(c_j)$ values in a finite abelian group, and $z$ the attacker's input. Let $G$ be a uniform function from points to that group, independent of $(z,S,c)$. Let $G'$ equal $G$, except that $G'(x_j)=c_j$.

The attacker $A(z)$ makes $q$ queries in $d$ parallel layers. In $R$ classical rounds it also *opens* a set $I$ of at most $o$ indices, and learns those points $x_I$. Reading the oracle there counts in $q$. For some $k\ge1$ we assume two things.

- Given $(z,S)$, any $o+2k-2$ or fewer of the $c_j$ are independent and uniform.
- For $|I|\le o$, any $k$ distinct points are all unopened points of $S$ with probability at most $e$, given $z$ and $x_I$.

The conditioning matters. If all the seeds were equal, each would be hard to guess, but one opening would show them all.

**Lemma 7 (one-way to hiding for $k$ points).**

```math
\Big|\sqrt{\Pr[A^{G'}=1]}-\sqrt{\Pr[A^{G}=1]}\Big|\le\big(2\sqrt d+\sqrt{R+1}\big)\sqrt{\binom qk\,e}.
```

*Proof.* Expand the attacker's state, as a function of the oracle, in characters. After $t$ queries it is $`\sum_D\chi_D(\text{oracle})\,f_D`$, where each $D$ is supported on at most $t$ points and the *weights* $\Vert f_D\Vert^2$ sum to 1. The part of the state with opened set $I$ depends on $S$ only through $x_I$. Call a term *low* if the support of $D$ holds fewer than $k$ unopened points of $S$, and *high* otherwise. Let $L$ be the low part of the state.

Low terms cannot tell the oracles apart. In the squared norm of a sum of them, each cross term reads at most $o+2(k-1)$ planted values, and these are uniform. So the squared norm has the same mean under $G'$ as under $G$, namely the mean total weight of those terms.

We now bound the root mean square of the state minus $L$, under $G'$. Steps are isometries, so each step adds at most the norms of the terms that change side. A rising term is low before the step and a falling term is low after it, so each of the two kinds costs the square root of its weight.

With the answer registers in the Fourier basis, a layer of queries on a set $T$ of $w$ points shifts $D$ on $T$. A term can rise or fall only if $`\mathrm{supp}\,D\cup T`$ holds $k$ unopened points of $S$, at least one of them in $T$. So each kind has mean weight at most $\big(\binom{t+w}k-\binom tk\big)e$. Over the layers this telescopes to $\binom qke$, with a counter for $t$ if the widths are adaptive. By Cauchy–Schwarz, the $d$ layers cost at most $2\sqrt d\sqrt{\binom qke}$.

Openings only make terms fall. Under $G$, the mean square of the final state minus $L$ is just the final high weight. That weight and the $R$ weights that fall at openings sum to at most the weight that rose, which is at most $\binom qke$. By Cauchy–Schwarz again, they cost at most $\sqrt{R+1}\sqrt{\binom qke}$. Finally, the accepting part of $L$ has the same mean squared norm under both oracles. ∎

Pads with independent 128-bit seeds have $e=2^{-128k}$, and the advantage is at most twice the left side of the lemma. With few rounds of opening, advantage $1/2$ then needs $2^{83.6}$ queries at $k=2$, against $2^{61}$ at $k=1$. The price is two more degrees of independence in the data.

The lemma needs the points to be hidden statistically. Unlike ordinary one-way to hiding, it does not turn a distinguisher into an algorithm that finds them, and it gives nothing if the attacker can test a guess at a single seed. We do not know whether it is tight.

## 5. Lean and related work

[The Lean](../../lean/zero-knowledge/bijective-hash-hiding/) proves freezing, and Lemma 1(a) for the polynomial key. It is one file, `FixedCoinRuns.lean`, with the namespaces `AdaptiveViews` and `CommitCollisions`. `AdaptiveViews.run_iff` is freezing, for a deterministic $f$. `AdaptiveViews.wi` deduces that two provers who give a view the same probability when fed its challenges also do so against $f$. `CommitCollisions.coll` is the collision count behind Lemma 1(a), for any pairwise independent $h$ and any $\varphi$ whose outputs have equally many preimages. `CommitCollisions.mean_chiSq_le` is Lemma 1(a) itself, for every bijection $P$ and the polynomial key of Section 1 at $t=2$, and `CommitCollisions.page_chiSq_le` states it on $K^{24}$.

The idea behind Lemma 1(b) and (d) comes from [Kiltz, O'Neill and Smith](https://eprint.iacr.org/2011/559), whose Theorem 4.2 uses a $t$-wise independent hash in OAEP padding to handle messages chosen after the key. They trace the technique to Trevisan and Vadhan (FOCS 2000) and to Dodis, Sahai and Smith (EUROCRYPT 2001). Lemma 4.5 of the same paper, which strengthens the crooked leftover hash lemma of [Dodis and Smith](https://doi.org/10.1145/1060590.1060688), has the shape of our commitment, and gives the first claim of Lemma 1(d) in statistical distance.

[Ciampi, Persiano, Siniscalchi and Visconti](https://eprint.iacr.org/2015/770) combine adaptive witness indistinguishability under Fiat–Shamir with an OR composition, for three-move protocols, and [Fouque et al.](https://eprint.iacr.org/2023/334) give a transform for many rounds. Our page on [unlinkable re-proofs](unlinkable-reproofs.md) has freezing, forms of Lemmas 1(a) and 3, and a simulator that takes advice (its Lemmas 1 and 2 and Theorems 3 and 12).

Lemma 7 runs between two known results. At $k=1$ it corresponds to Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), which allows any distribution of oracles. At $k>q$ its bound is 0, as in [Zhandry's](https://eprint.iacr.org/2012/076) Theorem 3.1, by which $q$ queries cannot tell a $2q$-wise independent function from a random one. [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracles give a search counterpart (Corollary 3), and [Czajkowski, Majenz, Schaffner and Zur](https://eprint.iacr.org/2019/428) develop one-way to hiding for those oracles.
