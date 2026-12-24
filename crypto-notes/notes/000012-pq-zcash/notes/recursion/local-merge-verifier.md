# A local verifier and an oracle proof for fixed-size merging

This page continues [fixed-size merging to a capped depth](capped-fixed-size-merging.md), and lays out the proof system that its prices assume. In that scheme each merged proof travels with a lattice digest of the proofs below it. To blame a bad child on its parent's proof, the security reduction must see the fault through a short *fingerprint* of that digest, which shows only a few kilobytes of the child. So the verifier needs a *local form*: a bad proof must be bad in some small piece. The proof must also cover the digest's equations, over a ring modulo a prime $Q$ of about 250 bits.

Can [our hash-based proof](self-verifying-proof-format.md), the *base proof*, do both? We start from [protocol X](lattice-digest-link.md), its extension to lattice equations. With about 16% of extra data, the verifier splits into checks that each read at most three pieces of about 2 kB, and some choice of that data passes them all exactly when the verifier accepts, the sums that it takes on trust (its hints) are true, and the scheme's tests on the child pass (Lemma Loc). A few changes to the rounds cover the new equations, with an error of at most $2^{-147}$ in every round at the shapes of Section 4, for true hints and with grinding counted (Theorem $`\mathrm{X}_Q`$). The schemes' reductions lose 32 to 45 bits, so 102 to 111 remain against classical attackers, under the random-oracle heuristic at each level, short of 128. Recursion assumes correct circuits of the sizes that we allow. This is a design on paper, and we estimate 169 kB for a proof and 5 to 7 s for a merge.

The idea is to write down what the verifier remembers. Suppose that it hashes three messages in turn and compares the result with a root. If the comparison fails, no one message is to blame. But write beside each message the hash state before it, and check separately that the first state is the initial one and that each message takes its state to the next, or to the root. Now a wrong hash makes one of these small checks fail, whatever states were written. Our verifier suits this well, because it streams through the proof and, apart from its challenges and some partial results, remembers only a few hundred bytes.

## 1. The payload

The circuit $C_l$ for a merge at level $l$ feeds each child's *payload* to the digest. The payload holds the child's statement, its proof and *advice*, the extra data that the parent writes down. It is a vector modulo a power of two $p$, cut into *units* of 256 coefficients.

We view a unit as $\log_2p$ bit planes and put four 64-bit words in each plane. Words then pack without waste at any $p$, and a unit of 66 planes holds 2,112 bytes. The scheme's condition (Lay) puts the child's own fingerprint in the top bits of coefficients, and is used only for its header and lanes. These take the top planes of 31 units, with other data below, in pieces of about half a unit. The fingerprint is hashed in this sliced form.

Each query of the base proof opens a Merkle path in a subtree of its own. We compute the root as one chain of hash calls over the tops of these subtrees, a call for each. That lets the openings be checked one after another.

The scheme also needs circuits that do not grow from level to level (its condition CL). Ours hold no verification key. The circuit digest, a hash of all circuits and parameters, is a public input, and $l$ is a public tweak of the hash. So one circuit serves every level from 3 up. Level 1 takes in wallet proofs, which wallets make and release to be merged. Level 2, the *adapter*, verifies proofs of level 1 with a second circuit of the same dimensions. A wire tells the parent which of the two a child used, and is tied to the child's level: it names the adapter exactly when that level is 2. The digest's moduli and number of rows grow slowly with the maximum depth $D$. Once the lattice parameters are fixed, $D$ affects the circuits' size only through $\log_2D$ index bits of the public table $M_E$, which holds the lattice keys.

## 2. The checks

We lay the statement and the proof out in the order in which the transcript absorbs them, with the Merkle openings, which it does not absorb, at the end. The data are of six kinds, listed below, and a unit may hold the end of one kind and the start of the next. Each unit opens with the child's level and the verifier's state on entering that unit. Check $k$ runs the verifier across unit $k$, making any test that falls there, and compares the resulting state with that in unit $k+1$. Only the first check starts from the initial state. After that the state, with its hash of the transcript, runs on from unit to unit. Where a unit holds two pieces, each is numbered in this order and has a state of its own. For the openings, which are two fifths of the payload, the state is just the root's hash chain and one running sum.

Some values are needed far from where they arise: about 360 challenges in the binary field, 94 challenges modulo $Q$ and 60 partial results. We copy these into a few *reference units*, and let each check read one of them as its third piece. A unit that needs several gets a check for each, and each check compares the part of the state that it can compute. No part may need two reference units, so every binary-field round also carries a copy of the one earlier challenge that it uses. Further checks *tie* each copy to the units that produce it, and make the verifier's closing tests on the reference units. These units show the level too, and every check compares it across all the units that it reads, and with the level in the statement if it reads that field.

The checks on the statement also read the parent's statement, which the reduction has in the clear, and make the scheme's three tests. The child's statement must be well formed (Parse), its level must be lower (1 if the parent is at level 2, and at least 2 if the parent is higher), and its anchor, the ledger state that it refers to, must lead to the parent's (Edge).

Finally, the verifier takes a few long sums on trust, as *hints*. Most of them, such as evaluations of the large public tables, are fixed by a point of under 1.5 kB. A local check may take any polynomial time, so it simply computes such a sum, and three units serve these hints. The others, of the kinds that protocol X calls (X) and (Y), are sums over the proof's own transcript. One of them binds the fingerprint, which is a public input of the proof: in round X5 the verifier needs the multilinear extension of its words at challenges of the base proof's round N2, and we take this as one more hint of the kind (Y). The partial sums of these hints travel in the state, and so does a product over the later challenges, from which some of their terms are computed. Each sum must start at 0 and end at its hint, and the product must be 1 after its last challenge.

[The cost model](../../code/recursion/local-merge-verifier/cost.out) itemizes the payload of the scheme with names, taking $D=72$ and the proof of Section 4. Each state is provisioned for up to four elements of $\mathbb{F}_Q$ and eight of the binary field.

| Part | Size (kB) | Level and state (bytes per piece) | Pieces | Checks per piece | Advice (kB) |
|-|-|-|-|-|-|
| Statement | 40.9 | 34 | 31 | 1 | 1.1 |
| Rounds modulo $Q$ | 8.4 | 258 | 5 | 3 | 1.3 |
| Integer sums (Section 3) | 18.6 | 106 | 20 | 2 | 2.1 |
| Binary-field rounds | 26.9 | 130 | 17 | 3 | 8.9, with the copies |
| The base proof's long messages | 15.8 | 226 | 10 | 1 | 2.3 |
| Merkle openings | 99.0 | 58 | 49 | 1 | 2.8 |
| Reference units | | | 7 | 32 in all | 13.5 |
| Path between the anchors | | | 1 | 1 | 1.3 |
| Total | 209.6 | | | | 33.3 |

This layout occupies 118 of the 128 units in the payload, and a proof of level 1 occupies all 128. The table leaves out the partial sum over the fingerprint, which adds 24 bytes to the state of each piece of the statement, or 0.7 kB in all. The 118 units still suffice, and level 1 keeps to 128 when the last 42 bytes of its openings share a unit with the path between the anchors. The layout has $\nu_V\le233$ checks, within the 300 that the schemes' bounds permit.

**Lemma Loc (local form).** Let the advice hold elements of $`\mathbb{F}_Q`$ as integers below $Q$, which every check that reads one tests. All checks pass if and only if the verifier accepts with true hints, the scheme's three tests pass, Edge on the path in the advice, and the levels, states and copies in the advice are those of the verifier's run.

*Proof.* If these conditions hold, every check repeats a step that succeeds. Conversely, let all checks pass. Take the stored values in three passes: hash states, challenges and the results that the verifier computes from them, forward in the order of the units; then the products over later challenges, backward; then the partial sums of hints, forward. The transcript absorbs only words of the statement and proof, so each value depends only on these and on values earlier in this order. Each is compared, by a check or a tie, with the result of its step, as a string of words. By induction all of them are true, and an element of $`\mathbb{F}_Q`$ has the one form from which the verifier cuts its limbs. So the tests and the evaluations of hints are those of the real run. ∎

By the lemma, $C_l$ need not run the checks one by one. It runs the verifier once and proves the hints true, as in X. A copy is then a second reading of the same word, which costs no constraint, and most states are already wires. A wire that serves as advice is read on $k_Q$ bits, as the weights of X4 are, and the verifier refuses the rare challenges for which a stored value does not fit. The exceptions are partial sums of hints. These take further constraints of the kinds (X) and (Y), batched on five more index bits in rounds of degree 6, and no more hash calls.

Wallet proofs that use the base proof have the same local form, and the layout covers no other kind. If one is split into halves, as in the scheme's optimization Ad3, each half gets a copy of the reference units and the two share a hash of them. This adds a collision term to the bound.

## 3. The oracle proof modulo $Q$

Protocol X commits to a table $W$ of bits, and reads groups of them as a matrix of small integers, called *cells*. The commitment fixes only a short list of tables, so in round X0 an early answer, the *pin*, singles out one. Rounds X1 to X3 are sumchecks modulo a prime, which reduce all equations on the cells to one weighted sum of them. The prover sends each column's share of that sum as an integer, X4 checks these integers in the exponent of the binary field, and X5 hands the remaining claims to the base proof.

We give only what changes. Our prime is about four times as long, and a merge multiplies two secrets: an encrypted bit that selects a child, and the difference between the children's digests.

### Constraints

Let $Q$ be a prime with $`0<Q-2^{k_Q}<2^{k_Q-90}`$, so that nearly every residue fits in $k_Q$ bits. Challenges in $`\mathbb{F}_Q`$ are uniform $k_Q$-bit integers. The ring is $`R_Q=\mathbb{F}_Q[X]/(X^N+1)`$ with $N=2^{14}$. Protocol X has quadratic constraints $`\mathsf{a}_i\mathsf{b}_i=\mathsf{c}_i`$ on field elements, called (Q), and we add two kinds.

**(L2) Ring equations with products.** Let $u_c$, $`a_{sd}`$ and $`\delta_{sj}`$ be elements of $R_Q$ whose coefficients are fixed linear forms in the cells, one of which is the constant 1. For public matrices $M$ and $M_2$ over $R_Q$, equation $\rho$ says that

```math
\sum_cM(\rho,c)\,u_c+\sum_{s,d,j}M_2(\rho,d,j)\,a_{sd}\,\delta_{sj}
```

has coefficient 0 at every exponent that is a multiple of its *stride* $2^{m(\rho)}$. A stride above 1 expresses an equation of which the scheme keeps only the component in a subring.

**(Pz) Products of polynomials.** These are equations $f_ig_i=h_i$ among polynomials of degree below $2^{12}$ over $`\mathbb{F}_Q`$. The scheme's optimization Ad1 uses them for its lists.

The merge's product, $`\mathrm{sb}\cdot\mathrm{Un}\,\mathrm{Df}`$ in the scheme, takes the form (L2) with no commitment to the encrypted bit $\mathrm{sb}$, since that is linear in the digits of the scheme's selector. Those digits, split by exponent into classes, are the $a$. The pieces of the difference Df are the $\delta$, and $M_2$ holds the selector's keys. Equations with another modulus, those of the fingerprint modulo $2^{75}$, become integer equations with a committed quotient. At under 130 bits they do not wrap modulo $Q$.

The selector finds the child by short names that the payments carry. [The scheme with no names](nameless-fixed-size-merging.md) picks it at random instead. Its *size rules*, whose odds follow the sizes of the children's lists, need only scalar $\delta$. Its *coin rule*, with equal odds, needs no products.

### Rounds

We allow $2^{18}$ equations (L2), $2^5$ elements $`\delta_{sj}`$ in all, and $2^{19}$ constraints (Q) and (Pz) together. Brackets give the degree of a round, and a tilde is a multilinear extension.

**X0** draws one more challenge $\theta$ after the pin [$`2^{32}`$]. Coefficient $k$ of equation $\rho$ gets the weight $\theta^{k+2^{14}\rho}$. Each equation (Pz) is evaluated at $\theta$, which makes it one more constraint (Q). These constraints are weighted by $`\mathrm{eq}(r_\theta,i)`$, the multilinear extension of equality at $`r_\theta=(\theta^{2^{13}},\theta^{2^{14}},\ldots)`$.

**X1** is X's sumcheck that folds the children's hints. With fresh challenges $\eta$ and $\eta_0$, its last 19 rounds [3] also carry the term $`\eta\,\mathrm{eq}(r_\theta,\cdot)(\mathsf{ab}-\mathsf{c})+\eta_0\,w_2\,\delta`$. Here $\delta(s,j,k')$ is coefficient $k'$ of $`\delta_{sj}`$, and $w_2$ collects everything that multiplies it:

```math
w_2(s,j,k')=\sum_{\rho,d,k,k''}\theta^{2^{14}\rho}\,M_2(\rho,d,j)_k\,(a_{sd})_{k''}\,S_\rho(k+k'+k'').
```

The factor $`S_\rho(e)`$ is $(-1)^{\lfloor e/N\rfloor}\theta^{e\bmod N}$ if the stride divides $e$, and 0 otherwise. The linear part of (L2), times $\eta_0$, goes into the running claim, which the verifier already keeps as an affine form in the cells.

**X2** also sends the value $\tilde\delta$ at the sumcheck's point. Now $\eta_0\tilde\delta\tilde w_2$ is linear in $a$, so it goes into the running claim too. The definition of $\tilde\delta$ is one more linear claim, merged with the others as in X [12].

**X3** ends, as in X, by sending the one value $\langle M_E,\Omega\rangle$ through which its weights depend on the keys. The verifier evaluates $\tilde\Omega$ itself, by carry automata of 2 to 4 states that follow the additions of exponents bit by bit. The proof leaves three hints on $M_E$: one on its own keys, after 28 rounds that share other rounds' messages, one on its constraint matrices, and the folded one from X1.

**X4** has weights that no longer fit in an exponent of the binary field $F$. So it follows Lemma RB of protocol X. Each weight is cut into $`n_w=\lfloor k_Q/32\rfloor+1`$ limbs of 32 bits, each column of $2^a$ cells sends $`n_w`$ sums, which the verifier reads on $48+a$ bits, and each limb gets a random base $`y_k`$. The bases come with $3+a$ bits of grinding. The verifier refuses a last challenge of X3 that puts a weight in $[2^{k_Q},Q)$, and the message before it has a nonce word, so that the prover can try again.

### Exponentials with committed bases

By the constraints (X), a parent proves its children's hints about exponentials. They write an exponential as a product over the bits of its exponent, and with a fixed base each factor is linear in $W$. But now a base is a child's challenge, and so part of the witness.

For child $c$, the parent commits to the table $`\mathsf{P}(c,k,\iota)=y_{c,k}^{2^\iota}`$ for $`\iota<64`$, and glue constraints check it by repeated squaring. An exponent has at most $`64n_w`$ bits, so a tree of (X) has 1,024 leaves, and these trees join the forest five layers above the leaves, where (X) may have at most $n-6$ variables for a matrix of $2^n$ cells. Leaf $\beta=(k,\iota)$ of term $\xi$ is $`1+\mathrm{bit}(c,\xi,\beta)\,(\mathsf{P}(c,\beta)+1)`$.

The last layer of X4 leaves four values of this forest. Merged by powers of $\alpha$, their definitions contain the term

```math
\sum_{c,\beta}\omega(c,\beta)\,\big(\mathsf{P}(c,\beta)+1\big)\,\widetilde{\mathrm{bit}}(c,x,\beta),
```

where the weights $\omega$ and the point $x$ are public. It has at most 12 variables, and shares the $a\ge14$ sum rounds of X5, which now have degree 3. They end at a point $r'$. The prover sends $`\pi=\tilde{\mathsf{P}}(r')`$, and the verifier draws $\alpha'$ and adds the definition of $\pi$ with that weight [1]. The term has become $`\tilde\omega(r')(\pi+1)`$ times an evaluation of the bits, which is linear in $W$, and L1 takes it with the other views.

**Lemma P (committed bases).** With these steps, Lemma F of protocol X holds, with degree 3 for the $a$ rounds and degree 1 for $\alpha'$.

*Proof.* The tables $\mathsf{P}$ and bit are fixed by $W$, and $\omega$ and $x$ by the transcript. So the $a$ rounds are ordinary sumcheck rounds on a product of three multilinear tables, beside the product of two for the forest of $U$. A term with fewer than $a$ variables has weight zero outside a subcube. After them the defect is $\Delta_0+\alpha'\Delta_1$, where $\Delta_1$ is the error in $\pi$, and $\Delta_0$ is the old defect if $\pi$ is true. From there on the weights on bits are fixed by the transcript, which is all that the proof for L1 uses. ∎

### The hiding form

Protocol X has a *hiding form*, which masks its messages. Two values need new dummies. One of the pieces $\delta$ is a dummy, with an index $j$ of its own, $M_2=0$ there and one uniform entry. The table $\mathsf{P}$ gets one more index $c$, with one uniform entry, on which all bits are zero and all leaves are 1. The stop T7 covers the $\mathrm{eq}$ factors of both entries. A hiding proof also has one constraint (X) on its own integer sums. There the bases are its own challenges, which are public, so the factors stay linear in $W$.

In the hiding form, the verifier's check in X3 becomes an equation $`\sum w_\nu m_\nu=0\bmod Q`$ on the cells $`m_\nu`$ of the hidden messages, the *late cells*. A hidden element has a cell at each place $2^{16i}$, and a column's sums have four cells for each limb, at the places $2^{32k+16i}$. So $`4n_w`$ late columns serve both, with one row for each element or column. Their sums $\mu'$ are sent XORed with masks and read on $48+a$ bits, like the $\mu$, and their $`16n_w^2`$ cells are late cells in turn. It remains to test that $`\sum\omega_\nu m'_\nu=0\bmod Q`$ for these cells $`m'_\nu`$ and public constants $`\omega_\nu\in[0,Q)`$.

Write $`\omega_{\nu k}`$ and $`Q_k`$ for the limbs of $`\omega_\nu`$ and of $Q$, and put $`S_k=\sum_\nu\omega_{\nu k}m'_\nu`$. With the $\mu'$, and before the bases are drawn, the prover sends a quotient $\kappa$ and carries $`c_0,\ldots,c_{n_w-2}`$, each as 28 bits XORed with a mask. The carries are shifted, and stand for $`c_k-2^{27}`$. Put $`c_{-1}=c_{n_w-1}=2^{27}`$. The claim is that for every $k$

```math
\Delta_k=S_k-Q_k\kappa+(c_{k-1}-2^{27})-2^{32}(c_k-2^{27})=0.
```

A view can complement bits, so $\bar\kappa=2^{28}-1-\kappa$ and $`\bar c_k`$ are late cells too, and $`\Delta_k`$ is $`S_k+Q_k\bar\kappa+c_{k-1}+2^{32}\bar c_k`$ less a public constant $`C_k`$. One last column of the forest holds all these cells, on rows whose entry of the table of exponentials is a product of nonnegative powers of the bases. The verifier takes its output to be $`\prod_ky_k^{C_k}`$.

**Lemma L (the late test).** Let $`n_w\le9`$. (a) If $`\sum\omega_\nu m'_\nu=0\bmod Q`$, there are $\kappa$ and $`c_k`$ in $[0,2^{28})$ with all $`\Delta_k=0`$. (b) If it is not, then for any values sent, the column's output is $`\prod_ky_k^{C_k}`$ with probability at most $2^{62}/(2^{192}-1)$ over the bases.

*Proof.* There are at most $1{,}296$ cells, so $`S_k<2^{58.4}`$. Also $`\sum_k2^{32k}\Delta_k=\sum\omega_\nu m'_\nu-Q\kappa`$, because the carries telescope.

(a) The sum is below $1{,}296\cdot2^{16}Q$, so $`\kappa<2^{26.4}`$ and $`Q_k\kappa<2^{58.4}`$. Define the carries from the bottom up. Each division by $2^{32}$ is exact, since the total vanishes, and the last carry is 0. By induction the carries are below $2^{26.5}$ in absolute value.

(b) If all $`\Delta_k`$ were zero, the sum would be $Q\kappa$. So some $`\Delta_k\ne0`$, and it is fixed before the bases. Its size is below $2^{58.4}+2^{60}+2^{27}+2^{59}$, and so below $2^{62}$. The output is right just when $`\prod y_k^{\Delta_k}=1`$, and the proof of Lemma RB applies. ∎

The other masks, the rules for abandoning an attempt and the derivation of seeded randomness are as in X, where hiding with seeded randomness (Theorem S) is a sketch.

### Soundness and hiding

Protocol X is analyzed at any shape of the base proof that is *admissible at $\lambda$*, a list of inequalities in Appendix B of its page. Theorem X there says that, with true hints, X is round-by-round knowledge sound: each round has a small set of bad challenges, and an accepted transcript that avoids them yields a valid table. Theorem $\mathrm{X}^z$ says the same of the hiding form. Theorem Z says that if the circuit ignores the masks, the verifier's view of that form has the same distribution for every witness. Theorem $\mathrm{X}^h$ passes to an ideal hash.

**Theorem $`\mathrm{X}_Q`$ (the proof modulo $Q$).** Take a shape that is admissible at $\lambda\le147$, let $`179\le k_Q\le287`$, and let the matrix of cells have $2^a$ rows, with $14\le a\le16$, and in the hiding form $`4n_w+4`$ columns and enough rows to spare for the late cells. Then Theorems X, $\mathrm{X}^z$ and Z hold for our constraints and rounds, each under its other hypotheses, with bad sets of density at most $2^{-\lambda}$. A round over $`\mathbb{F}_Q`$ has error at most $`2^{32-k_Q}`$, and the round of the bases at most $2^{(48+a)-(3+a)-192}=2^{-147}$. Theorem $\mathrm{X}^h$ holds with the chained roots and sliced hashing of Section 1, under its own hypotheses, which ask here for distinct hash keys at all levels. Here the instance is the statement, whose fingerprint is a public input in place of $h$, the language holds the statements that have a valid table off the trapdoor branch, and there is no case for SIS.

*Proof.* Fix the table $W$ that the pin singles out, before $\theta$ is drawn. The weighted sum of the equations (L2) is a polynomial in $\theta$ of degree below $2^{32}$, in which each constrained coefficient has a monomial of its own. The weighted sum of (Q) and (Pz) also has degree below $2^{32}$. Each $`f_ig_i-h_i`$ has degree below $2^{13}$, and the weights are linearly independent polynomials in $\theta^{2^{13}}$, so here too nothing cancels. Hence, if a constraint fails, one of the two sums is nonzero for all but $2^{32}$ of the $`2^{k_Q}`$ values of $\theta$.

The challenges $\eta$ and $\eta_0$ merge these sums into the running claim. The tables $`w_2`$ and $\delta$ are fixed by $W$ and $\theta$, and their inner product is the quadratic part of the first sum, because $`X^e=(-1)^{\lfloor e/N\rfloor}X^{e\bmod N}`$. So the 19 rounds are ordinary sumcheck rounds. A false $\tilde\delta$ makes its definition a false linear claim, which is merged with the others.

If X3's check passes with a defect and the hints are true, then $\langle M_E,\Omega\rangle$ is false, a defect that the rounds on $M_E$ (X3′) keep as in X, or some sum $\mu$ is false, or in the hiding form some $\mu'$ or the late test. In the latter cases, fix one such column. By Lemma RB or Lemma L(b), its claimed and true outputs agree for at most $2^{48+a}$ of the $2^{192}$ values of one base, since a zero base is refused. Grinding gains $3+a$ bits. This is an event about the pinned table alone, so it pays no factor for the list. The rest is the proof of Theorem X or $\mathrm{X}^z$, with Lemma P.

For Theorem Z, honest values pass by Lemma L(a). Its proof in Section 4 of protocol X's page orders the messages in ten groups, and we keep its names for them and for the rounds. The value $\tilde\delta$ joins group 2, the quotient and carries end group 3, and $\pi$ joins group 4. Each has a mask of its own. The true values of the degree-3 rounds read the dummy entry of $\mathsf{P}$, and belong to group 6. The weights of X3′ and L1 now read $\tilde\delta$ and $\pi$, which were sent.

For the hash, slicing is an injective encoding of the public input. A chained root is one chunk with $t$ message blocks in place of at most 16. Its calls all have counter 0, so they lie in the slice on which the ideal function answers. The proof of Theorem 3 of the base proof places a call after the inner entry whose digest is its chaining value, whatever the length of the chain, and each block has two windows as before. ∎

Corollary W of protocol X holds too, under its own hypotheses. With true randomness and any hash, proofs of one statement on two tables that are valid for all values of their masks can be told apart with advantage at most $\sqrt{2Tn_0}\,2^{-128}$ over $T$ attempts, where $n_0$ is the length of the first level's code. Its proof uses the groups above and the stop T7, and our new refusals depend only on the transcript so far. At [the shapes of Section 4](../../code/recursion/local-merge-verifier/cost.out), $n_0$ is $57\cdot2^{15}$ or $59\cdot2^{15}$ in a merge and $62\cdot2^{17}$ at level 1. So the advantage is below $2^{-117}\sqrt T$ in a merge, where an attempt draws 120 to 124 MB of salts, and below $2^{-116}\sqrt T$ at level 1, where it draws 520 MB.

To use this proof recursively, we also assume that $`C_l`$ has correct constraints within the sizes that we allow. That is Assumption (rows) of protocol X, read for $`C_l`$.

## 4. What it costs

A proof's size depends on its circuit, which in turn verifies proofs of that size. [The cost model](../../code/recursion/local-merge-verifier) solves for the fixed point, for the scheme with names and for the rules of [the scheme with no names](nameless-fixed-size-merging.md), with the lattice parameters of those pages. Its times are estimates for one core. They add the [measured time](../../code/recursion/local-merge-verifier/base/base_times.out) of the base proof at the same shape to operation counts at [measured rates](../../code/recursion/local-merge-verifier/kernels/kernels_times.out), and leave out the filling of the table. The prover keeps the keys that all levels share in transformed form, which takes about 3 GB more with names and 1 GB without.

An *object* is a statement, a proof and a digest modulo $q$, and Check is its full verifier. The fingerprint is not sent, since Check recomputes it. With names, the list of 1,024 items travels beside the object and adds [33 kB](../../code/recursion/capped-fixed-size-merging/params.out). Merges and Checks read the keys of all lower levels, so we give [times](../../code/recursion/local-merge-verifier/cost.out) at level 8 and at level $D$.

| Scheme | Bits of the moduli $p$, $q$, $Q$ | Object (MB) | Proof (kB) | Merge (s) | Check (s) | Keys (GB) |
|-|-|-|-|-|-|-|
| Names, $D=72$ | 66, 120, 237 | 1.30 | 169 | 5.6; 6.5 | 0.8; 1.4 | 5.2 |
| Size rule A, growth 7/6, $D=38$ | 78, 131, 263 | 1.47 | 169 | 4.9; 6.9 | 0.8; 2.1 | 7.6 |
| Coin rule, $D=24$ | 78, 132, 265 | 1.47 | 169 | 4.7; 5.4 | 0.7; 1.2 | 3.7 |

For reference, the 81 kB variant of our [recursive design](../../11-designs.md) [merges in around 0.7 s](../systems/build-timings.md). That variant assumes extraction and needs no lattice digest.

A merge proof has $a=15$, and opens 57 to 59 columns of a table with 21,000 to 23,600 blocks, each the room for one hash call. With names at level $D$, the base proof takes 1.4 s, X4 1.4 s, the ring products 0.9 s and the passes over keys 2.3 s. The adapter sets the size of the table, since a proof of level 1 is the largest child. Level 1 takes in 16 payments, each with up to four actions and two wallet proofs, and has 122,880 blocks and $a=16$. Its shape is chosen so that the proof fits the payload, at 189 to 199 kB, and it takes 12 s with hiding. In a balanced tree this step dominates, and all the work comes to about 1.2 s per payment.

The model prices each wallet proof as a base proof of the shape Pool, at [1,800 hash calls](../../code/recursion/local-merge-verifier/shapes.out). It takes the sizes of wallet objects from [the one-proof ledger](../../code/systems/one-proof-ledger/price.out), whose [wallet proofs V and S](../short-proofs/recursive-inner-proofs.md) are within 1 kB of Pool's 79.5 kB but use another protocol, on SHAKE128, that our layout does not cover.

### How strong the rounds must be

The two schemes' reductions lose some number $\ell$ of bits on the soundness of a single proof, so we sized these shapes for a round error of $2^{-147}$. The model finds them [admissible at 147](../../code/recursion/local-merge-verifier/cost.out). The tests and the round of the bases have 147 bits, with their grinding. No other round needs any, and as in X a hiding proof allows no grinding at its first row fold. The row folds have at least 148 bits, round L3 and the pin at least 153, and the challenge $\theta$ over 200.

For classical attackers, under the random-oracle heuristic at each level, the bound climbs to 1 after roughly $2^b$ queries, and we then say that $b$ bits remain. The quantity $b$ is the minimum of $147-\ell$ and $(256-\ell)/2$, the second term coming from collisions in the 256-bit hash. Adding the two terms with their constants would lower it by less than a bit. The losses, the remaining assumptions and the noise margins are taken from the two pages.

| Scheme | Loss $\ell$ | Bits left |
|-|-|-|
| $2^{16}$ names | 39 | 108 |
| $2^{22}$ names | 45 | 102 |
| Size rule A | 32.4 | 111 |
| Coin rule | 36.8 | 109 |

The table counts merge proofs only. In Theorem U of [the one-proof ledger](../systems/one-proof-ledger.md), the soundness of the wallet proof that the reduction reads is a further term, which loses 18, 24, 19.2 and 28 bits in the four rows. At Pool's 132 bits a round, that leaves 114, 108, 112 and 104, and at the 136 bits of V and S four more in each row. Either way it is the weaker term under the coin rule, and only there.

To keep the round error of $2^{-128}$ in our [profile P1](../../conventions.md#security-bounds) after the loss, merge proofs in the four rows would need rounds of 167, 173, 161 and 165 bits, and a longer hash. The base proof does not offer that, since round L3 has 161 bits less $\log_2$ of the size of the list, or about 154 at these shapes.
