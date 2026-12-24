# What two masked proofs hide: completeness, late queries and inverse queries

This supplement continues [What two masked hash-based proofs hide](masked-proof-hiding.md), which we call the main page, and uses its notation and numbering. The two proofs belong to [the tower design](../systems/tower-specification.md), a shielded ledger that stacks four fixed levels of proof. Its *block proof*, the one proof that the miner makes for a block, proves batches of *wallet proofs*, the two proofs that a wallet makes for each group of four actions.

The hiding argument needs the block proof to be complete: on valid input, the verifier's last equation must hold whatever the masks are, since the simulator computes one word from it. Part 1 writes out the protocol and proves this.

Parts 2 and 3 extend the wallet proof's zero-knowledge theorem for quantum attackers on an ideal hash. Queries made after the last proof gain nothing from having many wallets to attack, provided that the wallets' inputs have distinct digests. A form of the theorem also holds against attackers who can run the hash's permutation backward, provided that provers read only part of each state that gives masks.

Part 4 lists the block proof's formats and our experiments, Part 5 shows how to derive the salts from less randomness, and Part 6 compares the Lean statements with those of the two pages.

## 1. Steps 1 to 7 of the block proof, and completeness

### Verifying through pads

The prover hides a word $a\in K=\mathrm{GF}(2^{128})$ by sending $\hat{a}=a+\pi'$, where the *pad* $\pi'$ is a committed random word. The verifier treats the pad as an unknown, and carries $a$ as the expression $\hat{a}+\pi'$. Sums and public multiples of such expressions are again a public part plus a linear form in the pads.

Now suppose that it has to check $v=ab$, with $b$ sent as $\hat{b}=b+\pi''$. In characteristic 2,

```math
ab=\hat{a}\hat{b}+\hat{a}\pi''+\hat{b}\pi'+\pi'\pi''.
```

Only the last term is not linear. So the prover also commits to $\pi'\pi''$, as a *product word* that a constraint checks, and the verifier treats it as a third unknown. The check becomes the expression $v+ab$, a *residual*, which ought to vanish at the true pads. The verifier sets it aside, and later adds a random multiple of it to its running claim.

So the verifier runs the ordinary, unpadded protocol symbolically. To prove completeness, we put in the true pads and follow the ordinary protocol. [Frigo and shelat](https://eprint.iacr.org/2024/2010) pad a sumcheck in the same way. Section 6 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md) proves the steps below sound, in its own numbering.

### Three kinds of round

The verifier holds a value $v$, claimed to be a sum of products of tables. A round removes one variable, by folding the tables at a challenge $x$. Let $`h(x)=\sum_{\iota}h_{\iota}x^{\iota}`$ be the sum over the remaining variables. The claim fixes one coefficient of $h$, the prover sends the others, and a true claim becomes $h(x)$. A tilde marks a multilinear extension.

- A *sum round* starts from the claim $h(0)+h(1)$. The prover sends $h_0$, and $`h_{\iota}`$ for $\iota\ge 2$. The verifier sets $`v:=h_0+xv+\sum_{\iota\ge 2}(x+x^{\iota})h_{\iota}`$.
- An *eq round* serves a sum weighted by $\mathrm{eq}(r,\cdot)$. It starts from the claim $(1+r_j)h(0)+r_jh(1)$, where $r_j$ is this variable's coordinate of $r$. The prover sends $h_1$ and $h_2$, and the verifier adds $(r_j+x)h_1+(r_j+x^2)h_2$ to $v$.
- A *tree layer* moves a claim on $`\tilde{\Upsilon}_j(r)`$ one level down a tree of products $`\Upsilon_j(i)=\Upsilon_{j+1}(i0)\Upsilon_{j+1}(i1)`$. First $j$ eq rounds replace $r$ by their challenges. The prover sends the two folded factors as a pair $(a,b)$, with residual $v+ab$. A challenge $r_j$ then extends $r$, and gives $v=(1+r_j)a+r_jb$.

### What the table holds

Each of the $2^g$ batches is verified by a *client*, whose part of the table holds hash calls and other words. A hash call with bits $W$ is checked by four layers $T_l=A_lB_l+C_l$. The forms $A_l,B_l,C_l$ are affine in $W$ and $`T_{l-1}`$, with public constants. The call is true exactly when $T_3=0$ and each $T_l$ vanishes at its output positions.

The batches hold $N'=2^{11+g}$ wallet proofs. The even ones are of type V, for value, and the odd ones of type S, for spend authority. Proof $i$, numbered $i'$ within its client, has an *item* $`\mathsf{s}_i\in K^2`$, which is the value that a block lists for it. A *live bit* $\beta_i$ says whether it belongs to the block. An even proof also has an *anchor* $`\mathsf{t}_i\in K^2`$, which is a past root of the ledger, and a 13-bit index $j_i$.

As in Section 4 of the main page, each *slot* of the circuit has four affine forms $\mathsf{a},\mathsf{b},\mathsf{c},\mathsf{d}$, and a constraint sums $\mathsf{ab}+\mathsf{c}$ over a *run* of slots. We use these:

- For $`\iota<4`$, slot $4i'+\iota$ lies in no constraint's run. Its value $\mathsf{ab}+\mathsf{c}$ is $\beta_i$ times word $\iota$ of $`(\mathsf{s}_i,\mathsf{t}_i)`$.
- The 16 forms $`\mathsf{d}_{16i'+\iota}`$ are the bits of $j_i$, then $0,0,\beta_i$. For odd $i$, these forms and $`\mathsf{t}_i`$ are 0.
- The pad slots, whose forms $\mathsf{d}$ are mask words and product words, start at $2^{15}$. The prover writes the same words in every client. They may carry other constraints in $\mathsf{a},\mathsf{b},\mathsf{c}$.

The statement has a list of nonzero items $`\mathsf{l}_i`$ for $`i<n'`$, with $n'\le N'$ even, and a table of anchors $\mathsf{T}(j)$, filled out to $2^{13}$ entries with $\mathsf{T}(0)$. The verifier refuses any other list, since a zero item would match a dead proof in step 3. A star packs two words into one with a challenge $\vartheta$, as in $`\mathsf{s}^{*}=\mathsf{s}_0+\vartheta\mathsf{s}_1`$.

### The steps

Steps 1 to 4 reduce the calls, the list and the anchors to a few claims, and take their pads from the mask words. Steps 5 and 6 merge the residuals, the constraints and the claims on slots into one claim on committed bits. Step 7 joins all such claims. Steps 8 and 9 are those of [Section 4 of the main page](masked-proof-hiding.md#4-the-block-proof), which also defines the rows $\alpha'$ and $\psi$, the form $\lambda$ and the layout assumptions (P1) to (P4). From step 5 on, pads come from the row $\pi$. The letters $\rho$, $r'$ and $r''$ are local to these steps.

1. **A layer of the calls.** Challenges $r\in K^{26+g}$ give the claim $v=0$ on $`\tilde{T}_3(r)`$. Steps 1 and 2 then run for $l=3,\ldots,0$. Eq rounds fold the calls to a point $\rho$, and the positions to $\rho'$. The prover sends the folded $A_l$ and $B_l$ as a pair $(a,b)$, and the folded $C_l$ as $a'$. The residual is $v+ab+a'$.

2. **Passing down.** A challenge $x$ gives $v=a'+xa+x^2b$, from which the verifier removes the forms' constants. An index that names no call has zero forms, constants included. If $l>0$, the claimed sum also takes in $x^3$ times the output positions of $`T_{l-1}`$, folded at $(\rho,\rho')$. Pulling the weights back through the forms writes it as $`\langle U,\tilde{W}(\rho)\rangle+\langle U',\tilde{T}_{l-1}(\rho)\rangle`$.

   If $l>0$, the prover sends the second term, and 13 sum rounds on it fold the positions to $\rho''$. It sends $`v'=\tilde{T}_{l-1}(\rho,\rho'')`$, with residual $v+\tilde{U}'(\rho'')v'$ for the $v$ that those rounds leave. The first term, after two sum rounds if $`l\in\{0,3\}`$, is kept as the claim $`v_{2+l}`$. The next layer starts from $v'$ at $r=(\rho,\rho'')$.

3. **The list.** The live items are compared with the list through a product. Challenges $\gamma_0,\gamma_1,\vartheta$ give the public value $`v=(\gamma_0\gamma_1)^{(N'-n')/2}\prod_{i<n'}(\gamma_{i\bmod 2}+\mathsf{l}_i^{*})`$. It is claimed to be the root of a tree on the $N'$ factors $`\gamma_{i\bmod 2}+\beta_i\mathsf{s}_i^{*}`$. Tree layers $0,\ldots,10+g$ follow. With the constants removed, they leave a claim $v_F$ on $`\sum_i\mathrm{eq}(r,i)\beta_i\mathsf{s}_i^{*}`$.

4. **The anchors.** Let $`M(j)=\sum_{i\text{ even}}\mathrm{eq}(r,i)\beta_i[j_i=j]`$ be the weight of the live proofs that point to entry $j$. The prover sends $`y=\langle\mathsf{T}^{*},M\rangle`$, and 13 sum rounds fold the entries to $\rho$. It sends $y'=\tilde{M}(\rho)$, with residual $`v+\tilde{\mathsf{T}}^{*}(\rho)y'`$. A second tree has, for each $i$, the 16 factors $`(1+\rho,1,1,0)_{\iota}+\mathsf{d}_{16i'+\iota}`$. Its layers $11+g,\ldots,14+g$ start from $y'$ at $r$ and, with the constants removed, leave a claim $v_I$ on $\tilde{\mathsf{d}}$.

5. **Merging.** The prover sends $v_2,\ldots,v_5$ under new pads, and the differences from their old forms are residuals. The challenges are $r'\in K^{20}$, $r''\in K^g$ and $\tau$. The verifier sums the residuals so far and $v_F,y,v_I$, each times its own power of $\tau$. It cuts off the sum's linear form $\kappa'$ in the mask and product words. What remains is $v$, a claim on $\sum w(\mathsf{ab}+\mathsf{c})+w'\mathsf{d}$ over all clients and slots, with these weights:

   - On a constraint's run, $w$ is $\mathrm{eq}(r'',\text{client})$ times the sum of $\mathrm{eq}(r',\cdot)$ over the run.
   - On the slots $4i'+\iota$, it is the weight from $v_F$ or from $y$, which is now read as a claim on $`\sum_i\mathrm{eq}(r,i)\beta_i\mathsf{t}_i^{*}`$.
   - On the pad slots, $w'$ is $`\mathrm{eq}(r'',\text{client})\,\kappa'`$. Below them it is the weight from $v_I$.

6. **The slots.** There are $g+20$ sum rounds of degree 3. The prover sends the folded $\mathsf{a},\mathsf{b},\mathsf{c},\mathsf{d}$, the first two without pads. The residual is $v+\tilde{w}(\mathsf{ab}+\mathsf{c})+\tilde{w}'\mathsf{d}$. Two challenges join the four values by their eq weights. The verifier pulls this claim back to the clients' bits, and 15 sum rounds leave a claim $v_0$.

7. **Joining.** Each of $v_0,\ldots,v_5$ is now a claim on some $`\langle U_{\iota},\bar{W}_{\iota}\rangle`$. Here $`\bar{W}_{\iota}=\sum_bw_{\iota}(b)f(b,\cdot)`$ folds the table's bits over $b$, which is a place together with the last bit of the row number. That leaves 11 variables: 6 for the row, and 5 for the *plane* $l$ of the bit $f_l$. The weights $`w_{\iota}`$ lie on the clients' segments, except for $w_1$, which lies on the ring places. There $b$ has seven bits, and $w_1(b)=\mathrm{eq}(\varrho,(1,1,b))$ for the first nine challenges $\varrho$ of step 6's last 15 rounds. That term only brings in masks, and has $U_1=0$ and $v_1=0$.

   A challenge $\mu$ gives $`v=\sum\mu^{\iota}v_{\iota}`$, and 11 sum rounds lead to a point $x$. The prover sends the six values $`a_{\iota}=\widetilde{\bar{W}}_{\iota}(x)`$, with residual $`v+\sum\mu^{\iota}\tilde{U}_{\iota}(x)a_{\iota}`$. A challenge $\mu'$ defines the weights $`\xi=\sum\mu^{\prime\iota}w_{\iota}\cdot\mathrm{eq}(\text{row part of }x,\cdot)`$. The prover sends each $s_l=\sum\xi f_l$ without a pad. The second residual is $`\sum\mu^{\prime\iota}a_{\iota}+\sum_l\mathrm{eq}(x',l)s_l`$, where $x'$ is the plane part of $x$. Finally, challenges $\sigma_j$ give $v=\sum_j\sigma_j\sum_l\theta_ls_l^{2^j}$.

The forms are affine, so $`\bar{W}_0`$ also takes in one entry that holds the constant 1. Since it is not a committed bit, $a_0$ is sent without its share, and the verifier adds that share in the first residual of step 7 only.

One detail of step 6 matters for hiding. Its 15 rounds run over 64 indices of segments, of which [57 are in use](../../code/zero-knowledge/masked-proof-hiding-completeness/format_sizes.out). An index that names no segment of a client must hold only zeros or that constant, and absent calls in step 1 are likewise 0. It is not enough to give such an index weight 0, because a round's leading coefficient reads an entry of weight 0 whenever its neighbor has nonzero weight. A prover that read on into the masks would let them move words that the hiding proof needs to stay fixed.

With this rule, the layout assumptions (P2) and (P3) follow from the definitions, as does the claim of (P4) about the weights. Steps 1 to 4 send $542+37g+g^2$ single words and $19+g$ pairs, which is 800 and 25 at $g=6$, and steps 5 to 8 pad $138+3g$ words. The clause of (P4) about step 9 remains an assumption. The prototype's prover skips terms that vanish on valid input, which changes no word on such input. The lemma below starts from a valid table. We assume that the clients' program turns batches that verify into one, and [the prototype's runs](../../code/short-proofs/short-tower-block/real.out) test this on real batches.

### The proof

**Lemma 7 (completeness, first equation).** Assume (P1). For valid input, all masks and all challenges, step 8 reaches $v=\langle\alpha',\psi\rangle+\langle\lambda,\pi\rangle$.

*Proof.* Evaluate each of the verifier's expressions at the true pads. Its updates are affine in the words, apart from products of pairs, which the product words make exact. So we get the values of the unpadded verifier on the true words. By (P1), the masks change no call, item or other constraint. We show that every claim is true and every residual vanishes. Rounds and tree layers preserve this, and no step divides, so it suffices to look where a claim starts or changes form.

Step 1 starts true because $T_3=0$. In step 2 the output terms vanish, and pulling back is linear. In step 3, the live proofs of each type give the list's factors of that parity, and the others give $\gamma_0$ or $\gamma_1$, each $(N'-n')/2$ times. So the public product is the root. In step 4,

```math
\tilde{M}(\rho)=\sum_{i\text{ even}}\mathrm{eq}(r,i)\,\beta_i\prod_{\iota<13}(1+\rho_{\iota}+j_{i,\iota}).
```

This is layer $11+g$ of the second tree at $r$, since each odd $i$ has a zero factor there. The second reading of $y$ is true because $`\beta_i\mathsf{t}_i=\beta_i\mathsf{T}(j_i)`$ for even $i$.

In step 5, the sum before the cut is therefore a weighted sum of three true claims. The constraints add 0. The form that was cut off equals $\sum\mathrm{eq}(r'',\cdot)\kappa'\mathsf{d}$, because all clients hold the same mask words and the eq weights sum to 1.

Steps 6 and 7 consist of rounds and linear combinations, with $`\sum\mu^{\prime\iota}a_{\iota}=\sum_l\mathrm{eq}(x',l)\sum\xi f_l`$. Squaring fixes bits, so $s_l^{2^j}=\sum\xi^{2^j}f_l$, and step 7 ends with $v=\langle\alpha,f\rangle$. The seven sum rounds of step 8 turn this into $\langle\alpha',\psi\rangle$, and the three residuals of steps 6 and 7 add 0. The resulting expression has public part $v$, and its form in $\pi$ is $\lambda$. ∎

## 2. Late queries

A seeded wallet draws its masks from $H(\text{seed},\text{fresh},\mathrm{dg},\text{tag})$, where $\mathrm{dg}$ is a digest of its input. One of the first two arguments is among $u$ hidden 256-bit words, which requests refer to by *name*. Theorem 14(a) lets every query test all $u$ of them, and so charges it $up$, where $p=2^{-256}$.

That is too generous to someone who has recorded the wallet proofs and attacks them years later. Once the last proof is made, only the points that provers actually used matter. A query has to fill in a digest, and by doing so it chooses its target.

The adversary makes $T$ quantum and $C$ classical queries up to the last attempt, and $T'$ and $C'$ in all, the quantum ones in $d$ parallel rounds. Its steps are *late* from the first one that exceeds $T$ or $C$, so no attempt follows a late step.

**Theorem 14(b) (late queries).** Suppose that at most $m$ names ever share one digest. For wallet proofs, the terms $2\sqrt{dT'up}+(C'+N)up$ of Theorem 14(a) may be replaced by

```math
4\sqrt{dTup}+(2C+N)up+2\sqrt{dT'mp}+C'mp.
```

If more names can share a digest, add the probability that they do. In the first term, $d$ need only count the early rounds.

With $T'=d$ and $m=1$, the term in $T'$ now reaches 1 at $2^{127}$ queries. In (a) it does so at $2^{107}$, for $u=2^{40}$, and the early term here does so at $T=d=2^{106}$.

All names that are given one input count in $m$, so if the seed is known, each fresh word used on that input counts. If different names get different inputs and $m=1$, the added probability is that of a collision of $\mathrm{dg}$ across names, in the game $(H,H)$ below. The adversary chooses the inputs, so this term stays even when $\mathsf{col}=0$. The bounds on $\mathsf{col}$ cover it, and count only early queries. The quantum bound in Section 7 of the main page is below $2^{-55}$ at $2^{64}$ queries and reaches 1 at $2^{82.6}$, and that of Part 3 reaches 1 at $2^{83.9}$. So at $m=1$, (b) gives a bound below 1 only up to $2^{83.9}$ early quantum queries.

*Proof.* We redo step (1) of the proof of Theorem 14. There $\mathcal{S}$ is the set of mask points that hold a hidden word, and provers read independent tables $M$. The table $G$ is $M$ on $\mathcal{S}$ and $H$ elsewhere. Write $(A,B)$ for the game that answers the adversary's early steps from $A$ and its late steps from $B$. We must get from the real game to $(H,H)$.

As in step (1), the real game is $(G,G)$ until a request's hidden word equals another of its type, or its other word equals a hidden seed. In $(H,G)$, nothing reads the hidden words before the last attempt, so such a coincidence has probability at most $Nup$. Lemma 12, applied to the early steps and halting on a coincidence, therefore joins the real game to $(H,G)$ at a cost of $2\sqrt{dTup}+(C+N)up$.

Let $G^{\circ}$ be $G$ on the points that provers used, and $H$ elsewhere. Let $\tilde{H}$ be fresh on $\mathcal{S}$, and $H$ elsewhere. Then $(H,G)$ has the same distribution as $(\tilde{H},G^{\circ})$: in both, the two tables are independent on $\mathcal{S}$ and equal off it, and the late one agrees with the provers. Lemma 12 joins this game to $(H,G^{\circ})$, at a cost of $2\sqrt{dTup}+Cup$.

Last, $(H,G^{\circ})$ differs from $(H,H)$ only at used points. Nothing in $(H,H)$ reads the hidden words, and a given point's digest belongs to at most $m$ names. So it is a used point with probability at most $mp$, and Lemma 12 gives the last two terms. ∎

## 3. Inverse queries

The wallet proof hashes with SHAKE128, whose permutation anyone can run backward. Could that expose the simulator's programmed point?

We use the model of Section 2 of [the page on stacking the proofs](../recursion/short-proof-tower.md). The function $H$ maps the $2^{1336}$ one-block inputs to whole 1,600-bit states. An inverse query at $y$ returns the least preimage in the table, or a fixed function of $y$ if there is none. Inverse queries count in the budgets $T$, $C$, $T'$ and $C'$. The simulator Sim answers an inverse query at a value $`y^{*}`$ that it has written with the point where it wrote it, and otherwise as $H$ does.

Inverse queries help little because most states are no value of $H$, and provers use only part of each value. To find a hidden word from its masks, an attacker would have to guess the rest of the state. The proof uses three sizes. The mask function has at most $2^{16}$ tags, so an attempt reads at most $2^{16}$ of its values, and it reads 1,024 bits of each. A nonce has 32 bits. And at the programmed step V and S pass the same answers, those with 6 zero grinding bits and eight challenges outside $L$, so that a uniform passing answer has mass $\mu\le 2^{7-1600}$.

**Theorem 14(c) (inverse queries).** In this model, Theorem 14(a) holds for wallet proofs with $up+N2^{-559}$ in place of $up$, and with its last term replaced by

```math
8\sqrt{dTN\delta'}+5\hat{T}N\delta'+N2^{-264}+(T'+C')N2^{-790},\qquad\delta'=\delta+2^{-1300}.
```

For $N=u=2^{40}$ this reaches 1 at $T=d=2^{169}$, long after the term $2\sqrt{dT'up}$ of (a) does, at $2^{107}$.

*Proof.* We follow the numbered steps of the proof of Theorem 14(a). Up to step (6), inverse queries are answered from the *current table*, the one that answers forward queries at that moment. We use one fact throughout. If two tables $A$ and $B$ agree off a set $Z$, then they answer an inverse query at $y$ alike unless the least preimage of $y$ under $A$ lies in $Z$, or $y\in B(Z)$.

*Step (1).* The tables are $H$ and $G$, with $Z=\mathcal{S}$. In the run on $H$, the state before a query is fixed by $H$, the history and the 1,024 bits read from each value of $M$ that a prover has used. Given these, the least preimage of $y$ is one point, which lies in $\mathcal{S}$ with probability at most $up$. A used value of $M$ has 576 unread bits, so $y$ is one of them with probability at most $N2^{16-576}$. The unused values are uniform, and there are at most $u2^{256+256+16}$, which adds $u2^{-1072}$. Since $u\le N$, Lemma 12 applies with $P=up+N2^{-559}$.

*Steps (2), (3) and (5)* stand as they are. Step (3) holds for each fixed $H$, and in step (5) the table after an attempt is a function of the table before it, the line $\mathcal{R}$ and the trace.

*Hiding a line until it is used.* In steps (4) and (6), Lemma 12 takes the place of Lemma 13. In the idealized attempts, $(e_2,e_1,e_3)$ is uniform on $K^3$ given everything before it, for the prover and for $`\mathsf{P}^{*}`$. So we may draw $N$ triples at the start. Attempt $i$ runs up to its programmed step, takes triple $i$, and redraws its masks given the trace so far. Let $Z_i$ be the set of points that hold triple $i$ under one of the two programmed step numbers. It has $2^{256}\cdot 2\cdot 2^{32}=2^{289}$ points, over all states and nonces. Call $Z_i$ *pending* until attempt $i$ reaches its step, or steps turn late in the sense of Part 2, after which no attempt is made.

For a game $X$, let $X^{\circ}$ be the same game, except that it halts at the start if two triples agree, and that an independent table $\tilde{H}$ replaces $H$ on the pending sets, for forward and inverse queries and for the provers' other steps. In $X$, nothing reads a pending triple. A forward point therefore lies in a pending set with probability at most $N\delta$. So does the least preimage of a given $y$, and $y$ is a value of $\tilde{H}$ on these sets with probability at most $N2^{289-1600}$. Besides its own, an attempt reads at most one line under a programmed step number. The points of a line hold the same words, so it counts as one classical query. Only early steps matter, and Lemma 12 puts $X$ and $X^{\circ}$ within

```math
\Delta=2\sqrt{dTN\delta'}+(C+N)N\delta'+N^2\delta/2.
```

In $X^{\circ}$ the sets $Z_i$ are disjoint, and nothing reads $H$ on $Z_i$ while it is pending. So the line that attempt $i$ meets at its step is uniform and independent of the past.

*Step (4).* Let $X_3$ be the game after step (3), and let $X_4$ put a fresh line $\mathcal{R}$ at each programmed step. Then $`X_3^{\circ}`$ and $`X_4^{\circ}`$ are the same game, so the step costs $2\Delta$.

*Step (6), and Sim's rule.* Let $X_5$ be the game after step (5), let $X_6$ write only $`y^{*}`$, at the least passing nonce of the line of $H$, and let $X_7$ be $X_6$ with Sim's rule for inverse queries. In $`X_7^{\circ}`$ the rule reads $H$ with $\tilde{H}$ on the pending sets. As before, $`X_5^{\circ}`$ and $`X_6^{\circ}`$ are the same game. We pass from $X_5$ to $X_7$ through $`X_6^{\circ}`$ and $`X_7^{\circ}`$, at a cost of $2\Delta$ and the distance between these two.

They answer differently only at a written value that has another preimage, or at a value of $H$ that Sim has overwritten. For the first, draw the $N$ values $`y^{*}`$ at the start, which is possible because V and S pass the same answers. Halt if one of them is a value of $H$, a value of $\tilde{H}$ on some $Z_i$, or another of them. This has probability at most $N2^{1336-1600}+N^22^{289-1600}+N^2\mu/2\le N2^{-264}+N^2\delta'$. For the second, $`X_6^{\circ}`$ reads an overwritten value only to see that it passes. In the run without the halt, given all that fixes the state, it is uniform among the passing answers, so $y$ is such a value with probability at most $N\mu$. Lemma 12, with $d\le T'$, gives $2T'\sqrt{N\mu}+C'N\mu\le(T'+C')N2^{-790}$.

*Step (7)* takes $X_7$ to Ideal as before, since the adversary's oracle is a function of $H$ and the list of writes. The terms in $\delta'$ sum to at most $4\Delta+N^2\delta'\le 8\sqrt{dTN\delta'}+(4C+7N)N\delta'$, and $4C+7N\le 5\hat{T}$. ∎

Lean takes another route. It proves a bound in terms of the sizes, for any protocol that meets the general hypotheses of Part 6 and whose formats all pass the same answers at the programmed step (`sim_formats_long_whole`). At the sizes above, this gives the theorem's bound for the wallet proof (`inverse_leaf_chain`).

**An ideal permutation.** Let the inputs of $H$ be the *slice* of Keccak-f, as in Lemma 1 of [the page on stacking](../recursion/short-proof-tower.md), and count all queries, on or off it. The proof of that lemma couples a uniform permutation with $H$ and an independent background, so that given the permutation each point is answered differently with probability at most $2^{-264}$. By Lemma 12 with $d\le T'$, the real and simulated games each pay $2T'2^{-132}+c2^{-264}$, where $c$ counts all classical queries, including those of the provers and the simulator. Together these reach 1 at $T'=2^{130}$. To use the result beside the extractor in Theorem 5 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md), take one slice for both: the calls listed there, and the inputs with the mask and digest tags. The proof above holds for any slice within the one-block inputs that contains all that the provers and Sim query, since its counts only fall.

**Collisions.** The lemmas of the page on stacking bound $\mathsf{col}$ in this model. Fix $M$, fix $H$ off the inputs with the digest's tags, and take those inputs as the slice. Put them in one class with no names and no bad values, and let the digest of a value be the 256 bits that $\mathrm{dg}$ keeps. An inverse query is then one backward step, whose answer is compared with a fixed function of $y$. A collision of $\mathrm{dg}$, under one name or across names, repeats a digest among the provers' own calls. So with $c=C+2^{14}N$ and $Q=T+c$, Lemmas 2, 3(a) and 4 there give

```math
\mathsf{col}\le\left(Q2^{-129.5}+4T\sqrt{Qp}+4.3\sqrt{(T+1)cQp}\right)^2,
```

and $\mathsf{col}\le c^2p/2+c2^{-264}$ if $T=0$. The first bound [reaches 1](../../code/zero-knowledge/masked-proof-hiding/digits.out) at $T=2^{83.9}$ for $c\le 2^{73}$, and the second near $c=2^{128.5}$. Both also hold without inverse queries.

**Late queries.** Theorem 14(b) holds here too, for the first two terms of (c), with $up+N2^{-559}$ in place of $up$ and $mp+N2^{-559}$ in place of $mp$. Answer each inverse query from the table that answers forward queries at that step. Then $(H,G)$ and $(\tilde{H},G^{\circ})$ still have the same distribution, and the first use of Lemma 12 is step (1) above, on the early steps. In the second, the least preimage of $y$ under $H$ lies in $\mathcal{S}$ with probability at most $up$, and $y$ is a value of $\tilde{H}$ on $\mathcal{S}$ with probability at most $u2^{-1072}$. In the last, that preimage is a used point with probability at most $mp$, and $y$ is a value of $G$ at a used point with probability at most $N2^{16-576}$. For an ideal permutation, with $m=1$ and $d=T'$, the terms in $T'$ reach 1 at $2^{126.8}$.

**Answering the queries.** A reduction that has to simulate $H$ can look up inverse queries in its compressed record. By Lemma 2 of the page on stacking, this costs a distance of $2^{-129.5}$ for each step of any party. Lemma 5 there prices the table and its index for inverses, in gates and in further distance, given quantum RAM.

Lean covers neither the step to an ideal permutation nor these three results.

## 4. Formats and experiments

The prototype's block proof has seven formats. The number of places $k$, of columns $n$ and of opened columns $t$ are parameters. [A script](../../code/zero-knowledge/masked-proof-hiding-completeness/format_sizes.py) checks that the clients fit, and counts the mask words that steps 1 to 4 use.

| $g$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|-|-:|-:|-:|-:|-:|-:|-:|
| $k/256$ | 90 | 175 | 345 | 689 | 1,384 | 2,768 | 5,520 |
| $\log_2 n$ | 20 | 21 | 22 | 22 | 23 | 23 | 24 |
| $t$ | 42 | 41 | 41 | 50 | 49 | 63 | 63 |
| Singles, of 852 | 542 | 580 | 620 | 662 | 706 | 752 | 800 |
| Pairs, of 28 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |

**Completeness.** [A toy written from Part 1](../../code/zero-knowledge/masked-proof-hiding-completeness/README.md), with four layers and two clients over $\mathrm{GF}(2^{16})$, meets Lemma 7's first equation on the valid inputs that we tried. Flipping a single mask moves only words that (P1)–(P4) allow. If step 6 reads masks at an unused index, the toy stays complete, but flips move words that they should not.

**Exact distributions.** Once the words that enter products are fixed, a view is affine in the masks, so linear algebra compares two distributions exactly. [We did this](../../code/zero-knowledge/masked-proof-hiding/README.md) over $\mathrm{GF}(2^{16})$, for a small wallet proof without glue and a small block proof without steps 4 and 9. On the challenges that we drew, two witnesses and the patched prover $`\mathsf{P}^{*}`$ gave the same distribution. Reusing a pad made the views leak. So did dropping a class of masks, in some cases only after spare masks were removed too. Challenges that failed a test usually caused a leak, but not always: the tests are sufficient, and not necessary.

**The prototype.** Tests of [the wallet proofs](../../code/shared/wallet-proof/tests.out) V and S, and of [the block proof](../../code/short-proofs/short-tower-block/real.out) in all seven formats, flip single masks at fixed challenges. Only the words that the proofs allow move. If the block proof's low places are drawn anew and $\pi$ is moved to keep $\chi$, the later words repeat, as (P4) requires. On challenges that fail a test, the block prover stops before the word that the test guards. For V and S, the tests also check that the forms read only data rows and leave the idle position alone, and that the verifier accepts $`\mathsf{P}^{*}`$ at fixed challenges.

## 5. The wire, salt trees and related bounds

**The wire.** Both proofs send the key $\Theta$, the words, the nonces, the opened columns with their salts, and Merkle paths. A wallet proof adds four of its public words $`\mathsf{x}_i`$, the transcript's state after its 50 roots, and one more uniform key word, which is only hashed. A block proof adds its 32 bytes of context and its roots. Constants are hashed too. A column's salt is hashed first in wallet proofs, and last in block proofs.

**Salt trees.** Salts are most of the true randomness that a prover needs. Theorem 6 of [the page on unlinkable re-proofs](unlinkable-reproofs.md) makes do with far less, and its guarantee is still statistical. It gives each node of the Merkle tree a *label*, derived from its parent's and a small pool of true randomness, and takes the salts from the leaves' labels. It requires that the challenges read the trees only through one 256-bit value until the opened points are drawn, and afterwards only through the opened salts and the digests beside the paths. It also requires at most $\nu t$ trees of arity $\nu$.

On the wire above, the value is the root in a block proof. In a wallet proof it is the state after the 50 roots, which also depends on the statement and the key words. These do not depend on the salts, so the theorem applies once they are fixed. The queries that lead to this state count as part of computing the value, and their inner states are not shown. A wallet proof has 50 trees of arity 4 and height 5, with $t=25$, and in a block proof we start from the 64 nodes six levels below the root, with $\nu=2$ and $t\ge 41$. With 896-bit labels, the bound of Theorem 10 becomes $2\varepsilon$, for an adversary that sees the paths in place of all the digests (`wi_true_tree` in Lean, for any protocol that reads its trees through a value of the roots, the statement, the key and the first message).

[We compute](../../code/zero-knowledge/masked-proof-hiding/digits.out) that this cuts a wallet proof's salts from 4.1 MB to 71 kB, beside 0.1 MB of masks. A block proof's salts fall from at least 84 MB to between 146 and 274 kB, beside 1 to 23 MB of masks.

**Related bounds.** Lemma 13 bounds adaptive reprogramming by $\sqrt{2N\hat{T}\mu}$, with $N$ under the root as in [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998). In our letters, Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) gives $N(\sqrt{\hat{T}\mu}+\hat{T}\mu/2)$, and Lemma 3 of [Huang and Liao](https://eprint.iacr.org/2026/2140) gives $N^2\mu+2\sqrt{NT'\mu}$.

## 6. What Lean checks

[The Lean folder](../../lean/zero-knowledge/masked-proof-hiding/README.md) covers two developments. Wherever they write out the block proof, they take two finite checks of the clients' program as hypotheses. One tests the format (`GoodT`), and the other that the pads are free and nothing else reads them (`cenB`). On the prototype's circuit file, [a compiled program](../../code/systems/proof-tower-machine-checks/test.out) runs tests that imply them, outside the kernel.

**The first**, whose proofs are in [a shared folder](../../lean/shared/recursive-ledger/TowerZeroKnowledge), writes out both verifiers and covers classical attackers. It cuts a trace where its challenges can no longer be completed to good ones, and its statements are about what remains, so they have content only where good challenges exist. The second development bounds how often a prover stops, for this block proof (`built_stop`) and for its own wallet proof (`stop_chance_chain`).

| Result | Theorems | Scope |
|-|-|-|
| Lemma 4, Theorem 5 | `NL.front_post`, `nlZ`, `nlP`, `view_indep_witness`, `e_mass` | The glue and the public words read only data rows. Part (a) omits the message of step 0, and (c) covers attempts that do not stop. The words $(e_2,e_1,e_3)$ are shown unpredictable for the honest prover only. |
| Lemma 7's first equation, Theorem 8(a), (b) | `MkG.P0_fq`, `hideS`, `zkS`, `bdS` | Tables meet the constraints, attempts do not stop, and the upper levels are left out. The simulator of `zkS` is the prover on a second table that meets the constraints but need not match the list. |
| Theorem 10 | `nlC`, `topSA` | The constant is the same. Each game has one format. |

It also has a weaker bound for seeded wallet proofs, by programming the columns' digests (`nlK`, `nlR`). There the challenges are any function of the transcript that does not read the programmed oracle. In `nlR` a hidden word may repeat, if two requests under it agree in their mask inputs for few of its values. For a different salt tree, that of Lemma C.4 of [the short tower](../short-proofs/short-tower-block.md), `nlT` gives $2^{-181.6}\sqrt{N}$, against $2^{-183.6}\sqrt{N}$ with independent salts.

**The second** covers quantum attackers of finite dimension. It has Lemmas 1 to 3, 6, 12 and 13 and Proposition 9(b), with the classical bound of Lemma 13 for an algorithm that is classical throughout. It proves Theorems 10, 11, 14 and 15 for any protocol that meets general hypotheses, with 11(b) for two consecutive requests, and 14(b) with $d$ counting all rounds. The hypotheses describe the view on passing challenges, the key and salts, the unpredictability of the words that lead to the programmed point, the layout of hash inputs, the extractor, and the division of the random draws into key, masks and salts.

The simulator is a compiled prover with one written answer. In the general theorems that prover may be any function of the statement and the answer. Such a function could select a witness, so zero knowledge comes from the protocols below, where the prover is $`\mathsf{P}^{*}`$ on the zero table. The simulator's cost is counted in oracle queries, with a separate cap on each search (`extraction_sim_calls`). For the wallet proof, with its seeds squeezed from the first answer, the count is below $2^{33}$ (`leaf_sim_calls`, with the instance `leaf_sim_closed`). For the block proof it is made outside Lean.

The classical extractor reads the queries of any algorithm that runs the adversary and Sim within the count. The quantum one is any map from algorithms to distributions that keeps the algorithm's output, up to a distance that is added to the bound. Because Lean's verifier obtains the words of each step from the proof and the earlier answers, a wallet proof is taken with all 50 roots. On the wire of Part 5 the verifier computes half of them from the openings. An adversary can do the same at the cost of the verifier's queries; that step is on paper. The bounds on $\mathsf{col}$ and $\mathsf{col}'$ are classical (`seeded_wi_col`, `extraction_col`), and the second covers only chains whose first query absorbs the statement itself, as a wallet proof's does.

The second development treats three protocols:

- The wallet proof is transcribed from the main page, independently of the first development, for any circuit with eight public words whose forms read only data rows. It gets Lemma 4, Theorem 5 (`fed_coins`), and Theorems 10, 11(a) and 14(a), (b), (c). Its messages hold every word of steps 0 to 7 and the opened columns (`leaf_words_sent`).
- An abstract block proof, whose completeness and order of messages are hypotheses, gets Theorem 8 and Proposition 9(a), with the upper levels (`upper_levels`), in which repeated points count once (`upper_repeats`). The sampler of (d) takes its equations from the $R_j$ and $\pi[j]$ that it has drawn, and not from the words sent.
- The first development's block proof gets Theorem 8(a), (c), Proposition 9, and Theorems 10, 11(a) and 14(a). An input is a family of tables indexed by the values of the mask words that the format uses. Because the prover also draws the unused ones, Theorems 10, 11(a) and 14(a) have a second form, in which an input gives such a family for every value of those (`wi_top_spare`, `seeded_pattern_top_spare`, `seeded_quantum_top_spare`). Every valid table has these families (`bdS_spare`). The simulator uses the family of the zero table, which exists for every list (`early_ok`), and does not read the drawn values of the unused words. Here a round makes two queries, one for its message and one for its challenge, where the prototype makes one. In 9(c), all rounds grind equally many bits.

**Instances.** The hypotheses hold together on small circuits in tables of the real sizes, with the whole record shown. The first query absorbs the statement, and the column hash and the words of most other queries are arbitrary. For the wallet proof these are `leaf_chain_instance` and `inverse_leaf_instance`, at the shapes of V and S, with one gate in each call. There is a statement with two valid witnesses, and the zero table is not valid for it. For the block proof, `top_chain_instance` takes all seven formats of Part 4 and a clients' program that verifies no batch. It holds the 936 words of the pad slots, the pair $(r_a,r_b)$ and its product word, their constraints and two live bits. Both finite checks are proved for it. A list with one item has two valid inputs, which differ in the wallet proof that is live, and the simulator's table is not valid for it. The two tables behind these inputs also give inputs for the second form, with the drawn values in the unused pad slots (`spare_instance`). An attempt of $n$ messages stops with probability at most $n\exp(-256)+2^{-87}$.

**Broken variants.** The games are tested by attacks that stay within their query budgets. The small case of the main page's Section 1, over any finite field $\mathbb{F}$ and under a column hash that outputs $a+\Theta s$, meets the hypotheses (`small_case_premises`). Each row below removes one condition.

| Change | Attack | Theorem |
|-|-|-|
| No test $\beta\ne 0$ | One request finds the witness, if the hash answers 0. | `untested_leaks` |
| No key $\Theta$ | One request finds the witness from a digest. | `unkeyed_leaks` |
| The programmed query absorbs no word | One quantum query before the attempt and one classical query after it have advantage $1-2/\lvert\mathbb{F}\rvert$. | `unabsorbed_leaks` |
| Short hidden words | One late quantum query guesses the word, with advantage about one over the number of its values. | `guessed_seed_leaks` |
| Provers read whole values of $H$ | One inverse query finds a mask's preimage. A uniform value has one with probability at most the ratio of points to values. | `whole_state_leaks` |
| The two sides have different patterns | Two requests that agree on one side only compare their keys. | `repeated_seed_quantum` |
| Simulated statements count in Theorem 15 | Sim's proof of a false statement is accepted. | `replay_accepted` |

The last four rows use other protocols. In the first two of them the record is the prover's randomness. The third holds for any protocol that shows a key, and the fourth uses a proof system for the empty language.
