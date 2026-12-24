# Six moves prove the inner protocols of a proof tower sound

A hash-based proof commits to a table, and may then spend hundreds of rounds reducing "this table satisfies the circuit" to one linear equation about it. We call those rounds the *inner protocol*. An *opening test* checks the last equation against the commitment. A fast inner protocol is full of shortcuts: it leaves many wires uncommitted, packs bits into field elements, gives one challenge several jobs, and hides its messages under pads. How does one show that none of this lets a cheater through?

This page does so for the four proofs of the [tower design](../systems/tower-design-end-to-end.md), which covers a block of shielded payments with four fixed levels of proof. We keep a list of the prover's outstanding errors, and find that every round is made of six simple moves, each unlikely to clear the list. We then turn to the hashing that makes the proofs non-interactive. For one level at a time, with its hash ideal and the attacker classical, a witness can be extracted except with probability about $2^{-132}$ per hash query, plus a birthday term.

## 1. The idea and the results

A wallet proves its *actions*, the notes that it spends or creates, in groups of up to four, and one group is enough for an ordinary payment. For each group it makes two *wallet proofs*, V for value and S for signatures. V verifies a *history proof*, which shows that the group's nullifiers, the values that mark its notes as spent, are absent from past epochs of the chain. A *batch proof* verifies 1,024 pairs of wallet proofs, and the *block proof* verifies up to 64 batch proofs. One hash fixes all their circuits, programs and verifiers, the *circuit files*. We use the main set from Appendix F of [the page on the tower's block proof](short-tower-block.md).

**Following an error.** Here is one round in miniature. A table determines two quantities $\mathsf{A}$ and $\mathsf{B}$, each linear in its entries, and the prover falsely claims that their product is $v$. We work in characteristic 2, so the error is $v+\mathsf{AB}\ne 0$. To make the claim linear, the prover sends $a$, supposedly equal to $\mathsf{A}$. There are now two errors, $v+a\mathsf{B}$ and $a+\mathsf{A}$, and they cannot both be zero. The verifier draws a challenge $y$ and continues with the single claim $v+ya=a\mathsf{B}+y\mathsf{A}$, whose error is

```math
(v+a\mathsf{B})+y\,(a+\mathsf{A}).
```

Whatever the prover sent, this is a nonzero polynomial in $y$ of degree at most 1. So at most one challenge erases the error.

Every round of the four inner protocols can be read in this way. The new errors are polynomials in the round's challenges, and they are all identically zero only if the old errors were zero or a check fails. A round may work on many claims at once, but one surviving error is enough to catch the prover. So we follow just one nonzero polynomial, and the round pays for the largest degree, not for the sum of the degrees.

**Round errors.** The challenges that rescue a cheater form a round's *bad set*. Its *density*, the fraction of all challenges that it holds, is the *round error*. This is the figure that matters under Fiat–Shamir, where the prover can retry any one round for the price of a hash query. *Grinding* lowers it: the verifier also requires a few extra challenge bits to be zero.

Theorems 1 to 4 show that, with uniform challenges and grinding counted, every round error is at most $2^{-132}$ in the wallet, batch and block proofs, and $2^{-140}$ in the history proof. An accepted transcript with no bad challenge yields a witness, through an extractor that does not rewind and runs in polynomial time (Lemma 1 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)).

These figures include the opening tests, for which we use our theorems on [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) and [the folded opening test](folded-tower-openings.md). The first combines the committed Reed–Solomon rows with random polynomials rather than random numbers. Published Reed–Solomon bounds suffice for the history proof, and give a weaker guarantee for the other three. The multiplier test draws many pairs of random seeds. Those bounds give the wallet proofs 37 to 39 bits per round from one pair, and 45 to 46 from several, against our 132 (Section 6 of the page on the folded test).

**Hashing.** A proof's *hash format* says which hash calls build its trees and derive its challenges. [The extraction theorem for a short tower](../recursion/short-proof-tower.md) covers the block proof's format, and Theorem 5 covers the other three. It models the hash as a random function on the inputs that carry the format's tags, a fraction $\nu\le 2^{-208}$ of the underlying cipher's states. The attacker may also run the cipher backward, which is why $\nu$ enters the bound. All other hashing, and every circuit, is fixed code. With round error $\epsilon$ and $p=2^{-256}$, extraction after $c$ classical queries by all parties fails with probability at most

```math
c(\epsilon+\nu+p)+c^2p/2.
```

At $\epsilon=2^{-132}$ this reaches 1 at $c=2^{128.4}$, where the birthday term alone would reach it at $2^{128.5}$. Following [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210), we give a query its position in a proof only once its predecessors are on record, so that each older query rules out just one digest. Lean proves variants of this bound that reach 1 at $2^{128.0}$ queries or more (Section 9).

**Where this stops.** Sound levels need not make a sound tower, and the ideal hash matters too. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir for proofs with uncommitted wires, using circuits that compute the proof's own hash. All four of our proofs have such wires, the history proof's circuit contains its own hash, and for real hashes our theorems do not exclude the attack (Section 8). The theorems also concern the protocols as written here. Tests compare our programs with them in rounds, grinding bits and levels, and with Lean's verifiers in verdicts on sample wallet, batch and block proofs. That Lean describes the same protocols rests on reading, and the meaning of the circuits rests on mechanical checks (Section 10).

## 2. One lemma and six moves

The field $`F=\mathbb{F}_2(\mathsf{x})`$ has $q=2^{128}$ elements, and challenges are uniform in $F$ unless we say otherwise. Its subfield $`K=\mathbb{F}_2(\theta)`$ has $2^{64}$ elements, and we read a 64-bit word $w$ as $\hat{w}=\sum w_z\theta^z\in K$.

An index $i$ has bits $i_j$. We put $\mathrm{eq}(r,i)=\prod(1+r_j+i_j)$, so that $\tilde{f}(r)=\sum_i\mathrm{eq}(r,i)f(i)$ is the multilinear extension of $f$. For a vector $\vartheta$ we write $\vartheta^i=\prod\vartheta_j^{i_j}$. To *fold* a table on an index is to take a weighted sum over that index.

Points and polynomials are written in bases that suit characteristic 2. The Cantor basis has $\beta_0=1$ and $`\beta_i^2+\beta_i=\beta_{i-1}`$, and point number $a$ is $\omega(a)=\sum a_i\beta_i$. Put $\sigma_0=X$ and $`\sigma_{j+1}=\sigma_j^2+\sigma_j`$. Then $\sigma_j$ vanishes on the first $2^j$ points and has derivative $`\sigma'_j=1`$. The basis polynomial $X_i$ is the product of the $\sigma_j$ over the set bits of $i$, and is monic of degree $i$. Other letters are local to their section.

### Claims and defects

Let $\Pi$ be a public-coin protocol whose messages are sent in full, and which ends in some checks and one linear claim on the committed table. Both opening tests ask that $\Pi$ be *sound for tables*. This means that for each table $W$ that is not a witness, every prefix of the transcript has a bad set of next challenges, and if all challenges avoid these sets, then a check fails or the last claim is false. In all four proofs, the format and the statement are fixed before the first challenge of $\Pi$, so constraints may depend on them.

Fix $W$. A *claim* $(v,\Phi)$ is a value and a function of tables, both determined by the transcript. Its error $v+\Phi(W)$ is its *defect*. A constraint is a claim with $v=0$, and a witness is a table on which every constraint has defect zero.

We give each prefix a finite vector $E$ of defects. A round is *faithful of degree $d$* if two things hold. First, the new defects are, up to nonzero factors, the values at the round's challenges of polynomials of total degree at most $d$, which are fixed by $W$, the prefix and the prover's message. Second, if all these polynomials are zero and the round's checks pass, then the old vector $E$ was zero.

**Lemma 1 (faithful rounds).** Suppose that $E$ starts nonzero unless $W$ is a witness, that it ends as the defect of the last claim, and that round $i$ is faithful of degree $d_i$. Then $\Pi$ is sound for tables, with bad sets of density at most $d_i/q$. If the verifier also rejects unless $\mathsf{g}$ further challenge bits, the *grinding bits*, are zero, the density is at most $2^{-\mathsf{g}}d_i/q$.

*Proof.* If $E\ne 0$ and some polynomial is nonzero, call the zeros of the first such polynomial bad. The Schwartz–Zippel lemma bounds their density. Otherwise call nothing bad. If $E\ne 0$ and all the polynomials are zero, then a check fails whatever the challenge. So outside the bad sets, $E$ stays nonzero or a check fails. With grinding, call a challenge bad only if its grinding bits are also zero. They are uniform and independent of the rest of the challenge, which gives the factor $2^{-\mathsf{g}}$. ∎

Faithful steps on disjoint parts of $E$ may share their challenges, and together they form a faithful round of the largest of their degrees. An untouched defect has degree 0, and defects may be added to $E$ at any time. If the verifier rejects a challenge, for instance to avoid dividing by zero, that counts as a failed check.

### The moves

Every round below is built from six faithful *moves*. A move without a challenge belongs to a neighboring round. The techniques are known, and Section 10 credits them.

**(M) Merge.** Replace defects $`E_{i,j}`$ by $`E'_j=\sum_i\mu_iE_{i,j}`$, where the weights $\mu_i$ are linearly independent polynomials in the challenges. We use $\mathrm{eq}(r,i)$, monomials, Lagrange polynomials, and products of these in disjoint challenges. A merge needs no message, so it can borrow the challenges of other moves. Defects that are merged in this way before they join the main claim are said to *ride*.

**(I) Interpolate.** This is the sumcheck step. Suppose that $`\Phi=\mathcal{L}(\mathsf{h}^{*})`$, where $\mathcal{L}$ is a linear map and the table determines the polynomial $`\mathsf{h}^{*}`$, of degree at most $d$. The prover's message, with $v$, fixes a polynomial $\mathsf{h}$ of degree at most $d$ with $\mathcal{L}(\mathsf{h})=v$. The verifier draws $y$, and the new claim is $`(\mathsf{h}(y),\mathsf{h}^{*}(y))`$. The old defect is $`\mathcal{L}(\mathsf{h}+\mathsf{h}^{*})`$, so it is zero if $`\mathsf{h}+\mathsf{h}^{*}`$ is. The same holds for polynomials in several variables, with total degree $d$ and one challenge for each variable.

**(O) Open.** Suppose that $\Phi=\Gamma(\Phi_1,\ldots,\Phi_s)$ for a public function $\Gamma$. The prover sends values $v_i$, and the equation $v=\Gamma(v_1,\ldots,v_s)$ is either checked or, where it has one solution for $v_i$, used to define $v_i$. If no claim $(v_i,\Phi_i)$ has a defect, then $(v,\Phi)$ has none.

**(P) One factor.** This is the example of Section 1, with a further term. Let $\Phi=\mathsf{AB}+\Lambda$ have defect $e$. The prover sends $a$ and the verifier draws $y$. The claim $`(v+ya,\ a\mathsf{B}+y\mathsf{A}+\Lambda)`$ has defect $e+(a+\mathsf{A})(\mathsf{B}+y)$, which is zero for all $y$ only if $a=\mathsf{A}$ and $e=0$.

**(R) Rewrite.** Apply an identity that holds for all tables, or a map of defects that sends only zero to zero. We scale by a nonzero element, square, or pack up to 128 bits $t_i$ as $\sum t_i\mathsf{x}^i$. Most often we *pull back* a claim through a linear map. If $`f(i,\cdot)=M\,W(i,\cdot)`$ for one matrix $M$ over $F$ and all $i$, then $\langle u,\tilde{f}(r,\cdot)\rangle=\langle M^Tu,\tilde{W}(r,\cdot)\rangle$. Constants move into $v$, because $\sum_i\mathrm{eq}(r,i)=1$, and a public term $c(i,\cdot)$ added to $f$ moves there as $\langle u,\tilde{c}(r,\cdot)\rangle$.

**(Z) Pads.** To hide its witness, a prover may send value $i$ under a *pad* $\pi_i(W)$ taken from the committed table. We *read* the value as what was sent plus $\pi_i(W)$. For fixed $W$ this only permutes the possible messages, so rounds stay faithful. Read values may enter $v$, but never $\Phi$. The verifier cannot run a check on them, so the check becomes one more defect, a *residual*. The verifier holds a read value as a public part plus a combination $\langle\lambda,\pi\rangle$ of pads, and moving that combination into $\Phi$ keeps the defect.

Interpolation comes in six main kinds, and Section 4 has two more.

| Kind | $\mathcal{L}(\mathsf{h})$ | $`\mathsf{h}^{*}(Y)`$ | Degree |
| --- | --- | --- | --- |
| sum round | $\mathsf{h}(0)+\mathsf{h}(1)$ | products of 2 or 3 tables, folded on a bit | 2 or 3 |
| eq round | $(1+r)\mathsf{h}(0)+r\mathsf{h}(1)$ | the same for 2 tables, with that bit's factor of $\mathrm{eq}(r,\cdot)$ left out | 2, or 4 on two bits at once, with a variable for each |
| radix round $(m,s)$ | $`\sum_{j<m}\mathsf{a}_j\mathsf{h}(\omega(j))`$ | products of $s$ tables, folded on a digit $`j<m`$ | $s(m-1)$ |
| cross round | coefficient of $Y$ | $`\langle\mathsf{A}_0+Y\mathsf{A}_1,Y\mathsf{B}_0+\mathsf{B}_1\rangle+Y\Lambda`$ | 2 |
| Laurent round | coefficient of $Y^0$ | $\sum_pU_p(1/Y)S_p(Y)$, with degrees below 128 | 254, after scaling by $Y^{127}$ |
| skip round | $`\sum_{j<128}\mathsf{h}(\omega(j))`$ | products of 3 tables, folded on a digit $`j<128`$ | 381 |

Eq rounds on all the bits of $i$ *renew* the point $r$: they turn $\sum_i\mathrm{eq}(r,i)f(i)f'(i)$ into $\tilde{f}(y)\tilde{f}'(y)$, and $\tilde{f}(r)$ into $\tilde{f}(y)$, and we then call the new point $r$ again. A cross round halves the length of an inner product. A Laurent round folds 128 entries at once, and rejects $y=0$.

A digit is folded by the Lagrange polynomials $L_j(Y)$ of the points $\omega(j)$. In a radix round, the $`\mathsf{a}_j`$ are nonzero constants with sum 1, and one public table is folded by $`L_j/\mathsf{a}_j`$ to cancel them. So $\mathcal{L}(1)=1$ in radix rounds, as in eq rounds, and a term that does not depend on the variable passes through unchanged.

In a skip round, $\mathcal{L}$ is simply the coefficient of $`X_{127}`$. Indeed, $X_i$ vanishes on the 128 points for $i\ge 128$, and for $\mathsf{h}$ of degree at most 127, Lagrange's formula gives $`\sum\mathsf{h}(\omega(j))/\sigma'_7`$ as the coefficient of $X^{127}$.

### What the opening tests supply

The batch, block and history proofs use Theorem 1 of [the folded opening test](folded-tower-openings.md). A table of $2^R$ polynomials is committed by *columns*, each holding their values at one point. In the block proof, the prover also sends the *values* of the table's multilinear extension at random *samples*, and their *slopes* before each fold. Then $R$ rounds of $\Pi$, the *folds*, reduce the table to one polynomial, which further levels of the test open in turn.

If each level's sizes suit one of that theorem's three *ways*, every prefix has a bad set, and an extractor maps every accepted transcript with no bad challenge to a witness. A round of $\Pi$ keeps its density, multiplied by the number of candidate tables that the theorem must follow, which is 33 for the history proof and 1 otherwise. Folds gain a further term. By Section 6 of that page, with grinding counted, the rounds of the levels have error at most $2^{-132}$ in the batch and block proofs and $2^{-140}$ in the history proof.

The wallet proofs use Theorems 1(b), 2 and 3 of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md). Fix $n_0$ points of a subfield $B\subset K$. The prover commits to $w$ functions $`\mathsf{U}_i`$ from these points to $B$, honestly polynomials of degree below $k$, and to an offset $`\mathsf{U}_{*}`$ with values in $K$.

1. The verifier draws uniform *seeds* $\xi_j,\alpha_j\in K$, which define multipliers $`z_i=\sum_{j\le r_0}\xi_j\alpha_j^iX_j`$. The prover sends a *response* $g$ of degree below $k+r_0$, honestly $`\mathsf{U}_{*}+\sum z_i\mathsf{U}_i`$.
2. An inner protocol $\Pi_0$ runs, and ends with the prover sending a polynomial $h$ of degree below $H$.
3. The verifier draws $\zeta$. The prover sends a second combination $g_2$ of the $`\mathsf{U}_i`$, of degree below $k_2$, which ties $h$ to them.
4. The verifier opens the columns at $t_0$ points, and tests $g$ and $g_2$ at each.

Let $r_0\ge 1$ and $n_1\ge k+3r_0$. The bad seeds have density at most

```math
(w/\lvert K\rvert)^{r_0+1}\binom{n_0}{k+2r_0+1}\Big/\binom{n_1-r_0-1}{k+r_0}.
```

For all other seeds, if $g$ passes its test on at least $n_1$ points, then $`D\mathsf{U}_i=P_i`$ there, for polynomials with $D\ne 0$, $\deg D\le r_0$ and $`\deg P_i<k+r_0`$. The fractions $P_i/D$ are unique, so $g$ singles out one table before $\Pi_0$ begins. The challenge $\zeta$ has at most $H+r_0-1$ bad values, and the points have error at most $((\max(n_1,k_2+r_0)-1)/n_0)^{t_0}$.

## 3. Working with bits

The circuits are about bits, while the challenges lie in a 128-bit field. Three lemmas let the prover commit to many bits at once, multiply four at once, and leave most of BLAKE3's carries uncommitted.

### From bits to symbols

A committed table holds *symbols*, elements of $B=\mathrm{GF}(2^n)\subset F$, with $n=16$ in the wallet proofs and $n=32$ elsewhere. Symbol $J$ is $`\mathsf{f}_J=\sum_{c<n}\mathsf{e}_cW_{J,c}`$, for bits $`W_{J,c}`$ and a fixed $`\mathbb{F}_2`$-basis $`(\mathsf{e}_c)`$. So every table over $B$ is a table of bits, and no constraint has to check that they are bits.

An inner protocol reaches claims on the bits, and the opening test needs a claim on the symbols. Combining the claims with weights $`\mathsf{e}_c`$ is not enough. Take $n=2$, with basis $1,\mathsf{e}$, where $\mathsf{e}^2+\mathsf{e}=1$. The two defects lie in $F$, so a cheater can choose $\delta_0=\mathsf{e}\delta_1$ and make $\delta_0+\mathsf{e}\delta_1$ vanish. But squaring fixes bits, so we may square the claims and combine them again. This time the defect is $\delta_0^2+\mathsf{e}\delta_1^2=\delta_1^2$, and the error shows.

**Lemma 2 (ring switch).** Replacing the claims $`(s_c,\sum_Jw_JW_{J,c})`$, for $`c<n`$, by the claims $`(\sum_c\mathsf{e}_cs_c^{2^j},\ \sum_Jw_J^{2^j}\mathsf{f}_J)`$, for $`j<n`$, is a rewrite.

*Proof.* Let $\delta_c$ be the old defects. Squaring is additive and fixes bits, so the new defects are $`\sum_c\mathsf{e}_c\delta_c^{2^j}`$. If all of them vanish, taking $2^j$-th roots gives $`\sum_c\mathsf{e}_c^{2^{n-j}}\delta_c=0`$ for every $j$. The matrix $`(\mathsf{e}_c^{2^i})_{i,c<n}`$ is invertible, because a relation among its rows would be an additive polynomial of degree below $2^n$ that vanishes on all of $B$. So every $\delta_c$ is zero. ∎

### Four AND gates in one product

Keccak's only nonlinear step, $\chi$, sends three neighboring bits to $u+(u'+1)u''$. We can pack four bits into a byte so that one product in $\mathrm{GF}(2^8)$ holds four such results, and recover each with the trace $`\mathrm{Tr}(a)=\sum_{j<8}a^{2^j}`$. A claim on the bits then splits into eight claims on the bytes, one for each term of the trace.

**Lemma 3 (four bits to a byte).** Let $`\phi_{\iota},\psi_{\iota}\in\mathrm{GF}(2^8)`$, for $`\iota<4`$, satisfy $`\sum\phi_{\iota}=1`$ and $`\mathrm{Tr}(\psi_{\iota}\phi_k\phi_l)=[\iota=k=l]`$. Put $`\phi(u)=\sum u_{\iota}\phi_{\iota}`$. For $`u_J,u'_J,u''_J\in\mathbb{F}_2^4`$ and weights $`w_J,\tau_{\iota}\in F`$, let $`\chi_J=\phi(u_J)+(\phi(u'_J)+1)\phi(u''_J)`$ and

```math
\Phi=\sum_{J,\iota}w_J\tau_{\iota}\,(u_J+(u'_J+1)u''_J)_{\iota},\qquad\Phi_j=\Big(\sum_{\iota}\tau_{\iota}^{2^j}\psi_{\iota}\Big)\sum_Jw_J^{2^j}\chi_J.
```

Then $`\Phi^{128}=\sum_{j<8}\Phi_j^{2^{7-j}}`$.

*Proof.* We have $`\mathrm{Tr}(\psi_{\iota}\phi(u)\phi(u'))=u_{\iota}u'_{\iota}`$ and $\phi(1,1,1,1)=1$, so $`\mathrm{Tr}(\psi_{\iota}\chi_J)`$ is the bit that $\Phi$ weighs by $`w_J\tau_{\iota}`$. The right side is $`\sum w_J^{128}\tau_{\iota}^{128}\sum_j(\psi_{\iota}\chi_J)^{2^{7-j}}`$, and its inner sum is that trace. ∎

Such elements exist. Modulo the AES polynomial 0x11b, [a short search](../../code/short-proofs/tower-inner-protocols/toy_batch.py) finds the ones that we use, $\phi=(2, 16, 77, 94)$ and $\psi=(147, 138, 218, 126)$.

### BLAKE3 in four planes

BLAKE3's state map uses XOR, 336 additions modulo $2^{32}$, and rotations by 16, 12, 8 and 7. Three of these rotations are by multiples of 4. So let *plane* $`l<4`$ hold the bit positions congruent to $l$ modulo 4. Only two things ever leave a plane, a carry and a rotation by 7, and both move up by exactly one plane, modulo 4. If the prover commits to what enters plane 0, then planes 1, 2 and 3 follow in turn, and it remains to check that what leaves plane 3 is what was committed.

In detail, the *wires* are the carries $`\mathsf{c}_i`$ into each bit $i$ of each adder, with $`\mathsf{c}_0=0`$, and the bits of the 56 words that result from a rotation by 7. A sum bit is $`a_i+b_i+\mathsf{c}_i`$. So every bit of plane $l$ is a *form* of that plane, an XOR of its inputs and wires. The *gate* of a wire at position $i+1$ is the value that it ought to have. For a carry, with $`i<31`$, this is $`(a_i+\mathsf{c}_i)(b_i+\mathsf{c}_i)+\mathsf{c}_i`$. For a rotated bit it is bit $i+8$ of the word before rotation, with indices modulo 32. Either way, the gate is $\mathsf{AB}+\mathsf{C}$ for forms of the plane of $i$.

The prover commits to the inputs, the outputs and the wires of plane 0. These are 2,800 wires, where committing to every carry would take 10,416. (In the block proof, 32 of them are output bits.) The wires of the other planes are *defined* by their gates.

*Layer* $l$ is a table $T_l$ whose entries have the shape $\mathsf{AB}+\mathsf{C}$. For $`l<3`$ it holds the gates that read plane $l$. Layer 3 holds the *closing constraints*, each a gate plus its committed wire. At its *check positions*, layer $l$ also holds constraints on wires of plane $l$ and committed bits. Among these are the *output constraints*, each an output bit plus the form that it should equal.

**Lemma 4 (planes).** All closing and output constraints hold if and only if the outputs and the committed wires are the true ones.

*Proof.* Under the closing constraints, every wire equals its gate. The planes depend on each other in a circle, but BLAKE3's operations do not, so we go through those in order. If the operands of an adder are true, then $`\mathsf{c}_0=0`$ and $`\mathsf{c}_{i+1}=\mathrm{maj}(a_i,b_i,\mathsf{c}_i)`$ make its carries and its sum true. Bit $i+1$ of a word rotated right by 7 is bit $i+8$ of the word, so rotations are true too. Every form then has its true value, and the output constraints make the outputs true. Conversely, true wires equal their gates, and true outputs equal their forms. ∎

## 4. The wallet proofs

A wallet proof's table is cut into a few thousand *blocks*, each with room for one BLAKE3 call. The inner protocol starts from a random combination of the constraints in layer 3, and walks it down to the committed bits, picking up the other constraints on the way. It then switches from bits to symbols, and folds the claim until it concerns a vector short enough to send.

**The table.** Here $B=\mathrm{GF}(2^{16})$ and $`\mathsf{e}_c=\beta_c`$. The prover commits to $2m_0+20$ polynomials $`f_i=\sum_{n<k}f_i[n]X_n`$, where $(m_0,k)$ is $(312,1296)$ for V and $(288,1392)$ for S. Their first 32 coefficients are *masks*, random values that serve only for hiding. For $n\ge 32$ and $`\iota<2`$, block $I=2(n-32)+\iota$ consists of the symbols $`\mathsf{f}(I,m)=f_{m_0\iota+m}[n]`$, for $`m<m_0`$.

That leaves twenty polynomials. Four are masks, and count as $\mathsf{f}(I,m_0+j)$ for even $I$. Every other $\mathsf{f}(I,m)$ with $`I<2^{12}`$ and $`m<320`$ is zero. Two groups of eight give vectors $\mathsf{p},\mathsf{m}\in F^k$, with entries $`\sum_{j<8}\mathsf{x}^jf_{i+j}[n]`$, and the pads are distinct entries of $\mathsf{p}$. Here and in the block proof, columns are stored salted and read through a matrix, the *column key*. It is sent before the first challenge, so it changes no error (Section 5 of [the folded opening test](folded-tower-openings.md)).

**The relation.** A block holds 78 words of 64 bits in V, and 72 in S. Of these, 44 hold the call's committed wires, and the rest its inputs, its outputs and free words. Each layer has 4,096 positions $p=64p_1+p_0$. Apart from the glue below, their forms do not depend on $I$. No form has a constant term, since BLAKE3's IV is multiplied by a committed bit. There are three kinds of constraint.

- (i) *Within a block.* The entries $T_3(I,p)$ with $`p_1<62`$ vanish, as do the $T_l(I,p)$ at check positions for $`l<3`$. These are the constraints of Lemma 4, with selectors, a 64-bit adder and an AND.
- (ii) *Glue between blocks.* These are equations in $K[Y]/(\Upsilon)$, where $\Upsilon=Y^3+Y+1$. Their forms are combinations of words $\hat{w}$ from any blocks, with coefficients in $`K[Y]_{<3}`$. Every $I$ has sixteen, in the same layout: four sums of eight terms $\mathsf{AB}+\mathsf{C}$, and twelve single terms.
- (iii) *The statement.* Eight words of block 0 equal public words: 1, the 32-byte statement, a number for the type of proof, 0 and 0.

The protocol $\Pi_0$ consists of steps 1 to 4, and follows the response $g$. Through step 3, every value sent carries a pad, except $a$ and the $s_c$. In all the protocols, a number in square brackets after a challenge or a round is the degree of that round.

**Step 1 (weigh the constraints).** The verifier draws $r\in F^{12}$, $\vartheta\in F^6$ and $\vartheta'$, in three rounds [8, 8, 3]. For $`p_1<62`$, position $p$ gets the weight $U_3(p)=\vartheta^{p_1}\mathsf{x}^{p_0}$. The terms of glue constraint $j$ sit in $T_3$ at $p_1=62$, with weight $\vartheta'\vartheta^j$, and all other weights are zero. For a witness, the weighted sum $\Sigma(Y)=\sum_I\mathrm{eq}(r,I)\langle U_3,T_3(I)\rangle$ is a multiple of $\Upsilon$. The prover sends the quotient $Q_0+Q_1Y$, and the verifier draws $\eta$ [4]. From now on glue forms are evaluated at $Y=\eta$, and $v=\Upsilon(\eta)(Q_0+\eta Q_1)$.

**Step 2 (descend the layers).** For $l=3,\ldots,0$, the claim is

```math
v=\sum_I\mathrm{eq}(r,I)\big[\langle U_l,T_l(I)\rangle+\langle u,W(I)\rangle\big]+\langle\lambda,\mathsf{p}\rangle.
```

The weights $u$ on the committed bits start at zero, and $\lambda$ collects the weights on pads. Six eq rounds on two bits each [4] renew $r$. We put a pad in the folded $\mathsf{A}$ at $p=4095$, where $U_l$, $\mathsf{B}$ and $\mathsf{C}$ vanish. Six radix rounds $(4,3)$ [9] then fold the forms over $p$, by weights $\mathsf{E}(p)$, and leave $\bar{U}(\bar{\mathsf{A}}\bar{\mathsf{B}}+\bar{\mathsf{C}})$ as the first term.

The prover sends $a$, the verifier draws $\gamma_0,\ldots,\gamma_5$ [4 at $l=3$, otherwise 1], and we apply (P) with $\gamma_0$. The claim is now linear in the forms, so it pulls back to $W$, the pad and, if $l>0$, the layer $`T_{l-1}`$. That layer's own constraints join here: we add $\gamma_1\mathsf{E}(p)$ to $`U_{l-1}`$ at its check positions.

At $l=3$ we also add $\gamma_2(\gamma_3,\gamma_4,\gamma_5)^i$ times constraint $i$ of (iii). These and the glue give a term $\sum G(I,j)\hat{w}(I,j)$, whose public weights $G$ vary from block to block. To fit it in, the verifier rejects if any $`r_j\in\{0,1\}`$, and puts $G(I,j)\hat{w}(I,j)/\mathrm{eq}(r,I)$ in the bracket of layer 2. After that layer's eq rounds, the term joins $u$.

**Step 3 (from bits to symbols).** Now $`v=\sum_{m,c}u(m,c)\tilde{W}(r;m,c)+\langle\lambda,\mathsf{p}\rangle`$, with $u=0$ on masks. One radix round $(5,2)$ [8] and three $(4,2)$ [6] fold $m$, by weights $R(m)$, and leave $`\sum_c\bar{u}_cS_c`$ as the first term. The prover sends values $s_c$ for the $S_c$, $`c<16`$, and the verifier draws new $\gamma_0,\ldots,\gamma_7$ [2]. With $`\varsigma_j=\gamma_{j\bmod 4}\gamma_{4+\lfloor j/4\rfloor}`$, it adds $`\sum\bar{u}_cs_c+\sum_j\varsigma_j\sum_c\mathsf{e}_cs_c^{2^j}`$ to $v$. Pads aside, the claim is now on

```math
\sum_{j,m}\varsigma_jR(m)^{2^j}\sum_I\mathrm{eq}(r,I)^{2^j}\mathsf{f}(I,m).
```

Four radix rounds as before fold $m$ again, and one $(2,2)$ [2] folds $\iota$. This leaves $v=\langle\alpha,\mathsf{d}\rangle+\langle\lambda,\mathsf{p}\rangle$, where $\alpha$ is public and $\mathsf{d}\in F^k$ is a combination of the $f_i$.

**Step 4 (one short vector).** The sum of these two inner products is the coefficient of $Y$ in $`\langle\lambda+Y\alpha,\ \mathsf{d}+Y\mathsf{p}+Y^2\mathsf{m}\rangle`$. The prover sends the other three coefficients, and the verifier draws $b$ [3]. What remains is one inner product with $y=\mathsf{d}+b\mathsf{p}+b^2\mathsf{m}$, which we write as $`\sum y'_if_i`$. Two radix rounds $(4,2)$ [6] fold $n\bmod 16$, by weights $`y''_j`$. For $`n<k/16`$ the prover sends $h_n$, honestly $`\sum_jy''_jy[16n+j]`$, and the verifier checks the claim on $h$.

**Step 5 (the opening).** It remains to tie $h$ to the commitment, whose column at $x$ holds the $`\mathsf{U}_i(x)`$, honestly $f_i(x)$, and $`\mathsf{U}_{*}(x)`$. Sending all of $y$ would cost $8k$ symbols. Instead we write the weights as short polynomials over $B$, so that $h$ and $g_2$ together cost only $3k/2+127$.

The verifier draws $\zeta$, and rejects if $\zeta\in K$. For $t\in F$, let $`[t]\in B[Y]_{<8}`$ be the polynomial with value $t$ at $\zeta$. (Where $[t]$ is supplied as a hint, it has a check of its own.) Every polynomial splits into sixteen components, $`f=\sum_{j<16}X_j\cdot f_{(j)}(\sigma_4)`$. Put $`\Psi(f)=f_{(15)}(\zeta)`$, and let $`(X_j^{*})`$ be the basis dual to $`(X_j)_{j<16}`$ under the pairing $\Psi(ff')$. The prover sends $g_2$ over $B$, honestly $\sum M_if_i$ with $`M_i=\sum_jX_j^{*}\cdot[y'_iy''_j]\,(\sigma_4)`$. The verifier checks that $\Psi(g_2)=\sum h_nX_n(\zeta)$.

It then draws points $`x_1,\ldots,x_{25}`$, one from each of 25 equal parts of the domain, and in the same round an independent $\gamma$. At each point it computes $`\mathsf{S}(x)=\big[\sum_jy''_jX_j^{*}(x)\cdot\sum_iy'_i\mathsf{U}_i(x)\big]\,(\sigma_4(x))`$, the value that $g_2$ should have. The tests of $g$ and $g_2$ at all the points are merged into the claim

```math
0=\sum_s\gamma^s\Big[\mathsf{U}_{*}+\mathsf{xS}+\sum_n(g+\mathsf{x}g_2)[n]\,X_n+\sum_iz_i\mathsf{U}_i\Big]\,(x_s).
```

Five radix rounds $(4,2)$ [6] fold $n$ and $i$ modulo 1,024, with $`\mathsf{U}_{*}+\mathsf{xS}`$ passing through, and the verifier checks what is left.

The test has $n_0=51{,}200$, $t_0=25$, $H=k/16$ and $k_2=k+127$. The pair $(n_1,r_0)$ is $(1878,176)$ for V and $(1985,186)$ for S. The seeds have no grinding bits, the points have 13 for V and 15 for S, and Appendix A lists those of the other rounds.

**Theorem 1 (wallet proofs).** The protocol $\Pi_0$ is sound for tables, with the degrees in brackets. With Theorems 1(b), 2 and 3 of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), each wallet proof has bad sets of density at most $2^{-132}$, and an extractor that maps each accepted transcript with no bad challenge to a witness.

*Proof.* In step 1, pack the bits of $T_3$ by (R), and take the three coordinates of each glue constraint as defects. The polynomial $\Sigma(Y)$ has degree at most 4. Its remainder modulo $\Upsilon$ merges these defects with the weights $\mathrm{eq}(r,I)\vartheta^{p_1}$ and $\mathrm{eq}(r,I)\vartheta'\vartheta^j$, which are linearly independent and of degree at most 1 in each challenge. This is (M), up to eight challenges at a time. The round of $\eta$ is (I), with the remainder as $\mathcal{L}$.

In step 2, the eq and radix rounds are (I), and the pad changes no term of the sum. The constraints at the check positions of layer $l-1$ ride through layer $l$, at degrees 2 and 3, and become one defect $\rho$. Let $e$ be the claim's defect before $a$ is sent, and $e_i$ the defects of (iii), which appear only at $l=3$. The new defect is

```math
e+(a+\bar{\mathsf{A}})(\bar{U}\bar{\mathsf{B}}+\gamma_0)+\gamma_1\rho+\gamma_2\sum(\gamma_3,\gamma_4,\gamma_5)^ie_i.
```

If this polynomial is zero, its coefficients show that $a+\bar{\mathsf{A}}$, $\rho$ and the $e_i$ are zero, and then so is $e$. The glue term suits eq rounds because it is a product of two tables in $I$, and it can join $u$ because $\hat{w}$ is linear in the bits.

In step 3, put $\delta_c=s_c+S_c$. After the $s_c$, the defect is $`e+\sum\bar{u}_c\delta_c+\sum\varsigma_j\sum_c\mathsf{e}_c\delta_c^{2^j}`$. If this polynomial is zero, then (M) and Lemma 2 give $\delta_c=0$, and so $e=0$. All other rounds of $\Pi_0$ are (I), so Lemma 1 applies.

*Which table?* The response $g$ fixes fractions $P_i/D$ rather than polynomials, so we must choose the table $W$ to follow. Since $`\sigma_{j+4}=\sigma_j\circ\sigma_4`$, we have $`X_{16n+j}=X_j\cdot X_n(\sigma_4)`$. So $h=\sum h_nX_n(Y)$ is honestly $`\sum y'_iy''_j(f_i)_{(j)}`$, which is the setting of Section 5 of the polynomial-multiplier test. There the fractions have components $`\varphi_{i,j}\in B(Y)`$, and we take for $W$ their polynomial parts modulo $Y^{k/16}$. This map is $F$-linear and fixes $h$, so $`h=\sum y'_iy''_j\varphi_{i,j}`$ would make the last claim true for $W$. If that claim is false, the two sides therefore differ, and the test's Theorem 3 applies in its dual form, which compares $g_2$ with $`\sum M_i\mathsf{U}_i`$.

The verifier does make that comparison. Since $\zeta\notin K$, we have $B(\zeta)=F$, so $[\cdot]$ is a well-defined $B$-linear map. The values $`X_j^{*}(x)`$ and $`\mathsf{U}_i(x)`$ lie in $B$, and hence $`\mathsf{S}=\sum M_i\mathsf{U}_i`$.

*The points.* Suppose that no challenge so far was bad, the checks hold, and no witness is extracted. Call a tuple of points bad if all 25 pass both tests. The test's Theorem 2 bounds their density. The two tests have defects $e\in K$ and $e'\in B$, and packing them as $e+\mathsf{x}e'$ is a rewrite because $\mathsf{x}\notin K$. So for any other tuple, at most 25 values of $\gamma$ make the claim true, which by independence adds $25/q$ to the round's error before grinding. The last five rounds are (I), on data already fixed.

From the formulas of Section 2, [we compute](../../code/short-proofs/tower-inner-protocols/rounds.py) errors for V and S of at most $2^{-133.9}$ and $2^{-132.4}$ at the seeds, and $2^{-132.1}$ and $2^{-132.2}$ at the points. Every other round has $d\le 2^{\mathsf{g}-4}$ (Appendix A), and so has error at most $2^{-132}$. ∎

An extractor can also use unique decoding in place of the fractions, by the decoder lemma in Appendix A of [the page on the tower's block proof](short-tower-block.md). The dual basis is cheap to compute. A [direct calculation](../../code/short-proofs/tower-inner-protocols/identities.py) gives the Gram matrix $\Psi(X_iX_j)=[i\vee j=15]$, and its inverse acts on each bit of the index as $(y_0,y_1)\mapsto(y_0+y_1,y_0)$.

## 5. The batch proof

A batch proof runs 1,024 *copies* of one program, each verifying a pair of wallet proofs. The program makes Keccak calls and does arithmetic in $F$. The table holds the inputs of the calls and the program's other data, but neither the states inside a call nor the program's sums. So the inner protocol works backward, through five stages of multiplications and then 24 rounds of Keccak, until only claims on committed bits remain.

**The table.** Here $B=\mathrm{GF}(2^{32})$. The bits are $\mathrm{In}(i,m,\ell,z)$, for copy $`i<2^{10}`$, *slot* $`m<64\cdot 23`$, 64-bit *lane* $`\ell<32`$ and position $`z<64`$. We read them as zero for $`64\cdot 23\le m<2^{11}`$. A symbol packs the 32 bits that differ in the two low bits of $\ell$ and the three low bits of $z$. The other six bits of $\ell$ and $z$, with one bit of $m$, number the $2^7$ polynomials.

The slots $`m<64\cdot 21`$ are *live*, and hold one call each. There $S_0=\mathrm{In}$ on 25 lanes, and $`S_{l+1}=\chi(\mathsf{L}S_l)+RC_l`$, where $\mathsf{L}$ is the linear part of Keccak's round and $RC_l$ is the round constant. So $`\mathrm{Out}=S_{24}`$ is Keccak-f of the input. In the other slots all $S_l$ are zero. No $S_l$ with $l>0$ is committed.

**The relation.** The program is straight-line, and has three kinds of *wire*. A *view* is an $`\mathbb{F}_2`$-linear map from lanes of In and Out to $F$. A statement wire is a value from the copy's statement. A *sum* adds up a constant, multiples of earlier wires, and products $ww'$ of two earlier wires. There are fewer than $2^{14}$ constraints, each saying that a wire, or a view plus a constant, is zero.

A *schedule* gives the order in which the sums are undone. For each stage $l=5,\ldots,0$, it lists sums to *expand* into their definitions, and then products $uw$ to *open*, grouped by the factor $u$. Stage 0 opens none. Call a wire *weighted* if a constraint or an expanded sum names it, as a term or as a factor of a product. We require three things of the schedule, and the mechanical check of Section 10 tests them.

- Each weighted sum is expanded once, after all the sums and openings that name it.
- Each product of an expanded sum is opened once, after that expansion, and nothing else is opened.
- The schedule ends with a list of the remaining weighted wires, the views and statement wires, each exactly once.

The protocol $\Pi$ begins after the commitment's root and the statement.

**Step 1 (weigh the constraints).** The verifier draws $r\in F^{10}$ and $\vartheta\in F^{14}$ [24]. Constraint $j$ gets weight $\vartheta^j$, and $v=0$. From stage to stage, the claim keeps the shape

```math
v=\sum_i\mathrm{eq}(r,i)\Big[\sum o(w)w(i)+\sum o(w,w')w(i)w'(i)\Big],
```

with public weights $o$ on the unexpanded wires and the unopened products.

**Step 2 (undo the products).** Each stage $l=5,\ldots,1$ expands its sums and runs ten eq rounds [2]. These treat a product that is to be opened as two tables, and every other term as one. They leave $`\sum_u\mathsf{A}_u\mathsf{B}_u+\Lambda`$, where $`\mathsf{A}_u=\tilde{u}(r)`$, $`\mathsf{B}_u=\sum_wo(u,w)\tilde{w}(r)`$, and $\Lambda$ holds the other terms. Between 11 and 13 cross rounds [2], with challenges $y$, halve the sum down to one product $\mathsf{AB}$, and (P) [1] makes it linear. The verifier divides the claim by $\prod y$, rejecting if that is zero, and adds the weights of $\mathsf{A}$ and $\mathsf{B}$ to $o$.

**Step 3 (separate inputs from outputs).** Expand the sums of stage 0. Move constants and the listed statement wires into $v$, and rewrite the listed views as weights on the bits of In and Out. Eleven sum rounds [2] fold $m$. The claim is now on $`\langle U_0,\overline{\mathrm{In}}\rangle+\langle U,\bar{S}_{24}\rangle`$, where a bar marks a table folded over $(i,m)$, and the inner products run over $(\ell,z)$. The prover sends $v_0$ for the first term, and $v+v_0$ is the claim on the second.

**Step 4 (undo Keccak).** For each layer $l=23,\ldots,0$, we turn a claim on $`\langle U,\bar{S}_{l+1}\rangle`$ into one on $`\bar{S}_l`$. Split the bits of $(i,m)$ into $(n,j,\iota)$, with 12, 7 and 2 bits, so that $n$ tells whether a slot is live. Then $`\bar{S}=\sum\mathrm{eq}(r,n)\,\eta_j\tau_{\iota}S`$, where the weights $\eta$ and $\tau$ each sum to 1, and at first are eq weights.

- (a) A Laurent round on 15 groups of one or two lanes, with challenge $t$ [254], replaces $U$ by weights $`\kappa_{\ell}t^z`$. Move $RC_l$, on live slots, into $v$.
- (b) Pack the four bits indexed by $\iota$ into a byte, as in Lemma 3. The prover sends $`\mathsf{v}_0,\ldots,\mathsf{v}_6`$, and $`v^{128}=\sum\mathsf{v}_k^{2^{7-k}}`$ defines $`\mathsf{v}_7`$. The verifier draws $\gamma$ [7] and sets $`v=\sum\gamma^k\mathsf{v}_k`$.
- (c) A skip round folds $j$, with a challenge $\zeta$ [381] that is rejected if $\sigma_7(\zeta)=0$. Then 18 sum rounds [3] fold $n$ and $z$, to a new point $(r,\rho)$.
- (d) The prover sends the folded inputs $`b_{\ell}`$ of $\chi$, for $`\ell<25`$. The verifier checks $`v=\sum\bar{\kappa}_{\ell}(b_{\ell}+(b_{\ell'}+1)b_{\ell''})`$, where $`\bar{\kappa}_{\ell}`$ is the folded weight and $\ell',\ell''$ are the neighbors of $\ell$ in $\chi$. It draws $\alpha$ [24].
- (e) Put $`v=\sum\alpha^{\ell}b_{\ell}`$, $U=\mathsf{L}^T(\alpha^{\ell}\mathrm{eq}(\rho,z))$, $\eta_j=L_j(\zeta)$ and $`\tau_{\iota}=\phi_{\iota}`$.

No round folds $\iota$, because one layer's packing serves as the next layer's weights $\tau$. The last layer leaves a claim on the inputs of the live slots, with value $v_1$ and weights $U_1$.

**Step 5 (end batching).** The block proof reuses this step, so we give it for claims $`(v_k,\langle U_k,\bar{W}_k\rangle)`$, $k=0,\ldots,\mathsf{k}$, where each $`\bar{W}_k`$ is the table folded down to $(\ell,z)$. Here $\mathsf{k}=1$.

The verifier draws $\mu$ [$`\mathsf{k}`$], and eleven sum rounds [2] on $\sum\mu^kv_k$ lead to a point $\xi$. The prover sends the value $a_k$ of each $`\bar{W}_k`$ there. The verifier checks $`v=\sum\mu^k\tilde{U}_k(\xi)a_k`$ and draws $\mu'$ [$`\mathsf{k}`$]. The prover then sends $s_c$, for $`c<32`$. With $\xi'$ the five coordinates of $\xi$ inside a symbol, the verifier checks $\sum\mu^{\prime k}a_k=\sum\mathrm{eq}(\xi',c)s_c$. It draws $\varsigma\in F^{32}$ [1] and sets $`v=\sum_{j<32}\varsigma_j\sum_c\mathsf{e}_cs_c^{2^j}`$. This is a linear claim on the symbols, and seven sum rounds [2] on it are the folds of the opening test.

**Theorem 2 (batch proof).** For a schedule that passes the three tests, $\Pi$ is sound for tables. With Theorem 1 of [the folded opening test](folded-tower-openings.md), the batch proof has bad sets of density at most $2^{-132}$, and an extractor that maps each accepted transcript with no bad challenge to a witness.

*Proof.* Step 1 is (M), and expanding is (R). Step 2 is (I) and (P), and we must check that it keeps the claim's shape. An unopened product counts as one table, so $\Lambda$ has that shape at the new $r$. Each cross round multiplies $\Lambda$ by $y$, and the division restores it. By the schedule, $\mathsf{A}$ and $\mathsf{B}$ are linear in wires that are not yet expanded. After the last expansion, only views and statement wires remain. Step 3 is (I) and then (O), and the defect of $v_0$ waits in $E$ until step 5.

In step 4(a), a pair of lanes is the polynomial $`\sum_z(S_{\ell,z}+Y^{64}S_{\ell+1,z})Y^z`$, and likewise for $U$, so the constant term is $\langle U,\bar{S}\rangle$. Part (b) raises the claim to the power 128 by (R), opens it by (O) and Lemma 3, and merges by (M). The lemma is applied to $\mathsf{L}S_l$, packed over $\iota$, with weights $`\mathrm{eq}(r,n)\eta_j\kappa_{\ell}t^z`$, and slots that are not live add zero. In (c), the weight and both factors have degree at most 127 in $j$ and 1 in each bit, and the summand 1 of $\chi$ survives folding because $\sum L_j=1$. Parts (d) and (e) are (O), (M) and a pull-back, since $`b_{\ell}`$ is a claim on $`\sum\mathrm{eq}(r,n)L_j(\zeta)\phi_{\iota}\,\mathrm{eq}(\rho,z)(\mathsf{L}S_l)_{\ell,z}`$.

Step 5 merges and interpolates, opens to the $a_k$ and merges them, opens to the $s_c$, rewrites by Lemma 2, and merges and interpolates once more. So Lemma 1 applies. The opening theorem covers the folds, and every earlier round has $d\le 2^{\mathsf{g}-4}$ (Appendix A). ∎

## 6. The block proof

The block proof runs $2^g$ copies of a program that verifies a batch proof, where $g\le 6$. The statement of each wallet proof below it is an *item*, and a hidden bit says whether it belongs to the block. The proof must show that the chosen items are those on the block's public list. It must also show that each chosen V used a listed *anchor*, the digest of the chain's state against which it was proved.

Trees of products do both jobs. Most messages are padded, so every check is put off as a residual, and all but three of the residuals are proved at once, along with the program's constraints.

**The table.** There are 128 polynomials over $B=\mathrm{GF}(2^{32})$, packed as in Section 5, and one polynomial $P$ over $F$, which supplies pads. We read $P$ as 128 equal polynomials (Section 5 of [the folded opening test](folded-tower-openings.md)), so there are eight folds. Copy $\kappa$ owns some free data and $14\cdot 2^{10}$ BLAKE3 calls, each stored as its chaining value, block, final state and wires of plane 0. The rest of the table is masks, or is never read.

The table is cut into *segments* of 32 lanes of 64 bits, indexed by $(\ell,z)$ as in Section 5. A pair of calls fills four segments. Its inputs and outputs take 40 lanes and are sorted by plane, with planes 1 and 2 in the first segment and planes 0 and 3 in the second. The wires fill the remaining lanes. The free data and the mask of step 5 consist of whole segments.

The program sees a vector of $2^{26}$ entries. Of these, $57\cdot 2^{20}$ are whole segments of its copy: the free data, which [takes](../../code/short-proofs/short-tower-block/run.out) $29\cdot 2^{20}$ bits beside the calls, and the first two segments of each pair of calls, which take $28\cdot 2^{20}$. One entry is 1, and the others are 0. Here a *form* is an $F$-linear combination of the entries, the same for all copies. Each *slot* $`p<2^{20}`$ carries four forms $`\mathsf{A}_p,\mathsf{B}_p,\mathsf{C}_p,\mathsf{D}_p`$.

There are $N=2^{11+g}$ items $i=(\kappa,i')$, even for V and odd for S. Each has a bit $`\mathsf{b}_i`$ and a pair $`\mathsf{s}_i\in F^2`$. An even item also has an anchor $`\mathsf{a}_i\in F^2`$ and a 13-bit index $j_i$. The first slots give access to them. For $`t<4`$, slot $4i'+t$ has $`\mathsf{AB}+\mathsf{C}=\mathsf{b}_i\cdot(\mathsf{s}_i,\mathsf{a}_i)_t`$. For $`t<16`$, the forms $`\mathsf{D}_{16i'+t}`$ are the thirteen bits $`j_{i,t}`$ and then $`0,0,\mathsf{b}_i`$. For an odd item, $`\mathsf{a}_i`$ and these sixteen forms are zero.

**The relation.** The statement is a list of $n\le N$ nonzero pairs $`\mathsf{l}_i`$, with $n$ even, and a table of anchors $\mathsf{T}(j)$, filled up to $2^{13}$ entries with $\mathsf{T}(0)$. It is hashed first, with $n$, $g$ and 32 bytes of context. There are four kinds of constraint.

- (i) *The calls.* The constraints of Lemma 4 hold, where the rest of each call's starting state is a constant of the program.
- (ii) *The program.* A *program constraint* says that $`\mathsf{A}_p\mathsf{B}_p+\mathsf{C}_p`$ sums to zero over a set of slots. These sets are disjoint and avoid $`p<2^{13}`$. Among other things, they make $`\mathsf{s}_i`$ the statement of an S, and a BLAKE3 hash of $`(\mathsf{s}_i,\mathsf{a}_i)`$ that of a V.
- (iii) *The list.* For each parity of $i$, the $`\mathsf{l}_i`$ form the same multiset as the nonzero $`\mathsf{s}_i`$ with $`\mathsf{b}_i=1`$.
- (iv) *The anchors.* For even $i$, $`\mathsf{b}_i(\mathsf{a}_i+\mathsf{T}(j_i))=0`$.

**Products and their pads.** In a tree of products, $`\Theta_k(x)=\Theta_{k+1}(x0)\Theta_{k+1}(x1)`$. A *product layer* takes a claim on $`\tilde{\Theta}_k(c)`$ one level down. First $k$ eq rounds [2] renew $c$, and the prover sends the two factors $a$ and $b$. The verifier checks $v=ab$, draws $c_k$ [1], and sets $v=(1+c_k)a+c_kb$. These moves are (I), (O) and (M).

A residual must be linear in the table, and a product of two padded values is not. So the prover commits to triples $(\pi,\pi',\pi'')$, each with a program constraint $\pi\pi'+\pi''=0$. The two factors go under the pads $\pi$ and $\pi'$. If $\hat{a}$ and $\hat{b}$ are the values as sent, we read the product as $\hat{a}\hat{b}+\hat{a}\pi'+\hat{b}\pi+\pi''$. That is linear in the triple, and equals $(\hat{a}+\pi)(\hat{b}+\pi')=ab$ when the constraint holds.

Steps 1 to 3 take their pads from the $`\mathsf{D}_p`$ with $p\ge 2^{15}$. These include 28 triples, and each of the $8+\log_2N$ products uses a fresh one. From step 4 to the seventh fold, the pads are entries of $P$, except that $a$ and $b$ in step 4, the $s_c$, and the opening test's messages about its samples are sent in the clear.

The protocol $\Pi$ begins after the commitment's root, the samples, their values and their slopes for the first fold.

**Step 1 (descend the layers).** The verifier draws $c\in F^{26+g}$ [$`26+g`$], and the claim is that $`\tilde{T}_3(c)=0`$. Of the bits of an index, $13+g$ name a pair of calls and 13 a position. For each layer $l=3,\ldots,0$:

- (a) Eq rounds [2] lead to a point $(\rho,\rho')$, split in the same way. The prover sends $a,b,a'$ for the layer's folded $\mathsf{A},\mathsf{B},\mathsf{C}$. The verifier checks $v=ab+a'$, draws $\alpha$ [3], and sets $v=a'+\alpha a+\alpha^2b$.
- (b) If $l>0$, we add $\alpha^3$ times the output constraints of layer $l-1$, which are entries of $`T_{l-1}`$, folded at $(\rho,\rho')$. The claim pulls back to $`\langle U,\tilde{W}(\rho)\rangle+\langle U',\tilde{T}_{l-1}(\rho)\rangle`$, with no second term at $l=0$. The constants of the calls' starting states, folded in the same way, move into $v$.
- (c) If $l>0$, the prover sends the second term, 13 sum rounds [2] on it lead to $\rho''$, and the prover sends $v'$. The verifier checks $v=\tilde{U}'(\rho'')v'$. The next layer starts from $v'$ at $c=(\rho,\rho'')$.
- (d) The claim on the first term is set aside as $`v_{2+l}`$. For $`l\in\{1,2\}`$, the weights $U$ lie on the first segment of a pair. For $`l\in\{0,3\}`$ they span all four segments, so two sum rounds [2] come first.

**Step 2 (compare the list).** The verifier draws $\gamma_0,\gamma_1,\delta$ [$`N`$]. A star packs a pair, as in $`\mathsf{s}^{*}=\mathsf{s}_0+\delta\mathsf{s}_1`$. Take the tree whose leaves are $`\gamma_{i\bmod 2}+\mathsf{b}_i\mathsf{s}_i^{*}`$. An item that is not chosen contributes just $\gamma_0$ or $\gamma_1$, so the root should be

```math
v=(\gamma_0\gamma_1)^{(N-n)/2}\prod_{i<n}(\gamma_{i\bmod 2}+\mathsf{l}_i^{*}).
```

We run $\log_2N$ product layers and move the constants into $v$. This leaves a claim $v_F$ on $`\sum\mathrm{eq}(c,i)\mathsf{b}_i\mathsf{s}_i^{*}`$.

**Step 3 (look up the anchors).** If the anchors are right, a weighted sum of them can be taken either item by item or entry by entry of $\mathsf{T}$. So the prover sends one value $y$, as a claim on both $`\sum\mathrm{eq}(c,i)\mathsf{b}_i\mathsf{a}_i^{*}`$ and $`\langle\mathsf{T}^{*},M\rangle`$, where

```math
M(j)=\sum_{i\ \mathrm{even}}\mathrm{eq}(c,i)\mathsf{b}_i[j_i=j].
```

For the second claim, 13 sum rounds [2] lead to $\rho$, the prover sends $w$ for $\tilde{M}(\rho)$, and the verifier checks $`v=\tilde{\mathsf{T}}^{*}(\rho)w`$. Four product layers then descend from $(c,w)$ to the leaves $`\eta_t+\mathsf{D}_{16i'+t}`$, where $`\eta=(1+\rho_0,\ldots,1+\rho_{12},1,1,0)`$. Moving the constants leaves a claim $v_I$ on $\tilde{\mathsf{D}}$ at one point.

**Step 4 (prove the program and the residuals).** The prover sends $v_2,\ldots,v_5$ again, now under pads from $P$, and the differences become residuals. Let $e_1(\kappa),\ldots,e_m(\kappa)$ be all the residuals so far and the defects of $v_F$, of the first claim of $y$, and of $v_I$, read with the pads of copy $\kappa$. Counting step by step, $m=7+\log_2N+5+4+3$, which exceeds the 20 coordinates of $\vartheta$ below and so sets the error.

The verifier draws $\vartheta\in F^{20}$, $r\in F^g$ and $\tau$ [$`g+m`$]. Let $\Omega(p)$ be the sum of $\mathrm{eq}(\vartheta,\cdot)$ over the slots of the program constraint that contains $p$, or zero if there is none. The claim is

```math
0=\sum_{\kappa}\mathrm{eq}(r,\kappa)\Big[\sum_p\Omega(p)(\mathsf{A}_p\mathsf{B}_p+\mathsf{C}_p)(\kappa)+\sum_k\tau^ke_k(\kappa)\Big],
```

which we rewrite as $`v=\sum_{\kappa,p}\Xi\cdot(\mathsf{AB}+\mathsf{C})+\Xi'\mathsf{D}`$, for public tables $\Xi$ and $\Xi'$. After $g+20$ sum rounds [3], the prover sends $a,b,a',a''$ for the four folded forms. The verifier checks $v=\tilde{\Xi}(ab+a')+\tilde{\Xi}'a''$, and draws two challenges [2] whose eq weights merge the four claims. We pull back to the entries, and 15 sum rounds [2] leave a claim $v_0$.

**Step 5 (end batching).** This is step 5 of Section 5 with $\mathsf{k}=5$. Claim 1 is there for hiding: $U_1=0$, $v_1=0$, and $`\bar{W}_1`$ folds a mask. The entry 1 is not committed, so the verifier adds its share of $`\bar{W}_0`$ to $a_0$ in the first check. After the seventh fold it draws $\tau'$ [3], whose powers add the last three residuals to the claim, and the pads become a form on $P$. One more sum round [2] is the eighth fold. Before each fold after the first, the prover sends the slopes at the samples.

**Theorem 3 (block proof).** The protocol $\Pi$ is sound for tables. With Theorem 1 of [the folded opening test](folded-tower-openings.md), the block proof has bad sets of density at most $2^{-132}$, and an extractor that maps each accepted transcript with no bad challenge to a witness.

*Proof.* A cheater may commit to a wrong triple, or to different pads in different copies. So if any copy has a false program constraint, we let $E$ hold the program constraints alone until step 4. Otherwise we read steps 1 to 3 with the pads of copy 0. There $\pi''=\pi\pi'$, so products are read correctly and (Z) applies.

Step 1 begins with (M). In each layer, (a) and (b) are (I), (O), (M) and (R), part (c) is (O), (I) and (O), and the rounds of (d) are (I). The output constraints ride at degree 1. An index that names no call contributes zero, its constants included.

In step 2, take as the defects of (iii) the coefficients of $`v+\prod(\gamma_{i\bmod 2}+\mathsf{b}_i\mathsf{s}_i^{*})`$, a polynomial of degree at most $N$ in $\gamma_0,\gamma_1,\delta$. The factors $`\gamma_{\iota}+\mathsf{s}_0+\delta\mathsf{s}_1`$ are monic of degree 1 in $`\gamma_{\iota}`$, so they are irreducible, and they are distinct for distinct $(\iota,\mathsf{s})$. By unique factorization, the polynomial is zero exactly when (iii) holds.

The constraints (iv) ride at degree 1, on $\delta$ and on the challenges of the last layer of step 2. They become $`\sum_{i\ \mathrm{even}}\mathrm{eq}(c,i)\mathsf{b}_i(\mathsf{a}_i^{*}+\mathsf{T}^{*}(j_i))`$, which is the sum of the two defects of $y$. In the second tree, the sixteen leaves of an even item multiply to $`\mathsf{b}_i\,\mathrm{eq}(\rho,j_i)`$, and an odd item has a zero leaf. So $\tilde{M}(\rho)$ is indeed level $\log_2N$ of that tree, evaluated at $c$.

In step 4, add all program constraints and all $e_k(\kappa)$ to $E$. Their weights $\mathrm{eq}(r,\kappa)\Omega$ and $\mathrm{eq}(r,\kappa)\tau^k$ are linearly independent, because the sets of slots are disjoint, so this is (M). Each $e_k(\kappa)$ is a combination of the pads $`\mathsf{D}_p`$ of copy $\kappa$, plus a part that does not depend on $\kappa$ and leaves the sum because $\sum\mathrm{eq}(r,\kappa)=1$. That part goes into $v$, except for the quantities that $v_F$, $y$ and $v_I$ claim, which are weighted sums over slots. So the rewriting is exact, even if the copies' pads differ. A false $v_k$ leaves a nonzero residual or a false new $v_k$.

The rest is as in Theorem 2. After $\tau'$, the claim is a form on the folded table plus a form on $P$, which is a sum over the last variable, as the eighth fold needs. ∎

## 7. The history proof

Each *line* of the history proof's table can check one note against one past epoch. It derives the note's nullifier for that epoch with BLAKE3, and shows that it falls between two neighbors in the *epoch tree*, a sorted Merkle tree of that epoch's published values. The tree is hashed with 12-round Keccak, the permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)). This section writes out the rounds behind Theorem 7 of [the page on non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md).

Challenges now lie in $F'=K[Y]/(\Upsilon)$, which is a field because $3\nmid 64$, and has $q'=2^{192}$ elements. Sections 2 and 3 hold with $F'$ in place of $F$. The field is so large that the powers of one challenge can do the work of many, and $\Pi$ needs no grinding even at degree $2^{31}$.

**The table.** Here $B=\mathrm{GF}(2^{32})$. The bits are $W(i,m,z)$, for line $`i<2^{12}`$, 64-bit word $`m<416`$ and bit $`z<64`$. We read them as zero for $`416\le m<2^9`$. A symbol packs the 32 bits that differ in the five low bits of $z$. Each line feeds fixed words to Keccak calls $`\iota<16`$, the last of which runs on zero. Their states $S_l(i,\iota)$ are not committed.

**The relation.** A line has 256 positions $p$. Half of them hold 64 constraints $\mathsf{AB}+\mathsf{C}$ on committed bits, one for each $z$, among them BLAKE3's adders. The other half hold up to nine constraints $`\mathsf{A}\mathsf{B}_j+\mathsf{C}_j`$ over $K$, with these forms.

- $\mathsf{A}$ is an XOR of bits.
- $`\mathsf{B}_j`$ is a $K$-linear combination of bits, constants, the statement and the outputs of call $p\bmod 16$, which are read in the same way for all calls.
- $`\mathsf{C}_j`$ is a $K$-linear combination of bits of this line and the next, with zero after the last line.

One of these positions has $\mathsf{A}=0$, and constrains only a sum over all lines plus a public word.

**Step 1 (weigh the constraints).** The verifier draws $\zeta$ [$`3\cdot 2^{20}`$], rejects if $`\zeta\in\{0,1\}`$, and puts $r_b=\zeta^{2^b}$ for $`b<20`$. It weighs $(i,p)$ by $\mathrm{eq}(r,\cdot)$, and $j$ by $Y^{j\bmod 3}\zeta^{2^{20}\lfloor j/3\rfloor}$. It weighs $z$ by a fixed eq vector that is proportional to $\theta^z$, and treats the constraints over $K$ as constant in $z$. A term from the next line is counted in its own line, times the public table $\mathrm{eq}(r,i-1)/\mathrm{eq}(r,i)$, which is 0 at $i=0$. Likewise a summed term is multiplied by $1/\mathrm{eq}(r,i)$.

After 26 eq rounds [2], the prover sends $a$ and $b$ for the folded factors, and the verifier draws $\gamma$ [2]. It adds $ab+\gamma a+\gamma^2b$ to $v$, and the claim pulls back to

```math
v=\sum_{i,\iota}\mathrm{eq}(r,(i,\iota))\big[\langle U,S_{12}(i,\iota)\rangle+\langle u,W(i)\rangle\big].
```

**Step 2 (undo Keccak).** Each of twelve layers begins with 16 eq rounds [2]. Keccak's lanes have coordinates $`x,y<5`$, and we add zero lanes so that $y$ takes six values. Seven radix rounds $(2,3)$ [3], and one $(3,3)$ [6] on the points $0,1,Y\in F'$, fold $z$ and $y$. The prover sends the five folded inputs $b_x$ of $\chi$, and the verifier draws $\gamma$ [5]. It adds $`\sum\bar{U}_x(\chi(b)+\overline{RC})_x+\sum\gamma^{x+1}b_x`$ to $v$, and the claim pulls back through $\mathsf{L}$.

**Step 3 (from bits to symbols).** We pull back to $W$, and 15 sum rounds [2] fold $(m,z)$. The verifier checks $v=\tilde{u}w$, where $w$ is the prover's value for $\tilde{W}(\xi',\xi)$ and $\xi'$ holds the five coordinates inside a symbol. It rejects if any $\xi_b=1$, and divides $\mathrm{eq}(\xi,\cdot)$ by $\prod(1+\xi_b)$, which turns the weights into monomials. The prover sends $s_c$ for $`c<32`$. The verifier checks $w=\prod(1+\xi_b)\sum\mathrm{eq}(\xi',c)s_c$, draws $\varsigma$ [$`2^{31}`$], and sets $`v=\sum_{k<32}\varsigma^{2^k}\sum_c\mathsf{e}_cs_c^{2^k}`$. Seven cross rounds [2] are the folds.

**Theorem 4 (history proof).** The protocol $\Pi$ is sound for tables. With Theorem 1 of [the folded opening test](folded-tower-openings.md), each of its rounds contributes at most $`33\cdot 2^{31}/q'<2^{-155}`$ to a round error. The history proof has bad sets of density at most $2^{-140}$, and an extractor that maps each accepted transcript with no bad challenge to a witness.

*Proof.* Packing constraints over $K$ by $1,Y,Y^2$, and bits by $\theta^z$, is (R). For an index $`J<2^{20}`$ we have $\mathrm{eq}(r,J)=\zeta^J(1+\zeta)^{2^{20}-1-J}$, which has lowest term $\zeta^J$ and degree below $2^{20}$. So all the weights have distinct lowest terms, and are linearly independent, as (M) requires. The summed constraint is a defect that is constant in $i$. Shifting $i$ is (R), and a term times its public table is a product of two tables, which suits eq rounds.

The values $a$ and $b$ need no check. If the defect was $e$, it becomes

```math
e+ab+\bar{\mathsf{A}}\bar{\mathsf{B}}+\gamma(a+\bar{\mathsf{A}})+\gamma^2(b+\bar{\mathsf{B}}).
```

This is (O) and (M), with the check merged in as the constant term, and the $b_x$ work in the same way. The term $\langle u,W\rangle$ has degree 1 in each bit of $i$, and passes through the other rounds because $\mathcal{L}(1)=1$. In step 3 the $s_c$ determine $w$, so it does no harm that $w$ is not hashed. The rest is Lemma 2, (M) and (I). ∎

## 8. Uncommitted wires and real hashes

Theorems 1 to 4 take uniform challenges. When a real hash supplies them, uncommitted wires need care. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in a standard argument of this kind, the GKR protocol with a commitment. Any hash will do, once circuits may be a little deeper than the commitment and the hash together. Their circuit computes both, and so knows its own challenge. It can do so because the prover never commits to the wires of that computation. They also turn almost any circuit into an equivalent one with the same flaw (their Theorem 2), and treat universal circuits (their Section 4). [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to instances that a program generates.

All four of our proofs leave wires uncommitted.

| Proof | Left uncommitted | Hashes in its circuit | Its own hash |
| --- | --- | --- | --- |
| wallet | 3 planes of wires | BLAKE3 | SHAKE128 |
| batch | 24 rounds, 5 stages | Keccak-f | BLAKE3 |
| block | 3 planes, 2 trees of products | BLAKE3 | BLAKE2b |
| history | 12 rounds | 12-round Keccak, BLAKE3 | BLAKE3 |

In the ideal model of Section 9, one fact excludes the attack. Circuits are fixed gates that cannot query the random function, even where they contain the code of the real hash, so the bad sets do not depend on it either. For real hashes our theorems do not exclude it. The circuit files are fixed in advance, and by design only the history proof's circuit contains its own hash. But we derive no bound from these facts, and the attack's authors leave the security of countermeasures open.

[Arnon and Yogev](https://eprint.iacr.org/2025/329) add to the Fiat–Shamir transform a proof of work that costs more than the circuit and cannot be solved by a lucky guess. They prove the result secure for three-message protocols with a strong form of round-by-round knowledge soundness, in a model where circuits may query the random oracle. Our formats do not use it, and grinding is not such a proof of work.

Stacking the levels raises a second question. A circuit that verifies a lower proof must contain that proof's hash function, so the hashes cannot all be ideal at once. The wallet proofs' circuits also contain BLAKE3, which the batch proof above them uses, and the history proof's contains 12-round Keccak, the second half of the permutation that the wallet proofs use. Levels that are each sound in the ideal model need not make a sound tower, as Proposition 1 of [the short tower](../recursion/short-proof-tower.md) shows with a contrived batch proof.

Section 5 of that page therefore joins the levels by the random-oracle heuristic, used once for each. It grants the heuristic for the tower's own circuits, on two grounds: they interpret no program, and neither a circuit, on any witness, nor its interactive verifier evaluates its own level's hash on an input with that level's tags, in either direction, or tests such an evaluation when the prover supplies it. The verifiers of Sections 4 to 7 test only equations in a field. These grounds are not known to suffice. For the history proof, the second rests on its constraints, which [fix the counter, length and flags](../../code/sets/pruned-epoch-nonspend/child/slice_check.out) of its one BLAKE3 call off the slice.

The same section then turns to supply integrity, in the sense that nobody opens unspent notes worth more than the shielded pool holds. It adds the classical losses of the four levels, with one history circuit, and two collision terms. The sum reaches 1 at $2^{127.1}$ queries by all parties, against $2^{128.4}$ for one level. Its terms come from four ideal models, so it is a bound in none of them, and it charges nothing for the reductions' time. A sketch that charges this time, with $2^{159}$ bits of memory, leaves 113.3 to 126.9 bits, depending on guessed prices and on whether honest work is capped (Appendix A of [the page on the graded tower](graded-tower-seal.md)).

For supply integrity the heuristic comes close to assuming the conclusion. At success probability 1/2, and counting only hash queries, its four uses and the conclusion imply each other to within 2 bits, under three assumptions in the same appendix. What our theorems add is a bound for each level taken alone, with its hash ideal. In the whole tower, only the block proof's hash can be treated as a black box, since making an upper proof runs the code of the hash below.

## 9. Hash formats

A non-interactive proof hashes its transcript by a chain of calls, and in this section a *step* is one of those calls. To extract a witness, we look at the record of hash queries. Start at the step that draws a challenge, and follow the digests in its input back along the chain and down the Merkle trees. This reveals the prefix that the challenge answers, and so its bad set. The reading can fail if two queries return the same digest, or if a query returns a digest that an older one has already used as input. The prover might then settle its table after seeing the challenge.

How likely is that? A BLAKE3 query has three 32-byte input fields and a digest of its own, so at first sight it rules out four digests for each later query. If every input is tagged with its position in a proof, one is enough: its own digest if the newcomer has the same position, and otherwise the field, if any, that is meant for the newcomer's position. After $c$ queries, the reading has then failed with probability at most $c^2p/2$, where $p=2^{-256}$. But our tags are incomplete. The batch proof's chains are not numbered, and a step of a wallet proof does not show whether it belongs to V or to S.

So we let a query inherit its position. Suppose that it hashes a chaining value $h$ with a message. If a step with digest $h$ is on record and has a position, the query is the next step, and we know what its fields mean. If not, we never give it a position. It could then matter only if a later query returned $h$, so it still rules out just one digest.

### The model

We use the model of Sections 2 to 4 of [the short tower](../recursion/short-proof-tower.md). A cipher permutes $N$ states under each key. Keccak-f has one key and $N=2^{1600}$, while BLAKE3's key is the message block and $N=2^{512}$. A *slice* $\mathcal{X}$ is an ordered set of inputs (key, state), at most $\nu N$ under each key. On the slice, a uniformly random function $f$ answers. An inverse query gets its least preimage in the slice, if it has one. Fixed code, the *background*, answers everything else. A *game* plays the honest parties, and reaches $f$ only to make proofs, to check them, and to ask for the digest that names a format or a list of statements.

Theorem 1 of that page turns each adversary $\mathcal{A}$ into an adversary $\mathcal{B}$ against an ideal functionality, where a proof passes only along with passing lower proofs or witnesses. After $c$ classical queries by all parties, the probability of an event in the game changes by at most $c(\epsilon+\nu)+c^2p/2$. The theorem has three conditions.

- (i) There are bad sets of density at most $\epsilon$, with an extractor, as in Theorems 1 to 4.
- (ii) A decoder maps each extracted table to witnesses, or to lower proofs that pass the check which the circuit states.
- (iii) None of these, nor the circuit, depends on $f$.

It also needs complete tags, which it calls a *layout*. There each *cell*, an input or a bundle of inputs that are read together, shows its class and names digests of other classes. The classes are ranked. A cell names (T1) only lower classes, and (T2) each at most once, and (T3) the *walks* that follow names down from the roots of one proof name each class at most once. The block proof's format is the example of a layout in Section 3 of that page.

### The other three formats

Their slices contain the calls below. A step hashes data with the *state*, the digest of the step before, and a *squeeze* gives further challenges. The first state is a constant FD of the format, computed off the slice, and different for V and S. The batch proof's statement is the *list* of its 1,024 pairs of wallet statements, which a separate chain hashes. We write cv for BLAKE3's chaining value, and $\mathrm{FD}+x$ for FD with $x$ XORed into its last 8 bytes. An entry gives the kind of call, the rest of its tag in parentheses, and then its input.

| | Wallet proofs | Batch proof | History proof |
| --- | --- | --- | --- |
| call | Keccak-f on 160 bytes, the tag, 0x9f and 32 zero bytes, which is SHAKE128 of 167 bytes | BLAKE3 on a 32-byte cv and a 64-byte block, with length 64, flags 27 and the tag as counter | as in the batch proof |
| tag | kind, number, index | kind, subkind, a constant of its own | index, kind, level, $b$, 0x332 |
| $\nu$ at most | $2^{-264}$ | $2^{-252}$, for the 14 counters in use | $2^{-208}$ |
| bytes of digest, challenges, grinding | 32, 128, 8 | 32, 16, 16 | 32, 24, 8 |
| step | 1 (step number, nonce): state, 128 bytes | 1 (subkind 1 in the first step): state, block. Kind 2 ends a round, and its block is 48 bytes, nonce, round and $\mathsf{g}$ | 1 (step number): state, block with any nonce |
| absorbed first | statement, column key, 50 roots | the commitment's first root, and the list's digest; later roots begin a block of kind 2 | statement, index mask, then two roots per step |
| list | | 6: a chain of 1,024 blocks, from a constant cv | |
| squeeze $j$ | 4 ($j$): new state, zeros; for the seeds only | 3: cv is FD + (round, $j$); new state, zeros | 2 ($j$, step number): the step's own cv and block |
| block $j$ of a column | 2 ($j$, point): first 160 bytes, then a digest and 128 bytes; 11 or 10 blocks | 4 (subkind $j$): the first cv is FD + (tree, point); 8 or 4 blocks | 4 (level, $j$, point): the first cv is data |
| node | 3 (height, index): four digests, zeros | 5: cv is FD + (tree, height, index); two digests | 5 (level, $b$, index): up to three digests |

The formats come from a menu that is fixed independently of $f$. The history proof's FD does not cover all its constraints, so it may serve only one circuit. In the model, a call's digest, challenges and grinding bits are jointly uniform, since they are disjoint lanes of Keccak's state, or parts of a bijective image $(s+s',s'+\mathrm{cv})$ of BLAKE3's state $(s,s')$. The last two formats call keyed BLAKE3 under public keys, and that a random slice models such calls is [an assumption](../systems/hash-modes.md). For the batch proof the short tower takes a larger $\nu$, as a margin for BLAKE's column symmetry, and no figure below changes with it.

The history proof's verifier is the one that V's constraints state. It leaves some *fillers* free: the ends of messages and of last blocks, and unused fields of nodes. We count them as part of the proof string, and a squeeze repeats those of its step. The *index mask* chooses columns. The point $x$ reads the column at $x$, after clearing those of its six low bits that the mask lacks (Lemma 6 of [the page on non-spend](../sets/pruned-epoch-nonspend.md)).

The history format is a layout. Its trees split three index bits in two calls, told apart by $b$. At remaining height $h$, an upper node of index $a$ names the indices $a+2^hy$ for $y=0,1,5$, and these name the digits $`\{0,1,2\}`$, $`\{4,5,6\}`$ and $`\{3,7\}`$. A spare bit takes a binary node, or picks one of two roots. So each tag has one parent tag and one field in it. With a step and its squeezes as one cell, (T1) to (T3) hold, and Lemmas 3 and 4 of the short tower apply as stated. Walks ignore fillers, and the index mask only prunes them.

The other two formats are not layouts. They squeeze from the new state, and the batch proof's chains and inner blocks do not show their positions. V and S share tags, so that for $11\le j\le 22$, step $j$ may hold root $4j-41$ at either of two offsets, against (T2).

### Placing queries

A *place* is one of these: a format and a step number; a block number in the list; a tree, a point and a block number; or a tree, a height and an index. All steps form one *class*, as do all list blocks and all column blocks, and each node's place is a class of its own. Where a table has several roots, points and nodes are numbered through, so we count one tree for each table. The 50 roots of a wallet proof are its nodes of height 5, with indices 0 to 49, and V and S share these places.

Nodes, first steps and first blocks show their place in their input. Any other step or block is a *link*. When a link is queried, we look in the record for a placed entry of its class whose digest is the link's cv or state. If there is one, the format has a next place, and the tag fits, then the link is *placed* there. Otherwise it stays unplaced for good.

Placed steps and nodes have *windows*, the 32-byte fields that are meant for the digests of other places: roots, the last list block, children, or last column blocks. (A field of a bottom node in a wallet proof is a window for two places, blocks 10 and 9.) All three formats have this property.

- **(G)** An entry has at most one window for each place, and none for its own class.

Indeed, the children of a node have distinct indices, and a placed step knows its format and number, so its windows are for distinct roots or the list.

We read the *prefix* of a placed step along its chain and through the windows, matching entries by place and digest. Fillers are ignored in every format, but the zeros of a squeeze are not fillers. A missing column reads as zero, and if the list is missing there is no prefix.

**Theorem 5 (extraction).** Take the wallet proofs, with V and S in one game, or the batch proof, or the history proof. Let the bad sets have density at most $\epsilon$ and not depend on $f$, and let all parties together make $c$ queries, all classical. Except with probability

```math
c(\epsilon+\nu+p)+c^2p/2,
```

at every moment, each proof that is accepted on the recorded queries reads as an accepted transcript with no bad challenge. So, given (i) to (iii), Theorem 1 of the short tower holds for classical queries, with this loss.

*Proof.* Answer inverse queries from the record. Since $f$ is uniform off the record, this costs $c\nu$. When a placed step is first queried, draw its squeezes too, though they become entries only when they are queried. In the history format a step and its squeezes are one entry, placed and drawn at the first query to any of them, since each shows the step's number, cv and block.

For a new placed query $x$, let each older entry *bar* at most one value.

- An unplaced link bars its cv or state.
- A squeeze bars the state that it holds.
- A placed entry in the class of $x$ bars its own digest.
- Any other entry bars its window for the place of $x$, if it has one.

Call it a *hit* if the digest of $x$ is barred, or is the list's starting cv. Query number $j$ hits with probability at most $jp$, which sums to at most $cp+c^2p/2$. Four facts hold before the first hit.

(1) *Places are well defined.* Placed entries of a class have distinct digests. So a link has at most one predecessor, and a window at most one match.

(2) *Prefixes never change.* A new entry matches no window of an older one, and by (G) a step matches none in its own chain. So the prefix of a placed step is fixed before its value is drawn.

(3) *Challenges are fresh.* No older squeeze holds the digest of a new placed step, and no older placed step, whatever its number, has that digest. So its squeezes have not been drawn before. Its challenges are uniform, and bad with probability at most $\epsilon$.

(4) *The verifier's chains are placed.* In such a chain $x_0,x_1,\ldots$, the first entry is placed. Suppose that $`x_{i-1}`$ is. Then $x_i$ is a link, by its tag or because the digest of $`x_{i-1}`$ is not the list's starting cv. If $x_i$ were the older of the two, then $`x_{i-1}`$ would have hit either the cv of $x_i$, or the digest of the entry that placed $x_i$. So $x_i$ is the younger, and is placed after $`x_{i-1}`$.

By (4) and (1), the prefixes show the messages, list and opened columns that the verifier saw, and by (2) each root fixes all the columns below it. This proves the first claim. For the second, $\mathcal{B}$ samples $f$ lazily and answers a request for a format's digest with FD. (Games below the block proof never ask for the digest of a list.) When a proof passes, it reads the prefixes, extracts and decodes. Its run agrees with the real one outside the events that we counted. ∎

The last term of the bound is the same as for a layout, and is about the probability that a birthday search at one node finds a collision. So chains and inner blocks need not show their places, though the proof does use those of nodes and first blocks. [We compute](../../code/short-proofs/tower-inner-protocols/rounds.py) that for each of the three formats the bound reaches 1 at $c=2^{128.4}$, with the exponent rounded down.

The proof above is on paper. [Lean](../../lean/short-proofs/tower-inner-protocols/README.md) proves variants of the theorem, which take a whole cipher or permutation as ideal, a model that Lemma 1 of the short tower links to slices, and leave some tag fields free. For up to $2^{130}$ classical queries, and up to a factor $(1+p)^2$ and negligible terms, they bound the failure by $c\epsilon+\mathsf{w}c^2p$, where our $\mathsf{w}$ is $\frac{1}{2}$.

| Format | Lean's $\mathsf{w}$ | Its bound reaches 1 at |
| --- | --- | --- |
| wallet proofs, V and S together | $3/4$ | $2^{128.1}$ |
| batch proof | $5/6$ | $2^{128.0}$ |
| history proof | $1/2$ | $2^{128.4}$ |

Grinding counts in $\epsilon$ because each nonce lies in the call that gives the challenge and the grinding bits, so every try is a query. It costs an honest prover between $2^{14.7}$ tries on average, for V, and $2^{23.3}$, for the largest block proof.

The theorem extracts for statements, and does not make proof strings unique. The rounds after the last points run on public data, so anyone can redo them with other nonces, or other fillers in the history proof. Below the block proof, a column's hash does not depend on the statement either.

Nor does the theorem cover simulated proofs, which program $f$. Theorem 15 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md) extracts beside simulated wallet proofs, for statements that were never simulated. That costs one more collision term, and the bound then reaches 1 at $2^{127.9}$.

### Quantum queries

Theorem 1 and Proposition 1 of [graded towers](../recursion/graded-proof-towers.md) extend this extraction to quantum queries, for the same three formats. They assume (i) to (iii), circuit files that meet that page's conditions (V1) to (V3), and that each counter constant serves one shape of history proof and no other format. There the round error dominates, since a Grover search finds a bad challenge in about $1/\sqrt{\epsilon}$ queries. Beside up to $2^{80}$ classical queries and $2^{40}$ statements, with extraction at the end of the run, the bounds reach 1 at $2^{64.9}$ quantum queries for the wallet and batch proofs, and at $2^{68.9}$ for the history proof (Section 6 there).

## 10. Circuits, tests, Lean and related work

### What the theorems leave to the circuits

Theorems 1 to 5 extract a table that satisfies the constraints. Condition (ii) of Section 9 needs those constraints to mean the right thing: the programs must be the verifiers of the level below, and the circuits must state V and S. We also need the relations' own hash calls to miss the slices, and the verifiers to evaluate their public tables correctly. For these facts we rely on [mechanical checks of the circuit files](../systems/proof-tower-machine-checks.md) (Sections 2, 6 and 7 there), and for the slices on Section 8 above and Section 2 of [the end-to-end analysis](../systems/tower-design-end-to-end.md). Other pages treat [completeness](../systems/honest-prover-completeness.md) and [hiding](../zero-knowledge/masked-proof-hiding.md).

### Tests

Over $\mathrm{GF}(2^8)$ a cheater wins often enough to count. We run [small copies of the four inner protocols](../../code/short-proofs/tower-inner-protocols/README.md), without their opening tests, against one who gives the error of each interpolation round as many roots as its degree allows. There are 20 kinds of false table in all. The cheater's best pass rates are 0.317, 0.321, 0.186 and 0.136, against bounds $1-\prod(1-d/q)$ of 0.311, 0.344, 0.339 and 0.189. The first comes from 4,000 runs, and lies within the standard error of 0.007 of its bound. When we leave out a challenge, a check, a constraint or a residual, it passes almost every time. The same folder plays the game of Theorem 5 with short digests.

Provers and verifiers exist at full size for [the wallet and batch proofs](../../code/shared/wallet-proof), [the block proof](../../code/short-proofs/short-tower-block) and [the history proof](../../code/sets/pruned-epoch-nonspend). The [rounds, grinding bits and levels](../../code/systems/proof-tower-machine-checks/rounds.out) extracted from their circuit files match Appendix A and the page on the folded test. Across 465 wallet, batch and block proofs (16 honest, the remainder altered), the verifiers and Lean's compiled checks [return identical verdicts](../../code/systems/proof-tower-machine-checks/compare.out). Both accept the honest proofs and reject every altered one.

### Lean

[The Lean development](../../lean/short-proofs/tower-inner-protocols/README.md) proves the round errors of Theorems 1 to 4, with its own proofs of the opening tests. It also proves Lemmas 2 and 3, and that the constraints of Lemma 4 force the outputs. Its hypotheses on the circuit files are mechanical checks, which run as compiled code and [pass on our files](../../code/systems/proof-tower-machine-checks/test.out). The kernel checks their numerical parts at this page's sizes: the shapes of V and S, and the levels of the folded opening tests in the batch, block and history proofs.

Lean has its own descriptions of the protocols, and that they are those of this page rests on reading the two side by side. We find two differences: they skip filler words, and the batch verifier omits the rejection at $\sigma_7(\zeta)=0$ in step 4(c) of Section 5, which soundness does not need. This comparison does not cover the evaluators of weights, the batch's reference or the definitions that place the history proof's events (Section 6 of [the page on the checks](../systems/proof-tower-machine-checks.md)). The extractors are defined by choice, with no bound on time. For the history proof, the table is the one that erasure decoding finds from the logged columns. Lean's decoding of the block proof keeps only membership from constraint (iii), without multiplicities. Section 9 compares its versions of Theorem 5 with ours.

### Related work

[Canetti et al.](https://eprint.iacr.org/2018/1004) prove round-by-round soundness for sumcheck and GKR, and [Balbás et al.](https://eprint.iacr.org/2023/1342) compose such protocols by passing claims between them. Eq and skip rounds are in the work of [Gruen](https://eprint.iacr.org/2024/108), and cross rounds in that of [Bootle, Chiesa and Sotiraki](https://eprint.iacr.org/2021/333). [Bootle et al.](https://eprint.iacr.org/2016/263) read an inner product from one coefficient of a Laurent polynomial, as do [Maller, Bowe, Kohlweiss and Meiklejohn](https://eprint.iacr.org/2019/099) and [Eagen and Gabizon](https://eprint.iacr.org/2025/385). Move (P) adds a batching challenge to Maller's linearization, which [Gabizon, Williamson and Ciobotaru](https://eprint.iacr.org/2019/953) use and [Siim](https://eprint.iacr.org/2026/458) formalizes.

[Diamond and Posen](https://eprint.iacr.org/2023/1784) commit to bits packed into field elements. Lemma 2 is the switch in [Soukhanov's Hashcaster](https://github.com/morgana-proofs/hashcaster), which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe beside their own ring switch. [Cascudo and Giunta](https://eprint.iacr.org/2021/694) use embeddings like that of Lemma 3, and [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) verify Keccak without committing to its rounds.

Trees of products come from [Thaler](https://eprint.iacr.org/2013/351). [Nguyen et al.](https://eprint.iacr.org/2024/416) and [Arun and Setty](https://eprint.iacr.org/2024/1605) compare multisets by products of random factors. Our lookup of anchors has the form of [Setty, Thaler and Zhu](https://eprint.iacr.org/2025/105)'s Shout, with the table $M$ of [Soukhanov](https://eprint.iacr.org/2025/946). [Frigo and shelat](https://eprint.iacr.org/2024/2010) pad a sumcheck's messages under a Ligero commitment. [Xie et al.](https://eprint.iacr.org/2019/317), [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) and [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) hide a witness with masks.

Theorem 5 is closest to the proof by [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210) that tree hashing is indifferentiable up to the birthday bound. There too each query leaves one value to avoid, a chaining value or a dead end. [Daemen, Dusenge and Van Assche](https://eprint.iacr.org/2011/459) treat modes built on a permutation, and [Gunsing](https://eprint.iacr.org/2022/283) modes built on a cipher. For Micali's proofs with tagged inputs, [Chiesa and Yogev](https://eprint.iacr.org/2021/188) have a bound with no square term, provided that digests have at least $2\log_2c+6$ bits.

Compiling an oracle proof with Merkle trees and a chain of hashes is the transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). With a whole random oracle, their Theorem 7.1 bounds its error by the error against a prover that may retry rounds, plus $3(c^2+1)p$ for $c$ queries of the prover. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) (Lemma 2.14) and [Feneuil and Rivain](https://eprint.iacr.org/2025/1085) (Theorem 1) extract from Merkle trees. [Chiesa and Orrù](https://eprint.iacr.org/2025/536) analyze transcripts built on a permutation, and [Coratger, Khovratovich, Mennink and Wagner](https://eprint.iacr.org/2026/089) do so for trees. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) cover quantum queries.

## Appendix A. Degrees and grinding bits

An entry $(d,\mathsf{g})\times n$ stands for $n$ rounds of degree $d$, each with $\mathsf{g}$ grinding bits, and we leave out $\times 1$. [The degrees and counts](../../code/short-proofs/tower-inner-protocols/rounds.py) follow from Sections 4 to 6 and the batch proof's schedule. The grinding bits are parameters. Every entry has $d\le 2^{\mathsf{g}-4}$, so its round error is at most $2^{-132}$.

| Round | Wallet proofs | Batch proof | Block proof, $g=0$ to 6 |
| --- | --- | --- | --- |
| first challenges | (8, 8) × 2; (3, 8) | (24, 9) | ($26+g$, 9) |
| eq | (4, 6) × 24 | (2, 5) × 50 | (2, 5) × 209 to 338 |
| sum, 2 tables | | (2, 5) × 22 | (2, 5) × 82 |
| sum, 3 tables | | (3, 6) × 432 | (3, 6) × $(20+g)$ |
| radix | (9, 8) × 24; (8, 7) × 2; (6, 7) × 13; (2, 5) | | |
| $b$ (wallet), cross (batch) | (3, 6) | (2, 5) × 60 | |
| Laurent | | (254, 12) × 24 | |
| skip | | (381, 13) × 24 | |
| one factor | (4, 6); (1, 6) × 3 | (1, 5) × 5 | |
| $\eta$ (wallet), $\gamma$ (batch) | (4, 6) | (7, 7) × 24 | |
| $\alpha$ | | (24, 9) × 24 | (3, 6) × 4 |
| $\gamma_0,\gamma_1,\delta$ | | | ($2^{11+g}$, $15+g$) |
| $c_k$ | | | (1, 4) × $(15+g)$ |
| $\vartheta,r,\tau$ | | | ($30+2g$, 9 or 10) |
| merging four values | | | (2, 5) |
| $\tau'$ | | | (3, 6) |
| $\mu$ and $\mu'$ | | (1, 4) × 2 | (5, 7) × 2 |
| ring switch | (2, 5) | (1, 4) | (1, 4) |
| $\zeta$ | (256 for V or 272 for S, 13) | | |
| rounds above | 75 | 669 | 338 to 479 |
| with those of the opening test | 77 | 703 | 369 to 516 |

The history proof's inner rounds have no grinding bits, and Section 7 gives their degrees. Its transcript has 632 steps.
