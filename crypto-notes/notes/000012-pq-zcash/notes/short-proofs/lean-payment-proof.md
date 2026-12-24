# A proof of a lean payment in 11 kB

This page makes a hash-based proof of a shielded payment short by asking the payment to prove very little. Our *lean payment* spends two notes (coins), makes one for the payee and one for change, and keeps its fee under a signed cap. The signature is checked separately. The *nullifiers*, the public values that mark notes as spent, are static and are kept forever, so the proof says nothing about a note's history. And the wallet holds a public table in place of the top of the note tree.

When the ledger's hash is SHAKE128, a zero-knowledge proof of such a payment occupies 10.6 kB. [Our prover](../../code/short-proofs/lean-payment-proof/) generates it in about 31 ms, and verifying it needs roughly 12 ms. Using AES together with a permutation drawn from the Grøstl hash function instead of SHAKE128 shrinks the proof to 9.6 kB. Building the note tree from AES-256, to a design of ours, removes another kilobyte, though the security of that tree is conjectural. [Tachyon](../../01-tachyon.md), which is proposed as Zcash's next protocol, relies on elliptic curves and does more: it accounts for history and merges many proofs into a single one. Its compressed proof of a single payment takes [6.2 kB](../../code/shared/tachyon-sizes/), and an aggregator can still merge this proof by verifying it within the aggregator's own circuit.

The properties we establish are knowledge soundness, zero knowledge and simulation extractability, and the round errors are $2^{-127}$. The proofs are on paper, in a model with ideal oracles and classical adversaries. Two assumptions, stated in Section 3, connect the analyzed protocol with the measured programs: one on their layout, and one that keyed BLAKE3, which they use for the oracle, behaves as a random one.

## 1. The ideas and the result

The prover packs its witness bits, 128 at a time, into elements of $L=\mathrm{GF}(2^{128})$. It spreads these over the rows of a matrix, encodes each row with a Reed–Solomon code, and puts the columns in a Merkle tree. By opening a few random columns, it can then prove one $L$-linear claim about what it committed. With [the projected-quotient test](projected-quotient-testing.md), which checks the prover's early answers at random points through a short projection and is made for codes of very low rate, 13 columns out of $2^{16}$ are enough for an error of $2^{-127}$, given 20 bits of *grinding* (a small proof of work on the challenge).

The remainder of the protocol, the part we name the *front*, must reduce the circuit as a whole to this claim. For the payment constructed from SHAKE128 the front uses 181 field elements, and for the one constructed from AES, 39. It combines three ideas.

### From bits to field elements

A sumcheck ends in a claim that is linear over $\mathrm{GF}(2)$ in the committed bits, and the commitment wants one that is linear over $L$. To see how to cross the gap, pack just two bits to an element, in $\mathrm{GF}(4)$. A claim that is linear in the bits of the elements $t_j$ can be written as

```math
\sum_jc_jt_j+\Big(\sum_jd_jt_j\Big)^2=y.
```

The prover sends the inner sum, $\nu=\sum_jd_jt_j$. Now there are two claims, that $\nu$ is right and that $\sum_jc_jt_j=y+\nu^2$, and both are linear over $\mathrm{GF}(4)$. The verifier joins them with a random $\delta$:

```math
\sum_j(c_j+\delta d_j)\,t_j=y+\nu^2+\delta\nu.
```

Over $L$ the claim involves 128 powers, $t_j,t_j^2,t_j^4,\ldots$, and each such step halves their number. So seven steps, of one field element each, finish the job. We call this *descent*.

### Keccak in six layers

Each call to SHAKE128 executes 24 Keccak rounds. The prover commits to the input together with the states following rounds 9 and 18. Because the rounds are invertible, the circuit evaluates six rounds forward and three backward from the committed states, and requires the two directions to agree at their meeting point. A backward round is of degree 3 and needs two quadratic layers. Hence the calls, taken together, form one six-layer circuit. The front reduces each layer's claim to one about the layer underneath.

Every layer contains roughly 108,000 products of a bit with a field element. A sumcheck across all of them would need 17 rounds of two elements each. Descent costs less. Once the bits are packed 128 to an element, seven rounds of one element each collapse 128 products into one. After them, ten rounds of sumcheck complete the layer, at a total of 29 elements.

### An S-box is one product

AES needs only one layer. Its only nonlinear step is an inversion in $\mathrm{GF}(2^8)$, with 0 sent to 0. Let the prover commit to the circuit's inputs and to the result $y$ of every inversion. Then the argument $x$ of each inversion is an affine function of committed bits. The obvious check, $xy=1$, fails at $x=0$, but this pair of equations is right for every $x$:

```math
x^2y=x,\qquad x^{128}y=y^{128}.
```

Both multiply by the same $y$, so a combination of them with random weights $w,w'$ has a single product:

```math
(wx^2+w'x^{128})\,y=wx+w'y^{128}.
```

Squaring is linear on the bits of a binary field, so both factors and the right side are still affine in the committed bits. Adding up over all S-boxes gives one sum of products. One sumcheck reduces that to an affine claim about the bits.

### Where the bytes go

The front gains no messages from hiding, as each message is masked by a random value committed alongside the witness. No salts are needed on the Merkle leaves either: a spare random coefficient in each row leaves an unopened column infeasible to guess. [Our tally](../../code/short-proofs/lean-payment-proof/figures.out) of these bytes omits the values that the verifier can recompute, and these two totals differ from the measured means by under ten bytes.

| Part | SHAKE128 | AES, with our tree |
|---|--:|--:|
| Merkle paths, on average | 4,770 | 4,770 |
| 13 columns and their positions | 1,872 | 2,158 |
| Other messages of the opening, and nonces | 1,053 | 1,053 |
| The front | 2,896 | 624 |
| Total | 10,591 | 8,605 |

### What it amounts to

[Our standalone proof](standalone-leaf-proof.md) of a payment is 15.3 kB. Most of the reduction relative to it stems from proving less, working at a lower security level and leaving the leaves unsalted. On that same statement, we compute 13.6 kB for this system (Section 5).

Restoring what was dropped is expensive. With a signature made by the user's device, the 10.6 kB grows to 19.1 kB (see Section 4). A complete Tachyon payment, with its body beside the 6.2 kB proof, is 7.0 kB by [our estimate](../../code/shared/tachyon-sizes/tachyon_sizes.out), and its on-chain footprint shrinks to 0.77 kB when the proofs of all 910 payments in a block are merged into one. Ours remains on-chain in its entirety.

## 2. The statement

### The payment

The hash $h$ is SHAKE128 on one block, truncated to 256 bits, with a distinct tag for each use. The user's *device* keeps the seed and does the signing, and an untrusted *host* builds the proof. The proof establishes three things: the real inputs belong to the note tree, the values balance, and the quantities below are computed correctly.

- **Keys and notes.** An account has an authorizing key $\mathsf{ak}$. Each of its addresses has a nullifier key $\mathsf{nk}$ and a public key $\mathsf{pk}=h(\mathsf{ak},\mathsf{nk})$. A note of value $`v<2^{56}`$ with randomness $\mathsf{rho}$ has the commitment $\mathsf{cm}=h(\mathsf{pk},\mathsf{rho},v)$. The two inputs share $\mathsf{ak}$.
- **Nullifiers.** The nullifier of an input is $h(\mathsf{nk},p)$, with $p$ encoding both the note's position in the tree and a flag that marks dummy inputs. The circuit reads the position off the row and the path that it opens, and each position has one encoding. The second input, and no other, may be a dummy. It then has value 0 and need not appear in the tree.
- **The verification key** for this payment is $\mathsf{rk}=(x,h(\mathsf{ak},x))$, where $x$ is a hash of signed public fields.
- **Fee and change.** A *descriptor* $`h(\mathsf{pk}_c,\mathsf{rho}_c,\mathsf{cap})`$ determines the cap on the fee and also the change note's key and randomness. The cap is the sum of the fee and a nonnegative slack. The input values add up to the values of the two new notes plus the fee plus a public amount $`v_{\mathrm{bal}}\ge 0`$ that exits the pool. Note values, the cap and the slack are 56 bits wide, and adders that permit no carry out ensure that these sums hold over the integers.

As in Zcash's Sapling and Orchard protocols, $\mathsf{ak}$ is known to the host and is not the signing secret, which stays on the device. The device signs the nullifiers, the payee's commitment, the descriptor, $`v_{\mathrm{bal}}`$, $\mathsf{rk}$, the memo, the expiry and the chain's identifier. So the host can move the fee under the cap without a new signature. The device must derive $`\mathsf{pk}_c`$ and $`\mathsf{rho}_c`$ from its own seed, must compute for itself the digests that it signs, and must sign the destination of $`v_{\mathrm{bal}}`$, or the host could send those funds to itself.

### The note tree

Most of the circuit's calls are spent on the two Merkle paths; we shorten those by cutting off the top of the tree. A public table holds $2^{18}$ rows, and each row is the root of an eight-level tree with five children per node. That allows for more than $2^{36}$ notes. The wallet stores this 8.4 MB table and checks it against its digest. The circuit looks up a row without revealing which one.

Altogether, this *SHAKE variant* makes 26 calls, and its witness is 109,440 bits long.

### The variants on AES

Adding bit strings means taking their XOR. The hash function Grøstl shares its S-box with AES, and $P$ is the Grøstl permutation of that name. For an input $x$ of 512 bits, $\Omega(x)$ is 256 bits of $P(x)+x$. Public keys, commitments and the descriptor are now outputs of $\Omega$, each computed with its tag. A nullifier is made of two blocks. Block $i$ is $`\mathrm{AES}_{\mathsf{nk}}(p_i)+p_i`$, where $p_i$ encodes both $p$ and $i$ and $\mathsf{nk}$ is 256 bits long. For the verification key we take $`(x,\mathrm{AES}_{\mathsf{ak}}(x))`$, with $\mathsf{ak}$ and $x$ each 128 bits long.

Grøstl-256 applies $\Omega$ only to its last chaining value, while here it takes inputs that the attacker picks. A collision of $\Omega$ need not give one of Grøstl, so the collision resistance of $\Omega$ is an assumption of its own. For an ideal $P$ and $Q$ queries, a new query in either direction gives the same value of $\Omega$ as a chosen earlier one with probability at most $2^{256}/(2^{512}-Q)$, so a collision has probability about $Q^2/2^{257}$.

**$\Omega$ nodes.** The rows of the table are roots of binary trees with 18 levels, where a node is $\Omega$ of its two children. The circuit performs 5 AES calls and 43 calls of $\Omega$, for a witness of 241,920 bits.

**Cipher nodes.** Nodes are less expensive when they have 128 bits. Two children then fit in one AES-256 key, and one cipher call produces a node. Normally, nodes of this length are too short, since a party creating notes could prepare a collision with $2^{64}$ work. We therefore choose the hash function once the data are in place. A *chunk* is $2^{12}$ notes, and a *group* is $2^6$ chunks. As soon as a chunk or group closes, validators derive a *salt* $(s,s')$ of 256 bits from everything in it, and they build its tree only afterwards. For children $a$ and $b$, the *cipher node* above them is

```math
\mathrm{AES}_{(a+s')\Vert b}(T)+T,\qquad T=s+\mathrm{position}.
```

By the time an attacker learns the salt, the true contents are fixed, so it has to find a second preimage. And because each node of a tree has its own $T$, one guess aims at very few nodes.

Computing the salt involves two passes over the contents $X$, padded and canonically encoded. The first pass produces a digest $H(X)$, and the second hashes $X$ once more with that digest as its key. Trying another salt by altering one note therefore forces an attacker to spend a pass over all of $X$. In our programs both passes use BLAKE3, and the second pass calls it once on each 64-byte block. The *record* of a chunk or a group is made up of its root and its salt. A group's contents are the records of its chunks. The group's own record forms one row of the table, and the table then occupies 12.6 MB. To enter its tree, a commitment passes through one node over its two halves. A record passes through a node over its root and $s$, then through a second node over that output and $s'$. The position of a node is the pair of its level and its index. A group with too few chunks is topped up with the record of a chunk made only of padding.

The precise statement is Lemma (nodes) in Appendix A. If the cipher is ideal, the bound that lemma gives on a false opening is below 1/2 for as many as $2^{122.4}$ queries.

Treating AES-256 as ideal is a strong assumption here, because the attacker chooses the keys. [Biryukov, Khovratovich and Nikolić](https://eprint.iacr.org/2009/241) give a chosen-key distinguisher for AES-256, so the lemma is only a guide to how our nodes fare with the real cipher. Generic quantum search finds a second preimage of such a node in about $2^{64}$ queries.

This variant calls AES 47 times and $\Omega$ 7 times, and its witness is 151,232 bits long.

### What this gives a ledger

In the SHAKE variant and with $\Omega$ nodes, knowledge soundness and collision resistance imply *supply integrity*, the property that no value is created. The quantities $Q$ and $\mathrm{eps}$ keep their meaning from Section 3, and so does the assumption.

**Proposition (supply).** Let a ledger start with notes of total value $V$, whose openings are known. Validators accept a payment only if its proof verifies for a version of the ledger's table, its two nullifiers differ from each other and from all earlier ones, $`\mathrm{fee}<2^{56}`$, $`v_{\mathrm{bal}}\ge 0`$ and $`\mathrm{fee}+v_{\mathrm{bal}}<2^{57}`$. They put its two new commitments at new positions. In every version of the table, each row is the root of a tree whose leaf at each position is the commitment put there, or a padding value, which is the hash of an input that is not tagged as a note. Take the SHAKE variant or $\Omega$ nodes, under Assumption (layout). Then the fees and the values $`v_{\mathrm{bal}}`$ of all accepted payments sum to at most $V$, except with probability $Q\,\mathrm{eps}+1.5\,Q^2/2^{256}$ plus the probability that the attacker and the extractor, run together, yield a collision of the ledger's hash.

*Proof.* Count the honest provers as part of the attacker. By Proposition (knowledge), the extractor finds a witness for every accepted proof. So each commitment in the tree has an opening, known at the start or from the witness of the payment that made it. Assume that the witnesses and the trees hold no collision.

Take a real input. Its path ends in the row that its position names, in a version of the table. Going down from that root, each node's children are those of the true tree, so its commitment is the leaf at its position. This is not the padding value, whose preimage has another tag. So it is the commitment put there, with the same $\mathsf{pk}$ and value. Two real inputs at one position have the same $\mathsf{pk}$, hence the same $\mathsf{nk}$ and the same nullifier, and validators refuse the second. A dummy has value 0. So each note is spent at most once and at its own value. Each payment balances over the integers, and we add up. ∎

For cipher nodes, our conjecture is that supply integrity holds at the level of Lemma (nodes), and that lemma is our evidence for it. The conjecture idealizes AES-256 and $P$, though the circuit computes both. Validators must carry out the same checks, derive the salts themselves, and keep the table's rows fixed.

By the same heuristic, we estimate that theft from the variants on AES takes a search on one 128-bit block, with a loss linear in the number of wallets. That supposes the fee cap, a real first input, and a device that computes for itself the digests that it signs. The signing key (Section 4) and $\mathsf{ak}$ have 128 bits, where [profile P1](../../conventions.md#profiles-p1-and-p2) asks for 256. A host that proves for $W$ wallets holds their $\mathsf{ak}$, $\mathsf{nk}$ and notes. It tests each guess at a signing key against all of them, and any key that gives the same $\mathsf{ak}$ serves. At $W=2^{30}$ theft takes about $2^{97}$ guesses, as for one fixed block in [the key table of our AES signature](../signing/aes-proof-signature.md#the-numbers), and about the square root of that by generic quantum search with quantum access to the list of $\mathsf{ak}$.

Blocking a spend by matching its nullifier should succeed with probability $Q/2^{256}$ in $Q$ queries, for each nullifier shown. Privacy, too, relies on the ledger's hash being ideal. In the variants on AES this means $P$, and the nullifiers and $\mathsf{rk}$ rest on AES as well.

## 3. The proof system

This section fixes the *model protocol* and proves its properties. It has two fronts, one for AES and one for Keccak, and both are given in full. The commitment and opening are those of [the standalone proof](standalone-leaf-proof.md) (its sections "The oracle proof" and "Hiding of the oracle proof"), with $L$ for its field $K$ and $D=8$, and we recall what we need of them. All fields have characteristic 2, so signs are dropped.

### Rows and arrays

Put $F=\mathrm{GF}(2^{16})$, and let $L^{\circ}$ be the set of elements of $L$ that have degree 8 over $F$. A *row* is a polynomial over $F$ of degree below $k=k_1k_2+q+1$. It is evaluated at $n$ points of $F$, of which $q\le k-1$ will be opened. There are $\rho$ *data rows* and five random *mask rows*.

Write a row as $`f_i=\sum_{c<k_2}X^cf_{ic}(X^{k_2})`$. It carries the elements $`f_{ic}(\zeta_j)`$ of $L$, for $k_1/8$ fixed points $\zeta_j\in L^{\circ}$ with distinct minimal polynomials, whose product is $M$. The prover adds $`M(X^{k_2})\,\eta_i`$ to each data row, for a uniform polynomial $\eta_i$ of degree at most $q$, the row's *tail*. This changes none of the elements that the row carries. Of the tail's $q+1$ coefficients, $q$ will hide the opened columns, and the last does the work of a salt.

The *array* $t$ consists of the elements carried by the data rows together with those carried by the *fold mask*, which is the first mask row. The data rows contain the witness elements, the elements used by the front as masks, and uniform filler. Entries of the fold mask are denoted $t_R$, and they have fixed public weights $B_R$.

Any array determines bits, namely its coordinates over $\mathrm{GF}(2)$, and hence there is never a need to check that bits are bits. Let $\lambda$ be a generator of $L$ over $\mathrm{GF}(2)$; bit $`u<128`$ of an element $y$ is then the trace $\mathrm{Tr}(\lambda^uy)$. *Affine* will mean a constant plus a $\mathrm{GF}(2)$-linear map to $L$. Every such linear map can be written as $`\sum_{i<128}\langle c_i,\phi^it\rangle`$, in which $\phi(x)=x^2$ is the Frobenius map, applied to each entry.

### The relation for one sumcheck

There are $2^m$ *slots* $`i\in\{0,1\}^m`$, one for each product, and one of them, $\iota$, is kept spare. An equation has the form

```math
E_e=\sum_{i\ne\iota}a_{e,i}b_i+C_e=0,
```

where $`a_{e,i}`$, $b_i$ and $C_e$ are affine in the witness elements, and are fixed by the circuit, the table and the statement. The factor $b_i$ belongs to the slot, and all equations share it. A *witness* meets every equation. To combine the equations we use weights $w_e(\tau)$, which are polynomials in a challenge $\tau$ of total degree at most $`d_{\tau}\ge 1`$, linearly independent over $L$.

A lookup lays the table $f$ out as a square, $512\times 512$ in our setting, and puts two unit vectors $e_1,e_2$ into the witness. The entry they select is $`\sum_i\big(\sum_je_2[j]\,f[i,j]\big)\,e_1[i]`$. The lookup occupies 512 slots, plus an equation for each element read. A unit vector uses up one slot for each of its entries, and an entry must be 0 when an odd number of the entries before it are 1. It also uses one equation that sets the vector's sum to 1.

An S-box contributes two equations, both on one slot, with $b=y$. These equations take values in $\mathrm{GF}(2^8)$, and over that field $1,\lambda,\ldots,\lambda^{15}$ are independent. With these coefficients, the equations of eight S-boxes can therefore be summed into one. In the same manner, 128 equations on bits combine into one. We assign each equation a distinct variable as its weight, so that $`d_{\tau}=1`$.

**Lemma (gate).** For $x,y\in\mathrm{GF}(2^8)$, the equations $x^2y=x$ and $x^{128}y=y^{128}$ hold together if and only if $y=x^{254}$.

*Proof.* Squaring is a bijection, and turns the second equation into $xy^2=y$. For $x\ne 0$ the first says that $xy=1$, which gives the second. For $x=0$ the first holds, and the second says that $y=0$. ∎

### The front with one sumcheck

The challenges of the front are all uniform on $L$. The masks it uses are the *pads* $`p_j,p'_j`$ for $1\le j\le m$, and the elements $\alpha,\beta,\pi$ and $\sigma_0,\ldots,\sigma_6$. In an honest array, $\pi=\alpha\beta$, and the pads, $\alpha$, $\beta$, the $\sigma_l$ and the filler are uniform. The fold mask is uniform conditioned on

```math
U(t)=\langle B_R,t_R\rangle+\sum_{l<7}\phi^{2^l}(\sigma_l)=0.
```

Each of these has a job in hiding. The pads cover the sumcheck's messages. The random but true equation $\alpha\beta=\pi$ goes in the spare slot, and lets the sumcheck's last two values be sent in the clear. The term $U$ puts $\sigma_l$ on the $`l`$th message of the descent.

Since the messages are padded, the verifier does not know the sumcheck's running claim. It tracks the claim as a sum $R_j+W_j$, of an affine function $R_j$ of the array and a public value $W_j$.

1. **Combine the equations.** The verifier sends $\tau$ and $w_r$. Put $`a_i=\sum_ew_ea_{e,i}`$ for $i\ne\iota$, and $`a_{\iota}=w_r\alpha`$, $`b_{\iota}=\beta`$. Put $R_0=\sum_ew_eC_e+w_r\pi$ and $W_0=0$. The claim is that $\Sigma_0=\sum_ia_ib_i$ equals $R_0$. Let $\tilde{a},\tilde{b}$ be the multilinear extensions of $a$ and $b$.

2. **Sumcheck.** For $j=1,\ldots,m$, let $g_0+g_1X+g_2X^2$ be the sum of $`(\tilde{a}\tilde{b})(r_1,\ldots,r_{j-1},X,u)`$ over $`u\in\{0,1\}^{m-j}`$. The prover sends $\mu=g_0+p_j$ and $`\mu'=g_2+p'_j`$, and the verifier sends $r_j$. Let $\Sigma_j$ be the polynomial's value at $r_j$, and put

   ```math
   R_j=r_jR_{j-1}+p_j+(r_j+r_j^2)\,p'_j,\qquad W_j=r_jW_{j-1}+\mu+(r_j+r_j^2)\,\mu'.
   ```

3. **Join three claims.** With $r=(r_1,\ldots,r_m)$, the prover sends $a'=\tilde{a}(r)$ and $b'=\tilde{b}(r)$. The verifier sends $\theta_1,\theta_2,\theta_3$, and the claim becomes

   ```math
   \theta_1(\tilde{a}(r)+a')+\theta_2(\tilde{b}(r)+b')+\theta_3(R_m+W_m+a'b')+U=0.
   ```

   Write it as $\Theta_0(t)=y_0$, with $\Theta_0$ linear over $\mathrm{GF}(2)$ and $y_0$ public.

4. **Descent.** For $l=0,\ldots,6$, put $\chi=\phi^{2^l}$. The map $\Theta_l$ uses only powers of $\chi$, with all exponents of $\phi$ below 128. Separate the even powers from the odd ones, as $\Theta_l=\Gamma+\chi\circ\Lambda$, so that $\Gamma$ and $\Lambda$ use only powers of $\chi^2$. The prover sends $\nu_l=\Lambda(t)$, and the verifier sends $\delta$. Put $`\Theta_{l+1}=\Gamma+\delta\Lambda`$ and $`y_{l+1}=y_l+\chi(\nu_l)+\delta\nu_l`$.

The front ends with an $L$-linear claim $\langle B,t\rangle=v$, where $v=y_7$. The prover has sent $2m+2+7$ elements, which is 39 at $m=15$.

Below, a *bad set* is a set of values for one challenge that depends only on what came before it, and $\mathrm{eq}(r,\iota)$ is the weight of slot $\iota$ in a multilinear extension at $r$.

**Lemma (front).**

- (a) For each array that is not a witness, there are bad sets outside which $\langle B,t\rangle\ne v$. Their densities are at most $`d_{\tau}/|L|`$ in step 1, $2/|L|$ in each round of step 2, and $1/|L|$ in step 3 and in each round of step 4.
- (b) For the honest prover, $\langle B,t\rangle=v$. Both $B$ and $v$ are functions of the public data, and $B$ is $B_R$ on the fold mask.
- (c) For a witness and fixed challenges with $`w_r\,\mathrm{eq}(r,\iota)\ne 0`$, the honest messages are uniform, and they are functions of the array outside the fold mask.

*Proof.* We follow the *gap* between the two sides of the running claim. In the sumcheck it is $\Delta_j=\Sigma_j+R_j+W_j$, and it starts as

```math
\Delta_0=\sum_ew_e(\tau)E_e+w_r(\alpha\beta+\pi).
```

In any round, let $\omega$ and $\omega'$ be the differences between the values sent and the true ones. Since $`\Sigma_{j-1}=g_1+g_2`$, we have $`\Sigma_j=g_0+r_j\Sigma_{j-1}+(r_j+r_j^2)g_2`$, and so

```math
\Delta_j=r_j\Delta_{j-1}+\omega+(r_j+r_j^2)\,\omega'.
```

A round of descent takes the gap $\Delta=\Theta_l(t)+y_l$ to $\Delta+\chi(\omega)+\delta\omega$.

(a) The bad challenges are those that close the gap. Some $E_e$ is nonzero, so $\Delta_0$ is a nonzero polynomial in $(\tau,w_r)$ of degree at most $`d_{\tau}`$. If $`\Delta_{j-1}\ne 0`$, the coefficients $`\Delta_{j-1}+\omega'`$ of $r_j$ and $\omega'$ of $r_j^2$ are not both 0, so $\Delta_j$ has at most two roots. If $\Delta_m\ne 0$, one of the three brackets of step 3 is nonzero, because $\Sigma_m=\tilde{a}(r)\tilde{b}(r)$. The new gap is then a polynomial of degree 1 in $\theta$, whatever $U(t)$ is, so $U$ needs no check of its own. In step 4, a nonzero gap stays as it is if $\omega=0$, and otherwise exactly one $\delta$ closes it.

(b) All gaps are 0. Only $U$ reads $t_R$, and it does so in a term with the power $\phi^0$, which stays in $\Gamma$ in every round.

(c) The values $a'$ and $b'$ are $w_r\mathrm{eq}(r,\iota)\alpha$ and $\mathrm{eq}(r,\iota)\beta$ plus fixed values. Given $\alpha$ and $\beta$, each message of step 2 is a fixed value plus its own pad. In round $l$ of step 4, the term $`\phi^{2^{l'}}(\sigma_{l'})`$ with $l'>l$ is an even power of $\chi$, and $`\sigma_{l'}`$ with $`l'<l`$ has already come down to the power 0. Both stay in $\Gamma$. So $\nu_l$ is $\sigma_l$ plus a value that depends neither on $\sigma$ nor on $t_R$. ∎

### The front for Keccak

**Layers.** In the witness, each call has its input and its states after rounds 9 and 18. Five *segments* begin at these. Three go forward for six rounds, starting at rounds 0, 9 and 18, and two go backward for three rounds, starting at rounds 9 and 18. The bits where the segments of all calls begin make up $z_0$, and they are affine in the witness. A *meet* equates a forward segment with a backward one at the state after round 6 or 15.

Each round of Keccak is affine except for a map on rows of five bits, $`x_i+(1+x_{i+1})\,x_{i+2}`$ with $i$ taken modulo 5. In a row, all five products have $x_0$, $x_1$ or $x_3$ as a factor. The inverse of the map is given by

```math
x_i=y_i+(1+y_{i+1})\big(y_{i+2}+(1+y_{i+3})\,y_{i+4}\big).
```

We compute the inverse in two steps. The first step keeps $y$ and adds the four products $y_2y_4$, $y_3y_4$, $y_2y_3$ and $y_0y_3$, each of which has $y_3$ or $y_4$ as a factor. Each monomial of the inverse map is then one of these nine values, or one of them multiplied by $y_0$ or $y_1$, and forming these products is the second step.

All segments therefore advance in lockstep through bit vectors $z_1,\ldots,z_6$, each a function of the array. For arbitrary weights $c$ over $L$,

```math
\langle c,z_{l+1}\rangle=\sum_ia_ib_i+C,
```

with $a_i$, $b_i$ and $C$ affine in $z_l$ and each $b_i$ a bit. In a forward segment a row occupies three slots, and in a backward one two, giving each call $320\,(3\cdot 3+2\cdot 2)=4{,}160$ slots.

**Equations.** An equation has the shape used in the previous section, plus a term that is linear in the calls' outputs, and these outputs are part of $z_6$. The factors $b_i$ in it are bits, and the *glue* is the set of their slots. A meet spans 1,600 bits, which fit in 13 elements, and the two meets of call $g$ pack into 26 elements $`M_{g,w}`$. A witness satisfies all the equations and has $`M_{g,w}=0`$ throughout.

**The running claim** has the shape $K+R=T$, with $K$ the part that a round acts on, $R$ some other function of the array, and $T$ public. Below, a round always uses new pads. The six *stages* each have a separate random product $\alpha\beta=\pi$, and $U$ is the same term as earlier.

The verifier opens by sending $\tau$, elements $c_w$ and $\kappa_g$, and $w_r$. The initial claim is

```math
\sum_e\tau_eE_e+\sum_{g,w}c_w\kappa_gM_{g,w}+w_r(\alpha\beta+\pi)=0,
```

using the product of the first stage. The claim's terms in $z_6$ add up to $K=\langle c,z_6\rangle$, the other terms add up to $R$, and $T=0$. Stage $l$, for $l=5,\ldots,0$, runs in four steps.

1. **Split.** Expand $K=\sum_ia_ib_i+C$ by the formula above, dropping the slots whose weights are always zero, and shift $C$ into $R$. When $l=0$, also shift the products of the glue from $R$ to $K$, carrying the factors they have picked up.

2. **Pack and descend.** Index the slots by pairs $(k,u)$ with $`u<128`$, and take $y_k\in L$ to be the element whose bits are the $`b_{k,u}`$. The map $`\mathrm{Tr}_s`$ sums the $\phi^j$ over $`j<128`$ with $2^s\mid j$. Round $s$, for $s=0,\ldots,6$, starts from $`K=\sum a_{k,u}\mathrm{Tr}_s(\lambda^uy_k)`$. If $\chi=\phi^{2^s}$, then $`\mathrm{Tr}_s=\mathrm{Tr}_{s+1}+\chi\,\mathrm{Tr}_{s+1}`$. Set $`\Lambda=\sum\chi^{-1}(a_{k,u})\,\mathrm{Tr}_{s+1}(\lambda^uy_k)`$. The prover sends $\nu=\Lambda+p$, and $\delta$ comes back from the verifier. Each $`a_{k,u}`$ then gains $`\delta\chi^{-1}(a_{k,u})`$, $R$ gains $\chi(p)+\delta p$, and $T$ gains $\chi(\nu)+\delta\nu$. After the last round, $K=\sum_kA_ky_k$, where $`A_k=\sum_u\lambda^ua_{k,u}`$. The two factors remain affine in $z_l$ and in the witness.

3. **Sumcheck.** Take $w_r\alpha\beta$ out of $R$ and place it in a spare slot $\iota$, in the form of the pair $(w_r\alpha,\beta)$. Apply step 2 of the first front to the vectors $A$ and $y$. Each round, with messages $\mu,\mu'$ and challenge $r_j$, sets $K$ to the polynomial's value at $r_j$, $R$ to $r_jR+p+(r_j+r_j^2)p'$, and $T$ to $r_jT+\mu+(r_j+r_j^2)\mu'$.

4. **Close.** The prover supplies $a'=\tilde{A}(r)$ and $b'=\tilde{y}(r)$, after which the verifier supplies $\theta_1,\theta_2,\theta_3$ and, if $l>0$, the $w_r$ of the next stage. The claim is now

   ```math
   \theta_1(\tilde{A}(r)+a')+\theta_2(\tilde{y}(r)+b')+\theta_3(R+T+a'b')+V=0,
   ```

   with $V$ the next stage's $w_r(\alpha\beta+\pi)$, or $U$ when $l=0$. Its terms in $z_l$ add up to the new $K=\langle c,z_l\rangle$, its public terms to $T$, and all other terms to $R$.

After the final stage the claim is affine in the array, and step 4 of the first front brings it to the form $\langle B,t\rangle=v$. A stage whose sumcheck has $m$ rounds sends $7+2m+2$ elements. For our 26 calls, each stage has $m=10$, and the total is $6\cdot 29+7=181$.

**Lemma (Keccak front).** Parts (a) to (c) of Lemma (front) hold for this front. In (a) the densities are at most $2/|L|$ at the start and in each round of sumcheck, and $1/|L|$ in each round of descent and each closing. In (c) the condition is $`w_r\,\mathrm{eq}(r,\iota)\ne 0`$ in every stage.

*Proof.* The gap is $\Delta=K+R+T$, evaluated at the array, and moving a term does not change it. Let $\omega$ be the difference between a value sent and the true one.

(a) At the start, some $E_e$ or $`M_{g,w}`$ is nonzero, so the gap is a nonzero polynomial of degree at most 2 in the challenges. In a round of step 2, write $K=\Gamma+\chi(\Lambda)$ with $`\Gamma=\sum a_{k,u}\mathrm{Tr}_{s+1}(\lambda^uy_k)`$. The new $K$ is $\Gamma+\delta\Lambda$, so the new gap is $\Delta+\chi(\omega)+\delta\omega$, as in the first front, and at most one $\delta$ closes it. A round of step 3 takes the gap to $r_j\Delta+\omega+(r_j+r_j^2)\omega'$, as the first front's sumcheck does, and at most two $r_j$ close it. In step 4, $K=\tilde{A}(r)\tilde{y}(r)$, so a nonzero gap makes one of the three brackets nonzero. The new gap is then a polynomial of degree 1 in the challenges, whatever the values that $V$ reads. Lemma (front) treats the last descent.

(b) All gaps are 0. The weights depend only on the challenges and the public data, and only $U$ reads $t_R$.

(c) The vectors $A$ and $y$ of a stage, outside the spare slot, are functions of the witness and the challenges. So $(a',b')$ is a fixed pair plus $\mathrm{eq}(r,\iota)\,(w_r\alpha,\beta)$, and these pairs are uniform and independent. Given all the random products, each message of steps 2 and 3 is a fixed value plus its own pad, because $K$ reads no pad. Given all the pads as well, message $l$ of the last descent is $\sigma_l$ plus a value that depends neither on $\sigma$ nor on $t_R$, as in Lemma (front). ∎

The verifier computes weights separately for each call, each layer and each bit. [A variant](../systems/unmerged-ledger-stages.md) lets the calls share the weights, which speeds up verification but lengthens the front.

### The opening

The whole protocol runs in this order.

1. **Rows.** The prover commits to the columns.
2. **Samples.** The verifier sends $\ell$ *short samples*, as in Section 5 of [the projected-quotient test](projected-quotient-testing.md). Each has a point $\xi_j\in L^{\circ}$ and a weight for every row, and the prover answers with the weighted sum of the rows at $\xi_j$. The answers are the *pin*: they single out at most one candidate for the rows, and so one array, before $\tau$ is drawn.
3. **The front,** in either form.
4. **Fold.** The prover sends a polynomial $h$ of degree below $2k_1-1+e_0$, where $e_0=\lfloor q/k_2\rfloor+1$, that combines the $`f_{ic}`$ according to $B$. The verifier checks that $\sum_jh(\zeta_j)=v$, and sends $\zeta\in L^{\circ}$.
5. **Residue.** The prover sends a combination of the rows modulo $X^{k_2}-\zeta$, with public weights $\psi$. The verifier checks that its top coefficient is $h(\zeta)$, and sends a random $F$-linear *projection* $\gamma$ with two outputs.
6. **Response.** Each claimed answer or residue says that some quotient is a polynomial. The prover applies $\gamma$ to all these quotients and to the last two mask rows, and sends the resulting pair $z$ of polynomials of degree below $k-1$. The verifier opens the columns at a uniform set $S$ of $q$ points, and checks that $z$ agrees with them.

Steps 4 to 6, with all their checks, are those of the standalone proof. The difference is in step 2. Where that proof takes one sample in a huge field $K_0$, our $K_0$ is the ring $L^{\ell}$, with $`\xi=(\xi_1,\ldots,\xi_{\ell})`$, and the pin vector is the samples' weights.

We prove that the masks hide perfectly at *good* challenges. These have $w_r\mathrm{eq}(r,\iota)\ne 0$ in each sumcheck, and pass four rank tests of the standalone proof. In its letters, the fold mask's weight $\psi_R$ is a unit, the spanning condition (G) holds, $S$ has full rank, and the matrix $T(x)$ is invertible for $x\in S$. All five conditions are public.

### The non-interactive format

The Merkle tree and the Fiat–Shamir chain use a random oracle $H$, which the relation never calls. Queries are tagged as in Section 4 of [the projected-quotient test](projected-quotient-testing.md) and Appendix A of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md). A leaf query names its point and has no salt. The table counts as part of the statement. Its digest is the label of a chain query of round 0, which draws no challenge, on the initial label and the whole table. The rest of the statement and the root enter the chain next.

The input to a chain query is the label preceding it, the index of its round and the prover's new messages. The answer is cut into disjoint pieces: a 256-bit *label* for the next query, and all of the challenge, with nothing left for further queries to expand. A nonce appears in four rounds: those of the samples, $\zeta$, $\gamma$ and the points. In those rounds the query on the messages returns no challenge, and the query after it has the nonce as its sole new message. That query's answer carries *grinding bits* as well, and they must all be zero. A round that grinds $g$ bits has its error divided by $2^g$. Decoding a challenge either fails or produces precisely the required distribution: the $\xi_j$ and $\zeta$ are of degree 8 over $F$, the $2\times 2$ block $C$ that $\gamma$ has on the mask rows is invertible, and $S$ is a uniform set of $q$ nonzero points. $S$ comes from $q$ points sampled independently, and decoding fails if any of them is zero or repeats another.

The prover chooses nonces by a *nonce rule*. In each of the four rounds it uses the smallest nonce, subject to a cap, that passes the grinding and a test of the challenges obtained up to then. In each sumcheck, it tests as well that $`w_r\,\mathrm{eq}(r,\iota)\ne 0`$. Jointly, these tests ensure that the challenges are good. The prover outputs $\bot$ when no nonce passes or when the last test fails. The probability of that outcome, when the chain's answers are all fresh, is called $\mathrm{stop}$. In a sumcheck with $m$ rounds, the last test fails with probability no more than $(m+1)/|L|$, and Lemma 3 of [the page on these tests](../systems/unmerged-ledger-hiding.md) bounds the four searches. With nonces of 2, 2, 3 and 4 bytes, as in our programs, its Proposition (stop bound) gives $`\mathrm{stop}<2^{-119}`$ for each of the six payment proofs of Section 4, whose [shapes](../../code/short-proofs/lean-payment-proof/figures.out) meet its hypotheses. The device's signatures use only $n$ points of $F$, so the first bound in its Lemma 2(b) becomes $q(8\ell+q)/n$, which is below 0.85. The search for the points then runs out with probability below $2^{-800}$, and the same bound on $\mathrm{stop}$ follows.

In both propositions, $Q$ counts the queries of all parties and the points that a simulator writes into $H$. The extractor reads all of these.

### Knowledge soundness

The projected-quotient test does not promise that the committed rows are close to polynomials. It promises a *fraction*, a vector of rational functions with a common denominator. The fraction's *norm* bounds the degree of that denominator, and the amount by which the numerators' degrees exceed $k-1$. A fraction of norm at most 7 has no pole where the array is read, since the $\zeta_j$ have degree 8. So it still defines an array, and an array is all that the front needs.

**Proposition (knowledge).** The probability that the verifier accepts some proof for which the extractor finds no witness is at most

```math
Q\,\mathrm{eps}+1.5\,Q^2/2^{256},
```

where $\mathrm{eps}$ is the largest round error after grinding. Before grinding, the errors are $\epsilon_1$ for the samples, those of Lemma (front) or Lemma (Keccak front), $(2k_1+e_0+5)/|L^{\circ}|$ for $\zeta$, $`\epsilon_{\gamma}`$ for the projection, and $`\prod_{i<q}(A-1-i)/n`$ for the points, which includes the chance that they decode. Here $\epsilon_1$, $`\epsilon_{\gamma}`$ and the agreement threshold $A$ are those of Theorem 1G of [the projected-quotient test](projected-quotient-testing.md), with two projections, $c'=8$ and norm at most 7.

*Proof.* Read a fraction of norm at most 7 as an array $t$, as in Lemma 5 of [the standalone proof](standalone-leaf-proof.md), and suppose that $t$ is not a witness. Outside the bad sets of the front, $\langle B,t\rangle\ne v$. That lemma has a polynomial $\Psi$, which measures how far $h$ is from the true fold. By its part (b), the check $\sum_jh(\zeta_j)=v$ forces $\Psi\ne 0$. By part (a), $\Psi$ has at most $2k_1-2+e_0+7$ roots. By part (c), if $\zeta$ is not a root, a residue that passes its check is wrong for this fraction.

So the front, fold and residue are sound for fractions, which is what Theorems 1G and 2 of the projected-quotient test ask. Its paragraph "Other mask coefficients" allows our invertible block $C$. Its non-interactive form then gives the bound, where a leaf that names another point fails to parse. The bound holds for any choice of nonces. It counts events at queries, so it covers all accepted proofs at once. ∎

In the SHAKE variant there are 71 rows ($\rho=66$), with $n=2^{16}$, $q=13$, $k_1=16$, $k_2=8$ and $k=142$. It uses $\ell=23$ samples. In the language of the test, these are packed and drawn from a common set, and we choose $A=225$ and a cutoff of 63. Using its Theorem 1G and Lemma 6, [we calculate](../../code/short-proofs/lean-payment-proof/figures.out) errors of at most $2^{-139}$ for the samples, $2^{-122.7}$ for $\zeta$, $2^{-115}$ for the projection and $2^{-107}$ for the points. We grind 5, 12 and 20 bits on the last three. The front contributes errors no larger than $2/|L|$, and the largest round error after grinding is therefore $\mathrm{eps}=2^{-127}$. The proof with cipher nodes has the same shape but 82 rows, and the proofs of Section 4 all share this $\mathrm{eps}$. The bound of Proposition (knowledge) then [reaches](../../code/short-proofs/lean-payment-proof/figures.out) 1/2 near $Q=2^{125.8}$.

### Hiding

The *view* consists of all the prover's messages and the columns on $S$. We begin by showing that the view reveals nothing and that $16\rho$ bits of every unopened column remain undetermined by it. In the SHAKE variant, this amounts to 1,056 bits. A small relation is padded with filler rows until $\rho=16$.

**Lemma (view).** For a witness and fixed good challenges, the view is uniform among the views that the verifier accepts. For each $x\notin S$, the $\rho$ data entries of column $x$ are uniform given the view and the array of the data rows.

*Proof.* Part (c) of Lemma (front), or of Lemma (Keccak front), treats the front in use. Now fix the array of the data rows, which fixes the front's messages, $B$ and $v$. What remains random is the tails and the mask rows, so the rows are uniform in a coset of the space $V$ in the proof of Theorem 3 of [the standalone proof](standalone-leaf-proof.md). The rest of the view is linear in the rows, and is accepted.

That proof splits the rest of the view into five blocks, and shows that $V$ maps onto their product. Of $K_0$ it uses only that it is a commutative $F$-algebra in which $x+\xi$ is a unit for $x\in F$, so it applies here. It also uses only tails of degree below $q$. So if $c_i$ is the coefficient of $X^q$ in tail $i$, then $V$ maps onto the product of the blocks and the $c_i$, and the $c_i$ are uniform given the view.

A tail is its interpolant on $S$ plus $c_iZ_S$, where $Z_S$ is the monic polynomial with roots $S$. So $c_i$ enters entry $i$ of column $x$ with the coefficient $M(x^{k_2})Z_S(x)$, which is nonzero. ∎

This is why the leaves need no salts. The argument relies on the random oracle, so it no longer applies once a circuit computes $H$.

**The simulator** commits to $n$ uniform columns, and arranges to learn $S$ before it has to answer. It runs the chain and the nonce rule up to the projection, on messages that are uniform subject to the two checks on $h$ and the residue. It then draws for itself the oracle's answers for nonces $0,1,\ldots$ of the last round, up to the first that passes, which gives $S$. It draws $z$ uniformly among the responses that agree with its columns on $S$. (If no nonce passes, $z$ is uniform and the output is $\bot$.) Finally it makes the chain query on $z$, and writes those answers into $H$ at the inputs that hold its label.

Part (a) below is zero knowledge. Part (b) is *simulation extractability* (SE): seeing simulated proofs does not help to prove a new statement without a witness. This is its weak form, which says nothing of a second proof of a simulated statement, such as a second signature on a message that the device has signed.

**Proposition (hiding, SE).** Let the prover's randomness be uniform, and fresh for each proof.

- (a) $N$ proofs of adaptively chosen statements with witnesses are within statistical distance $N(\mathrm{stop}+2Q/2^{256}+2Q/2^{16\rho})$ of simulated ones.
- (b) Let the attacker see $N$ simulated proofs of any statements, true or false. The probability that it gives an accepted proof of a statement that was never simulated, and no witness is extracted, is at most $`Q\,\mathrm{eps}+1.5\,Q^2/2^{256}+NQ/2^{16\rho}`$.

*Proof.* (a) We change one proof at a time, in four steps.

*Step 1.* Let the prover draw uniform labels for the leaves in place of making leaf queries, and write them into $H$ at the opened leaves when it releases the proof. The runs differ only if a leaf input was asked before, an unopened one is asked later, or the output is $\bot$. We bound these events in the new run, where the labels and the oracle are independent of the rows.

A query names one point, so it is one guess at one column. Before the proof, a column's data entries are uniform because of the tails. Afterwards, given the oracle, the labels, good challenges and the view, the prover's randomness is uniform among the values that give this view at these challenges, as in the proof of Lemma 9 of the standalone proof. So Lemma (view) applies. The first two events together have probability at most $Q/2^{16\rho}$.

For the third, follow one path from a leaf to the root and on through the chain. Each input holds the label before it and names its depth or round, so all are new except with probability $Q/2^{256}$. If they are new, $\bot$ has probability $\mathrm{stop}$.

*Step 2.* Replace the prover by a party that sends uniform messages that pass the checks, and then uniform columns that agree with $z$ on $S$. This changes nothing, by Lemma (view) and that Lemma 9, which passes from fixed challenges to adaptive ones. The oracle and the labels are the randomness of the strategy that picks the challenges.

*Step 3.* The last round's inputs are new except with probability $Q/2^{256}$. Their answers are then independent of $z$, and may be drawn first. Given $S$, the response and the columns on $S$ are uniform among agreeing pairs. Every tuple of columns agrees with the same number of responses, $|F|^{2(k-1-q)}$, so the columns may be drawn first, and uniformly.

*Step 4.* Undo step 1, now for $n$ uniform columns, at a cost of at most $Q/2^{16\rho}$. The result is the simulator.

(b) Follow the proof of Theorem 5 of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), counting the simulator's writes as queries. That proof stops at a *clash*, a new label that has already appeared in a query or as an answer. Written labels are uniform given the past, so its bound on clashes stands.

Suppose that a written input had been asked before that run of the simulator. The input holds the label of the query before it. If that query was first asked in this run, it is a clash. Otherwise we repeat the argument, down the chain and then along one fixed path of the tree, and reach a leaf input that was asked before the run. This has probability at most $Q/2^{16\rho}$ for each simulated proof.

Outside these events each label has one preimage. So the chain of a written point starts with a simulated statement, and the verifier's chain on a new statement holds no written point. Every other answer is drawn after its prefix is fixed, as that proof requires. ∎

Neither proposition covers an $H$ that is chained from blocks, a circuit that computes $H$, or faults in the prover.

**Seeded randomness.** Because the masks protect only a single set of challenges, the same randomness must never face two different sets. If a prover derives its randomness from a secret key, it has to apply a PRF to everything it sees, together with the nonce rule and a fresh value. Provided the keys are independent of the witnesses and no PRF input repeats under one key, the bound of part (a) grows by the PRF's advantage over all the provers' keys. Such a repeat gives the same proof again, which shows that the witness was the same.

A fault causing a passing nonce to be skipped would alter the challenges while the masks stay the same, and [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) use faults of this kind against deterministic lattice signatures. For this reason the prover should *rescan* the nonces before releasing a proof, checking that each one is minimal. The rescan does not catch a fault in an unopened leaf. If the fresh value also repeats, such a fault moves the challenges under the same masks, and the section "The prover's randomness" of [the standalone proof](standalone-leaf-proof.md) has this attack and a check against it.

### From the model to the programs

**Assumption (layout).** With $H$ ideal and queried as above, each proof of Section 4 is the model protocol at its sizes. Every solution of its equations and meets decodes to a witness for its statement, provided that a payment's fee and $`v_{\mathrm{bal}}`$ lie in the ranges of Proposition (supply), and every such witness encodes to a solution.

We test the programs against this. Their circuits match the test vectors for AES, Grøstl and SHAKE128. The verifiers reject false witnesses that each violate one rule (for instance a fee over the cap, a dummy that has a value, a selector with three entries, or one wrong S-box), and they reject altered statements, tables and proofs too ([SHAKE128](../../code/short-proofs/lean-payment-proof/shake.out), [AES](../../code/short-proofs/lean-payment-proof/aes.out)). For $H$ the programs use keyed BLAKE3, under public keys and the chain's labels, and [we assume](../systems/hash-modes.md) that such calls behave as a random oracle.

For the projected-quotient test, [Lean proves](../../lean/short-proofs/projected-quotient-testing/) forms of the Theorems 1G and 2 and of the Lemma 6 that Proposition (knowledge) uses, for distributions with rational probabilities and an extractor with no running time. The fronts, the propositions and the parameters of this page are argued on paper or computed by our scripts.

## 4. Sizes and times

Sizes are [means over 100 proofs](../../code/short-proofs/lean-payment-proof/figures.out). Times are [medians](../../code/short-proofs/lean-payment-proof/times.out), measured on a single core of a Xeon Platinum 8488C that has AVX-512 and GFNI (x86 instructions for binary fields). The *checks* column covers what a prover does before releasing a proof: testing the witness, verifying the proof and rescanning the nonces. The times leave out one-time work, and the hashing of the table, which is done once for each version of it.

| Statement | kB | Prove (ms) | Checks (ms) | Verify (ms) |
|------|--:|--:|--:|--:|
| SHAKE variant | 10.6 | 31 | 19 | 12 |
| SHAKE variant, no table | 11.7 | 43 | 24 | 15 |
| $\Omega$ nodes | 9.6 | 25 | 15 | 5.8 |
| Cipher nodes | 8.6 | 19 | 10 | 4.3 |
| Cipher nodes, table of $2^{14}$ rows | 8.9 | 18 | 10 | 2.5 |
| Cipher nodes, no table | 9.6 | 20 | 11 | 3.1 |
| Device's signature on SHAKE128, $n=2^{14}$ | 8.5 | 10 | 9 | 0.8 |
| Device's signature on AES, $n=2^{14}$ | 6.6 | 9 | 7 | 0.11 |
| Device's signature on AES, $n=2^{12}$ | 7.5 | 7 | 5 | 0.13 |

Each payment has room for at least $2^{36}$ notes, so a smaller table means longer paths. With cipher nodes the room is exactly $2^{36}$, and notes fill it only if every chunk and group is full when it closes. Using the table cuts about 1 kB.

The device's signature is itself a proof, whose statement includes the message. It shows a signing key $\mathsf{sk}$ from which one call yields $\mathsf{ak}$ and a second yields the value in $\mathsf{rk}$. On AES the first call is $`\mathsf{ak}=\mathrm{AES}_{\mathsf{sk}}(0)`$, with $\mathsf{sk}$ of 128 bits, so both calls are to AES-128. With a shorter code, of $n=2^{12}$ or $2^{14}$ columns, there is less hashing. These times were also measured on the Xeon. The programs sign a message that they are given. They neither form it by the rules of Section 2, which is the device's task, nor make the ledger's checks on nullifiers. Taking the signature at $n=2^{14}$, the proof and the signature together take 19.1 kB on SHAKE128, 16.2 kB with $\Omega$ nodes and 15.2 kB with cipher nodes. The payment's public fields and its memo come on top.

Holding $\mathsf{ak}$ is enough to recognize the account's keys $\mathsf{rk}$. [The unmerged ledger](../systems/unmerged-ledger.md) combines this proof, on SHAKE128, with a signature that hides the account.

## 5. Where the gain comes from

To separate the proof system from the lean statement, [we calculate](../../code/short-proofs/lean-payment-proof/figures.py) its size on the payment of [the standalone proof](standalone-leaf-proof.md), with 55 SHAKE calls, round errors of $2^{-132}$ and leaves salted with 64 bytes. That proof occupies 15.3 kB. Each row then changes one thing more. The first three rows are calculated, and the others are measured.

| Step | kB | Saving |
|---|--:|--:|
| This system, on the standalone proof's payment and terms | 13.6 | 1.7 |
| No salts | 12.7 | 0.9 |
| Round errors of $2^{-127}$ | 12.3 | 0.4 |
| The lean payment, without a table (42 calls) | 11.7 | 0.6 |
| With the table (26 calls) | 10.6 | 1.1 |
| AES and $\Omega$ nodes | 9.6 | 1.0 |
| Cipher nodes | 8.6 | 1.0 |

Of the 4.7 kB separating the standalone proof from the SHAKE variant, the proof system and its heavier grinding therefore account for 1.7. The standalone proof also provides more. Its bounds extend to quantum attackers, and with true randomness its salts hide which witness was used, for any choice of hash.

## 6. Limits and open problems

This is a proof for one shape of payment, and a ledger needs much more: a proof of a whole block, note ciphertexts, shielding of public coins, delivery of Merkle paths, restoring from a seed, viewing keys and shared accounts. Tachyon also offers [syncing through a service that holds no keys](../../goals.md#r15), optional memos, further inputs and outputs at little cost, and a shielded coinbase.

Keeping the statement lean also has drawbacks. Static nullifiers make every retry of a payment linkable to it, and a host that has produced a single proof can recognize every spend from the account. When cipher nodes are used, a new note cannot be spent before its group closes, and if each block closes a chunk this takes up to 64 blocks, or 1,024 with the table of $2^{14}$ rows. Without a table, the whole tree is one group. Because nullifiers are position-dependent, a chain reorganization that moves a note requires a new signature. A dishonest host can also misstate the change recorded in the memo, so a restoring wallet has to recompute that amount.

The proof is designed to be verified outside a circuit. A circuit verifying it so as to merge proofs would need to read the table and evaluate $H$. Soundness would then require the [random-oracle heuristic](../../07-recursion.md), and the argument we give that leaves need no salts would no longer apply.

Several questions are open.

- Are there quantum analogues of the propositions in Section 3 and of Lemma (nodes)?
- Is the game of Appendix A hard for the real AES-256, or with 128-bit salts?
- Are seven elements optimal for descent, if each round keeps one running claim and has error exactly $1/|L|$?
- Can the signer run on device hardware in constant time, and withstand repeated faults?

## 7. Prior work

Notes, commitments, nullifiers and the names of the keys follow Zerocash, Sapling and Orchard. The closest work in spirit is that of [Chiang et al.](https://eprint.iacr.org/2025/113), who build anonymous ledger transactions from AES with VOLE-in-the-head proofs. [Baum et al.](https://eprint.iacr.org/2024/490) check an S-box with the same pair of equations, up to a squaring. [Aguilar-Melchor et al.](https://eprint.iacr.org/2023/492) shorten the Merkle trees of batch signatures by choosing the hash's key late, as we do for cipher nodes.

SmallWood, designed by [Feneuil and Rivain](https://eprint.iacr.org/2025/1085), targets small instances like ours. In [Baum et al.](https://eprint.iacr.org/2026/109), Keccak's rounds are run both forward and backward from committed states, while [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) handle batches of hashes through a layer-wise reduction. The pin is an out-of-domain sample similar to those of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). [Frigo and shelat](https://eprint.iacr.org/2024/2010) put committed pads on a sumcheck, and our bit packing follows [Diamond and Posen](https://eprint.iacr.org/2024/504).

Descent has relatives in the basis switching of [Liu and Zhang](https://eprint.iacr.org/2025/594) (their Section 6), and in the way that [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220) prove a trace through a tower of rings. In these notes it also appears as the standalone proof's Frobenius rounds. The fee cap comes from [the flat design's ledger](../systems/flat-ledger-theorems.md), and the device that signs by proving comes from [our AES proof signature](../signing/aes-proof-signature.md).

## Appendix A. Cipher nodes bind

An attacker chooses the contents of chunks, sees their salts, and tries to open a leaf to a value that the chunk does not hold there. We state this as a game of our own, whose letters are local to this appendix.

**The node game.** $E$ is an ideal cipher with a 256-bit key and a 128-bit block, which may be queried in both directions. $H$ takes strings, and $g$ takes a 256-bit state and a 64-byte block. They are random functions to 256 bits, independent of each other, of $E$ and of the proof's oracle.

An *object* $X$ is a string of $B\ge 1$ blocks that names a tree of at most $4B$ nodes, with distinct 128-bit positions. Each of a node's inputs $a,b$ is a 128-bit word of $X$ or the value of a child node. The object's salt $(s,s')$ is the last state of $g$, chained over the blocks of $X$ from the state $H(X)$. A node has the plaintext $T=s+\mathrm{position}$, the key $`K^{*}=(a+s')\Vert b`$, the ciphertext $`C^{*}=E_{K^{*}}(T)`$ and the value $`C^{*}+T`$.

The attacker wins with an object, a node and a key $`K\ne K^{*}`$ such that $`E_K(T)=C^{*}`$. It makes $Q$ queries to $E$, $H$ and $g$, including those for this salt and this $E_K(T)$. When an object's salt is drawn, the game evaluates all its nodes, from the bottom up and free of charge.

A chunk of $2^{12}$ leaves of 32 bytes, with one lowest node to a leaf, has $B=2^{11}$ and $2^{13}-1$ nodes. For a group of $2^6$ records of 48 bytes, with two lowest nodes to a record, the figures are $B=48$ and 191 nodes. A path that begins at a word other than the one the object holds there and arrives at the true root, under the true salt and positions, wins the game at the highest node where its inputs and the true ones differ. An object with another object's root and salt among its words, like a group, binds those too.

**Lemma (nodes).** For $`4Q<2^{128}`$, $p=1/(2^{128}-4Q)$ and any integer $\kappa\ge 1$,

```math
\Pr[\text{win}]\le\frac{Q^2}{2^{256}}+\frac{16Q^2p}{2^{128}}+\kappa Qp+2^{129}\,\frac{(4Qp)^{\kappa+1}}{(\kappa+1)!}.
```

The main term is $\kappa Qp$, for $Q$ guesses that each aim at up to $\kappa$ nodes. [We compute](../../code/short-proofs/lean-payment-proof/figures.out) that the bound is below 1/2 at $Q=2^{122.4}$, with $\kappa=20$, and below $2^{-20}$ at $Q=2^{105.3}$, with $\kappa=6$.

*Proof.* We stop the game at the first of five events.

*Clash:* an answer of $H$ or $g$ equals an earlier answer, or a state asked so far. Query $i$ has at most $2i-1$ targets, which gives the first term.

Before a clash, the chains of two objects share no query, and each is asked in order. So a salt is uniform when it is drawn, for an object that is already fixed. Each object has cost $B$ queries of its own, so the table of entries $(K,P,C)$ of $E$, nodes included, has at most $4Q$ entries. A new entry therefore takes a given value with probability at most $p$.

For the next two events, pair a node with an entry $(K,P,C)$ that was made before the node's salt was drawn. There are at most $8Q^2$ such pairs. We need not pair nodes of one object, since they have distinct $T$.

*Old:* $`(K^{*},T)=(K,P)`$, so that the node's entry is not new. First, $T=P$ has probability $2^{-128}$. Then $a+s'$ is uniform if $a$ is a word of the object, and otherwise $a$ is the value of a new entry. Either way the keys match with probability at most $p$.

*Early:* $T=P$, and the new $`C^{*}`$ equals $C$. This also has probability at most $p/2^{128}$. Old and Early together give the second term.

*Load:* more than $\kappa$ nodes share a $T$, or share a $`C^{*}`$. Suppose that some events have probabilities $p_1,p_2,\ldots$ given the past, and always $\sum p_i\le\lambda$. Then the mean number of sets of $j$ events that all occur is at most $\lambda^j/j!$. This follows by induction on the steps, since

```math
\frac{(\lambda-p_1)^j}{j!}+p_1\frac{(\lambda-p_1)^{j-1}}{(j-1)!}\le\frac{\lambda^j}{j!}.
```

Fix a 128-bit value. An object of $M$ nodes has it as a $T$ with probability $M/2^{128}$, and at most once. A node has it as $`C^{*}`$ with probability at most $p$. Take $\lambda=4Qp$ and $j=\kappa+1$, and sum over all values, for $T$ and for $`C^{*}`$, to get the last term.

*Late:* a new query to $E$ gives an entry whose $(P,C)$ is the $`(T,C^{*})`$ of a node. The query names $P$ or $C$, and so at most $\kappa$ nodes, and its answer matches the other half of one with probability at most $\kappa p$. This gives the third term.

A win is two entries with equal $(P,C)$, one of which is a node's. If the later of the two is a node's then Early occurred, and if not then Late did. ∎

The second pass is what keeps the table to $4Q$ entries, and the independent $s'$ is what makes Old rare. So the lemma does not cover salts made in one pass, or salts of 128 bits, where $s'$ is absent or a function of $s$.
