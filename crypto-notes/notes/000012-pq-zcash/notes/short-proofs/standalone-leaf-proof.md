# A standalone zero-knowledge proof of a payment in 15 kB

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a wallet attaches to each payment a zero-knowledge proof that the payment is valid. These *wallet proofs* are built on elliptic curves, and anyone can merge several of them into one. Suppose that we give up merging, and ask only for a proof that stands alone and hides its witness. How short can hashes make it, and how much can we prove about it?

This page builds such a proof, with no trusted setup, for statements about Keccak, the permutation inside SHA-3 and SHAKE. A payment with two inputs and two outputs makes 55 Keccak calls, and its proof takes 15.3 kB. [Our prototype](../../code/short-proofs/standalone-leaf-proof/README.md) makes it in about 17 ms and verifies it in about 3 ms, on one core. That payment holds no signature and no *exclusion proofs*, which show that the notes (coins) being spent were not spent before. Adding exclusion proofs for seven periods brings it to 337 calls and 23.6 kB. For comparison, [our estimate](../../code/shared/tachyon-sizes/tachyon_sizes.out) for Tachyon's *compressed wallet proof*, the form in which a wallet sends its proof, is 6.2 kB. An aggregator can still merge Tachyon's proof, by verifying it inside its own circuit.

We prove knowledge soundness and zero knowledge in the random-oracle model, against both classical and quantum attackers. At this size the soundness bound lasts until about $2^{128}$ classical or $2^{65}$ quantum queries. If the prover's random bits are truly uniform, the proof also hides which witness was used from an attacker of unlimited power, whatever the hash function.

## The idea

We start from the pattern of [Ligero](https://eprint.iacr.org/2022/1608), by Ames, Hazay, Ishai and Venkitasubramaniam. The prover spreads its witness over the rows of a matrix, encodes each row with a Reed–Solomon code, and puts the columns in a Merkle tree. The verifier checks the prover's claims against a few random columns. The proof is short if the columns are short and few of them are opened.

### Commit to little

A Keccak call runs 24 rounds on a state of 1,600 bits. Our prover commits to the call's input and to three *checkpoints*, the states after rounds 6, 12 and 18. That is 6,080 bits, where the input and every intermediate state would take 38,080.

The checkpoints cut a call into four segments of six rounds. Lay the segments of all the calls side by side, and they make one wide circuit with six layers. A sumcheck turns a claim about one layer's outputs into a claim about its inputs, as in the protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396), which [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) apply to batches of hashes. After six layers, all that is left is one linear claim about the committed data. The bits are packed densely into elements of a binary field, following [Diamond and Posen](https://eprint.iacr.org/2024/504), and a few more rounds turn the claim into one about evaluations of the rows.

Fewer checkpoints would mean shorter columns but more layers. With three, the opened columns take 3.6 kB and the layers take 3.5 kB.

### Open few columns

For the payment, the matrix has 113 rows. Each is a polynomial of degree below $k=233$ over $`\mathbb{F}_{2^{16}}`$, evaluated at $n=49{,}152$ positions. An opened column brings a Merkle path and a salt with it, and the openings together make up two thirds of the proof.

A cheating prover whose claims agree with fewer than $a$ columns survives each opening with probability below $a/n$, so we want $a$ small. The usual analysis stops at the Johnson bound, $a\approx\sqrt{nk}$, which is about 3,400 here. There an opening is worth under 4 bits, and we would need 31 of them. We go down to $a=326$, not far above $k$, where an opening is worth over 7 bits and 16 are enough. Both counts aim at 132 bits, of which a proof of work supplies about 16.

The price is that the commitment is no longer sure to tie the prover to a short list of possible rows. How many choices of polynomials can agree with one matrix on 326 columns? Counting says only that there are at most about $2^{1852}$, as [we compute](../../code/short-proofs/standalone-leaf-proof/rounds.out). So straight after the commitment, the verifier asks for a random combination of the rows, at a random point of a huge extension field. We call the answer the *pin*. It has 3,984 bits, more than twice 1,852, so by the birthday bound it is very unlikely that any two members of the list give the same answer. For 498 bytes, the prover is pinned to at most one member before the sumcheck starts.

This is the out-of-domain sample of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) taken to an extreme. [The deep pin](deep-pin.md) develops it without zero knowledge, and here we make it hide.

### Hide what is sent

Suppose that a row $f$ holds two secrets, as its values at two points $\zeta_1,\zeta_2$ that are not positions, and that the verifier will see it at one position $x$. Add $`(X-\zeta_1)(X-\zeta_2)\,\eta`$ to the row, for a uniform field element $\eta$. The secrets are unchanged, and $f(x)$ is now uniform. To cover 16 openings, $\eta$ becomes a random polynomial, which we call the *row tail*.

The sumcheck's messages are hidden by one-time *pads*. As in the work of [Frigo and shelat](https://eprint.iacr.org/2024/2010), the pads are committed along with the witness, so the final linear claim can account for them.

The pin and the last few messages are linear combinations of the rows, and five random *mask rows* hide those. They do so perfectly whenever the verifier's challenges pass a public test, which mostly asks that some matrices have full rank. We call such challenges *good*, and a prover that gets others starts again. At good challenges, the messages and opened columns are exactly uniform among those that the verifier would accept.

That leaves the Merkle digests of the unopened columns. To make a leaf of the tree, we mask the column's digest with a universal hash of a 512-bit salt, and then hash the result together with the salt. This is a variant of [Halevi and Micali](https://doi.org/10.1007/3-540-68697-5_16)'s commitment (Definition 19 in [Unruh](https://eprint.iacr.org/2015/361)), with one key shared by all the leaves. The salt is 256 bits longer than the leaf, and that surplus makes the leaf almost independent of the column, for any hash function.

## What we prove

We first build an interactive [*oracle proof*](https://eprint.iacr.org/2016/116), in the sense of Ben-Sasson, Chiesa and Spooner, whose verifier reads only a few columns of the matrix. Merkle trees and Fiat–Shamir then make it a single message. Each round has a *round error*, the probability that its challenge rescues a cheating prover. *Grinding*, a small proof of work on the challenge, lowers that error by one bit for each bit of work. Our parameter sets have 256-bit digests, and round errors below $2^{-\lambda}$ after grinding, with $\lambda=128$ or 132. The 15.3 kB proof uses the *main set*, which has $\lambda=132$.

- **Knowledge soundness (Theorem 4).** A witness can be extracted from an accepted proof, without rewinding the prover. At $\lambda=132$ the bound gives 128.4 bits against classical attackers and 65.5 against quantum ones, and at $\lambda=128$ it gives 127.6 and 63.5. On this page, "$`b`$ bits" means that a bound reaches 1 at $2^b$ queries.
- **Witness indistinguishability, for any hash (Theorem 5).** With *true randomness*, meaning exactly uniform and independent bits, one proof shows which of two witnesses was used with advantage at most $2^{-118}$.
- **Zero knowledge (Theorem 6).** With true randomness, a simulator that may program the oracle can imitate the prover without a witness.
- **Simulation extractability (Theorem 7).** Extraction still works after the attacker has seen simulated proofs, for any statement that was not simulated. Showing it $2^{40}$ of them costs at most half a bit.
- **Seeded randomness (Theorem 8).** The main set uses 3.2 MB of random bits, so a wallet will want to expand them from a secret key, a nonce, the statement and the witness. Our timings above are for such *seeded randomness*. If the expansion is pseudorandom, both kinds of hiding survive against bounded attackers, even ones who choose the nonces. The exception is a repeat: under one key, the same statement, witness and nonce give the same proof, which shows that the witness was the same.

These proofs are on paper, and Lean proves only [separate algebraic steps](#lean-and-code) of them. Theorems 4, 6 and 7 use a random oracle, and the relation being proved must not call it. So there are two families of hashes: SHAKE for the ledger, and BLAKE3's compression function for the proof. We call the latter with our own flags and counters, and we [assume that such calls act as a random oracle](../systems/hash-modes.md).

Witness indistinguishability says nothing about a statement that has only one witness. To make it hide which note was spent, the payment relation has a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a preimage of zero under a tagged hash counts as a witness for every statement. Nobody generates a secret, since the target is a public constant. We assume that a preimage exists, so that there is a second witness, and that it is hard to find, since whoever found one could forge proofs. The public statement must hide the note as well, and that is a computational assumption.

## Where it stops

**The proof stands alone.** It cannot be merged, *lifted* (moved to a newer state of the ledger) or *rerandomized* (turned into an unlinkable copy). Verifying it inside another proof would make Theorems 4, 6 and 7 heuristic. It would also be expensive. With the payment's hashes changed to BLAKE3, [our mergeable proof system](blake3-leaf-proof.md) gives a proof of 50 kB (see [the price of standing alone](#the-price-of-standing-alone)). There we estimate that our verifier, as written, would cost over twenty times as much as that proof's to run in a circuit.

**The payment is a thin one.** Without exclusion proofs, validators must keep a long window of *nullifiers*, the values that mark notes as spent, check each new one against them, and accept spends only of notes made in the current period or the one before. Our statement with exclusion proofs spends only notes made in the last seven periods or the current one, and like the other larger statements it serves to measure cost and is not a complete relation. If a broadcast payment fails, its retry can be linked to it. We prove nothing about a ledger built on these payments.

**An honest prover can fail.** It has four attempts to get good challenges. On the main set an attempt aborts with probability at most about $2^{-7}$ in the random-oracle model and with true randomness, so all four do with probability at most about $2^{-28}$ (see "Completeness").

**Faults can leak the witness.** If our prover repeats a nonce while a hardware fault changes its commitment, it opens the same rows at new positions, and enough such proofs reveal them. The section "The prover's randomness" describes this attack, a check against it (Lemma 15), and the faults that the check misses.

## Notation and security definitions

$`F[X]_{<j}`$ is the space of polynomials of degree below $j$ over a field $F$, and $\deg 0=-\infty$. We write $\langle c,v\rangle=\sum_ic_iv_i$, for arrays as well as vectors. For a field $K$, a point $\tau\in K^{\nu}$ and an integer $`j<2^{\nu}`$ with bits $j_i$, put

```math
\mathrm{eq}(\tau,j)=\prod_i\big(j_i\tau_i+(1-j_i)(1-\tau_i)\big).
```

On the cube $`\{0,1\}^{\nu}`$ this is 1 at $j$ and 0 elsewhere. We put $p_0=2^{-256}$, the probability of guessing a digest, and write $\mathrm{KL}$ for relative entropy in nats.

The oracle proof is sound in the sense that a prover without a witness needs a lucky challenge in some round.

**Definition 1 (round-by-round knowledge, late extractor).** A public-coin oracle proof has rounds $i=1,\ldots,R$, each a prover message $m_i$ and then a challenge $\chi_i$, uniform in a fixed set. It has errors $\varepsilon_1,\ldots,\varepsilon_R$ with extractor $\mathcal{E}(\mathsf{st},m_1,\chi_1,\ldots,m_R)$ if every prefix $(\mathsf{st},m_1,\chi_1,\ldots,m_i)$ defines a set $`\mathcal{B}_i`$ of challenges such that (a) $`\Pr[\chi_i\in\mathcal{B}_i]\le\varepsilon_i`$, and (b) on every accepted transcript with $`\chi_i\notin\mathcal{B}_i`$ for all $i$, the output of $\mathcal{E}$ is a witness for the statement $\mathsf{st}$.

The extractor is late in that it needs the prover's last message, so this is weaker than the notion of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). By the proof of Lemma 6 of [the deep pin](deep-pin.md), it is a case of the relaxed notion that [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) introduce and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) use against quantum queries.

**Runs.** The non-interactive proof uses a random oracle $\mathsf{O}$, whose values are independent and uniform. The relations are fixed before $\mathsf{O}$ is sampled, and do not call it. A *run* holds all the parties together, and puts no bound on their computation. It has a quantum work register and a classical *history*, a list that only grows. To measure a value is to copy it to the history. Each step is of one of three types, and the history determines which.

- A *free step* is an isometry that does not touch $\mathsf{O}$.
- A *quantum query* maps $|y,\eta\rangle$ to $|y,\eta\oplus\mathsf{O}(y)\rangle$.
- A *recorded query* reads $y$ from the history and appends $\mathsf{O}(y)$.

Verifiers, honest provers, simulators and classical adversaries make recorded queries. We count these separately, since a busy ledger makes a great many. An $(N,C)$ run has at most $N$ quantum and $C$ recorded queries on every history. *Query* alone means either kind, and $\bar{N}=N+C$.

**The prover.** An *index* describes a relation and the parameters of its proof. The verifier knows a fixed list of *registered* indices, each named by its digest $\mathrm{ix}$. The index is public, and we assume that all transactions of a class share one. $\mathsf{Prove}(\mathrm{ix},\mathsf{st},w)$ makes at most four *attempts*, and returns the first proof that it obtains, or $\bot$. So $N_P$ requests for a proof lead to at most $N_A=4N_P$ attempts.

Four games define security. An advantage is the difference between two probabilities of output 1.

**Definition 2 (straight-line knowledge).** The adversary outputs records $(\mathrm{ix},\mathsf{st},\mathsf{pf})$, and the verifier $V$ runs on each. The extractor simulates $\mathsf{O}$ perfectly and measures its own state once, at the end. The error is the probability that, for some accepted record, its output is not a witness.

**Definition 3 (witness indistinguishability).** All hash functions are fixed and known, and a bit $b$ is secret. Up to $N_P$ times, adaptively, the adversary submits $(\mathrm{ix},\mathsf{st},w_0,w_1)$ with two witnesses and receives $\mathsf{Prove}(\mathrm{ix},\mathsf{st},w_b)$. It may be unbounded or quantum, but its requests and their answers are classical.

**Definition 4 (zero knowledge).** The adversary submits up to $N_P$ triples $(\mathrm{ix},\mathsf{st},w)$, each with a witness. It receives $\mathsf{Prove}(\mathrm{ix},\mathsf{st},w)$ in the real game, and $\mathsf{Sim}(\mathrm{ix},\mathsf{st})$ in the ideal one. The simulator may *write* pairs of an input and a value into the history, and later queries at that input return the last value written. The adversary is idle while a request is answered.

**Definition 5 (simulation extractability, new statements).** This is the game of Definition 2, except that the adversary first runs $\mathsf{Sim}$ up to $N_P$ times on any pairs $(\mathrm{ix},\mathsf{st})$, true or false. A record counts only if its pair was never simulated.

## The relation

A payment is mostly hashing, with a little glue between the hashes. Take one step up a Merkle tree whose nodes have five children. A Keccak call hashes five 256-bit values, and the output of the call below must equal one of them, chosen by secret bits. We call the equality a *link* and the choice a *selection*. Amounts need *adders*, and an equality that applies only when some bit is set is a *gate*. These pieces and affine equations make up our whole language.

### Calls

A round of Keccak-p[1600] applies an $`\mathbb{F}_2`$-linear layer $\mathsf{L}$, then a quadratic layer $\chi^{\mathsf{K}}$, and then adds a constant. The quadratic layer acts on each row of five bits, by $`\chi^{\mathsf{K}}(\mathsf{x})_i=\mathsf{x}_i+\mathsf{x}_{i+2}+\mathsf{x}_{i+1}\mathsf{x}_{i+2}`$ with $i$ modulo 5.

There are $n_c\le 2^{\nu}$ calls, where $\nu\ge 1$. Each has $`n_sn_{\ell}`$ rounds, cut into $n_s$ segments of $`n_{\ell}`$ rounds. For each call $`j<n_c`$, the vector $`w\in\mathbb{F}_2^W`$ holds an input of five 256-bit *slots*, and $n_s-1$ checkpoints of 1,600 bits. It also holds auxiliary bits, and padding bits that no equation reads.

Keccak's state has 25 lanes of 64 bits. Segment 0 starts with the five slots in lanes 0 to 19, a public value added to lane 16, a second public value in lane 20, and 256 zero bits. Segment $g\ge 1$ starts from checkpoint $g$. Let $`s_j^{(0)}\in\mathbb{F}_2^{1600n_s}`$ be the starts of the segments of call $j$, side by side. All segments advance together, each with its own public round constants:

```math
s_j^{(\ell+1)}=\chi^{\mathsf{K}}(\mathsf{L}s_j^{(\ell)})+\mathrm{rc}^{(\ell)},\qquad \ell<n_{\ell}.
```

The last segment begins at bit $m_0=1600(n_s-1)$, and the call's output $`\mathrm{out}_j`$ is bits $m_0,\ldots,m_0+255$ of $`s_j^{(n_{\ell})}`$. Outputs and inner states are functions of $w$, and are not part of it. To fill the cube, put $s_j^{(\ell)}=0$ for $`n_c\le j<2^{\nu}`$.

With 24 rounds, this one layout covers both standard functions. If a three-byte tag and the padding go in lane 20, a call is SHAKE128 on 160 bytes and the tag, cut to 256 bits. If they go in lane 16, and the last slot and lane 20 are zero, it is SHAKE256 on 128 bytes and the tag.

### Equations and their weights

The verifier will check all the equations at once, through a random linear combination. The coefficient of an equation is its *weight*, a polynomial in variables that the verifier later sets at random. Most weights are a factor for the call or link, times a factor for the bit. That product form is what lets one sumcheck run across all the calls.

Let $`K=\mathbb{F}_{2^{\kappa}}=\mathbb{F}_2(\mathsf{g})`$, and take variables $`\tau_1,\ldots,\tau_{\nu}`$, $\alpha_1,\alpha_2,\ldots$ and $`\mathsf{a}_0,\mathsf{a}_1,\ldots`$. The factor for bit $m$ is

```math
\mathsf{c}_m=\mathsf{a}_{\lfloor m/\kappa\rfloor}\,\mathsf{g}^{m\bmod \kappa}.
```

Since the equations are over $`\mathbb{F}_2`$, a run of $\kappa$ of them can share a variable, each with its own power of $\mathsf{g}$.

A *committed string* is a slot or any other string of bits of $w$. A *public string* is a constant or a part of $\mathsf{st}$. The index lists equations over $`\mathbb{F}_2`$ of four kinds, and $w$ is a witness if all of them hold.

1. **Checkpoints.** Each segment ends where the next begins: for $`j<n_c`$ and $`m<m_0`$, bit $m$ of $`s_j^{(n_{\ell})}`$ equals bit $1600+m$ of $s_j^{(0)}$. The weight is $`\mathrm{eq}(\tau,j)\,\mathsf{c}_m`$.
2. **Links.** Bit $`b<256`$ of a left string equals bit $b$ of a right string, with weight $`\alpha\,\mathsf{c}_{m_0+b}`$. Each call has exactly one link whose left string is $`\mathrm{out}_j`$, and there $\alpha=\mathrm{eq}(\tau,j)$. Any other link has a committed left string, and its $\alpha$ is a variable $\alpha_l$ of its own. The right string is public, committed, or a selection $`S_0+\sum_{i=1}^4e_i(S_0+S_i)`$ from the slots $S_0,\ldots,S_4$ of a call, with witness bits $e_i$.
3. **Gates.** $`(e+e'+e'')(A_b+A'_b+A''_b)=0`$ for each $b$ below a length of at most 256. Here $e,e'$ are witness bits or 0, and $e''$ is a constant. The strings $A,A'$ are committed or 0, and $A''$ is public. The weights are $`\alpha_l\,\mathsf{c}_{m_0+b}`$, with a variable $\alpha_l$ of the gate's own.
4. **Single equations.** Each has a weight $`\mathsf{c}_m`$ of its own, with $m\ge m_0+256$. They are the equations $`e_ie_{i'}=0`$ for $`i<i'`$ in each selection, any affine equations in witness bits and public bits, and the equations of adders.

An adder acts on committed strings $x,y,z$ of $n'$ bits, where the top bits of $y$ may be the constant 0. Its carries need not be committed, since they can be read off as $c_i=x_i+y_i+z_i$ for $`i<n'`$. Put $`c_{n'}=0`$. The adder requires that $c_0$ equal a constant $`c_{\mathrm{in}}`$, and that $`(y_i+z_i)(x_i+z_i)+c_i+c_{i+1}=0`$ for $`i<n'`$. A comparison $`x<z`$ is an adder with a free $y$ and $`c_{\mathrm{in}}=1`$.

Let $`E_e(w)\in\mathbb{F}_2`$ be the sum of the two sides of equation $e$, and let $`\mathrm{wg}_e`$ be its weight. The next lemma says that a false equation cannot cancel out of the weighted sum, and that the glue and the quadratic layer both come down to inner products.

**Lemma 1 (relation).** (a) The weights are linearly independent over $`\mathbb{F}_2`$, homogeneous of degree 1 in the $`\mathsf{a}_u`$, and of total degree at most $\nu+1$.

(b) Let $`\mathsf{U}=(\mathsf{c}_0,\ldots,\mathsf{c}_{m_0+255},0,\ldots,0)`$ have length $1600n_s$. Then

```math
\sum_e\mathrm{wg}_eE_e(w)=\sum_j\mathrm{eq}(\tau,j)\langle\mathsf{U},s_j^{(n_{\ell})}\rangle+\langle\mathsf{Y}_G,\mathsf{u}_G\rangle+\langle\upsilon,w\rangle+v_0.
```

The *glue* vectors $`\mathsf{Y}_G,\mathsf{u}_G`$ have four entries per selection, one per gate and one per adder bit. They are affine in $w$, and $`\mathsf{Y}_G`$ has entries in $`\mathbb{F}_2`$ that do not depend on the variables. The vector $\upsilon\in K^W$ and the constant $v_0$ do not depend on $w$.

(c) For all $\mathsf{U},\mathsf{x}\in K^{1600n_s}$, we have $\langle\mathsf{U},\chi^{\mathsf{K}}(\mathsf{x})\rangle=\langle\mathsf{U}^{\mathrm{lin}},\mathsf{x}\rangle+\langle\mathsf{Y},\mathsf{u}\rangle$, where on each row of five

```math
\mathsf{U}_i^{\mathrm{lin}}=\mathsf{U}_i+\mathsf{U}_{i+3},\qquad\mathsf{Y}=(\mathsf{x}_1,\mathsf{x}_3,\mathsf{x}_0),\qquad\mathsf{u}=(\mathsf{U}_0\mathsf{x}_2+\mathsf{U}_4\mathsf{x}_0,\ \mathsf{U}_1\mathsf{x}_2+\mathsf{U}_2\mathsf{x}_4,\ \mathsf{U}_3\mathsf{x}_4).
```

(d) For a witness, every call computes all its rounds, every selection equals one slot, and every adder has $`x+y+c_{\mathrm{in}}=z`$ over the integers.

*Proof.* (a) A combination of the weights with coefficients in $`\mathbb{F}_2`$ is $`\sum_m\mathsf{c}_mE'_m`$ with $`E'_m\in\mathbb{F}_2[\tau,\alpha]`$. Suppose that it is zero. The coefficient of $`\mathsf{a}_u`$ times a monomial in $(\tau,\alpha)$ is an $`\mathbb{F}_2`$-combination of $1,\mathsf{g},\ldots,\mathsf{g}^{\kappa-1}$, which are independent. So every $`E'_m`$ is zero. For $`m<m_0+256`$, $`E'_m`$ is a combination of the $\mathrm{eq}(\tau,j)$ and the $\alpha_l$. These are independent, and each belongs to one equation, because each call has one output link. For larger $m$, $`E'_m`$ is the coefficient of a single equation.

(b) Collect the quadratic terms. A selection in a link with factor $\alpha$ gives the four pairs of entries $`\big(e_i,\ \alpha\sum_b\mathsf{c}_{m_0+b}(S_0+S_i)_b+\sum_{i'>i}\mathsf{c}\,e_{i'}\big)`$, where $\mathsf{c}$ is the weight of $`e_ie_{i'}=0`$. A gate gives $`\big(e+e'+e'',\ \alpha_l\sum_b\mathsf{c}_{m_0+b}(A+A'+A'')_b\big)`$. An adder bit of weight $\mathsf{c}$ gives $`(y_i+z_i,\ \mathsf{c}(x_i+z_i))`$. The ends of the segments make up the first sum, and all other terms are affine in $w$.

(c) Expand $`\sum_i\mathsf{U}_i\mathsf{x}_{i+1}\mathsf{x}_{i+2}`$, and group its five terms by $`\mathsf{x}_1,\mathsf{x}_3,\mathsf{x}_0`$.

(d) The checkpoints chain the segments. In a selection, at most one $e_i$ is 1. In an adder, $y_i+z_i=x_i+c_i$ and $x_i+z_i=y_i+c_i$, and $(x+c)(y+c)+c$ is the majority of three bits $x,y,c$. So $c_i$ is the carry into position $i$, $z_i$ is the sum bit, and no carry leaves. ∎

We use Keccak only through (c). So the proofs below hold for any round made of a linear map, a quadratic map written as in (c), and a constant.

## Testing the committed matrix

The prover will make two assertions about its rows $f=(f_1,\ldots,f_r)$. The first is the pin, $y_0=\langle\varphi,f(\xi)\rangle$. The second is the claim that is left after the sumcheck, which has the same shape: $y'=\langle\psi,f(\theta)\rangle$. This section shows how a few opened columns can check both.

If the pin is true, then $(\langle\varphi,f\rangle-y_0)/(X-\xi)$ is a polynomial, and the verifier can compute its value at a position from the column there. The same goes for the claim. The prover could send both quotients, to be compared with the opened columns. But on the main set the first has 232 coefficients, each as long as the pin, so it would take 116 kB. Instead the verifier picks two random linear maps down to the small field, and the prover sends only the two projected polynomials. This *response* takes under 1 kB.

This is a form of the [projected-quotient test](projected-quotient-testing.md). We follow Lemmas 1 to 3 and Theorem 1 of [the deep pin](deep-pin.md), with one change. The last two rows, the *response masks*, are also projected directly, beside the quotients, so that they can hide the response.

### The test

Let $F$ be any finite field, and put $Q=|F|$. Fix the following integers.

| Symbol | Meaning | Condition | Main set |
|-|-|-|-|
| $r$ | Number of rows | $r\ge 2$ | 113 |
| $k$ | Honest rows have degree below $k$, and quotients and response masks below $d=k-1$ | $k\ge 2$ | 233 |
| $t$ | Degree of the pin's field over $F$ | $t\ge 2$ | 249 |
| $D$ | Lower bound on the degree of the claim's point | $D\ge 2$ | 8 |
| $t_0$ | A cutoff used in the analysis | $1\le t_0\le t$ | 93 |
| $a$ | Threshold of agreement | $a\ge d+t_0$ | 326 |
| $n$ | Number of columns | $n\ge a$ | 49,152 |

Fix also two reals $\mu,\mu'>0$, which trade one error term against another. The committed matrix is an arbitrary set $\mathcal{P}$ of $n$ *points* $(x,v_x)\in F\times F^r$, with distinct positions $x$ and columns $v_x$. We name a point by its position, and for $S\subseteq\mathcal{P}$ we put $`Z_S=\prod_{x\in S}(X-x)`$. For any vector $v$ with $r$ entries, $v^{\mathsf{M}}$ is the pair of its last two entries.

**The pin.** Let $K_0$ be the extension of $F$ of degree $t$. The pin challenge $(\xi,\varphi_0)$ is uniform in $K_0^2$, and it defines $\varphi=(1,\varphi_0,\ldots,\varphi_0^{r-1})$. The prover answers with $y_0\in K_0$. For $c\ne 0$ in $K_0^r$, the value $\langle\varphi,c\rangle$ is a nonzero polynomial in $\varphi_0$ of degree below $r$, so it vanishes with probability at most $`\varepsilon_{\varphi}=(r-1)Q^{-t}`$.

**The claim.** Let $M'\in F[X]$ be monic, with all its irreducible factors of degree at least $D$. Put $\mathcal{R}=F[X]/M'$, and let $\theta$ be the class of $X$. A *claim* is such an $M'$, with a vector $\psi\in\mathcal{R}^r$ and a value $y'\in\mathcal{R}$. For $c\in F[X]$, the value $c(\theta)$ is a unit exactly when $\gcd(c,M')=1$. So $x-\theta$ is a unit for $x\in F$, and a nonzero $c$ for which $c(\theta)$ is not a unit has degree at least $D$.

**The projection.** For $\xi\notin F$, each column gives the verifier a vector in the $F$-space $\mathcal{A}=K_0\times\mathcal{R}\times F^2$:

```math
\mathrm{qu}(x,v)=\Big(\frac{\langle\varphi,v\rangle-y_0}{x-\xi},\ \frac{\langle\psi,v\rangle-y'}{x-\theta},\ v^{\mathsf{M}}\Big).
```

The projection challenge $\gamma=(\gamma^{(1)},\gamma^{(2)})$ is two independent uniform $F$-linear maps $\mathcal{A}\to F$. A response $`z\in F[X]_{<d}^2`$ *agrees* at $x$ if $z^{(l)}(x)=\gamma^{(l)}(\mathrm{qu}(x,v_x))$ for $l=1,2$. A linear map $\gamma_1:\mathcal{A}\to F$ also acts on $\mathcal{A}[X]$, coefficient by coefficient. This action is $F[X]$-linear, and commutes with evaluation at $x\in F$.

### What the test binds is a fraction

One would hope that a response agreeing at $a$ points shows that the matrix agrees there with polynomials. Over a small field it does not. Take honest rows $f$ and add a pole: commit to $v_x=f(x)+b/(x-c)$, for a nonzero $b\in F^r$ and some $c\in F$ that is not a position. No choice of polynomials of degree below $k$ agrees with this matrix in more than $k$ columns. Yet if the prover gives the pin and the claim of this rational function, the vectors $\mathrm{qu}(x,v_x)$ follow a polynomial plus a single term $A/(x-c)$, with $A\in\mathcal{A}$. Both projections kill $A$ with probability at least $Q^{-2}$, which is $2^{-32}$ on the main set, and then a response agrees everywhere.

More projections would make the response longer. Instead we accept rational functions, and the next section reads a would-be witness out of any that has only a few poles. Roughly, each further pole costs the prover another factor of $Q^{-2}$, and so does each wrong column that it hopes to pass off as agreeing. The following definitions keep that account.

The *norm* of a pair $(p,g)\in F[X]\times F[X]^r$ is $\max(\deg p,\max_i\deg g_i-d)$, so honest rows $(1,f)$ have norm 0 and the example has norm 1. A *fraction* is a pair $\pi=(p,g)$ with $p$ monic and $\gcd(p,g_1,\ldots,g_r)=1$, and $`s_{\pi}\ge 0`$ is its norm. It *fits* $x$ if $p(x)v_x=g(x)$, in which case $p(x)\ne 0$ by coprimality. Let $`u_{\pi}\ge 0`$ be least such that $\pi$ fits at least $`a-u_{\pi}`$ points.

A *candidate* is a fraction with $`s_{\pi}+u_{\pi}<t_0`$. Its weight is $`\mathrm{wt}(s_{\pi},u_{\pi})`$, where

```math
\mathrm{wt}(s,u)=Q^{-2(s+u)}\,\frac{n^u}{u!}\,\exp(n/Q^2).
```

The weight will bound the probability that the projection lets this candidate through, with $n^u/u!$ counting the choices of wrong columns. A candidate is *heavy* if its weight exceeds $\mu$, and *light* otherwise. Let $s_0$ be the largest $s$ with $\mathrm{wt}(s,u)>\mu$ for some $`u<t_0-s`$, or 0 if there is none.

All this depends on the matrix alone. Once the prover has spoken, a candidate *survives* $y_0$ if it gives that pin, so that $`\langle\varphi,g(\xi)\rangle=y_0\,p(\xi)`$. Its *defect* is $`\Delta_{\pi}=\langle\psi,g(\theta)\rangle-y'p(\theta)`$, which is zero if it satisfies the claim. Our goal is Theorem 1: except with small probability, at most one heavy candidate survives, and a response can agree at $a$ points only if that candidate has defect zero.

### From agreement to a fraction

We measure how far the quotients on a set $S$ are from a polynomial by the dimension of their syndromes. The parity checks of the Reed–Solomon code of dimension $d$ on $S$ form the space

```math
\mathcal{L}(S)=\Big\{\lambda\in F^S:\sum_x\lambda_xx^j=0\text{ for }0\le j<d\Big\},
```

which has dimension $|S|-d$ when $|S|\ge d$. (In this section $\lambda$ is always such a vector.) The syndromes form the space $`I(S)=\{\sum\lambda_x\mathrm{qu}(x,v_x):\lambda\in\mathcal{L}(S)\}`$, and the *rank* of $S$ is $\mathrm{rk}(S)=\dim I(S)$. Each parity check also gives a pair of a denominator and numerators,

```math
p_{\lambda}=\sum_x\lambda_x\frac{Z_S}{X-x},\qquad g_{\lambda}=\sum_x\lambda_xv_x\frac{Z_S}{X-x}.
```

**Lemma 2 (duality).** Let $|S|=d+m$ with $m\ge 1$, and let $\lambda\in\mathcal{L}(S)$.

(a) For a linear map $\gamma_1:\mathcal{A}\to F$, some $`z_1\in F[X]_{<d}`$ equals $\gamma_1\circ\mathrm{qu}$ on $S$ if and only if $\gamma_1$ kills $I(S)$.

(b) The pair $`(p_{\lambda},g_{\lambda})`$ has norm below $m$. For $x\in S$ we have $`g_{\lambda}(x)=p_{\lambda}(x)v_x`$, and $`p_{\lambda}(x)\ne 0`$ exactly when $\lambda_x\ne 0$.

(c) If $\sum\lambda_x\mathrm{qu}(x,v_x)=0$, then $`\langle\varphi,g_{\lambda}(\xi)\rangle=y_0p_{\lambda}(\xi)`$ and $`\langle\psi,g_{\lambda}(\theta)\rangle=y'p_{\lambda}(\theta)`$.

(d) For each $\rho\le\mathrm{rk}(S)$, every $S_0\subset S$ of size $d$ extends to a set $S_0\subseteq S'\subseteq S$ with $|S'|=d+\rho$ and $\mathrm{rk}(S')=\rho$.

*Proof.* (a) $\mathcal{L}(S)$ is the orthogonal complement of the evaluations of $`F[X]_{<d}`$ on $S$.

(b) As a series in $1/X$, the sum $\sum\lambda_x/(X-x)=\sum_j(\sum_x\lambda_xx^j)X^{-j-1}$ starts at $j\ge d$, so $`\deg p_{\lambda}\le m-1`$. Clearly $`\deg g_{\lambda}\le d+m-1`$. At $x\in S$ only one term of each sum is left, with the nonzero factor $`\prod_{y\ne x}(x-y)`$.

(c) The first coordinate of the sum is $`-(\langle\varphi,g_{\lambda}(\xi)\rangle-y_0p_{\lambda}(\xi))/Z_S(\xi)`$, and the second is the same with $\psi,y',\theta$. Both $Z_S(\xi)$ and $Z_S(\theta)$ are units.

(d) For $x\in S\setminus S_0$ the space $`\mathcal{L}(S_0\cup\{x\})`$ is a line, and its generator is nonzero at $x$ because $\mathcal{L}(S_0)=0$. These $m$ generators are independent, so they are a basis of $\mathcal{L}(S)$, and their images span $I(S)$. Add $\rho$ points whose images are independent. ∎

By (a), a response that agrees on $S$ exists with probability $`Q^{-2\,\mathrm{rk}(S)}`$. So sets of high rank will be easy to dismiss. On a large set of low rank, some nonzero parity checks have syndrome zero, and by (b) and (c) each gives a rational function that matches the pin. We want them all to give the same one.

Let $\xi$ have degree $t$ over $F$, with minimal polynomial $`M_{\xi}`$. Let $E$ be a set of $a$ points with $`\rho=\mathrm{rk}(E)<t_0`$. A *base* of $E$ is a subset $S$ with $|S|=d+\rho$ and $\mathrm{rk}(S)=\rho$, and one exists by Lemma 2(d). A base has $I(S)=I(E)$, the map $\mathcal{L}(S)\to I(S)$ is bijective, and $E\setminus S$ is not empty.

Now add one more point $x\in E\setminus S$. The map $`\mathcal{L}(S\cup\{x\})\to I(E)`$ has a kernel of dimension 1, which meets $\mathcal{L}(S)$ only in 0. So the kernel has a unique vector with $\lambda_x=1$. Call its pair $(p_x,g_x)$. This has norm at most $`\rho<t`$, and $p_x(x)\ne 0$, so $p_x(\xi)\ne 0$. Put $`\mathsf{s}_x=g_x(\xi)/p_x(\xi)\in K_0^r`$. The base is *split* if two of the $`\mathsf{s}_x`$ differ, and *whole* otherwise. By Lemma 2(c) every one of them has $`\langle\varphi,\mathsf{s}_x\rangle=y_0`$, so a split takes a coincidence in $\varphi$.

A whole base will give one fraction. There are far too many sets $E$ for a union bound, so we also want to describe the projections that kill $I(E)$ by that fraction and the few points that it misses. Write $`M_{\xi}=(X-\xi)M_{\xi}^{-}`$ in $K_0[X]$ and $M'=(X-\theta)M^{\prime-}$ in $\mathcal{R}[X]$. Over the common denominator $`pM_{\xi}M'`$, the quotients of a fraction $\pi=(p,g)$ have the numerator

```math
\mathcal{N}_{\pi}=\big((\langle\varphi,g\rangle-y_0p)M_{\xi}^{-}M',\ (\langle\psi,g\rangle-y'p)M^{\prime-}M_{\xi},\ g^{\mathsf{M}}M_{\xi}M'\big)\in\mathcal{A}[X].
```

For $U\subseteq\mathcal{P}$, let $\mathcal{J}(\pi,U)$ be the space of linear maps $\gamma_1:\mathcal{A}\to F$ such that $`\gamma_1(\mathcal{N}_{\pi})=z_1pM_{\xi}M'`$ for some $`z_1\in F[X]_{<d}`$ that equals $\gamma_1\circ\mathrm{qu}$ on $U$. The response masks $g^{\mathsf{M}}$ are part of $\pi$, so this space does not depend on $E$.

**Lemma 3 (rank lemma).** Let $S$ be a whole base of $E$. Then all the $(p_x,g_x)$ are polynomial multiples of one fraction $\pi$. Let $U\subseteq E$ be the points that $\pi$ does not fit, and put $u=|U|$ and $`s=s_{\pi}`$. Then

(a) $\pi$ is a candidate that survives $y_0$, and $`u\ge u_{\pi}`$;

(b) $\rho\ge s+u$, and $\rho\ge s+u+D$ if $`\Delta_{\pi}\ne 0`$;

(c) $\mathcal{J}(\pi,U)$ is the annihilator of $I(E)$, so it has codimension $\rho$.

Part (b) is the account promised above. The rank is at least the norm plus the number of wrong columns, and a false claim raises that bound by $D$.

*Proof.* For $x,x'\in E\setminus S$, each entry of $`g_xp_{x'}-g_{x'}p_x`$ has degree at most $d+2\rho$. It vanishes on $S$ by Lemma 2(b), and at $\xi$ because the base is whole. So it is divisible by $`Z_SM_{\xi}`$, of degree $d+\rho+t>d+2\rho$, and must be zero. Let $\pi=(p,g)$ be the fraction with $g/p=g_x/p_x$. From $`p_xg_i=g_{x,i}\,p`$ and coprimality, $p$ divides $p_x$. So $(p_x,g_x)=c_x(p,g)$ for a polynomial $c_x\ne 0$ with $\deg c_x+s\le\rho$.

The factor $c_x$ has to absorb everything that $\pi$ gets wrong. For $`y\in S\cup\{x\}`$ we have $c_x(y)(p(y)v_y-g(y))=0$. Since $c_x(x)\ne 0$, the fraction fits $x$. Hence $U\subseteq S$, and $Z_U$ divides every $c_x$. Fix one $x$ and put $c=c_x/Z_U$, so that $`s+u+\deg c\le\rho<t_0`$. Since $\pi$ fits $a-u$ points, $`u_{\pi}\le u`$ and $\pi$ is a candidate.

Both $Z_U(\xi)$ and $Z_U(\theta)$ are units, so Lemma 2(c) gives $c(\xi)(\langle\varphi,g(\xi)\rangle-y_0p(\xi))=0$ and $`c(\theta)\Delta_{\pi}=0`$. As $`\deg c<t`$, we have $c(\xi)\ne 0$, and $\pi$ survives. If $`\Delta_{\pi}\ne 0`$, then $c(\theta)$ is not a unit, and $\deg c\ge D$. This proves (a) and (b).

For (c), let $E'=E\setminus U$. At $x\in E'$ we have $`\mathcal{N}_{\pi}(x)=(pM_{\xi}M')(x)\,\mathrm{qu}(x,v_x)`$ in all coordinates, and the scalar is nonzero. So if $\gamma_1\in\mathcal{J}(\pi,U)$, its $z_1$ equals $\gamma_1\circ\mathrm{qu}$ on $E'$ as well as on $U$, and $\gamma_1$ kills $I(E)$ by Lemma 2(a).

Conversely, let $`z_1\in F[X]_{<d}`$ equal $\gamma_1\circ\mathrm{qu}$ on $E$. Division by a monic linear polynomial works over any commutative ring, so we can write $c(\langle\varphi,g\rangle-y_0p)=(X-\xi)G_0$ and $c(\langle\psi,g\rangle-y'p)=(X-\theta)G_1$. Put $G=(G_0,G_1,cg^{\mathsf{M}})\in\mathcal{A}[X]$. Its degree is at most $\deg c+s+d\le d+\rho-u$, which is below $a-u=|E'|$ because $`\rho<t_0\le a-d`$. On $E'$ we have $G(x)=c(x)p(x)\mathrm{qu}(x,v_x)$. So $\gamma_1(G)-cpz_1$ has degree below $|E'|$ and vanishes on $E'$, and is therefore zero. Also $`c\mathcal{N}_{\pi}=GM_{\xi}M'`$. Applying $\gamma_1$ and canceling $c$ in $F[X]$ gives $`\gamma_1(\mathcal{N}_{\pi})=z_1pM_{\xi}M'`$. ∎

### The pin leaves one heavy candidate

For the birthday bound we need to know how many candidates there can be, and how often two give the same pin.

**Lemma 4 (counts).** (a) For $`s+u<t_0`$, the number of candidates with $`(s_{\pi},u_{\pi})=(s,u)`$ is at most $\Lambda(s,u)=\min(\Lambda_1,\Lambda_2)$, where

```math
\Lambda_1=\frac{Q^{s+1}}{Q-1}\binom{n}{k+s}\Big/\binom{a-u}{k+s},\qquad\Lambda_2=\binom{n}{k+2s}\Big/\binom{a-u}{k+2s},
```

and $\Lambda_2=\infty$ if $`a-u<k+2s`$.

(b) Say that distinct candidates $\pi=(p,g)$ and $\pi'=(p',g')$ *collide* if $\langle\varphi,b(\xi)\rangle=0$ for $b=gp'-g'p$. They collide if they survive the same $y_0$, and they collide with probability at most $`\varepsilon_c=(k+2t_0-3)Q^{-t}+\varepsilon_{\varphi}`$.

*Proof.* (a) Each such candidate fits at least $a-u\ge d+t_0-u\ge k+s$ points. There are fewer than $Q^{s+1}/(Q-1)$ monic $p$ of degree at most $s$. Given $p$, any $k+s$ fitted points determine $g$, whose degree is below $k+s$. So different $g$ own disjoint families of at least $\binom{a-u}{k+s}$ subsets of size $k+s$, which gives $\Lambda_1$. For $\Lambda_2$, two fractions of norm $s$ that fit the same $k+2s$ points are equal, because $gp'-g'p$ has degree below $k+2s$.

(b) If both survive $y_0$, then $\langle\varphi,g(\xi)\rangle p'(\xi)=y_0p(\xi)p'(\xi)=\langle\varphi,g'(\xi)\rangle p(\xi)$. Some entry of $b$ is nonzero, and has degree at most $d+2(t_0-1)$. In a collision, either $\xi$ is a root of that entry, or $b(\xi)\ne 0$ and $\varphi$ kills it. ∎

**Theorem 1 (pin and projection).** Put

```math
\varepsilon_{\mathrm{pin}}=2Q^{-t/2}+\varepsilon_c\Big(\sum_{s+u<t_0}\Lambda(s,u)\min\big(1,\mathrm{wt}(s,u)/\mu\big)\Big)^2+\frac{\varepsilon_{\varphi}}{\mu'}\binom{n}{2}\sum_{\rho<t_0}\binom{n}{d+\rho},
```

```math
\varepsilon_{\mathrm{proj}}=\binom{n}{d}\binom{n}{t_0}\binom{a}{d}^{-1}Q^{-2t_0}+\mu'+1.62\,\mu+Q^{-2D}\exp(n/Q^2).
```

There is a set $`\mathcal{B}_{\mathrm{pin}}`$ of pin challenges, depending only on $\mathcal{P}$, of probability at most $`\varepsilon_{\mathrm{pin}}`$. Outside it, $\xi$ has degree $t$ and two statements hold.

(a) For every $y_0$, at most one heavy candidate $`\pi^{*}`$ survives, and its norm is at most $s_0$.

(b) For every $y_0$ and every claim, there is a set $`\mathcal{B}_{\mathrm{proj}}`$ of projections, of probability at most $`\varepsilon_{\mathrm{proj}}`$, such that the following holds for $\gamma$ outside it. If some response agrees on a set $E$ of $a$ points, then $`\pi^{*}`$ exists and $`\Delta_{\pi^{*}}=0`$. Moreover $`\mathrm{rk}(E)<t_0`$, and $(p_x,g_x)$ is a multiple of $`\pi^{*}`$ for every base $S$ of $E$ and every $x\in E\setminus S$.

So $`\pi^{*}`$ is determined as soon as the pin is sent, and the sumcheck faces just one would-be witness. The last sentence lets an extractor find it by linear algebra, but only once the response has shown which columns to use. That is why Definition 1 has a late extractor.

*Proof.* **The pin.** We first list every set that could become a split base, whatever the prover answers. Let $\xi$ have degree $t$, and let $`\rho<t_0`$. Let $`\mathcal{S}_{\rho}`$ be the family of sets $S$ of size $d+\rho$ for which there are two further points $x,x'$ and vectors $`\lambda\in\mathcal{L}(S\cup\{x\})`$ and $`\lambda'\in\mathcal{L}(S\cup\{x'\})`$ with $`\lambda_x=\lambda'_{x'}=1`$, such that $`c=(g_{\lambda}/p_{\lambda}-g_{\lambda'}/p_{\lambda'})(\xi)`$ is nonzero and $\langle\varphi,c\rangle=0$. For other $\xi$, let $`\mathcal{S}_{\rho}`$ be empty. This family depends only on $(\xi,\varphi)$, and contains every split base of rank $\rho$. Each of $\lambda,\lambda'$ ranges over an affine space of dimension $\rho$, and $\varphi_0$ is independent of $\xi$. So the mean of $`|\mathcal{S}_{\rho}|`$ is at most $`\binom{n}{d+\rho}\binom{n}{2}Q^{2\rho}\varepsilon_{\varphi}`$.

We let light candidates collide, as long as little weight is involved. Let $\Theta$ be the sum of the products of weights, over ordered pairs of distinct light candidates that collide. Let $n_1$ be the number of heavy candidates, and $n_2$ the total weight of the light ones. The set $`\mathcal{B}_{\mathrm{pin}}`$ is the union of four events.

- The degree of $\xi$ is below $t$. There are at most $2Q^{t/2}$ such elements.
- Two heavy candidates collide. This has probability at most $\varepsilon_cn_1^2$.
- $\Theta>\mu^2$. By Markov's inequality, this has probability at most $\varepsilon_c(n_2/\mu)^2$.
- $`\sum_{\rho}|\mathcal{S}_{\rho}|Q^{-2\rho}>\mu'`$. Markov's inequality gives the last term of $`\varepsilon_{\mathrm{pin}}`$.

The middle two add to at most $\varepsilon_c(n_1+n_2/\mu)^2$, and Lemma 4(a) bounds the bracket. Statement (a) follows from Lemma 4(b).

**The projection.** Fix a pin challenge outside $`\mathcal{B}_{\mathrm{pin}}`$, an answer $y_0$ and a claim. Say that $\gamma$ kills a space, or lies in $\mathcal{J}$, if both $\gamma^{(l)}$ do. The set $`\mathcal{B}_{\mathrm{proj}}`$ is also the union of four events, one for each term of $`\varepsilon_{\mathrm{proj}}`$.

1. *A set of high rank passes:* $\gamma$ kills $I(E)$ for a set $E$ of size $a$ and rank at least $t_0$. Count the pairs $S_0\subset S'$, of sizes $d$ and $d+t_0$, with $\mathrm{rk}(S')=t_0$ and $I(S')$ killed. The mean is at most $\binom{n}{d}\binom{n}{t_0}Q^{-2t_0}$. In this event each of the $\binom{a}{d}$ subsets $S_0\subset E$ gives such a pair, by Lemma 2(d) and because $I(S')\subseteq I(E)$. Markov's inequality gives the first term.
2. *A split base passes:* $\gamma$ kills $I(S)$ for some $`\rho<t_0`$ and some $`S\in\mathcal{S}_{\rho}`$ of rank $\rho$. The probability is at most $\mu'$.
3. *A light candidate passes:* $\gamma$ lies in $\mathcal{J}(\pi,U)$ for a light survivor $\pi$ and a set $U$ with $`|U|\ge u_{\pi}`$, where this space has codimension at least $`s_{\pi}+|U|`$. For one $\pi$ the probability is at most $`\sum_{u\ge u_{\pi}}(n^u/u!)Q^{-2(s_{\pi}+u)}`$, which is at most its weight because $`u!\ge u_{\pi}!\,(u-u_{\pi})!`$. Any two survivors collide, so the total weight $\Sigma$ of light survivors has $\Sigma^2\le\mu\Sigma+\Theta\le\mu\Sigma+\mu^2$. Hence $`\Sigma<1.62\,\mu`$.
4. *A false claim passes:* $`\pi^{*}`$ exists, and $\gamma$ lies in $`\mathcal{J}(\pi^{*},U)`$ for a set $U$ where this space has codimension at least $|U|+D$. The probability is at most $`\sum_{u\ge 0}(n^u/u!)Q^{-2(u+D)}`$, which is the last term.

Now let $`\gamma\notin\mathcal{B}_{\mathrm{proj}}`$, and let a response agree on $E$, so that $\gamma$ kills $I(E)$. Event 1 fails, so $`\rho=\mathrm{rk}(E)<t_0`$. Take any base $S$. Then $\gamma$ kills $I(S)=I(E)$, and event 2 fails, so $S$ is whole. Lemma 3 gives a surviving candidate $\pi$ and a set $U$ with $\gamma$ in $\mathcal{J}(\pi,U)$, which has codimension $`\rho\ge s_{\pi}+|U|`$. Event 3 fails, so $\pi$ is heavy and equals $`\pi^{*}`$. Event 4 fails, so $`\rho<|U|+D`$, and $`\Delta_{\pi^{*}}=0`$ by Lemma 3(b). ∎

On the main set we take $\mu=2^{-127}$ and $\mu'=2^{-130}$. Heavy candidates then have norm at most $s_0=3$, and [we compute](../../code/short-proofs/standalone-leaf-proof/rounds.py) $`\varepsilon_{\mathrm{pin}}\approx 2^{-127}`$ and $`\varepsilon_{\mathrm{proj}}\approx 2^{-126}`$. Twelve bits of grinding bring both well below $2^{-132}$.

## The oracle proof

Theorem 1 checks one claim about the rows, so it remains to reduce the statement to such a claim. The rows will hold an *array* $\Omega$ of elements of $K$, which contains the witness and the pads. Both parties keep a running equation $\Phi(\Omega)=v$, in which the function $\Phi$ and the value $v$ are public, and each round trades it for a simpler one.

The equation starts as the weighted sum of Lemma 1. The layers of the sumcheck make it linear in the bits of the witness. The *Frobenius rounds* then make it linear over $K$, so that it reads $\langle B,\Omega\rangle=v$ for a public array $B$. Last, the *fold* turns this into a claim about the rows at one point.

### Arrays and the fold

Take the last step first, for a single row $f$ whose values at points $\zeta_1,\ldots,\zeta_J$ are the array. Let $\tilde{B}$ be a polynomial whose values there are the entries of $B$. The prover sends the product $h=\tilde{B}f$, and the verifier checks that $\sum_jh(\zeta_j)=v$. To see that $h$ really is this product, the verifier asks whether $h(\zeta)=\tilde{B}(\zeta)f(\zeta)$ at a random $\zeta$. That is a claim about one evaluation of $f$.

The drawback is that $h$ is about twice as long as a row. So we use the *block fold* of [Eagen and Gabizon](https://eprint.iacr.org/2025/385). We deal out the coefficients of each row into $k_2$ short polynomials, and let $h$ be the sum of all the short products. On the main set it has 49 coefficients, where a row has 233.

**Parameters.** From here on $`F=\mathbb{F}_{2^L}`$, so we drop signs. The field $K$ is its extension of degree $D$, and $\kappa=LD$. Let $K^{\circ}$ be the set of elements of $K$ of degree $D$ over $F$, so that $|K^{\circ}|\ge|K|-2Q^{D/2}$. Fix $n$ distinct positions in $F$, the number $q$ of opened columns, the number $r_0$ of *data rows*, and two integers $k_1,k_2$. Put

```math
k_0=k_1k_2,\qquad k=k_0+q+1,\qquad e_0=\lfloor q/k_2\rfloor+1,\qquad J=k_1/D,\qquad r=r_0+5.
```

The *side conditions* are $D\mid k_1$, $k_1\ge 2D$ and $`s_0<D`$, with two more that serve only completeness: $(k_1-D)(k_2-3)\ge q$ and $2(k_0+1)\ge t$. The main set has $L=16$, $D=8$, $k_1=24$ and $k_2=9$, and each of its 108 data rows holds 27 elements of 128 bits.

**Arrays.** Fix $\zeta_1,\ldots,\zeta_J\in K^{\circ}$ with distinct minimal polynomials, whose product is $M$. By the Chinese remainder theorem, evaluation at the $\zeta_j$ is a bijection $`F[Y]_{<k_1}\to K^J`$. An array is a family $`(\Omega_{icj})`$ of elements of $K$, with $i\le r_0+1$, $`c<k_2`$ and $j\le J$. We write $`\tilde{\Omega}_{ic}\in F[Y]_{<k_1}`$ for the polynomial whose values are $`(\Omega_{icj})_j`$. Split each row as $`f_i=\sum_cX^cf_{ic}(X^{k_2})`$. The array of the rows $f$ is $`\Omega_{icj}=f_{ic}(\zeta_j)`$.

**The claim.** One evaluation of a row, at a formal $k_2$-th root of $\zeta$, gives all its short polynomials at $\zeta$. For $\zeta\in K^{\circ}$ with minimal polynomial $`M_{\zeta}`$, put $`M'=M_{\zeta}(X^{k_2})`$. The $k_2$-th power of a root of $M'$ is conjugate to $\zeta$, so every irreducible factor of $M'$ has degree at least $D$, as Theorem 1 requires. The ring $\mathcal{R}=F[X]/M'$ maps onto $K[X]/(X^{k_2}-\zeta)$, and their dimensions agree. So $\mathcal{R}$ has the $K$-basis $1,\theta,\ldots,\theta^{k_2-1}$, with $\theta^{k_2}=\zeta$, and the coordinates of $f_i(\theta)$ are the $`f_{ic}(\zeta)`$. Let $\mathrm{top}$ be the last coordinate. For an array $B$, the vector of the claim is

```math
\psi_i=\sum_c\tilde{B}_{ic}(\zeta)\,\theta^{k_2-1-c}\quad\text{for }i\le r_0+1,
```

with $\psi_i=0$ for the last four rows. The order is reversed so that matching products meet in the top coordinate of $\psi_if_i(\theta)$.

**The array of a fraction.** A cheating prover may have committed to a fraction $\pi=(p,g)$, of norm $`s<D`$. To read an array from it, we make its denominator a polynomial in $X^{k_2}$. Let $\bar{p}\in F[Y]$ be the characteristic polynomial of multiplication by $X^{k_2}$ on $F[X]/p$. It is monic of degree $\deg p\le s$, and $p$ divides $\bar{p}(X^{k_2})$ by the Cayley–Hamilton theorem. Define $`\Gamma_{ic}`$ and the array $\Omega(\pi)$ by

```math
g_i\cdot\frac{\bar{p}(X^{k_2})}{p}=\sum_cX^c\,\Gamma_{ic}(X^{k_2}),\qquad\Omega(\pi)_{icj}=\frac{\Gamma_{ic}(\zeta_j)}{\bar{p}(\zeta_j)}.
```

The last denominator is nonzero because $`\deg\bar{p}<D`$. For $\pi=(1,f)$ this is the array of $f$.

In the next lemma, $\Psi$ is the difference between the $h$ that the prover sends and the one that it should send, with the denominator cleared.

**Lemma 5 (block fold).** Let $B$ be an array and $\pi$ a fraction of norm $`s<D`$. Let $`h\in F[Y]_{<2k_1-1+e_0}`$, and put $`\Psi=h\bar{p}+\sum_{i,c}\tilde{B}_{ic}\Gamma_{ic}`$.

(a) $\deg\Psi\le 2k_1-2+e_0+s$.

(b) If $\Psi=0$, then $\sum_jh(\zeta_j)=\langle B,\Omega(\pi)\rangle$.

(c) If $`\Delta_{\pi}=0`$ for the claim $(M',\psi,y')$, then $`\Psi(\zeta)=(h(\zeta)+\mathrm{top}(y'))\,\bar{p}(\zeta)`$.

*Proof.* (a) The polynomial that defines the $`\Gamma_{ic}`$ has degree at most $k-1+k_2s$, which is below $(k_1+e_0+s)k_2$ because $q+1\le e_0k_2$. So $`\deg\Gamma_{ic}<k_1+e_0+s`$.

(b) Evaluate at $\zeta_j$, divide by $\bar{p}(\zeta_j)$, and add over $j$.

(c) Multiply $`\Delta_{\pi}=0`$ by the value of $\bar{p}(X^{k_2})/p$ at $\theta$. This gives $`\sum_i\psi_i\sum_c\theta^c\Gamma_{ic}(\zeta)=y'\bar{p}(\zeta)`$. The exponent $k_2-1-c'+c$ is congruent to $k_2-1$ modulo $k_2$ only for $c=c'$. So the top coordinate of the left side is $`\sum\tilde{B}_{ic}(\zeta)\Gamma_{ic}(\zeta)`$. ∎

### What the prover commits to

Let $\mathrm{Fr}(y)=y^2$ be the Frobenius map of $K$, applied to arrays entry by entry. Fix a normal basis $\epsilon_b=\mathrm{Fr}^b(\epsilon)$, $`b<\kappa`$, of $K$ over $`\mathbb{F}_2`$. Since the trace is invariant under $\mathrm{Fr}$, the dual basis has the same form, $`\epsilon_b^{*}=\mathrm{Fr}^b(\epsilon^{*})`$. We pack the witness into *witness symbols* $`\Omega_{\iota}`$, with each call padded to whole symbols, and the trace unpacks it:

```math
\Omega_{\iota}=\sum_bw_{\iota,b}\,\epsilon_b,\qquad w_{\iota,b}=\sum_{o<\kappa}\mathrm{Fr}^o(\epsilon_b^{*}\Omega_{\iota}).
```

Every array defines bits in this way, so we never have to check that a value is 0 or 1.

The second sum has $\kappa$ terms, and each Frobenius round will halve their number. Put $T_0=\kappa$ and $`T_i=\lceil T_{i-1}/2\rceil`$, until $`T_{n_F}=1`$. Our parameter sets have $n_F=7$.

**Data rows.** The first $r_0$ rows of the array hold, in a fixed order, the witness symbols, the pads $\mathsf{p}$ of the sumcheck, symbols $`\Upsilon_1,\ldots,\Upsilon_{n_F}`$ that will hide the Frobenius rounds, and filler. All but the witness symbols are uniform, and each pad is used once. The data row itself is

```math
f_i=\sum_cX^c\tilde{\Omega}_{ic}(X^{k_2})+M(X^{k_2})\,\eta_i(X),
```

with a uniform row tail $`\eta_i\in F[X]_{<q+1}`$, which does not change the array.

**Mask rows.** Row $r_0+1$ is the *fold mask* $\mathsf{R}$. On this row the array $B$ is a constant $`B_{\mathsf{R}}`$, with $`\tilde{B}_{\mathsf{R},0}=Y^{k_1-1}`$, $`\tilde{B}_{\mathsf{R},1}=1`$, $`\tilde{B}_{\mathsf{R},2}=Y^D`$, and $`\tilde{B}_{\mathsf{R},c}=0`$ for $c>2$. Put

```math
\delta(\Omega)=\langle B_{\mathsf{R}},\Omega_{\mathsf{R}}\rangle+\sum_i\mathrm{Fr}^{T_i}(\Upsilon_i).
```

The fold mask is uniform in $`F[X]_{<k}`$ subject to $\delta=0$. So we can add $\delta$ to the running equation without making it false, and this is how the fold mask and the $\Upsilon_i$ enter it. Next come two *pin masks* $`\mathsf{P}_1,\mathsf{P}_2`$, uniform in $`F[X]_{<k}`$. The last two rows are the response masks $`\mathsf{M}_1,\mathsf{M}_2`$, uniform in $`F[X]_{<k-1}`$.

### The protocol

1. **Matrix.** The prover sends the columns $`v_x=(f_i(x))_{i\le r}`$ as an oracle. The challenge is $(\xi,\varphi_0)\in K_0^2$.
2. **Pin.** The prover sends $y_0=\langle\varphi,f(\xi)\rangle$. The challenge is a value in $K$ for each variable of Lemma 1. The running equation starts as $`\delta+\sum_e\mathrm{wg}_eE_e(w)=0`$, written as in Lemma 1(b), with $v=v_0$ and with $\Phi$ the other terms.
3. **Layers.** For $`\ell=n_{\ell}-1,\ldots,0`$, run the rounds of a layer, given below. They leave $\Phi$ equal to $\langle\upsilon,w\rangle+\delta$ plus a $K$-linear form in the pads, for a new vector $\upsilon\in K^W$.
4. **Frobenius rounds.** Run the $n_F$ rounds given below. They leave $\Phi=\langle B,\Omega\rangle$, where $B$ is $`B_{\mathsf{R}}`$ on the fold mask and 0 on the filler.
5. **Fold.** The prover sends $`h=\sum_{i\le r_0+1,\,c}\tilde{B}_{ic}f_{ic}\in F[Y]_{<2k_1-1+e_0}`$. The challenge is $\zeta\in K^{\circ}$.
6. **Residue.** The prover sends $y'=\langle\psi,f(\theta)\rangle$. The challenge is the projection $\gamma$, uniform subject to $\det\mathsf{C}\ne 0$. Here $`\mathsf{C}_{lj}`$ is the coefficient of $\gamma^{(l)}$ on coordinate $j$ of the factor $F^2$ of $\mathcal{A}$.
7. **Response.** For $l=1,2$, the prover sends $`z^{(l)}=\gamma^{(l)}\big((\langle\varphi,f\rangle+y_0)/(X+\xi),\ (\langle\psi,f\rangle+y')/(X+\theta),\ f^{\mathsf{M}}\big)\in F[X]_{<d}`$. The challenge is a set $\mathcal{Q}$ of $q$ positions to open.

The response masks enter the two agreement equations at $x$ twice, directly and through the pin. Let $\gamma^{\circ}:K_0\to F^2$ be the restriction of $\gamma$ to $K_0$. The coefficients of $v_x^{\mathsf{M}}$ in those equations form a $2\times 2$ matrix $\mathsf{T}(x)$, which is $\mathsf{C}$ plus the matrix with columns $`\gamma^{\circ}\big(\varphi_{\mathsf{M}_j}/(x+\xi)\big)`$ for $j=1,2$. Let $\mathrm{Pass}$ be the set of positions where $z$ agrees. **The verifier accepts** if $\xi\notin F$, no challenge of a halving round (below) is 0, $\mathsf{T}(x)$ is invertible for all $x\in\mathcal{Q}$, and

```math
\sum_jh(\zeta_j)=v,\qquad\mathrm{top}(y')=h(\zeta),\qquad\mathcal{Q}\subseteq\mathrm{Pass}.
```

### The rounds of a layer

A layer turns a claim about the states after a Keccak round into a claim about the states before it. A sumcheck over the calls first reduces it to a claim about one random combination of their states. By Lemma 1(c), the quadratic part of that claim is an inner product. We halve its length repeatedly, as in the inner-product argument of [Bootle et al.](https://eprint.iacr.org/2016/263) When at most five entries are left, the prover sends one of the two vectors, and what remains is linear. On the main set these three stages take six rounds, ten rounds and one round.

Each message has a *true value*, which is a function of the array. The honest prover sends it, and a hat marks what was actually sent. To *move* a constant term of $\Phi$ is to delete it and add it to $v$. Terms that a round does not mention stay as they are.

Layer $\ell$ finds the term $\sum_j\mathrm{eq}(\tau,j)\langle\mathsf{U},s_j^{(\ell+1)}\rangle$ in $\Phi$. Move its constant, $`\sum_{j<n_c}\mathrm{eq}(\tau,j)\langle\mathsf{U},\mathrm{rc}^{(\ell)}\rangle`$. Put $`\mathsf{x}(\omega)=\sum_j\mathrm{eq}(\omega,j)\,\mathsf{L}s_j^{(\ell)}`$ and $G(\omega)=\langle\mathsf{U},\chi^{\mathsf{K}}(\mathsf{x}(\omega))\rangle$. The term is now $\Sigma_0$, where

```math
\Sigma_i(\omega_1,\ldots,\omega_i)=\sum_{b\in\{0,1\}^{\nu-i}}\mathrm{eq}(\tau_{>i},b)\,G(\omega_1,\ldots,\omega_i,b).
```

(a) **Instance rounds,** for $i=1,\ldots,\nu$. As in Section 3.2 of [Gruen](https://eprint.iacr.org/2024/108), the round's factor of $\mathrm{eq}$ stays out of the message. Write $`\Sigma_i(\omega_1,\ldots,\omega_{i-1},X)=h_0+h_1X+h_2X^2`$. The true values are $e_1=h_1+\mathsf{p}$ and $e_2=h_2+\mathsf{p}'$, with two new pads. The challenge is $\omega_i\in K$. Add $`(\omega_i+\tau_i)\hat{e}_1+(\omega_i^2+\tau_i)\hat{e}_2`$ to $v$, and replace $`\Sigma_{i-1}`$ by $\Sigma_i+(\omega_i+\tau_i)\mathsf{p}+(\omega_i^2+\tau_i)\mathsf{p}'$.

(b) **Halving rounds.** Split $`\Sigma_{\nu}=G(\omega)`$ by Lemma 1(c), into a linear term and an inner product $\langle\mathsf{Y},\mathsf{u}\rangle$ of length $960n_s$. For $`\ell=n_{\ell}-1`$, take in the glue term by appending $`\mathsf{Y}_G`$ and $`\mathsf{u}_G`$. Then prepend pairs of entries $(\mathsf{p},0)$ with new *tail pads*, at least as many as the length at which the halving will stop.

While the length $m$ exceeds 5, let lo be the first $\lceil m/2\rceil$ entries and hi the rest, filled with a zero if $m$ is odd. The true values are $`e_1=\langle\mathsf{Y}_{\mathrm{lo}},\mathsf{u}_{\mathrm{hi}}\rangle+\mathsf{p}`$ and $`e_2=\langle\mathsf{Y}_{\mathrm{hi}},\mathsf{u}_{\mathrm{lo}}\rangle+\mathsf{p}'`$, with two new pads. The challenge is $\beta\in K$. Add $`\hat{e}_1/\beta+\beta\hat{e}_2`$ to $v$, and $\mathsf{p}/\beta+\beta\mathsf{p}'$ to $\Phi$. Set $`\mathsf{Y}=\mathsf{Y}_{\mathrm{lo}}+\beta\mathsf{Y}_{\mathrm{hi}}`$ and $`\mathsf{u}=\mathsf{u}_{\mathrm{lo}}+\mathsf{u}_{\mathrm{hi}}/\beta`$.

(c) **Tail round.** The prover sends the *tail vector* $\hat{\mathsf{Y}}$, whose true value is $\mathsf{Y}\in K^m$. The challenge is $\vartheta\in K^m$. Add $\langle\vartheta,\hat{\mathsf{Y}}\rangle$ to $v$, and replace $\langle\mathsf{Y},\mathsf{u}\rangle$ by $\langle\hat{\mathsf{Y}},\mathsf{u}\rangle+\langle\vartheta,\mathsf{Y}\rangle$. This is affine in $\mathsf{x}(\omega)$, $w$ and the tail pads, and we move its constant. Its part in $\mathsf{x}(\omega)$, together with the linear term from (b), has the form

```math
\langle\mathsf{U}',\mathsf{x}(\omega)\rangle=\sum_j\mathrm{eq}(\omega,j)\langle\mathsf{L}^{\top}\mathsf{U}',s_j^{(\ell)}\rangle.
```

That is the term we began with, one Keccak round earlier. Set $\mathsf{U}=\mathsf{L}^{\top}\mathsf{U}'$ and $\tau=\omega$. After layer 0 the states consist of committed bits and public lanes, and we move the public part.

### The Frobenius rounds

The equation is now linear in the bits, but not in the symbols that pack them, since unpacking takes Frobenius powers. Suppose that it were $B\Omega+B'\Omega^2=v$, in one symbol $\Omega$. The prover could send $e=B'\Omega^2$. Then $B\Omega=v+e$ and, taking square roots, $`\sqrt{B'}\,\Omega=\sqrt{e}`$. Both equations are linear, and the verifier keeps a random combination of them. With many powers, the same move lays the upper half onto the lower half.

On witness symbols put $`B_{\iota}^{(o)}=\sum_b\upsilon_{\iota,b}\mathrm{Fr}^o(\epsilon_b^{*})`$ and $`\Phi^{(o)}=\sum_{\iota}B_{\iota}^{(o)}\mathrm{Fr}^o(\Omega_{\iota})`$, so that $`\langle\upsilon,w\rangle=\sum_{o<\kappa}\Phi^{(o)}`$. In round $i=1,\ldots,n_F$, let $T=T_i$. The true value is

```math
e=\sum_{T\le o<T_{i-1}}\Phi^{(o)}+\mathrm{Fr}^T(\Upsilon_i).
```

All these terms are in $\Phi$, the last as part of $\delta$. The challenge is $\beta\in K$. Add $`\hat{e}+\beta\,\mathrm{Fr}^{-T}(\hat{e})`$ to $v$, and replace the terms that make up $e$ by $`\beta\,\mathrm{Fr}^{-T}(e)`$. That is, add $`\beta\,\mathrm{Fr}^{-T}(B^{(o+T)})`$ to $B^{(o)}$, delete $B^{(o)}$ for $o\ge T$, and give $\Upsilon_i$ the coefficient $\beta$.

The final array $B$ depends only on the index, the challenges of steps 2 to 4, and the tail vectors.

### Soundness and completeness

A running equation that is false stays false, unless the prover gets a lucky challenge.

**Lemma 6 (error recurrences).** Fix any array $\Omega$, and put $\mathrm{err}=v+\Phi(\Omega)$. In a round of step 3 or 4, let $\mathsf{d}$ be the difference between the message sent and its true value at $\Omega$. The round changes the error as in the table. If $\mathrm{err}\ne 0$, the last column bounds the probability that the new error is zero.

| Round | New error | Probability |
|-|-|-|
| (a) Instance | $`\mathrm{err}+(\omega_i+\tau_i)\mathsf{d}_1+(\omega_i^2+\tau_i)\mathsf{d}_2`$ | $2/\vert K\vert$ |
| (b) Halving, with $\beta\ne 0$ | $`\mathrm{err}+\mathsf{d}_1/\beta+\beta\mathsf{d}_2`$ | $2/\vert K\vert$ |
| (c) Tail | $\mathrm{err}+\langle\mathsf{d},\vartheta+\mathsf{u}\rangle$ | $1/\vert K\vert$ |
| (d) Frobenius | $`\mathrm{err}+\mathsf{d}+\beta\,\mathrm{Fr}^{-T}(\mathsf{d})`$ | $1/\vert K\vert$ |

*Proof.* Moving a constant does not change the error. At a point $j$ of the cube we have $\mathsf{x}(j)=\mathsf{L}s_j^{(\ell)}$, and $\chi^{\mathsf{K}}(0)=0$ covers $j\ge n_c$, so the layer's term is indeed $\Sigma_0$.

(a) $G$ has degree at most 2 in each variable. Splitting the first factor off $\mathrm{eq}$ gives $`\Sigma_{i-1}=(1+\tau_i)h_0+\tau_i(h_0+h_1+h_2)=h_0+\tau_i(h_1+h_2)`$. So $\Phi$ changes by $(\omega_i+\tau_i)e_1+(\omega_i^2+\tau_i)e_2$.

(b) The new inner product is the old one plus $`\langle\mathsf{Y}_{\mathrm{lo}},\mathsf{u}_{\mathrm{hi}}\rangle/\beta+\beta\langle\mathsf{Y}_{\mathrm{hi}},\mathsf{u}_{\mathrm{lo}}\rangle`$.

(c) $\Phi$ changes by $\langle\mathsf{d},\mathsf{u}\rangle+\langle\vartheta,\mathsf{Y}\rangle$.

(d) We have $`\mathrm{Fr}^{-T}(\Phi^{(o+T)})=\sum_{\iota}\mathrm{Fr}^{-T}(B_{\iota}^{(o+T)})\mathrm{Fr}^o(\Omega_{\iota})`$, so $\Phi$ changes by $`e+\beta\,\mathrm{Fr}^{-T}(e)`$.

If $\mathsf{d}=0$, the error stays as it was. Otherwise the new error is a nonconstant polynomial in the challenge, of degree at most 2 in (a) and of degree 1 in (c) and (d). In (b), $\beta$ times the new error is the nonzero polynomial $`\mathsf{d}_1+\mathrm{err}\,\beta+\mathsf{d}_2\beta^2`$. ∎

**Completeness.** With a witness, the honest prover's error is 0 after step 2 and stays 0, so $\langle B,\Omega\rangle=v$. Lemma 5 for $\pi=(1,f)$ has $\Psi=0$ and $`\Delta_{\pi}=0`$, which gives both checks on $h$. The divisions in step 7 are exact, so $z$ agrees everywhere. The verifier therefore rejects only if $\xi\in F$, a halving challenge is 0, or some $\mathsf{T}(x)$ with $x\in\mathcal{Q}$ is singular. The last is by far the likeliest, and we bound it under "How often challenges are good".

**The extractor** computes $\mathrm{Pass}$, and lets $E$ be its first $a$ points. It builds a base $S$ as in Lemma 2(d), takes the kernel vector of one $x\in E\setminus S$, and reduces $(p_x,g_x)$ to a fraction $\pi$. It outputs the bits $w$ of $\Omega(\pi)$. All this is linear algebra, of size polynomial in $n,r,a,t$.

**Theorem 2 (round errors).** With this extractor, the protocol satisfies Definition 1 with the following errors.

| Round | Error |
|-|-|
| 1. Matrix | $`\varepsilon_{\mathrm{pin}}`$ |
| 2. Pin | $(\nu+1)/\vert K\vert$ |
| Each instance or halving round | $2/\vert K\vert$ |
| Each tail or Frobenius round | $1/\vert K\vert$ |
| 5. Fold | $(2k_1-2+e_0+s_0)/\vert K^{\circ}\vert$ |
| 6. Residue | $`\varepsilon_{\mathrm{proj}}/(1-2/Q)`$ |
| 7. Response (the *opening round*) | $\binom{a-1}{q}/\binom{n}{q}$ |

This is where the pin pays off. The errors of steps 2 to 5 are those for one fixed array, with no factor for the number of candidates.

*Proof.* We define the sets $`\mathcal{B}_i`$, recalling that steps 5, 6 and 7 are rounds $R-2$, $R-1$ and $R$. Put $`\mathcal{B}_1=\mathcal{B}_{\mathrm{pin}}`$. After a challenge in $`\mathcal{B}_1`$, or a halving challenge 0, all later sets are empty. Otherwise put $`\mathcal{B}_{R-1}=\mathcal{B}_{\mathrm{proj}}`$. A uniform $2\times 2$ matrix is singular with probability below $2/Q$, so the condition on $\mathsf{C}$ costs the factor in the table. Let $`\mathcal{B}_R`$ be the family of $q$-subsets of $\mathrm{Pass}$ if $`|\mathrm{Pass}|<a`$, and empty if not.

If no heavy candidate survives $y_0$, the other sets are empty. Otherwise $`\pi^{*}`$ is fixed before $\chi_2$, and so is the whole array $`\Omega^{*}=\Omega(\pi^{*})`$, with its bits $`w^{*}`$, its pads and its value of $\delta$. Let $`\mathcal{B}_{R-2}`$ be the set of roots of $\Psi$ for $`\pi^{*}`$ if $\Psi\ne 0$, and empty if not. Lemma 5(a) bounds its size.

If $`w^{*}`$ is a witness, then $`\mathcal{B}_2,\ldots,\mathcal{B}_{R-3}`$ are empty. If it is not, take the error at $`\Omega^{*}`$, and let $`\mathcal{B}_i`$ be the challenges that make it zero, provided that $i=2$ or that it was nonzero before. In step 2 the error is $`\delta(\Omega^{*})+\sum_e\mathrm{wg}_eE_e(w^{*})`$. By Lemma 1(a), the sum is a nonzero polynomial with no constant term. So whatever $`\delta(\Omega^{*})`$ is, the error is a nonzero polynomial of degree at most $\nu+1$, and the Schwartz–Zippel bound applies. Lemma 6 bounds the other rounds.

Now take an accepted transcript that avoids every $`\mathcal{B}_i`$, and read it backward. First, $|\mathrm{Pass}|\ge a$. By Theorem 1, $`\pi^{*}`$ exists, the extractor outputs $`w^{*}`$, and $`\Delta_{\pi^{*}}=0`$. Lemma 5(c) gives $\Psi(\zeta)=0$, so $\Psi=0$, and Lemma 5(b) gives $`\langle B,\Omega^{*}\rangle=v`$. So the last error is zero. If $`w^{*}`$ were not a witness, the first round with zero error would have $`\chi_i\in\mathcal{B}_i`$. ∎

### Computing the Frobenius rounds

Neither party has to build all $\kappa$ arrays $B^{(o)}$. Expand each coefficient $`\upsilon_{\iota,b}`$ in the basis $1,\mathsf{g},\ldots,\mathsf{g}^{\kappa-1}$ of $K$ over $`\mathbb{F}_2`$. Frobenius powers fix the bits of that expansion, so the bits can be collected first, once for each symbol.

**Lemma 7 (computing step 4).** There are $`\mathrm{co}_o\in K`$, which depend only on the Frobenius challenges, such that $`B_{\iota}=\sum_o\mathrm{co}_o\mathrm{Fr}^{-o}(B_{\iota}^{(o)})`$ for the initial $B^{(o)}$. Let $`\Xi(y)=\sum_o\mathrm{co}_o\mathrm{Fr}^{-o}(y)`$, which is linear over $`\mathbb{F}_2`$. Write $`\upsilon_{\iota,b}=\sum_l\upsilon_{\iota,b,l}\,\mathsf{g}^l`$ with bits $`\upsilon_{\iota,b,l}`$, and put $`C_{\iota,l}=\sum_b\upsilon_{\iota,b,l}\,\epsilon_b^{*}`$. Then, for the initial $\Phi^{(o)}$,

```math
B_{\iota}=\sum_l\Xi(\mathsf{g}^l)\,C_{\iota,l},\qquad\Phi^{(o)}=\sum_l\mathsf{g}^l\,\mathrm{Fr}^o\Big(\sum_{\iota}C_{\iota,l}\Omega_{\iota}\Big).
```

Number the symbols of call $j$ as $(j,m)$, take a term of $\upsilon$ of the form $`\alpha'_j\upsilon'_{m,b}`$, and let $`C'_{m,l}`$ be formed from $\upsilon'$ in the same way. The term contributes $`\sum_l\Xi(\alpha'_j\mathsf{g}^l)\,C'_{m,l}`$ to $`B_{(j,m)}`$, and $`\alpha'_j\sum_l\mathsf{g}^l\,\mathrm{Fr}^o\big(\sum_mC'_{m,l}\Omega_{(j,m)}\big)`$, summed over $j$, to $\Phi^{(o)}$.

*Proof.* Start with $`\mathrm{co}_o=1`$ at place $o$. A round sends a place $o'\ge T$ to $o'-T$, and its $`\mathrm{co}_o`$ to $`\beta\,\mathrm{Fr}^{-T}(\mathrm{co}_o)`$. The shifts add up to $o$. Since $`\mathrm{Fr}^{-o}(B_{\iota}^{(o)})=\sum_b\mathrm{Fr}^{-o}(\upsilon_{\iota,b})\,\epsilon_b^{*}`$, we get $`B_{\iota}=\sum_b\Xi(\upsilon_{\iota,b})\,\epsilon_b^{*}`$. The rest is substitution, using that $\Xi$ is linear over $`\mathbb{F}_2`$ and that $\mathrm{Fr}$ fixes bits. ∎

If no link, gate or single equation reads a checkpoint, as in the prototype, then on the checkpoints $\upsilon$ is a sum of two such terms: one from the checkpoint equations, and one from the claim that layer 0 leaves. So their $C'$ is computed once for all the calls, and each of their symbols costs $2\kappa$ products in $K$. The prototype expands $\upsilon$ bit by bit only on the slots and the auxiliary bits.

## Hiding of the oracle proof

The verifier's *view* is all the messages after the matrix, together with the opened columns. Fix the challenges. The pads and the $\Upsilon_i$ hide steps 3 and 4, one message at a time. Once they are fixed too, the rest of the view is linear in the rows, so it is uniform if the rows' randomness can move it to any accepted value. The row tails cover the opened entries of the data rows. The fold mask covers $h$ and $y'$, the response masks cover $z$, and the pin masks cover $y_0$.

The pin is the delicate part. On the main set it has 249 coordinates over $F$, while a pin mask has only 217 to spare once 16 of its entries are open, so we need two. And a change in the pin masks changes $z$. The response masks must change to undo that, and they feed back into the pin. We will see that this feedback is described by the $F$-linear map

```math
\mathsf{A}:K_0\to K_0,\qquad u\mapsto\xi u+\langle\varphi^{\mathsf{M}},\mathsf{C}^{-1}\gamma^{\circ}(u)\rangle.
```

With $z$ held fixed, the pin in effect evaluates the pin masks at $\mathsf{A}$, in place of $\xi$.

A vector of challenges is *good* if it meets six conditions, which read only the index and the challenges. Three are the verifier's own: $\xi\notin F$, no halving challenge is 0, and $\mathsf{T}(x)$ is invertible for $x\in\mathcal{Q}$. The other three serve the masks.

- $`\psi_{\mathsf{R}}`$ is a unit of $\mathcal{R}$.
- $\mathcal{Q}$ *has full rank*: the monomials $X^{c+k_2i}$ with $`2<c<k_2`$ and $`i<k_1-D`$, evaluated on $\mathcal{Q}$, span $F^{\mathcal{Q}}$.
- **Condition (G).** The vectors $`\mathsf{A}^i\varphi_{\mathsf{P}_j}`$ with $0\le i\le k_0$ and $j=1,2$ span $K_0$ over $F$.

Some such test is needed. At $\varphi_0=0$, where (G) fails, the pin is $f_1(\xi)$. If $k\le t$, as on the main set, and $\xi$ has degree $t$, that reveals the whole first row.

We begin with the fold mask. Let $`V_{\mathsf{R}}`$ be the space of $`f\in F[X]_{<k}`$ whose array has $`\langle B_{\mathsf{R}},\Omega_{\mathsf{R}}\rangle=0`$, which is the freedom left in that row. Let $\mathcal{H}$ be the space of pairs $(h,y')$ with $\sum_jh(\zeta_j)=0$ and $\mathrm{top}(y')=h(\zeta)$, which is the freedom that the verifier's checks leave in those messages.

**Lemma 8 (fold mask).** Let $`\psi_{\mathsf{R}}`$ be a unit, and let $\mathcal{Q}$ have full rank. For $f=\sum_cX^cf_c(X^{k_2})$, put $h_f=Y^{k_1-1}f_0+f_1+Y^Df_2$. Then $`f\mapsto\big(h_f,\ \psi_{\mathsf{R}}f(\theta),\ (f(x))_{x\in\mathcal{Q}}\big)`$ maps $`V_{\mathsf{R}}`$ onto $\mathcal{H}\times F^{\mathcal{Q}}$.

*Proof.* The image lies in $\mathcal{H}\times F^{\mathcal{Q}}$ by Lemma 5. We reach the three parts in turn, each without disturbing the earlier ones.

First, $f_0$ can be any polynomial of degree at most $\lfloor(k-1)/k_2\rfloor=k_1+e_0-1$, and $f_1$ any of degree below $k_1$. So $h_f$ reaches every polynomial of degree below $2k_1-1+e_0$, and $`f\in V_{\mathsf{R}}`$ exactly when $\sum_jh_f(\zeta_j)=0$.

Second, take $f_0=b$, $f_1=Y^Db'$ and $f_2=Y^{k_1-1-D}b+b'$, where $b$, $b'$ and the $f_c$ for $c>2$ are any polynomials of degree below $D$. All degrees are below $k_1$ because $2D\le k_1$, and $h_f=0$. The values $f(\theta)=\sum_c\theta^cf_c(\zeta)$ form a space of dimension $(k_2-1)D$ over $F$. The kernel of $\mathrm{top}$ has the same dimension, and $`\psi_{\mathsf{R}}`$ is a unit, so $y'$ fills that kernel.

Third, take $`f=M_{\zeta}(X^{k_2})X^{c+k_2i}`$ with $c>2$ and $`i<k_1-D`$. It has degree below $k_0$, with $h_f=0$ and $f(\theta)=0$. As $`M_{\zeta}`$ has no root in $F$, full rank gives every vector of opened entries. ∎

**Theorem 3 (perfect hiding at good challenges).** For every witness $w$ and every fixed good vector of challenges, the view is uniform on the views that the verifier accepts. These are in bijection with their *free coordinates*: $y_0$, the messages of steps 3 and 4, $h$ subject to $\sum_jh(\zeta_j)=v$, $y'$ subject to $\mathrm{top}(y')=h(\zeta)$, $z$, and the opened columns without $v_x^{\mathsf{M}}$.

*Proof.* Since $\mathsf{T}(x)$ is invertible, the two agreement equations at $x$ determine $v_x^{\mathsf{M}}$. This gives the bijection.

Each $\mathsf{Y}$ depends only on $w$, the challenges and its own tail pads. If its final length is $m$, then its first $m$ entries stay in lo at every halving. So final entry $i$ holds tail pad $i$ with coefficient 1, and no other of the first $m$ tail pads. Hence the tail vectors are uniform. Given all the tail pads, every other message of step 3 is a fixed value plus its own pad, and message $i$ of step 4 is a fixed value plus $\mathrm{Fr}^{T_i}(\Upsilon_i)$. So these messages are uniform too.

Now fix the pads, the $\Upsilon_i$ and the filler, which fixes $B$ and $v$. The rows are uniform in a coset of the space $V$ in which $`f_i\in M(X^{k_2})F[X]_{<q+1}`$ for $i\le r_0$, $`f_{\mathsf{R}}\in V_{\mathsf{R}}`$, and the other masks are free. The rest of the view is $F$-linear in the rows, and is accepted by completeness. So it suffices that $V$ maps onto the following five blocks of coordinates. We reach each block by rows that give zero on the earlier ones.

1. *The opened entries of the data rows.* Use row tails of degree below $q$. The factor $M(X^{k_2})$ has no root in $F$.
2. *The pair $(h,y')\in\mathcal{H}$ and the opened entries of $\mathsf{R}$.* Use Lemma 8.
3. *The opened entries of $`\mathsf{P}_1,\mathsf{P}_2`$.* Use pin masks of degree below $q$. The last four rows enter neither $h$ nor $y'$.
4. *The response.* Let only the last four rows be nonzero. Let $G_j\in K_0$ be the coefficients of $\langle\varphi,f\rangle$ and $`\mathsf{m}_j\in F^2`$ those of $f^{\mathsf{M}}$. Divide by $X+\xi$ with Horner's rule: $u_k=0$ and $`u_j=G_j+\xi u_{j+1}`$. Then $y_0=u_0$, and coefficient $j\le k-2$ of $z$ is $`\gamma^{\circ}(u_{j+1})+\mathsf{C}\mathsf{m}_j`$. Here $`u_{j+1}`$ reads only the $`\mathsf{m}_{j'}`$ with $j'>j$. So for any pin masks, solving downward from $j=k-2$ reaches every $z$.
5. *The pin.* Take $`\mathsf{P}_j=Z_{\mathcal{Q}}g_j`$ with $\deg g_j\le k_0$, and the response masks that give $z=0$. Then $`\mathsf{m}_j=\mathsf{C}^{-1}\gamma^{\circ}(u_{j+1})`$ for all $j\le k-1$. So $u_j$ is $`\mathsf{A}u_{j+1}`$ plus the coefficient of $X^j$ in $`\varphi_{\mathsf{P}_1}\mathsf{P}_1+\varphi_{\mathsf{P}_2}\mathsf{P}_2`$, which is Horner's rule at $\mathsf{A}$. Hence $`y_0=Z_{\mathcal{Q}}(\mathsf{A})\sum_jg_j(\mathsf{A})\varphi_{\mathsf{P}_j}`$, and the sum covers $K_0$ by (G).

It remains to see that $`Z_{\mathcal{Q}}(\mathsf{A})`$ is invertible. Suppose that $(\mathsf{A}+x)u=0$ with $x\in\mathcal{Q}$, and put $\mathsf{m}=\mathsf{C}^{-1}\gamma^{\circ}(u)$. Then $u=\langle\varphi^{\mathsf{M}},\mathsf{m}\rangle/(x+\xi)$, so $\mathsf{T}(x)\mathsf{m}=\mathsf{Cm}+\gamma^{\circ}(u)=0$. Hence $\mathsf{m}=0$ and $u=0$. ∎

The proof holds for any vector $\varphi$, and does not use that its entries are powers.

Under Fiat–Shamir the challenges are not fixed in advance. They depend on the messages, and so does whether the prover must start again. That leaks nothing, provided that they depend on the prover's secrets only through the messages after the matrix. The proofs of Theorems 5 and 6 will arrange this, by replacing the Merkle leaves with independent values.

**Lemma 9 (adaptive challenges).** Let each of two parties send messages round by round, computed from its own randomness and the earlier challenges. Suppose that at every fixed good vector of challenges their views have the same distribution. Let the challenges, or an abort, be chosen by a strategy that reads only the earlier messages of the view (so not the matrix), and randomness $\varrho$ independent of the party's. Let the outcome be the challenges and the view if the challenges are good, and $\bot$ otherwise. Then the joint distribution of $\varrho$ and the outcome is the same for both parties.

*Proof.* Fix $\varrho$, a good vector and a view. Call them consistent if the strategy answers each prefix with the next challenge. By induction on the rounds, the party's randomness produces them against the strategy exactly when they are consistent and the party, fed the fixed vector, sends this view. So their probability is the same for both parties, and $\bot$ has the remaining mass. ∎

### How often challenges are good

A faultless prover never releases a proof whose challenges are not good, so this question bears only on completeness. It almost never happens that $\xi\in F$, or that a halving challenge is 0. Likewise $`\psi_{\mathsf{R}}=\theta^{k_2-2}(\theta^{k_2(k_1-1)+1}+\theta^{k_2D-1}+1)`$ is a unit unless $\zeta$ is the $k_2$-th power of a root of this trinomial, which excludes at most $k_0$ values of $\zeta$. Full rank is left to the prover of the next section, which searches for a set $\mathcal{Q}$ that has it. The search is easy. The determinant of any $q$ of the monomials at $q$ points is a nonzero polynomial in the points, of degree the sum of their exponents. For the $q$ lowest monomials of the main set that sum is 210, so uniform distinct positions miss full rank with probability at most $210/(n-q)$, which is below $2^{-7}$.

A singular $\mathsf{T}(x)$ is less rare. In a uniform projection, $\mathsf{C}$ is independent of $\gamma^{\circ}$, and a fraction below $1/Q+1/Q^2$ of all matrices is singular. So when $\mathcal{Q}$ is independent of the earlier challenges, some $\mathsf{T}(x)$ on it is singular with probability at most $q(1/Q+1/Q^2)/(1-2/Q)$. This is about $q/Q$, which runs from $2^{-12}$ to $2^{-16}$ on our parameter sets.

For (G), Lemma 1 of [another page on these tests](../systems/unmerged-ledger-hiding.md) treats a pin made of many short samples, and its proof carries over. Let $\xi$ have degree $t$, with $\varphi_0\ne 0$. With $\xi$ in place of $\mathsf{A}$, the condition fails only if $\varphi_0$ is a ratio of two polynomials in $\xi$ of degree below $t-k_0-1$, and fewer than $2Q^{2(t-k_0-1)-1}$ of the $Q^t$ values of $\varphi_0$ have that form, a fraction below $2^{-2000}$ on our sets. Outside that case, (G) itself fails with probability at most $2t/Q$, about $2^{-7}$ on the main set.

That bound looks loose. If $\varphi$ were uniform, we would expect a rate of about $Q^{-2}$. A random linear map preserves about one hyperplane on average, and (G) fails if both $`\varphi_{\mathsf{P}_j}`$ lie in one that $\mathsf{A}$ preserves. With our vector of powers, it failed in none of [2,000 runs](../../code/short-proofs/standalone-leaf-proof/tests.out) of the prototype, which bounds the rate by about $2^{-9.4}$, at 95% confidence.

## The non-interactive argument

We compile the oracle proof with Merkle trees and Fiat–Shamir. Beyond the usual recipe, every hash input says where it is used, the leaves are salted, and the proof leaves out the parts of messages that the verifier can solve for.

**Functions.** Chaining values, keys, states and digests have 256 bits, and are read as elements of $`\mathbb{E}=\mathbb{F}_{2^{256}}`$ where needed. Blocks and salts have 512 bits. There are five families of hash functions.

| Family | Use |
|-|-|
| $`\mathsf{Leaf}(x,u,\mathrm{last};\ \mathrm{cv},\text{block})`$ | Hashes block $u$ of column $x$ |
| $`\mathsf{Cos}(x;\ \mathrm{cv},\text{salt})`$ | Makes the salted leaf at $x$ |
| $`\mathsf{Node}(\text{height},\text{offset};\ \text{key},\text{left},\text{right})`$ | Makes an inner node of a tree |
| $`\mathsf{Abs}(c;\ \text{state},\text{block})`$ | Absorbs a block into the transcript |
| $`\mathsf{Ch}(c;\ \text{state},\text{nonce})`$ | Draws a challenge |

The first four return a *digest*. $\mathsf{Ch}$ returns *squeezes* $0,\ldots,2^{16}$, of 256 bits each. Squeeze 0 is its digest, and the others are its *stream*. The *location* of an input is its family and the part before the semicolon, except that $\mathsf{Abs}$ and $\mathsf{Ch}$ with the same counter $c$ share one location in the transcript's *chain*. The prototype takes the first 256 output bits of BLAKE3's compression function, with the family in the flags, and the rest of the location and the squeeze's number in the counter.

**Index.** The index lists, in a fixed order, a format number, a context string, all parameters, moduli and bases, and every tag, constant and address of the relation. Nothing in it depends on the prover's source of randomness. Its digest $\mathrm{ix}$ comes from a sixth family, and we treat it as a constant. Every public value that an equation reads is in the index or in $\mathsf{st}$, which has a fixed length.

A registered index has a digest of its own, meets the side conditions, and has every round error at most $2^{-\lambda-0.09}$ after grinding. It is also *well formed*: it has known kinds of equation, addresses and lengths in range, one output link per call, at most 24 Keccak rounds, and irreducible moduli.

**Commitment.** Encode the column $v_x$ injectively in $n_b$ blocks. Starting from a key $`\mathrm{key}_1`$, chain them by $\mathrm{cv}\gets\mathsf{Leaf}(x,u,[u=n_b-1];\mathrm{cv},\text{block }u)$, and call the result $`\mathrm{in}_x`$. The prover draws uniform $\mathsf{t}\in\mathbb{E}^2$ and $\mathsf{k}\in\mathbb{E}$, which key the universal hash, and a uniform salt $\varsigma_x\in\mathbb{E}^2$ for each position. The *coset leaf* at $x$ is

```math
\mathrm{dg}_x=\mathsf{Cos}\big(x;\ \mathrm{in}_x+\mathsf{k}+\langle\mathsf{t},\varsigma_x\rangle,\ \varsigma_x\big).
```

Write $n=n_02^H$ with $H\ge 1$. Binary trees of height $H$ over these leaves, under a key $`\mathrm{key}_2`$, give $n_0$ roots.

**Transcript.** The state starts at $\mathrm{ix}$, with $c=0$. Each step of the chain applies $\mathsf{Abs}$ or $\mathsf{Ch}$, replaces the state by the digest, and adds 1 to $c$.

- *Round 0.* Absorb $\mathsf{st}$, and apply $\mathsf{Ch}$ with nonce 0 and no grinding. Squeezes 1 and 2 are $`\mathrm{key}_1`$ and $`\mathrm{key}_2`$.
- *Round 1.* Absorb each root, in the first half of a block of its own, then $\mathsf{t}$, and then $\mathsf{k}$ in a block of its own. Apply $\mathsf{Ch}$.
- *Rounds $i=2,\ldots,R$.* Absorb $m_i$ in full, except for $\mathrm{top}(y')$. Apply $\mathsf{Ch}$.

The challenge $\chi_i$ is read from the stream by rejection sampling, which fails if the stream ends.

**Grinding.** Round $i\ge 1$ has $`\mathrm{gr}_i`$ bits of grinding, where the threshold $`\mathrm{thr}_i=2^{64-\mathrm{gr}_i}`$ is an integer between 1 and $2^{64}$. A nonce, or its value under $\mathsf{Ch}$, *passes* if the first 64 bits of the digest are below the threshold. If $`\mathrm{gr}_i\le 13`$, that is, if $`\mathrm{thr}_i\ge 2^{51}`$, the round uses the least passing nonce below $2^{21}$, which the verifier finds for itself. Otherwise the proof names one of $2^{16}$ *windows* of $2^{14}$ nonces, and the round uses the least passing nonce in it. The opening round always has $`\mathrm{gr}_R>13`$.

**Prover.** The prover refuses a $w$ that is not a witness. In each round, an attempt takes the first window that has a passing nonce. In the opening round it also skips a window unless $\mathcal{Q}$ passes the *position test*: its paths need at most a fixed number of sibling digests, and the $q+8$ lowest monomials in the definition of full rank already span $F^{\mathcal{Q}}$. The attempt aborts if a search or a stream runs out, or if the challenges are not good.

The prover then wipes its secrets, runs the verifier $V$, and releases the proof only if it is accepted. Without a fault, this *release check* never fails. The fault check of "The prover's randomness" adds two tests to it.

**Proof string and verifier.** Let $M^{-}$ be $M$ without the minimal polynomial of $\zeta_1$, and write $h=Mh_2+M^{-}h_1+h_0$, with $`\deg h_1<D`$ and $`\deg h_0<k_1-D`$. The proof holds

- $\mathsf{t}$, $\mathsf{k}$, the set $\mathcal{Q}$, its $q$ columns with their salts, and the missing siblings and roots;
- $y_0$, the messages of steps 3 and 4, and the numbers of the windows;
- $h_2$ and $h_0$, the first $k_2-1$ coordinates of $y'$, and the quotients of the $z^{(l)}$ by $`Z_{\mathcal{Q}}`$.

The verifier hashes the columns up to the roots and runs the transcript, filling in what is missing as it goes. It solves for $h_1$ from $\sum_jh(\zeta_j)=v$, which it can do because $h_1$ adds $M^{-}(\zeta_1)h_1(\zeta_1)$ to the sum. It sets $\mathrm{top}(y')=h(\zeta)$, and it rebuilds $z$ from its quotients and the agreement equations on $\mathcal{Q}$.

It accepts if the index is registered, every search succeeds, the oracle proof's checks on the challenges hold, $\chi_R=\mathcal{Q}$, the position test holds, and the *window rule* holds: every named window is the one that the prover above would take. The rebuilt messages then satisfy all the checks of the oracle proof, and for an honest proof they are the prover's own. Every accepted proof has one encoding.

The window rule leaves no choice of nonces, which Lemma 15 will need. $V$ tests it last, by scanning the earlier windows, and that scan counts among the $C$ recorded queries. The rule reads only the transcript, can only reject, and never rejects the prover or the simulator, so the proofs of Theorems 4 to 7 can ignore it.

**Completeness.** Let the five families be a random oracle, and let the prover have true randomness. Each attempt absorbs a fresh $\mathsf{t}$, so the later inputs of its chain are new, except with probability about $R\bar{N}p_0$. Its challenges are then uniform, and independent of the earlier attempts. A round with at most 13 bits of grinding finds no nonce with probability at most $`(1-2^{-13})^{2^{21}}<2^{-360}`$. On our parameter sets only the fold and the opening round can have more. The fold has at most 15 bits, so its $2^{30}$ nonces all fail with probability at most $\exp(-2^{15})$. In the opening round, the windows give independent uniform sets $\mathcal{Q}$. On our parameter sets a window has a passing nonce with probability above $2^{-6}$, and the position test admits more than a third of all sets, so the $2^{16}$ windows run out with probability below $2^{-400}$. The test reads only $\mathcal{Q}$, so the set that the prover takes is independent of the earlier challenges. By "How often challenges are good", an attempt therefore aborts with probability at most

```math
\frac{2t}{Q}+\frac{q\,(1/Q+1/Q^2)}{1-2/Q},
```

up to terms below $2^{-100}$. [We compute](../../code/short-proofs/standalone-leaf-proof/rounds.out) that this lies between $2^{-10.4}$ and $2^{-6.3}$ on our sets, and is $2^{-7.0}$ on the main set. The probability that all four attempts abort is at most its fourth power.

## Tools for quantum queries

Against a classical attacker, an extractor reads the list of its queries. A quantum attacker queries in superposition, and there is no such list. The compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276) supplies a substitute: it simulates a random oracle exactly, with a superposition of short lists. We need to know how far one query can push these lists toward a bad event (Lemma 10), and how the pushes add up (Lemma 11). Other forms of both are Lemmas 1 and 2 of [our quantum bounds for a ledger](../quantum-proofs/quantum-layer-ledger-bounds.md).

In this section and the next two, letters such as $S$, $J$ and $z$ take new meanings. We identify a predicate on basis states with its projector, and write $`a^{*}`$ for the bra of a vector $a$.

**The compressed oracle.** Purify $\mathsf{O}$, by giving each input $y$ a *cell*: a register spanned by its possible values and one more state $\perp$. The cell starts in the uniform superposition $\phi$ of the values. Let $\alpha=\phi-\perp$, and let $`S=1-\alpha\alpha^{*}`$, the reflection that swaps $\phi$ and $\perp$. Conjugate by $S$ every cell that has not yet had a recorded query, so that an untouched cell reads $\perp$. A basis state is then a *database* $\mathsf{Db}$, whose *entries* are the cells other than $\perp$. It starts empty.

The first recorded query at an input applies $S$ and copies the value. From then on the cell holds exactly that value, so every recorded pair is an entry. A quantum query, in the Fourier basis of its response, is block diagonal in the history, the input and the character. On each block it is either a sign, or applies $U=SOS$ to an unrecorded cell, where $O$ is a nontrivial character on the values and fixes $\perp$. Either kind of query touches one cell, so $`|\mathsf{Db}|<s`$ before query number $s$.

A query for one squeeze of $\mathsf{Ch}$ counts as one query for the whole value. A quantum query puts the other parts of its response in uniform superposition, and a recorded query copies them to an unread part of the history.

Before conjugation a cell never holds $\perp$, so afterward an unrecorded cell is orthogonal to $\phi$. This also holds on each block, and for each basis state of the other cells. We call such vectors *real*, in the sense that no others really occur. Since $U\phi=\phi$, the operator $`\hat{U}=U-\phi\phi^{*}`$ is a self-adjoint contraction that equals $U$ on real vectors.

A classical query lands in a set of density $e$ with probability $e$. A quantum one moves an amplitude of at most about $\sqrt{2e}$ into it.

**Lemma 10 (one cell).** Let $J$ project on a set of values of density at most $e$. The following bounds hold, also after tensoring with an environment.

(a) $\Vert JS(1-J)\Vert^2=\Vert(1-J)SJ\Vert^2\le 2e$.

(b) $\Vert J\hat{U}(1-J)\Vert^2=\Vert(1-J)\hat{U}J\Vert^2\le 3e$.

(c) For real $\psi$, $\Vert JU(1-J)\psi\Vert^2\le(2e+4e^2)\Vert\psi\Vert^2$.

(d) For real $\psi$, $\Vert JS\psi-J\psi\Vert^2\le e\Vert\psi\Vert^2$.

*Proof.* Put $\phi'=O\phi$. The vectors $\phi',\phi,\perp$ are orthonormal, and $\Vert J\phi\Vert^2=\Vert J\phi'\Vert^2\le e$.

(a) We have $`JS(1-J)=-J\phi\,\alpha^{*}(1-J)`$, with $\Vert\alpha\Vert^2=2$ and $`S=S^{*}`$.

(b) From $O\alpha=\phi'-\perp$ and $`\alpha^{*}O\alpha=1`$ we get $`U=O-\alpha(O\alpha)^{*}-(O\alpha)\alpha^{*}+\alpha\alpha^{*}`$. Hence

```math
JU=JO-J\phi\,(\phi'-\phi)^{*}-J\phi'\,\alpha^{*},\qquad J\hat{U}=JO-J\phi\,\phi^{\prime*}-J\phi'\,\alpha^{*},
```

and $JO(1-J)=0$. For a unit vector $\psi'$ in $1-J$, put $`a=\Vert\phi^{\prime*}\psi'\Vert`$ and $`b=\Vert\alpha^{*}\psi'\Vert`$. Then $a^2+b^2/2\le 1$, so $a+b\le\sqrt{3}$.

(c) With $\psi'=(1-J)\psi$, we have $`JU\psi'=-J\phi\,\phi^{\prime*}\psi'+J\phi'\perp^{*}\psi'+(J\phi-J\phi')\phi^{*}\psi'`$. The first two terms together have norm at most $\sqrt{2e}\Vert\psi'\Vert$. As $\psi$ is real, $`\phi^{*}\psi'=-\phi^{*}J\psi`$ has norm at most $\sqrt{e}\Vert J\psi\Vert$, so the third has norm at most $2e\Vert J\psi\Vert$. The Cauchy–Schwarz inequality combines the two bounds.

(d) $`JS\psi-J\psi=-J\phi\,\alpha^{*}\psi=J\phi\perp^{*}\psi`$. ∎

Errors made at different steps can interfere, so in general their norms add. But errors that are orthogonal add in squares, as classical probabilities do. The next lemma sorts them into *groups* $g$, and adds squares within a group and norms across groups.

**Lemma 11 (unrolling).** Let $a_0=0$ and $`a_t=X_ta_{t-1}+\sum_g\epsilon_{t,g}`$, where the $X_t$ are contractions. Put $`b_{0,g}=0`$ and $`b_{t,g}=X_tb_{t-1,g}+\epsilon_{t,g}`$. If $`\epsilon_{t,g}`$ is always orthogonal to $`X_tb_{t-1,g}`$, then

```math
\Vert a_t\Vert\le\sum_g\Big(\sum_{t'\le t}\Vert\epsilon_{t',g}\Vert^2\Big)^{1/2}.
```

The hypothesis holds for a group $g$ if all $X_t$ keep the earlier history, and each $`\epsilon_{t,g}`$ lies in a predicate $`E_{t,g}`$ of the history before step $t$, no two of which hold on one history. In that case the probabilities of the $`E_{t,g}`$ sum to at most 1.

*Proof.* We have $`a_t=\sum_gb_{t,g}`$ and $`\Vert b_{t,g}\Vert^2\le\Vert b_{t-1,g}\Vert^2+\Vert\epsilon_{t,g}\Vert^2`$. In the special case, $`X_tb_{t-1,g}`$ lies in the union of the earlier $`E_{t',g}`$, which excludes $`E_{t,g}`$. ∎

The last tool is for zero knowledge. An honest prover hashes inputs that contain secret salts, and later reveals a few of them. We want to answer those inputs from a separate oracle, without the attacker noticing. It could notice by querying one that is still secret, or by having queried one before the prover chose it. The bound has a term for each.

**Lemma 12 (closed inputs).** A classical party keeps in the history a set $\mathrm{Cl}$ of *closed* inputs, and a subset $\mathrm{Rel}$ of *released* ones. The set $\mathrm{Cl}$ grows at *closings*, each of which adds a set disjoint from it. The party makes *closed queries*, at inputs in $\mathrm{Cl}$. There are at most $\bar{N}$ other queries, which we call *open*. In world L, $\mathsf{O}$ answers every query. In world R, an independent oracle $\mathsf{O}'$ answers the closed queries and the open queries in $\mathrm{Rel}$, and $\mathsf{O}$ answers the rest. Suppose that

- at most $n_1$ closings follow an open query, and on every history each of them adds any given input with probability at most $e_1$, over randomness drawn at that step;
- in R, for each $s$, the input of open query number $s$, if measured, lies in $\mathrm{Cl}\setminus\mathrm{Rel}$ with probability at most $e_2$.

Then the advantage in telling L from R is at most $2\bar{N}\sqrt{e_2}+n_1\sqrt{2\bar{N}e_1}$.

*Proof.* Purify both oracles, without compression, and treat a recorded query as a quantum query followed by a copy. Let $W$ swap the two cells of each input in $\mathrm{Cl}$, controlled on the history. Let $\psi_L,\psi_R$ be the states in the two worlds. We apply Lemma 11 to $\psi_L-W\psi_R$, with the steps of L as the $X_t$.

Free steps that keep $\mathrm{Cl}$ commute with $W$. A closed query is carried by $W$ to the step of L, and so is an open query on a block whose input is outside $\mathrm{Cl}\setminus\mathrm{Rel}$. So the group "open query number $s$" has norm at most $2\sqrt{e_2}$.

When a set $A$ is closed, the error is $(1-\mathrm{sw})W\psi_R$ up to sign, where $\mathrm{sw}$ swaps the cells of $A$. Their $\mathsf{O}'$ cells are still $\phi$. Let $P$ say that some $\mathsf{O}$ cell of $A$ is orthogonal to $\phi$. The swap fixes the part outside $P$, and sends the part in $P$ to a vector orthogonal to it, so the squared error is $2\Vert PW\psi_R\Vert^2$. Split each $\mathsf{O}$ cell into $\phi$ and its complement. At most $\bar{N}$ cells outside $\mathrm{Cl}$ are in the complement, and none before the first open query. Since $A$ is disjoint from $\mathrm{Cl}$ and its randomness is fresh, the group "closing number $j$" has squared norm at most $2\bar{N}e_1$.

Finally, $W$ does not touch the output, and unit vectors $a,b$ have trace distance $`\sqrt{1-|a^{*}b|^2}\le\Vert a-b\Vert`$. ∎

## Knowledge soundness

The extractor reads a proof backward out of the database. Each input of the chain contains the digest of the one before, so from the last it can walk back to the roots, and from there down the trees to the columns. That gives a transcript of the oracle proof, to which Theorem 2 applies. Only two things can go wrong: the database holds a collision, or it holds a lucky challenge.

**Walks.** A *name* is a location and a digest. A *match* for it is an entry with that location and digest, and, for a node, also with the key $`\mathrm{key}_2`$ of the walk. A name *resolves* if it has exactly one match.

A walk starts from an input of the chain. An input with counter $c>0$ names location $c-1$ with its state, and the walk goes on from the match. The walk is *defined* if it starts at or after the input that absorbs $\mathsf{k}$, all these names resolve, the state at $c=0$ is a registered $\mathrm{ix}$, the families are those that the index prescribes, and all challenges below the start decode. It then yields $\mathsf{st}$, $`\mathrm{key}_2`$, the roots, $\mathsf{t}$, $\mathsf{k}$, the messages (with padding and filler ignored) and the earlier challenges.

The walk continues into the trees. A root names its node's location, and a node names its children at the two locations below. A coset entry $(\mathrm{cv},\varsigma)$ at $x$ names the digest $\mathrm{cv}+\mathsf{k}+\langle\mathsf{t},\varsigma\rangle$ at the last $\mathsf{Leaf}$ location of $x$, and a $\mathsf{Leaf}$ entry with $u>0$ names its $\mathrm{cv}$ at $(x,u-1,0)$. The blocks, with spare bits ignored, give the column $v_x$. If a name on its path does not resolve, we put $v_x=0$. With $\mathrm{top}(y')=h(\zeta)$ filled in, a defined walk from the challenge input of a round $i\ge 1$ gives a prefix of the oracle proof.

Now we can state the bad events. Let $\mathrm{CL}$ say that two entries have the same location and digest. Let $g_z$ say that the input $z$ is an entry and gives a lucky challenge: its walk is defined, it is the challenge input of a round $i\ge 1$, its value passes, and its stream decodes to a challenge in the set $`\mathcal{B}_i`$ of its prefix. Put $`\varepsilon=\max 2^{-\mathrm{gr}_i}\varepsilon_i`$, over all rounds and registered indices.

**Lemma 13 (flips).** Fix a database $\mathsf{Db}'$ and an input $y$ outside it, and consider adding $y$ with some value.

(a) Outside a set of values of density at most $|\mathsf{Db}'|p_0$, this changes neither $\mathrm{CL}$ nor the walk from any entry.

(b) For $z\ne y$, it changes $g_z$ only on a set of values of density at most $p_0$, and never unless $z$ is an entry.

(c) It makes $g_y$ true only on a set of values of density at most $\varepsilon$.

*Proof.* Order the locations from the top: the chain by decreasing $c$, the nodes by decreasing height, the coset leaves, and $\mathsf{Leaf}$ by decreasing $u$. A walk names each location at most once, only below its start, and the name depends only on higher cells. Unless its digest is the one named, $y$ is no match. This gives (b), and shows that the walk from $y$ does not read cell $y$. Digest and stream are independent, and rejection sampling is uniform when it ends, which gives (c).

For (a), we let each entry forbid at most one digest for $y$. An entry at the location of $y$ forbids its own. Other entries forbid as follows.

- If $y$ is at location $c$ of the chain, an entry at $c+1$ forbids its state.
- If $y$ is a node or coset input, an entry at the parent location forbids its child on that side.
- If $y$ is a node input, an $\mathsf{Abs}$ entry forbids the first half of its block.
- If $y$ is a $\mathsf{Leaf}$ input with $\mathrm{last}=0$, a $\mathsf{Leaf}$ entry at $(x,u+1)$ forbids its $\mathrm{cv}$.
- If $y$ is a $\mathsf{Leaf}$ input with $\mathrm{last}=1$, an $\mathsf{Abs}$ entry forbids the digest that its own walk names at the location of $y$, if any.

Every defined walk passes through an entry that absorbs $\mathsf{k}$, and below it gives the same names as that entry's walk. So every digest named at the location of $y$ is forbidden. ∎

**Theorem 4 (knowledge).** Let the five families be a random oracle, and take an $(N,C)$ run.

(a) If $N=0$, the error of Definition 2 is at most $C\varepsilon+C^2p_0/2$.

(b) In general, it is at most

```math
\frac{8}{9}(1+\bar{N}p_0)^2\bar{N}^3p_0+\Big(N\sqrt{2\varepsilon+4\varepsilon^2}+\sqrt{C\varepsilon}+\sqrt{\frac{4}{3}\bar{N}^3p_0}\Big)^2.
```

The quantum bound has the two shapes that one expects: $N^2\varepsilon$ from a Grover search for a lucky challenge, and $\bar{N}^3p_0$ from a search for collisions. On our parameter sets the first is the one that matters, so the bound reaches 1 near $N=1/\sqrt{2\varepsilon}$.

*Proof.* The extractor runs the compressed oracle and measures $\mathsf{Db}$. For each accepted record, it walks from the last challenge input and runs $\mathcal{E}$. Suppose that neither $\mathrm{CL}$ nor any $g_z$ holds. The queries of $V$ are entries. From the last one down, each of its queries on the chain and on the opened paths is a match, and so is the only one. The walk therefore has the rebuilt messages, the challenges and the opened columns, and the oracle proof's verifier accepts. The walk from the passing challenge input of round $i$ is part of it and gives the prefix, so $`\chi_i\notin\mathcal{B}_i`$. Theorem 2 gives a witness. It remains to bound the probability of the bad events.

(a) Each new value is fresh and uniform. By Lemma 13(a) and (c), if no bad event holds yet, query number $s$ makes one true with probability at most $\varepsilon+(s-1)p_0$.

(b) Let $\psi$ be the state, and first *unroll* $\mathrm{CL}\psi$, that is, apply Lemma 11 to it. At query number $s$, on a block whose other cells are $\mathsf{Db}'$, the projector $\mathrm{CL}$ is either 1 or a set $J$ of density $e_s\le(s-1)p_0$. Take $X=JUJ$ for a quantum query, and $JSJ$ followed by the copy for a recorded one. By Lemma 10(c) and (a), the group "query number $s$" has norm at most $(1+\bar{N}p_0)\sqrt{2e_s}$. Now $`\sum_{s\le\bar{N}}\sqrt{s-1}\le\frac{2}{3}\bar{N}^{3/2}`$ gives the first term.

Next unroll each $g_z\psi$, and use the triangle inequality in $\ell_2$ over $z$, group by group. There are three kinds of group, one for each term in the bracket.

- *Quantum query number $j$, on blocks with input $z$.* By Lemmas 13(c) and 10(c), the squared error is at most $2\varepsilon+4\varepsilon^2$ times the weight of those blocks. The weights sum over $z$ to at most 1, and there are $N$ such groups.
- *The first recorded query at $z$.* Take $X=J$, followed by the copy. This happens once per history, so it is a single group. By Lemma 10(d), the squares sum over $z$ and over time to at most $C\varepsilon$.
- *Query number $s$, on blocks with input $y\ne z$.* By Lemma 13(b), $g_z$ is $J$ or $1-J$ in cell $y$, for a set $J$ of density at most $p_0$. Take $X=g_z\hat{U}g_z$, or $g_zSg_z$ followed by the copy. By Lemma 10(b) and (a), the squared error is at most $3p_0$ times the weight of the blocks where $z$ is an entry. The sum over $z$ is at most $3p_0(s-1)$, so these groups add to at most $`\frac{2}{3}\sqrt{3p_0}\,\bar{N}^{3/2}`$.

A union bound ends the proof. ∎

With the simulation trapdoor every payment statement has a witness, so the extractor's cost is part of the result. Beyond linear algebra for each accepted record, it simulates the oracle. Against quantum queries it keeps a list of $\bar{N}$ entries in quantum memory, and spends about $2^{13}\bar{N}^2$ plain gates, by Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) for inputs of 896 bits. This count takes a query to $\mathsf{Ch}$ to ask for one squeeze, and gives each squeeze a cell of its own. The extractor may split the cells in this way, since it can take the chain from the recorded queries of $V$ and measure only the cells of the trees. An argument that uses the extracted witnesses takes its assumptions on SHAKE at the cost of the adversary and the extractor together. [The three-hash ladder](../quantum-proofs/three-hash-ladder.md) computes that this cost passes that of a generic collision search on 256 bits, also without quantum RAM, at about $2^{52}$ queries. With quantum RAM and at most $2^{80}$ queries, the same lemma gives under $2^{23}$ gates per query, at an added error below $2^{-10}$.

It matters that the transcript absorbs the shared key $\mathsf{t},\mathsf{k}$. If our protocol left it out, a cheating prover could give the salt 0 to the columns that its response will agree with, and then choose $\mathsf{t}$ at the end so as to open any two other columns as it liked. A response can be interpolated through $k-1$ columns, and the two free ones multiply its probability of success by about $\binom{q}{2}(n/k)^2$. That is 22 to 25 bits on our parameter sets for 55 calls.

BLAKE3's compression function is built from a block cipher, which an attacker can also run backward. Do Theorems 4 and 6 still hold, with a small added term, if we model that cipher as ideal instead? Section K9 of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) conjectures that related bounds do.

## Privacy and simulation

Theorem 3 hides everything that the oracle proof's verifier sees. The non-interactive proof shows more, since its Merkle digests depend on every unopened column, and so do its challenges. We will replace the leaves by values that are independent of the matrix, and then Theorem 3 and Lemma 9 do the rest. We do this first for an arbitrary hash function, and then for a random oracle, which also gives an efficient simulator.

### Hiding under any hash

At a given position, the input of $\mathsf{Cos}$ has 768 bits. As the salt varies, that input ranges over a coset of a subspace with $2^{512}$ elements. The key $\mathsf{t}$ chooses the subspace, and the column, shifted by $\mathsf{k}$, chooses the coset. A hash function could treat the cosets of one subspace very differently. But the subspace is drawn after the function is fixed, so a coset behaves like a random sample of $2^{512}$ inputs. With only $2^{256}$ possible outputs, so large a sample has almost the same distribution of outputs as the whole space.

**Lemma 14 (coset leaf).** Let $\mathsf{h}:\mathbb{E}\times\mathbb{E}^2\to\mathbb{E}$ be any function. Let $P$ be the distribution of its value at a uniform input, and let $`P_{\mathsf{t},u}`$ be the distribution of $\mathsf{h}(u+\langle\mathsf{t},\varsigma\rangle,\varsigma)$ for uniform $\varsigma$. For uniform independent $\mathsf{t}$ and $u$, the mean of $`\mathrm{KL}(P_{\mathsf{t},u}\Vert P)`$ is at most $p_0$.

*Proof.* Since $\ln a\le a-1$, we have $`\mathrm{KL}\le\sum_oP_{\mathsf{t},u}(o)^2/P(o)-1`$, summed over the outputs $o$ with $P(o)>0$. The square is the probability that two independent salts $\varsigma,\varsigma'$ both give $o$. They are equal with probability $p_0^2$, and then the input is uniform. If they differ, $u+\langle\mathsf{t},\varsigma\rangle$ and $u+\langle\mathsf{t},\varsigma'\rangle$ are uniform and independent. So the mean of $`P_{\mathsf{t},u}(o)^2`$ is at most $p_0^2P(o)+P(o)^2$, and there are at most $1/p_0$ outputs. ∎

**Theorem 5 (indistinguishability for every hash).** Let the six families be arbitrary functions, and let the prover have true randomness. For each $(\mathrm{ix},\mathsf{st})$ there is one distribution $`P^{*}`$ such that $`\mathrm{KL}(\mathsf{Prove}(\mathrm{ix},\mathsf{st},w)\Vert P^{*})\le 4np_0`$ for every witness $w$. The advantage in Definition 3 is at most $\sqrt{8N_Pnp_0}$, for the largest registered $n$.

*Proof.* Take one attempt, and put $`u_x=\mathrm{in}_x+\mathsf{k}`$. Its *trace* consists of $\mathsf{t}$, $\mathsf{k}$ and all the leaves $`\mathrm{dg}_x`$, followed either by $\bot$, or by the good challenges, the view and the opened salts. The output is a function of the trace.

Let $P_x$ and $`P_{x,\mathsf{t},u}`$ be the distributions of Lemma 14 for $\mathsf{Cos}(x;\cdot)$. Drawing a salt and hashing it is the same as first drawing $`\mathrm{dg}_x`$ from $`P_{x,\mathsf{t},u_x}`$, and then drawing $\varsigma_x$ uniformly among the salts that give it. An *ideal* attempt draws $`\mathrm{dg}_x`$ from $P_x$ instead. It draws $\varsigma_x$ by the same rule, or takes 0 if no salt fits. In both attempts the leaves are independent, given $\mathsf{t}$, $\mathsf{k}$ and the rows. The value $`\mathrm{in}_x`$ depends only on $\mathrm{ix}$, $\mathsf{st}$, $x$ and $v_x$, so each $u_x$ is uniform and independent of $\mathsf{t}$. By Lemma 14, the chain rule and data processing, the real and ideal traces have $\mathrm{KL}\le np_0$.

In the ideal attempt, $\varrho=(\mathsf{t},\mathsf{k},\mathrm{dg})$ is independent of the rows. The trees, the chain, the searches and the tests then make up a strategy with randomness $\varrho$, as in Lemma 9. An opened salt is drawn from $\varrho$, the opened column and fresh randomness. So by Theorem 3 and Lemma 9, the distribution of the ideal trace does not depend on $w$. Let $`P^{*}`$ be the output of a prover whose attempts are ideal. The relative entropies of the four attempts add.

In the game, the adversary's next move has a fixed distribution given the classical history. So for each $b$, the chain rule puts the game within $\mathrm{KL}\le 4N_Pnp_0$ of the one that is answered from $`P^{*}`$. Pinsker's inequality, applied twice, gives $2\sqrt{4N_Pnp_0/2}$. ∎

Our parameter sets have $n\le 2^{17}$, so the advantage is at most $2^{-118}$ for one proof and $2^{-98}$ for $2^{40}$ proofs. The bound is statistical, so it survives any later processing of the proofs, even by a circuit that evaluates the hash.

To hide which note was spent, we take the simulation trapdoor as the second witness. A proof then adds almost nothing to what its statement shows. The statement must hide the note even from attackers who are given the preimage, since the reduction needs it to make the proofs. Theorem E.1 of [our page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) makes this argument for a similar trapdoor. Lemma 2 there treats other lengths of salt, and each bit below 512 would cost half a bit of our bound.

All our privacy results are for valid witnesses. If the prover ran on an invalid one, Lemma 6 shows that its error after step 2 would be carried unchanged to the end, where an observer could test guesses of it offline. So the prover's check of the witness and its release check are both required.

### Zero knowledge

The ideal attempt above has to invert the hash to find its salts. A simulator that can program the oracle picks any salt, and declares its hash afterward.

**Simulator.** Like the prover, $\mathsf{Sim}$ makes at most four attempts. Each has three steps.

1. Run round 0 of the transcript. Draw $\mathsf{t}$, $\mathsf{k}$ and all the leaves $`\mathrm{dg}_x`$ uniformly, and build the trees.
2. Run the rest of the prover's transcript, with its searches and aborts. Draw each message uniformly in the free coordinates of Theorem 3.
3. For each $x\in\mathcal{Q}$, draw the free entries of the column, solve for $v_x^{\mathsf{M}}$, and compute $`\mathrm{in}_x`$. Draw a salt $\varsigma_x$, and write $`\mathrm{dg}_x`$ as the value of $\mathsf{Cos}$ at $`(x;\ \mathrm{in}_x+\mathsf{k}+\langle\mathsf{t},\varsigma_x\rangle,\ \varsigma_x)`$.

**Theorem 6 (zero knowledge).** Let $\mathsf{Cos}$ be a random oracle, let the other families be arbitrary functions independent of it, and let the prover have true randomness. If at most $\bar{N}$ queries to $\mathsf{Cos}$ are made outside the prover, the advantage in Definition 4 is at most

```math
\Big(2\bar{N}\sqrt{N_A}+N_A\sqrt{2\bar{N}}\Big)p_0+N_A^2np_0^2.
```

*Proof.* We set up Lemma 12. Let each real attempt first compute all the $`\mathrm{in}_x`$, and then draw its salts and close its $n$ inputs of $\mathsf{Cos}$. Its queries to $\mathsf{Cos}$, including those of the release check, are closed queries. When it releases a proof, it adds the opened inputs to $\mathrm{Rel}$. To keep the closed sets disjoint, we halt the run if a salt repeats at a position. In any world this has probability at most $N_A^2np_0^2/2$, and paying for it twice gives the last term.

Until a halt, world R is the game R0 in which all the $`\mathrm{dg}_x`$ are fresh uniform values, and the released pairs are written. In R0 nothing reads an unopened salt, and which leaves are opened does not depend on the salts. An input has one position $x$, where each attempt has one salt, so we can take $e_2=N_Ap_0^2$. With $n_1=N_A$ and $e_1=p_0^2$, Lemma 12 gives the first term.

In an attempt of R0, the challenges follow a strategy with randomness $(\mathsf{t},\mathsf{k},\mathrm{dg})$, and the opened salts are uniform. By Theorem 3, the prover's view and the simulator's have the same distribution at good challenges. So by Lemma 9, R0 is the ideal game. ∎

For $2^{40}$ proofs, the bound is at most $2^{-234}\bar{N}+2^{-213.5}\sqrt{\bar{N}}+2^{-411}$.

### Extraction beside simulated proofs

The simulator can prove false statements, so it leaves behind trees and transcripts from which no witness can be extracted. Round 0 stops an attacker from reusing them for another statement. The trees are keyed by $`\mathrm{key}_2`$, which is derived from the statement, so a new statement needs new trees.

**Theorem 7 (simulation extractability, new statements).** Let the five families be a random oracle, and take an $(N,C)$ run in which $C$ also counts the simulator's queries and written pairs. Put $\eta=3N_A\bar{N}p_0$. The error of Definition 5 is at most $C\varepsilon+C^2p_0+\eta$ if $N=0$, and in general it is at most

```math
\Big(\frac{4}{3}(1+2\bar{N}p_0)\sqrt{\bar{N}^3p_0}+\sqrt{\eta}\Big)^2+\Big(N\sqrt{2\varepsilon+4\varepsilon^2}+\sqrt{C\varepsilon}+\sqrt{\frac{4}{3}\bar{N}^3p_0}+\sqrt{\bar{N}\eta}\Big)^2.
```

*Proof.* We adapt the bad events of Theorem 4. Let $\mathsf{Db}^{+}$ be $\mathsf{Db}$ overwritten by the written pairs. A query at a written input touches no cell. Let $\mathcal{K}$ list the values of $`\mathrm{key}_2`$ that the simulator has obtained. Let $\mathrm{CL}^{+}$ say that $\mathrm{CL}$ holds on $\mathsf{Db}^{+}$, or that two entries of $\mathsf{Ch}$ have the same squeeze 2. Let $g_z^{+}$ say that $g_z$ holds on $\mathsf{Db}^{+}$, and that the $`\mathrm{key}_2`$ of the walk is not in $\mathcal{K}$.

Suppose that $\mathrm{CL}^{+}$ does not hold, and that $V$ accepts a record whose pair $(\mathrm{ix},\mathsf{st})$ was never simulated. The queries of $V$ are entries of $\mathsf{Db}^{+}$. If its key were in $\mathcal{K}$, its query of round 0 would have the same input as one of the simulator's, and following the two chains down would give the same pair. So the key is new, and unless some $g_z^{+}$ holds, extraction succeeds as before.

At queries, Lemma 13 holds on $\mathsf{Db}^{+}$. For $\mathrm{CL}^{+}$ each entry forbids one more value, so now $e_s\le 2(s-1)p_0$. Growth of $\mathcal{K}$ only shrinks $g_z^{+}$.

It remains to treat the writes of an attempt, which we take as one step. Let $E$ say that just before this step, for any of the $n$ positions $x$, some entry of $\mathsf{Db}^{+}$ is

1. a coset entry at $x$ with digest $`\mathrm{dg}_x`$;
2. a node of height 1, under a key other than this attempt's, with $`\mathrm{dg}_x`$ as its child at $x$; or
3. at an input that is about to be written.

Outside $E$, no collision appears, nothing is overwritten, and no walk with a key outside $\mathcal{K}$ names a new entry. The first two cases read cells that the attempt does not touch after it draws its leaves. So they have the probability that they had at that draw, which is at most $2p_0$ per entry. The third has probability at most $p_0^2$ per entry, because the salts are fresh. Over all attempts, the probabilities of $E$ add to at most $\eta$, which proves the classical bound.

For the quantum bound, suppose that we are unrolling a predicate whose form is $Z$ before the writes and $Z'$ after them. Take $X=Z'Z$. The error $Z'(1-Z)\psi$ is orthogonal to the range of $X$, so all the writes form one group in Lemma 11. The error lies in $E$, and for $g_z^{+}$ also in "$`z`$ is an entry". So its squares sum to at most $\eta$ for $\mathrm{CL}^{+}$, and to at most $\bar{N}\eta$ over all the $g_z^{+}$. ∎

The theorem says nothing about a new proof of a statement that was simulated. It ties a proof only to its statement, so for a proof to sign a transaction, $\mathsf{st}$ must hold the transaction's digest. If [a transaction has several parts with one proof each](../signing/one-call-device-signatures.md), $\mathsf{st}$ must also hold the number of the part.

## The prover's randomness

So far every attempt has had fresh uniform bits, and reusing them can be fatal. A row of the main set has 233 coefficients, and a proof opens it at 16 positions. If the same rows are opened again and again at new positions, 15 proofs are enough to interpolate them all. So a prover that derives its randomness from a seed must make sure that anything which changes the positions also changes that randomness.

### Deriving it

We collect the inputs of an attempt in its *request*, $\mathrm{rq}=(\text{version},\text{attempt},\mathrm{ix},\mathsf{st},w)$, where $w$ includes its padding bits. The version field names the whole deterministic map from request and randomness to proof: the layout of the random bits, the order of the searches, the tests and the bounds. It affects only the randomness, so it is not visible in the proof.

The prover has three sources of secrets, and we want a guarantee from each one alone.

- The *wallet key* $\mathrm{kw}$ has 256 bits, and is derived from the wallet's seed under a tag of its own. It must be independent of every witness. So it is not derived from a nullifier key or a viewing key, is not part of a viewing key, and is never an input of a relation.
- The *nonce* is the sum of 64 bytes from the operating system and 64 from a hardware generator, read as two 256-bit halves. It has nothing to do with the nonces of grinding.
- The optional *tape* has a first part of 512 bits, and a second part as long as all the randomness of an attempt. The index fixes that length.

Each attempt draws its own nonce and tape. We mix them in with two Feistel rounds, whose output is uniform if their input is, and pseudorandom if their key is secret. For a pair $`\mathsf{G}=(\mathsf{G}_1,\mathsf{G}_2)`$ of keyed functions, put

```math
\mathrm{Fe}_{\mathsf{G}}(\mathrm{key};\mathrm{rq};a,b)=b\oplus\mathsf{G}_2(\mathrm{key};\mathrm{rq},u),\qquad\text{where }u=a\oplus\mathsf{G}_1(\mathrm{key};\mathrm{rq},b).
```

One pair $\mathsf{G}$ makes a 256-bit seed, and a second pair $\mathsf{G}'$ expands it:

```math
\mathrm{sd}=\mathrm{Fe}_{\mathsf{G}}(\mathrm{kw};\mathrm{rq};\text{nonce}),\qquad\text{randomness}=\mathrm{Fe}_{\mathsf{G}'}(\mathrm{sd};\emptyset;\text{tape}).
```

An absent tape counts as zeros, and $`\mathsf{G}'_1`$ then reads a mark in place of $b$. Let $\mathrm{Adv}$ and $\mathrm{Adv}'$ be the multi-user pseudorandomness advantages against $\mathsf{G}$ and $\mathsf{G}'$, of the adversary and the provers together.

**Theorem 8 (randomness).** (a) If the tape is uniform and independent of everything else, the prover has true randomness, for any $\mathsf{G}$ and $\mathsf{G}'$.

(b) If the nonces are uniform, independent and erased, the provers are within $\mathrm{Adv}'$ of provers with true randomness. This holds for any $\mathsf{G}$, even if the adversary knows every $\mathrm{kw}$ and chooses the tapes.

(c) Let the keys $\mathrm{kw}$ be uniform and independent of everything else, and let the adversary choose all requests, nonces and tapes. Consider provers that draw true randomness for each new tuple (wallet, request, nonce, tape), and repeat their answer when a tuple repeats. The real provers are within $\mathrm{Adv}+\mathrm{Adv}'+N_A^2p_0$ of these. Deriving the keys from the wallets' seeds adds the pseudorandomness advantage of that step.

(d) If a pair is replaced by a separate random oracle, with $N_U$ keys and $\bar{N}$ queries, the advantage against it is at most $2\bar{N}\sqrt{N_Up_0}+N_U^2p_0$.

*Proof.* (a) For a fixed key and request, both maps in $(a,b)\mapsto(u,b)\mapsto(u,\mathrm{Fe})$ are bijections. So a uniform $(a,b)$ gives a uniform output.

(b) For the same reason, each $\mathrm{sd}$ is a fresh uniform key. With a random function in place of $`\mathsf{G}'_2`$, the randomness is uniform.

(c) Replace $\mathsf{G}$ by independent random functions for each wallet. A new pair of a request and a nonce gets a fresh uniform $\mathrm{sd}$, unless an earlier one had the same request and the same $u$. Two different nonces with the same $b$ have different $a$, and so different $u$. For nonces with different $b$ to have the same $u$, two independent values of $`\mathsf{G}_1`$ must have a chosen sum. Until that happens all answers are independent of $`\mathsf{G}_1`$, so each pair of attempts costs $p_0$. Repeat the argument for $\mathsf{G}'$ under the keys $\mathrm{sd}$, where a pair costs $p_0^2$.

(d) Close all the inputs under the keys at the start, and halt if two keys are equal. Apply Lemma 12 with $n_1=0$ and $e_2=N_Up_0$. ∎

As a guarantee, part (a) leaves a hardware source almost no room for a flaw. On the main set, let the entropy of each tape, given the key, the nonce, the request and the past, fall short of its $2.5\cdot 10^7$ bits by at most a fraction $\gamma$. Over $4N_P$ tapes, the chain rule and Pinsker's inequality [add at most](../../code/short-proofs/standalone-leaf-proof/extraction.py) $2^{13.6}\sqrt{\gamma N_P}$ to the advantage in Theorem 5. That is about $2^{-2.5}$ for one proof at $\gamma=2^{-32}$, and it comes down to the theorem's own bound only near $\gamma=2^{-264}$.

To use (c), extend Definitions 3 and 4 so that the adversary also submits the wallet, the nonces and the tapes, which the simulator ignores. Then Theorems 5 and 6 hold for seeded provers, with the terms of (c) added for each real game, as long as no tuple repeats. In Definition 3, that means for neither value of $b$.

The condition is needed. Under one nonce, submitting $(w_0,w_1)$ and then $(w_0,w_0)$ returns two equal proofs only if $b=0$. And in Definition 4 the prover would repeat its answer, where the simulator would not. So when a wallet's nonce and tape repeat, two proofs of one statement show whether their witnesses are equal, though they show nothing else.

Parts (b) and (c) use no oracle, so they still hold if the proof is verified inside another. But they are computational. Without a secret tape, whoever learns $\mathrm{kw}$ and the nonce can test guesses of $w$. And a stored tape that is reused after a rollback is covered only by (b) or (c).

For $2^{40}$ proofs we take $N_U=2^{42}$, and (d) is about $2^{-106}\bar{N}$, for quantum queries. In practice each pair is built from chains of compressions, and the usual cascade argument loses a factor of a chain's length. Without a tape, $\mathsf{G}'$ has chains of length two, so we estimate $2^{-105}\bar{N}$ for (b). Hashing the main set's request takes 679 blocks and one more call, so we estimate $2^{-96.5}\bar{N}$ for (c). Both estimates count only the adversary's queries, and a chosen tape would bring in the longer chain that hashes it.

### Faults

A hardware fault can change the positions without changing any input. So our prover is open to the kind of attack that [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) mount on deterministic lattice signatures. Suppose that a request is repeated under a stuck nonce, and that a fault flips one bit of a leaf. The rows are the same as before, but the root is new, and so are the positions. Unless that leaf is opened the proof is valid, and the release check lets it through.

[A test](../../code/short-proofs/standalone-leaf-proof/tests.h) runs this attack on our prototype. With one flipped bit in each run, 15 proofs of the main set reveal all 113 rows.

**The fault check.** The defense is to commit twice. An attempt draws its nonce and tape once. A *first pass* starts from these, $\mathrm{kw}$ and $\mathrm{rq}$, runs until $\mathsf{k}$ is absorbed, and keeps only the state of the transcript. The *second pass* is the whole attempt, and reads nothing that the first computed. The release check gains two tests: $V$ must rebuild the first pass's state from the proof, and a digest of all cached tables, the parsed index and the code must equal a constant.

With the check in place, the same test recovers no row, because every faulty attempt is refused. A bit that stays flipped in an encoder's table spoils both passes alike, and it is the digest that catches it. The proof's format and the network's verifier do not change. Nor does Theorem 6, where both passes make closed queries at the same inputs.

There is no need to repeat the rest of the attempt. Once an honest matrix is committed, it is infeasible to finish the proof in any way but the honest one.

**Lemma 15 (unique response).** Let $`\mu<1`$, let the five families be a random oracle, and take an $(N,C)$ run. Except with probability at most the bound of Theorem 4, the following holds for every accepted record. Suppose that its state after $\mathsf{k}$ equals that of a faultless first pass in the run, made for a witness under the same index. Then its proof is the string that the faultless second pass computes, if we leave out that pass's tests that the challenges are good.

*Proof.* Call a matrix *honest* if it is the evaluation, at all $n$ positions, of a prover's rows $f$ for a witness. For any candidate $\pi=(p,g)$ of such a matrix, $g-pf$ has degree at most $`d+s_{\pi}`$, and it has at least $`a-u_{\pi}\ge d+t_0-u_{\pi}>d+s_{\pi}`$ zeros. So $g=pf$, and $(1,f)$ is the only candidate. Its weight is at least 1, so it is heavy.

We define new bad sets $`\mathcal{B}'_i`$, which catch any false message, and which are empty unless the matrix is honest. Keep $`\mathcal{B}_1`$, $`\mathcal{B}_{R-1}`$ and $`\mathcal{B}_R`$ from the proof of Theorem 2, and let $`\mathcal{B}'_2`$ be empty. Let $`\mathcal{B}'_{R-2}`$ be the roots of $\Psi$ for $(1,f)$, if $\Psi\ne 0$. In steps 3 and 4, if $\mathrm{err}\ne 0$ or $\mathsf{d}\ne 0$, take the challenges that make the new error zero. When $\mathsf{d}\ne 0$, the proof of Lemma 6 does not use that $\mathrm{err}\ne 0$, so these sets have the round errors of Theorem 2.

On an accepted transcript that avoids them all, $|\mathrm{Pass}|\ge a$. By Theorem 1, $(1,f)$ survives and has defect 0. So $y_0$ is true, and $y'$ is the true value for the array $B$ in use. As in Theorem 2, $\Psi=0$ and the last error is zero. Going backward, $\mathrm{err}=0$ and $\mathsf{d}=0$ in every round, so $B$, $h$ and $y'$ are true. The true response agrees everywhere, and $z$ agrees at $a\ge d$ points, so the two are equal.

The $`\mathcal{B}'_i`$ are functions of the prefix, so Lemma 13 and the proof of Theorem 4 hold for them. The queries of the first pass are entries. So outside $\mathrm{CL}$, the walk from the record yields the first pass's matrix, $\mathsf{t}$, $\mathsf{k}$, salts and siblings. The window rule fixes each grinding nonce from the state, and the encoding is unique. ∎

An attempt on the main set, with both passes and the release check, makes about $2^{20}$ queries. Counting only those, the exception has probability about $2^{-112}$.

Now consider a single fault, which either lies in digested memory or is *transient*, meaning that it spoils values of just one pass or of the check.

- If it strikes after the first pass and before the check, either the digest fails or Lemma 15 applies.
- If it strikes earlier, either the digest fails or the second pass is a faultless attempt, perhaps for a changed request, nonce or tape. If the changed $w$ is not a witness, $(1,f)$ is still the only candidate, and $V$ rejects by Theorem 4.
- If it strikes during the check, the proof is already made, and its challenges are good provided that the attempt ran all its tests on them.

So apart from the cases below, the prover either releases a faultless proof or starts again, and Theorem 8(c) stands in the random-oracle model. The check leaves five things open.

- **A skipped test.** With any nonce, a fault could skip a test that the challenges are good, and $V$ does not repeat the tests of $`\psi_{\mathsf{R}}`$ and (G). The harm is limited by how often the test would have failed. On the main set that is at most about $2^{-7}$ per fault for (G).
- **A stuck bit in scratch memory.** If both passes use the same buffers for rows, leaves or salts, it spoils both alike. The states match, and a repeated nonce leaks the rows as above. Separate buffers would avoid this.
- **A fault in $\mathrm{kw}$.** This gives a related key, which only the model of Theorem 8(d) covers.
- **Whether a fault took effect.** An observer may learn this one bit.
- **Two faults,** such as one in each pass.

## Parameters and costs

### The statements

Our payment has two inputs and two outputs. A note has an address, a 51-bit amount, an asset, a nullifier seed and a blinding value. The asset is either the native one or a second asset, which the payment hides. [The relation](../../code/short-proofs/standalone-leaf-proof/statements.h) makes these calls.

| Purpose | Calls |
|-|-|
| For each input, the address from an authorization key, a nullifier key and a diversifier, and the note's commitment | $2\cdot 2$ |
| For each input, the note's key, from the nullifier key and the nullifier seed, and from the note's key the nullifiers of the current period and the next, each through a key for a run of 256 periods | $2\cdot 5$ |
| For each input, a hidden Merkle path through 16 five-way levels and a top node | $2\cdot 17$ |
| For each output, the nullifier seed, derived from the first nullifier and a random value under a tag for that output, and the note's commitment | $2\cdot 2$ |
| A blinded commitment to the second asset | 1 |
| A blinded commitment to both authorization keys and the transaction's digest, for a spend authorization that travels outside the proof | 1 |
| The simulation trapdoor | 1 |

Each kind of call has its own tag, and links hold every unused slot at zero. Affine equations hold each amount to 51 bits. Gates tie each note's asset to the native one or to the committed one, and split its amount by asset. Six adders check the balance of both assets against a public fee and a public burn. A dummy input has no amount, and its path is not checked. Each output that the statement shows is tied to it by a gate, and so are the fee and the burn. The trapdoor's bit turns these gates off. When that bit is set, another gate requires the output of the trapdoor's call to be zero. That makes 55 calls and 494 entries of glue, or 63 and 526 with paths of 20 levels. The nodes of the paths use SHAKE128, and all other calls use SHAKE256.

We prove nothing about a ledger built on this relation. It would rest on the collision resistance of both functions, on the pseudorandomness of SHAKE256 with a key as prefix, and on the trapdoor's preimage being hard to find, since the extractor may return either kind of witness. Its validators would have to recompute or range-check the statement's public strings, and refuse a payment whose two inputs show the same nullifier. A dummy input also shows nullifiers, so whoever holds a note's nullifier key and seed can make the note unspendable without its authorization key. A note's nullifiers change with the period, so two spends of a note show a common nullifier only if their periods are equal or adjacent. Without exclusion proofs, validators could therefore accept only a root over notes made in the period that the statement names or the one before, and would keep both nullifiers of each input. Hashing the notes with Keccak would also change the cost of every BLAKE3 circuit that reads their trees. On an emulated Cortex-M4, the kind of processor in a signing device, a Keccak call [takes](../../code/shared/device-kit/calls.out) 9 to 11 times as many cycles as a BLAKE3 compression.

Three other statements show how the cost grows, and all use only the four kinds of equation. The first authorizes the spend inside the proof, by a preimage of each authorization key, and has 56 calls. The transaction's digest is then tied to the proof as a part of $\mathsf{st}$. The second adds exclusion proofs for the last seven periods. For each input and period, it derives the nullifier, opens a pair of neighboring values in that period's sorted tree, and shows that the nullifier lies strictly between them. One input and one period take 20 calls and two comparisons of 256 bits. The notes' tree then also holds the period in which a note was made, at one more call for each input, and earlier periods can be skipped. A note made before those seven periods cannot be spent in this way. The total is 337 calls. The third is a chain of 873 calls, each hashing the output of the one before.

### Sizes and times

The table gives [means over 200 proofs](../../code/short-proofs/standalone-leaf-proof/bench.out), with seeded randomness, on one core of an Intel Xeon Platinum 8375C at 2.9 GHz. Times are in milliseconds. "With checks" adds the check of the witness, the wiping of secrets and the release check, so it is the cost of a proof that can be released. "Fault check" adds that check too. "First" is the median time, with checks, of the first proof in a process, which must also build its tables. That is often the only proof that a wallet's process makes. The top line is the main set.

| Statement | Calls | $\lambda$ | kB | Prove | With checks | Fault check | First | Verify | Memory (MB) |
|-|-|-|-|-|-|-|-|-|-|
| **Payment** | 55 | 132 | **15.3** | 13 | 17 | 23 | 22 | 2.7 | 15 |
| Payment, fast | 55 | 132 | 16.2 | 10 | 12 | 16 | 17 | 2.1 | 12 |
| Payment, short | 55 | 132 | 14.4 | 32 | 41 | 60 | 40 | 8.1 | 26 |
| Payment | 55 | 128 | 14.9 | 13 | 17 | 22 | 21 | 3.1 | 15 |
| Payment, fast | 55 | 128 | 15.6 | 10 | 13 | 17 | 18 | 2.5 | 12 |
| Payment, short | 55 | 128 | 14.0 | 28 | 33 | 52 | 41 | 4.0 | 26 |
| With preimages as authorization | 56 | 132 | 15.3 | 13 | 16 | 22 | 20 | 2.8 | 15 |
| With paths of 20 levels | 63 | 132 | 15.7 | 13 | 17 | 22 | 21 | 2.9 | 15 |
| With exclusion proofs | 337 | 132 | 23.6 | 45 | 54 | 66 | 70 | 7.3 | 38 |
| With exclusion proofs | 337 | 128 | 22.8 | 54 | 64 | 82 | 79 | 7.7 | 42 |
| A chain of hashes | 873 | 132 | 29.4 | 125 | 154 | 181 | 175 | 26 | 79 |

The size grows slowly: 16 times as many calls take a little under twice as many bytes. For a given statement, a longer code needs fewer openings and more time, which is the main difference between the fast and short sets.

Suppose that a proof carries $\mathrm{sib}$ digests for its Merkle paths, and that layer $\ell$ has $`f_{\ell}`$ halving rounds and a tail vector of length $`m_{\ell}`$. Then there are $`R=12+\sum_{\ell}(\nu+f_{\ell}+1)`$ rounds. Apart from about 35 bytes of positions and windows, the proof's size in bits is

```math
256(\mathrm{sib}+2q+3)+L\big(qr+t+(2k_1-1+e_0-D)+(k_2-1)D+2k_0\big)+\kappa\Big(7+\sum_{\ell}(2\nu+2f_{\ell}+m_{\ell})\Big).
```

On the main set the bytes go as follows. The paths vary from proof to proof, and the position test caps the total at 15.4 kB.

| Part | kB |
|-|-|
| Merkle paths | 5.4 |
| Opened columns | 3.6 |
| Layers of the sumcheck | 3.5 |
| Salts, with $\mathsf{t}$ and $\mathsf{k}$ | 1.1 |
| Response | 0.9 |
| Pin | 0.5 |
| The rest | 0.35 |

**True randomness** is almost all spent on salts, since every column needs one. The main set takes 3.2 MB, and the short sets 8.4 MB. Drawing the bits from a hardware generator brings the main set to about 0.4 s per proof, in the same format.

**The fault check** costs less, since it repeats only the commitment. It adds about 6 ms on the main set.

**The prototype** is vectorized by hand. It is not constant-time, since it indexes tables by witness data, and running time is outside our model. [Its tests](../../code/short-proofs/standalone-leaf-proof/tests.out) alter proofs, statements and witnesses. On the main set, the verifier refused all of 2,066 altered proofs and 507 proofs from false witnesses. For each altered witness, the prover's last error equaled the weighted sum of Lemma 1(b), evaluated one equation at a time.

### The parameter sets

Steps 1 and 6 have 12 bits of grinding. A round with error $c/|K|$ has the threshold $\lfloor 15\cdot 2^{60+\kappa-\lambda}/c\rfloor$, capped at $2^{64}$, which means up to 12 bits of grinding in steps 2 to 4, and 6 to 15 bits in the fold. The opening round has $`\mathrm{gr}_R`$ bits, chosen to bring its error to about $2^{-\lambda-0.1}$. The position test has the least cap on digests that admits two sets $\mathcal{Q}$ in five, so it adds a little over one bit to the search. That choice affects only time and length. [A search](../../code/short-proofs/standalone-leaf-proof/search.py) over the other parameters, with the field, the length of the code and the grinding fixed, finds nothing shorter than the main set. For the other sets it finds proofs up to 2.2% shorter.

[A script](../../code/short-proofs/standalone-leaf-proof/rounds.py) evaluates Theorems 1 and 2, with exact binomials and $\mu'=2^{2-\lambda}$, and checks the side conditions. Every set passes, with $\varepsilon\le 2^{-\lambda-0.09}$. The last column gives the errors of steps 1 and 6 after grinding, as negative powers of 2.

| Calls | $\lambda$ | $`n_{\ell}`$ | $L,D$ | $k_1,k_2$ | $r$ | $n$ | $q,a$ | $t,t_0,s_0$ | $-\log_2\mu$ | $R$ | $`\mathrm{gr}_R`$ | Pin, projection |
|-|-|-|-|-|-|-|-|-|-|-|-|-|
| **55** | 132 | 6 | 16, 8 | 24, 9 | 113 | $3\cdot 2^{14}$ | 16, 326 | 249, 93, 3 | 127 | 114 | 15.7 | 139.0, 138.2 |
| 55, fast | 132 | 8 | 16, 8 | 24, 7 | 112 | $2^{15}$ | 17, 279 | 191, 70, 3 | 124 | 148 | 14.4 | 134.5, 135.3 |
| 55, short | 132 | 6 | 18, 7 | 28, 7 | 111 | $2^{17}$ | 13, 315 | 233, 88, 3 | 127 | 114 | 18.6 | 139.6, 138.2 |
| 55 | 128 | 6 | 16, 8 | 24, 8 | 126 | $3\cdot 2^{14}$ | 15, 291 | 227, 84, 3 | 119 | 114 | 16.5 | 129.7, 130.1 |
| 55, fast | 128 | 8 | 16, 8 | 24, 7 | 112 | $2^{15}$ | 16, 259 | 195, 72, 3 | 126 | 148 | 15.6 | 138.8, 136.6 |
| 55, short | 128 | 6 | 17, 7 | 21, 10 | 109 | $2^{17}$ | 13, 336 | 259, 99, 3 | 119 | 114 | 15.8 | 129.9, 130.3 |
| 56 | 132 | 6 | 16, 8 | 24, 9 | 114 | $3\cdot 2^{14}$ | 16, 326 | 249, 93, 3 | 127 | 114 | 15.7 | 139.0, 138.2 |
| 63 | 132 | 6 | 16, 8 | 24, 9 | 127 | $3\cdot 2^{14}$ | 16, 326 | 249, 93, 3 | 127 | 114 | 15.7 | 139.0, 138.2 |
| 337 | 132 | 12 | 16, 8 | 40, 10 | 174 | $2^{16}$ | 17, 585 | 411, 151, 3 | 127 | 243 | 16.0 | 154.4, 138.2 |
| 337 | 128 | 12 | 20, 6 | 30, 15 | 122 | $3\cdot 2^{15}$ | 16, 700 | 377, 130, 2 | 119 | 243 | 13.7 | 173.5, 130.3 |
| 873 | 132 | 12 | 18, 7 | 49, 13 | 232 | $2^{16}$ | 18, 852 | 529, 183, 3 | 130 | 252 | 19.0 | 145.5, 140.6 |

These sets open 13 to 18 columns, where the Johnson bound [would need](../../code/short-proofs/standalone-leaf-proof/rounds.out) 25 to 35. Little is left to gain from a still lower threshold $a$. A prover who cheats against our protocol can always interpolate its response through $k-1$ columns, and hope that only those are opened. That takes $2^{135}$ to $2^{143}$ queries, which is within 11 bits of what we prove for the opening round.

### Bits of security

From the round errors, [we compute](../../code/short-proofs/standalone-leaf-proof/extraction.py) the following bits in the random-oracle model.

| | $\lambda=128$ | $\lambda=132$ |
|-|-|-|
| Theorem 4, classical | 127.6 | 128.4 |
| Theorem 7 with $2^{40}$ simulated proofs, classical | 127.3 | 127.9 |
| Either theorem, quantum | 63.5 | 65.5 |

An honest load of $C=2^{61}$ recorded queries leaves the quantum figures unchanged. With that load and no quantum queries, the general bounds are below $2^{-66}$ at $\lambda=128$, and below $2^{-69}$ at $\lambda=132$.

What would $2^{128}$ quantum queries cost? Our [larger profile, P2](../../conventions.md#security-bounds), asks for round errors of $2^{-256}$ and 384-bit digests. With $2^{-384}$ in place of $p_0$, Theorem 4(b) then gives 126.8 bits. To reach 128 we need a little more of both. At $\varepsilon=2^{-258.1}$ and $N=2^{128}$, the bound is still a vacuous 4.27 with 384-bit digests, and falls to 0.57 with 392-bit ones.

So take 392-bit digests from BLAKE2b, with $\kappa=252$, 656-bit salts and 384-bit seeds. SHAKE256 absorbs only two values of that length in a call, so the trees become binary, with 38 levels, and the payment makes about 105 calls. By [the size formula](../../code/short-proofs/standalone-leaf-proof/search.out), a proof would take 38.7 kB with $n=2^{16}$ and 16 bits of grinding in the opening round, or 35.6 kB with $n=2^{18}$ and 20 bits.

### The price of standing alone

With BLAKE3, one compression takes three 256-bit values. Our payment then makes 74 calls: 24 three-way levels for each path (room for $2^{38}$ notes, against $2^{39.5}$), one call for each of the other 21 hashes, and a second one for the four commitments to notes and the commitment to the keys. The table compares the standalone proof with [the mergeable BLAKE3 proof](blake3-leaf-proof.md) of a sample circuit of 75 calls, in two shapes. All were [timed on the same core](../../code/short-proofs/standalone-leaf-proof/bench.out), and have round errors below $2^{-132}$.

| Proof | Calls proved | kB | Prove (ms) | Verify (ms) | Verifier's hash calls |
|-|-|-|-|-|-|
| The standalone proof, main set | 55 of Keccak | 15.3 | 17 | 2.7 | 800 |
| The mergeable BLAKE3 proof | 75 of BLAKE3 | 50 | 38 | 1.4 | 834 |
| The same, with a shorter code | 75 of BLAKE3 | 57 | 19 | 1.5 | 917 |

The standalone proof is under a third of the size of the mergeable one. It takes about as long to make as the faster shape, and about twice as long to verify. These times favor the standalone proof, since of the two only it uses GFNI, the x86 instructions for binary fields, in these runs.

**Recursion.** A circuit that verified a standalone proof would make 800 hash calls, each one compression. That leaves out about 130,000 trials of grinding nonces, most of them to check the window rule in the opening round. The circuit could take those nonces as hints, since Theorem 4 uses only that they pass, though it would then not enforce the window rule.

The greater cost is the verifier's field arithmetic. Our verifier makes about 900,000 products in $K$, most of them for the array $B$. A *block* of the mergeable proof's circuit holds one hash call, four products and four sums of eight products, so these would fill at least 25,000 blocks. The mergeable proof's own verifier makes about 4,200 products and fits in about 1,050 blocks, so ours would cost over twenty times as much. The circuit would also compute the oracle, which makes Theorems 4, 6 and 7 heuristic. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can fail when a circuit computes the hash that draws its challenges.

**Without merging.** At 100 payments per second, standalone proofs take 1.5 MB per second, which cannot be pruned, and verifying them keeps about a quarter of a core busy. Spend authorizations are extra. An invalid proof can cost a full verification, since the verifier solves for the missing parts and finds a mismatch only at the last challenge.

By comparison, the mergeable BLAKE3 proofs of a whole block end in a single *block proof* of 52 to 53 kB, shorter than four standalone proofs. [A tower of Keccak layers](../recursion/keccak-layer-tower.md) shrinks a block proof to about 15 kB, the size of one.

## Related work

**The commitment and its masks.** Row tails and mask rows follow Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608). [Feneuil and Rivain](https://eprint.iacr.org/2025/1085) use such masks in SmallWood, which shares our aim of short hash-based zero-knowledge proofs for small statements. [Chiesa, Fenzi and Weissenberg](https://eprint.iacr.org/2026/391) make proximity tests zero-knowledge at little cost, and hide out-of-domain samples, as our pin masks do. Committed pads on sumcheck messages are used by [Frigo and shelat](https://eprint.iacr.org/2024/2010), and by [Dalal, Hemo, Rabinovich and Rothblum](https://eprint.iacr.org/2026/683) in VEIL.

**The sumcheck.** [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) also run a layered sumcheck over many Keccak calls, [Baum et al.](https://eprint.iacr.org/2026/109) leave some of Keccak's rounds uncommitted in a VOLE-in-the-head proof, and [Setty](https://eprint.iacr.org/2026/1656) proves batches of hashes with links between them. [Bagad, Domb and Thaler](https://eprint.iacr.org/2024/1046), [Liu and Zhang](https://eprint.iacr.org/2025/594), and [Hu et al.](https://eprint.iacr.org/2025/717) speed up sumchecks whose inputs are bits or other small values. The packing follows [Diamond and Posen](https://eprint.iacr.org/2024/504), who also describe the form with Frobenius powers, from Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster).

**Quantum queries and simulation.** [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) apply Zhandry's compressed oracle to succinct arguments, and also treat zero knowledge for salted trees. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) extract from Merkle trees without rewinding, and [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) bound the effect of reprogramming a quantum oracle. Chiesa, Di, Hu and Zheng also show that classical round-by-round security is enough for straight-line extraction against quantum queries, and Theorem 4 is a bound of that kind for our format. Our extractor learns from the response which columns to use, and is akin in this to that of [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753), which corrects erasures rather than errors. Against classical attackers, [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove hash-based arguments secure under universal composition, which includes extraction beside simulated proofs.

**Randomness and faults.** The two guarantees of Theorem 8(b) and (c) are like those of the hedged extractors of [Bellare and Tackmann](https://eprint.iacr.org/2016/290), though (b) asks for uniform nonces, where they ask only for unpredictable ones. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) recover witnesses from provers whose randomness is reset, and defend them by deriving it from the statement and the witness. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study hedged Fiat–Shamir signatures under faults.

**Larger statements.** For 873 Keccak permutations, on one core of their machine, [Osadnik and Seiler](https://eprint.iacr.org/2026/2103) report 250 kB in 165 ms for Binius, and 91 kB in 276 ms for their lattice-based LaBinius with [LaBRADOR](https://eprint.iacr.org/2022/1341), which is not zero-knowledge. Our chain of 873 calls takes 29 kB and about 150 ms. Those systems are built for much larger statements, and their proofs grow more slowly than ours.

**In these notes.** Lemma 5 adapts Lemma 4 of [the deep pin](deep-pin.md) to row tails. Tail rounds and Frobenius rounds are also in [the tower of Keccak layers](../recursion/keccak-layer-tower.md). Lemmas 9 and 14 and Theorem 5 follow Lemmas 1 and 2 and Corollary C.2 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md), and our Lemma 13 adds extraction from those leaves.

## Lean and code

The theorems of this page are argued on paper. [Our Lean lemmas](../../lean/short-proofs/standalone-leaf-proof/README.md) prove separate algebraic steps of Lemmas 1, 3, 6 and 8 and of Theorems 2 and 3, and do not compose them.

Two related developments go further. [The deep pin](deep-pin.md) has forms of Theorem 1 and Lemma 5 in Lean (`deep_pin_sound`, `Fold.fold_step`), with slightly larger constants and without response masks or row tails. Its vector $\varphi$ is uniform or made of powers of $\xi$, where ours has powers of $\varphi_0$. That form of Theorem 1 concludes only that each pin ties the prover to one fraction, and omits the statement about rank that our extractor uses. [The page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) has the distance bound behind Theorem 5 (`CompileCore.compilation_adaptive`), for a deterministic classical adversary, and for leaves that do not first hash the column.

[The code](../../code/short-proofs/standalone-leaf-proof/README.md) holds the prototype with its tests and measurements. Scripts beside it compute the round errors and the bounds of Theorems 4 and 7, search for parameters, and test the inequalities of Lemma 10.
