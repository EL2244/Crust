# Quantum reductions for a shielded ledger without recursion

Can a shielded ledger built on hash-based proofs be proved safe against a quantum attacker, without assuming that its proofs have an extractor? [The flat ledger](../systems/flat-ledger-theorems.md) is a good place to ask. It has no recursion: validators derive every challenge from digests on chain, so no circuit computes a Fiat–Shamir hash, and there is a classical proof in the random-oracle model. That proof rewinds the attacker to get the witnesses of many payments, and compares them. Our quantum rewinding yields one witness, and uses up the attacker's state in doing so.

So we change the ledger until one witness is enough. Each payment names its history by an oracle digest, which lets a reduction measure that history before it rewinds. Each payment also carries data that make it true or false by itself, given its history. One rewinding, run on all payments in superposition, then turns a false payment into an attack on the hash that the circuits compute.

We do this in two ways. One changes the format of notes, and the other keeps it and has the reduction search for a key. For both, we bound the probability that an attacker with $q$ quantum queries inflates the supply, spends a note twice or alters an approved payment. The main term is a small multiple of $q^2$ times the proofs' soundness error per round. The hash enters through the success of explicit programs that attack it, and these are far slower than the attacker. With ideal values for their success, the bound for our main parameter set reaches 1/2 near $2^{63}$ queries, for an attacker that does one step of work for each. The flat ledger's privacy theorem extends to an observer who records the chain and the relayed proofs, though not private channels, and turns quantum later, provided that the keyed hash and the KEM are pseudorandom against it and nobody's actions depend on quantum work. We also sketch its extension to the changed ledgers and to attackers who are quantum throughout.

Sections numbered with an S are in four supplements, on [the clock](quantum-ledger-reductions-segments.md) (S1–S3, S6–S9), [further options](quantum-ledger-reductions-options.md) (S4, S5, S10–S12), [set W](quantum-ledger-reductions-set.md) (S13–S16, S20, S21) and [memos](quantum-ledger-reductions-memos.md) (S17–S19).

## 1. Introduction

### The flat ledger

A payment consists of a *transaction*, which goes on chain, and a *wallet proof*, which mostly does not. The proof refers to an *anchor*, a recent state of the chain. It shows that the inputs are notes under that anchor, that the values balance, and that the owner's signing *device* approved the payment. A note has a different nullifier in each *epoch*, a period of about a month. Validators test the recent nullifiers, and the proof shows that the older ones were never recorded as spent. It is made by the *host*, the untrusted computer that drives the device.

The wallet proof is an interactive oracle proof (IOP), compiled with two different hashes. Its Merkle tree and the digests of its messages use a fixed hash $h$. Its challenges come from a random oracle $G$. Only the digests, called the *stub*, stay on chain, and every validator derives the challenges from them. The rest is the *proof body*, which travels to a *block prover*. Once the challenges are known, a body can be checked with $h$ alone. So a *block proof*, made with a second oracle $G'$, can show that a whole list of transactions have valid bodies, and its circuit never calls an oracle.

The ledger is safe if an attacker can bring about none of six events.

- **Sup:** unspent notes are worth more than the shielded pool holds.
- **Dbl:** a note is spent twice, or a transaction id or a note commitment repeats.
- **Dev:** a mined transaction deviates from the approved payment whose id it bears. The anchor, the fee up to an approved cap, and the nullifiers of dummy inputs are allowed to vary.
- **Lost:** an approved payment is mined, but the owner of an output does not find it by scanning.
- **Thf:** a note is spent without its device's approval.
- **Frz:** a note is frozen, so that an approved payment from it cannot be proved or is refused in the next block, although it is unexpired, cites a current anchor and fits that block's rules and capacity.

### The obstacle

Block proofs commit under an oracle. [Zhandry's](https://eprint.iacr.org/2018/276) *compressed oracle* keeps a database of the attacker's queries, even quantum ones, so a reduction can read the proof bodies out of that database without rewinding. Wallet proofs commit under $h$, because the block circuit has to check them. No database records the calls of $h$, so their witnesses must come from rewinding.

Now suppose that one transaction creates a note worth 1, and a later one spends it as a note worth 100. Each may have a perfectly good witness. The collision in the note commitment appears only when the two witnesses are put side by side. A classical reduction extracts one, restores the attacker's state and extracts the other. Ours cannot, and how to extract several witnesses jointly, when the transactions do not carry them encrypted, is open.

### Making one witness enough

**Make "false" a property of one transaction.** Suppose that the maker of the note had put a statistically binding commitment to its value in the proof body, and that the note commitment were a hash of such public strings. We call these binding commitments *pins*. The value 1 is then fixed, whether or not anyone can extract it. The spend is false by itself, because no opening of the pins makes it balance. Any witness for it gives a collision with a hash call that the reduction sees in the clear (Section 5).

The second way leaves notes as they are. Each transaction encrypts the short part of its witness under a 32-byte key, and proves that it did so. Decrypting takes that key, which the sender's host derives and never publishes. The transaction is false if no key gives a witness that is valid for its history, and the reduction can look for the key by a Grover search of about $2^{128}$ steps (Section 6). This is complexity leveraging: it helps only if finding a collision costs far more than the search.

If no transaction is false, supply integrity is a matter of counting. The exceptions are collisions that the reduction sees in the clear or, with the key, uncovers by further searches.

**Measure the history first.** Both definitions of "false" refer to a transaction's history, so the reduction needs that history as classical data. Measuring it could spoil the state that we are about to rewind. We therefore put into each statement an oracle digest of the history below its anchor. The history is then a function of the compressed oracle's database, and a query barely moves that function. It can be measured at a small cost, with no assumption on $h$ (Section 3).

**Rewind all transactions at once.** The reduction does not know which transaction is false, so it picks one in superposition. It then sorts them by an operator that we call the *energy*, which has two parts. The first measures luck: it is large on states whose proof would fail if a challenge were redrawn. The second is the *read*. We can lay out the witness so that the proof contains the inner product of a challenge with a short secret, either the openings of the pins or the key. A Fourier transform on that challenge can then test whether a valid secret is there.

Unless measuring the prover's messages already gives an attack on $h$, the attacker's false transactions have little energy, since luck is rare and there is no valid secret to read. But rewinding shows that any state that we can prepare has energy near 1 or above, or else yields such an attack. So the reduction keeps the part of low energy and rewinds it once (Section 4).

### The results

The attacker is a quantum program with fixed code and no advice. It queries $G$ and $G'$ in superposition and calls devices classically, and the reduction may run every party backward. We take [the flat ledger's assumptions](../systems/flat-ledger-premises.md), among them a sound transparent pool, and we assume correct circuits, whose constraints express the stated relation. Upgrades are covered only if they are fixed in advance and keep the ledger's timing, tree depths and block capacity, as well as the changes made here, and then only for validators that do not prune. The oracles are ideal. Our prototypes [instantiate them in two ways](../systems/hash-modes.md), and that either acts as a quantum random oracle is an assumption.

A proof's *round error* bounds the probability that one oracle answer both passes the prover's proof of work (*grinding*) and gives a challenge that lets it cheat. We write $\hat{\varepsilon}$ for that of wallet proofs and $\epsilon$ for that of block proofs.

**Theorem A1 (informal).** On the ledger with pins, let the attacker make $q$ superposed queries to each oracle, let the whole run make $Q$ queries, and let the chain hold at most $N$ transactions. For any $\delta>0$, one of two things holds. Either the probability that any of Sup, Dbl and Dev occurs is at most about

```math
5q^2\hat{\varepsilon}+4q^2\epsilon+O(\delta)+O(NQ^3\,2^{-256}/\delta)+2^{-55},
```

plus terms linear in the numbers of classical queries and of proof rounds on the chain. Or one of eight programs compiled from the attacker succeeds against $h$ or a truncation of it. Up to logarithmic factors, it finds a collision with probability of order $\delta$, or tells a measured preimage from an unmeasured one with a gap of order $\delta^2/N$.

At the concrete choices of Sections S3 and S13, the constant 5 becomes 7 to 13. The eight programs need quantum-addressable memory. They are slower than the whole run, honest work included, by a factor polynomial in the numbers of queries, $N$, the proof length and $1/\delta$. These running times are estimates, made by counting steps. At our sizes [the factor](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) is up to about $2^{100}$, or $2^{75}$ with the *clock* of Section S1, which needs the steps of the run to be addressable.

The other three events add terms for the signature scheme and the KEM, and smaller ones for an honest prover that halts. For freezing we also assume that honest block proving fails only by running out of nonces, and that the next block's header can meet any consensus rule on timestamps (Section 5).

Theorem A2 is the counterpart for the ledger with a searched key. However small the attacker, its searching collision finders take about $2^{130}$ hash calls or more. Its rewinding runs the search too, unless the key is laid out for the read. Theorem E, in Section S13, carries Theorem A2 to our main parameter set, called W. It uses the faster rewinding of Section S4, lays the key out for the read, has smaller proofs and allows long signature keys.

For privacy, Section 7 states a theorem and a sketch, which [a separate page](quantum-ledger-privacy.md) develops. Theorem B1 needs neither change to the ledger. It covers an observer who records the chain and the relayed proofs and turns quantum later, provided that nobody's actions depend on quantum work. Theorem B2, the sketch, takes either changed ledger, with the assumptions and terms of Theorem A1 or A2. It covers attackers who query the oracles in superposition throughout and call wallets classically. Both assume that the keyed hash and the KEM are pseudorandom for such programs. Both also inherit the assumptions of the flat ledger's classical privacy theorem, and add a rule on where accounts' secret keys enter $G$. Disclosures are fixed in advance, and private channels are not recorded.

### Pins or a key

Both changes are there for the proof, and we know of no attack that either stops. Table 1 compares them with a third route, from Section S5. That route also encrypts the witness, but splits the key into shares and has an oracle *tag* each share, so that the reduction finds the key in the oracle's database.

**Table 1.** Three ways to define a false transaction. Sizes are for two inputs and 910 payments per block on the flat ledger's own proofs, and we [compute](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py) them from the formats.

| | Pins (Section 5) | Searched key (Section 6) | Tags (Section S5) |
| --- | --- | --- | --- |
| A transaction is false if | no opening of the pins is valid | no key gives a valid witness | the witness that the reduction decrypts is invalid |
| False ones are found by | the read and the energy | a search of $2^{128}$, or the read | reading an oracle's database |
| The reduction's slowdown | polynomial in the queries, $N$ and $1/\delta$ | leveraged | as for pins, without $N$ |
| Extra on-chain bytes per payment | under 1 | under 1 | 112 |
| Extra bytes per block header | 32 | 32 | 0 |
| Extra proof body | 0.7 kB | 0.7 kB | 3.3 kB |
| Extra bytes per address | 72, making 1,320 | 0 | 0 |
| Notes and devices | changed | unchanged | unchanged |
| Privacy against quantum attackers | sketched | sketched | open |

Pins need no search, but they change how a note binds its value. Their history digest also covers block proofs. So a reorganization below the anchor voids a wallet proof even if the roots stay the same, and the theorem does not cover a new validator that is served fresh proofs of old blocks. Pins also leak more, in two ways (Section 7).

The key adds one clause to the relation, and its price is the leverage. For $N=2^{38}$ transactions, the bound multiplies the success probabilities of those very slow collision finders by up to $2^{75}$, and the argument depends on the key being short. Every proof body also carries a lasting ciphertext of the short witness. A faulty prover that reused its randomness under several sets of challenges would reveal the key to it. Tags leave the same ciphertext, which two unopened shares suffice to decrypt, and our proof for them does not cover long signature keys.

### What the bound is worth

The theorems put no value on the terms for $h$. To get a feeling for them, Section 8 takes the values that they would have for a random function or an ideal sponge, the latter from Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md). This is a heuristic, since no circuit can evaluate an ideal hash. It also needs a count of the honest work in the run. Ours leaves out mining and wallets' scans, which can lower the figures or make the bound vacuous. Mining drops out if the proof of work is ideal too, miners draw a fresh random nonce for each try and publish only a try that wins, and the rule on difficulty limits the blocks that they can be led to find (Section S3).

We leave aside the term $\varepsilon_u$, which holds the signature scheme and the KEM, so the figures say nothing of theft, lost outputs or freezing. On the worst of four hash bounds, the rest of Theorem E reaches 1/2 near $2^{63}$ queries for set W. For comparison, Grover's search for an AES-128 key takes about $2^{64}$. The bound is $2^{-10}$ near $2^{56}$ queries and $2^{-20}$ near $2^{44}$, and it never falls below about $2^{-31}$. At the flat ledger's own sizes, our bounds reach 1/2 at $2^{51}$ to $2^{55}$ queries with our bound for a random function, depending on the way to rewind, and at $2^{48}$ to $2^{55}$ with a more cautious value. These figures say what the proof guarantees, and are not the costs of attacks.

On a chain that is twenty years old, a payment in set W uploads 366 kB, against the flat ledger's 710 kB. Checking that upload [takes](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) 5.6 ms on one core, against 3.1 ms. At 910 payments per block, and without memos, a payment leaves 870 bytes on chain, against 908.

These savings come from two coding results, on which the figures for W rest and which the flat ledger could use too. The wallet proof uses Theorem 1G and Lemma 4 of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). With Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) instead, which works up to half the code's distance, the upload is 815 kB (Table 3). The block proof uses Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), at the Johnson radius, through Lemma S16.1. With that block proof, we [compute](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/list_table.py) that the flat ledger would leave 766 bytes on chain.

## 2. Model

The ledger, its notation and its games are those of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), with the changes stated below. We say transaction for that page's *version*, and nullifier for its *name*. The letters $\Lambda,\gamma,\delta,N,E,H$ have their own meanings on this page. Anchor $l$ is the state after $l$ blocks, and $rt_l$ is the root of its note tree. $F_f$ is the set of nullifiers that validators record for epoch $f$, one for each input mined in it. The ledger's fixed identifier is $pid$. (Tr) is the assumption that the transparent pool is sound.

A *type* of wallet proof fixes an IOP and the *tables* that describe its circuit, and ty is its digest under $G$. Types come from a fixed finite family, and a *branch* names the rules and types in force. Round $i$ of a proof with statement $x$ and stub $d_1,d_2,\ldots$ gets its challenge from $G$ at the *point*

```math
z_i=(\mathrm{ty},i,x,d_1,\ldots,d_i,lk_{i-1}),
```

where $lk_0$ is fixed. The answer holds $b_i$ *grinding bits*, which must be zero, the next *link* $lk_i$, and the challenge. The validator's procedure Derive asks these points and returns the *record*: the type, statement, stub and challenges.

A proof body holds the prover's messages, the columns that it opens in its Merkle tree, and the *ports*, which are public inputs that stay off chain. Check verifies a body against a record, and Tie tests that the ports match the transaction. Both call only $h$. A block proof shows that every record in its list has a body that passes both, and its *reader* recovers these bodies from the calls made to $G'$.

We write $p_0=2^{-256}$, and $[\cdot]$ for the projector of a predicate on basis states. An operator is *diagonal* in a register if it commutes with that register's basis projectors. An *effect* is an operator between 0 and 1, and $\preceq$ is the semidefinite order.

### A fixed hash

A quantum attacker might hold a superposition of preimages of one digest without being able to output two of them. [Unruh's](https://eprint.iacr.org/2015/361) *collapsing* game (Definition 22) tests for this. A first stage outputs a state, a classical digest, and a register that surely holds preimages of that digest. The register is measured or not, and a second stage outputs a bit. The program's *gap* is its probability of outputting 1 when the register is measured, less that probability when it is not.

The literature defines collapsing for keyed families ([Unruh](https://eprint.iacr.org/2016/508), Definition 7) or asymptotically for uniform programs, and [Zhandry](https://eprint.iacr.org/2022/678) builds collapsing hashes from several kinds of collision resistance. Our $h$ is one function of one size. A program that has a collision written into it achieves a gap of 1/2, so we never call $h$ collapsing. Instead we follow [Rogaway's](https://eprint.iacr.org/2006/281) treatment of collisions, as [our classical ledger theorem](../systems/ledger-theorem-no-oracle.md) does, and exhibit the programs.

Each proof compiles the code of the run, its bounds and our free parameters into explicit programs, such as those of Table 2 in Section 4. For $f$ equal to $h$ or a truncation of it, $\mathrm{Clp}(f)$ is the absolute value of the gap of the program in question, and $\mathrm{Col}(f)$ is its probability of finding a collision. These programs simulate the oracles with exact gates. On a branch of the state that they drop, they output a fixed preimage and the bit 0. A gap is weaker evidence against a hash than a collision: it cannot be written down, and these programs are too slow for anyone to run.

The code is fixed before $G$, $G'$ and any key, and is given no state. It may depend on $h$, and the bound may then be vacuous. If $h$ has a key, that key is drawn first, and $\mathbf{E}$ is the mean over it. Gaps are averaged before their absolute value is taken. Assumptions, sizes and errors are common to all keys and to all values of the public string $G(pid)$, from which Section 5 takes a random matrix. Given the key, the starting state $\varphi_0$ can be prepared and tested in time $T$, which also bounds the time of the run.

### Time

Time is a strict bound on the total work of all parties, precomputation included. The machine has quantum-addressable dictionaries, as in Section 2 of [the quantum bound for logged proofs](logged-pcd-quantum-bound.md), and one of them can find the least key with a given prefix. On plain circuits the time is about squared.

One kind of precomputation need not be rewound. Suppose that a first phase of work $T_p$ asks only $G(pid)$, calls no party, and leaves a classical string that is read-only afterward. We may treat that string and $G(pid)$ as a key. Then $T$ covers only the rest of the run, and every program, finder and forger pays $T_p$ once. In exchange, only the keyed statements of our theorems hold.

### The oracles as registers

We want two different things from the oracles. Challenges must be redrawn, and digests must be traced back to their inputs. So we split the answers of $G$ and $G'$ into independent parts, and keep these in two kinds of register.

A *challenge cell* $`\mathsf{C}_z`$ holds $G(z)$ for a point $z$ of a wallet proof, or all the grinding bits and challenges of one round $z$ of a block proof, or the string $G(pid)$. Its basis is the set of values, and it starts in their uniform superposition $|+\rangle$.

A *name cell* $`\mathsf{D}_{\mathsf{c}}`$ holds the 32-byte digest, or *name*, of a call $\mathsf{c}$. There is one for each call of $G'$ (for a round of a block proof, it holds only the new Fiat–Shamir state), for each ty, and for each $G$-digest of a part of a statement. Its basis is the set of values together with $\bot$, which means "not yet asked", and it starts in $\bot$. The name cells form the compressed database $`\mathsf{D}=\otimes\mathsf{D}_{\mathsf{c}}`$.

All other answers are simulated in the workspace $\mathsf{A}$, which starts in 0 and on which all parties act as unitaries. A *basis state* is one of $\mathsf{A}$, $\mathsf{D}$ and all challenge cells together.

A *challenge query* is diagonal in its address and in all challenge cells, and at address $z$ it acts only on $`\mathsf{A}\otimes\mathsf{C}_z`$. A *name query* at $\mathsf{c}$ applies $O'=\mathsf{K}O\mathsf{K}$ to $`\mathsf{D}_{\mathsf{c}}`$. Here $\mathsf{K}$ swaps $|\bot\rangle$ with $|+\rangle$, and $O$ adds the cell's value to an answer register, or does nothing on $\bot$. Conjugating by $\otimes\mathsf{K}$ gives the purified random oracle, so the simulation is exact ([Zhandry](https://eprint.iacr.org/2018/276), Lemmas 2 and 4).

### The run

The run begins with a unitary on $\mathsf{A}$ and then takes $Q$ *steps*. A step is a query to $G$, a query to $G'$ and a unitary on $\mathsf{A}$. Each of its two queries consists of a challenge query and a name query, whose addresses may be idle. We number all of these $t=1,\ldots,4Q$. The final state is $\varphi$, and $\langle X\rangle=\langle\varphi|X|\varphi\rangle$. Let $`\mathsf{U}_t`$ be the run from query $t+1$ on, and put

```math
X^{(t)}=\mathsf{U}_tX\mathsf{U}_t^{*}.
```

This operator rewinds to time $t$, applies $X$ and runs forward again.

Honest parties make a great many queries, and we do not want to pay for them at the quantum rate. So each challenge query has a *flag* and an address register of its own, and the query and all later operations are diagonal in both. If the flag is set, the query is *classical* and uses this address. On $\varphi$, at most $q$ flags of each oracle are unset.

The run ends with the validator, replayed from block 0 with classical queries. A register *out* holds the chain and a log of the validator's distinct name queries. For each transaction it also holds the record, links and points, and says where to find the body: the digest $st$ and the step of a block proof's last round, as in Section 3, and an index into that proof's list.

### Three tools

Our algorithms are made of rotations, as Grover's is. Let $\iota$ be an isometry, $Y$ a projector, and $`\mathrm{Rot}=(2\iota\iota^{*}-1)(1-2Y)`$. If $\chi$ is an eigenvector of $`\iota^{*}Y\iota`$ with eigenvalue $\sin^2\vartheta$, then Rot rotates the plane spanned by $\iota\chi$ and $Y\iota\chi$ through the angle $2\vartheta$. On that plane it has the eigenvalues $e^{\pm 2i\vartheta}$, and $\iota\chi$ has equal weight on the two. A *turn* is one controlled use of Rot.

We take three results from [the quantum bound for logged proofs](logged-pcd-quantum-bound.md): its Lemma 1, its Lemma 2(a) with the count given in the proof, and its Lemma 6. The first two concern the function $\tau/(\sigma+\tau)$ of an eigenvalue $\sigma$. This is a soft threshold, near 1 when $\sigma$ is well below $\tau$ and near 0 when it is well above. It has a variational formula, and it can be measured in about $1/\sqrt{\tau}$ turns.

**(E1)** For a linear map $S$, a number $\tau>0$ and $`\Phi=\tau(SS^{*}+\tau)^{-1}`$,

```math
\langle\chi|\Phi|\chi\rangle=\min_{\xi}\ \lVert\chi-S\xi\rVert^2+\tau\lVert\xi\rVert^2.
```

If $`X\succeq SS^{*}`$, then $\tau(X+\tau)^{-1}\preceq\Phi$.

**(E2)** A procedure *Test* makes fewer than $2.5/\mathrm{arsinh}\sqrt{\tau}$ turns, and accepts with an effect between $`\Phi=\tau(\iota^{*}Y\iota+\tau)^{-1}`$ and $`1.03\,\Phi`$.

The third result is the rewinding itself. One proof body opens only a few columns, and decoding a witness takes many. *Fill* collects columns in a classical table until the prover is unlikely to open one that the table lacks. Unless a collapsing gap is large, it does so while hardly raising the mean of a given operator $H$, which will be the energy.

**(E3)** Start from unnormalized states of total weight at most 1, one for each value of the earlier measurement outcomes. Let $\bar{\gamma}\ge 1$, let $H/\bar{\gamma}$ be an effect, and let the $`V_{\mathsf{o}}`$ be orthogonal projectors with sum $V$, all realized in time $T_1$. Each $\mathsf{o}$ opens at most $\ell'$ of $\ell$ columns, and opens each by a chain of $\bar{\ell}$ preimages under $h$, as on a Merkle path. The first digest of a chain is fixed by the column and the earlier outcomes, and each later digest by the column and the preimage before it. A *table* tb fills some columns with chains that some $\mathsf{o}$ opens, and $V^{\mathrm{tb}}$ is the sum of those $`V_{\mathsf{o}}`$ whose columns are all filled.

Let $`0<\zeta\le 1`$ and $`\bar{J}=\lceil\log_{5/4}(2\ell'/\zeta)\rceil`$. Then Fill takes time $O((\bar{\gamma}+2)\bar{J}^2\ell\zeta^{-1}T_1)$, and either stops or outputs a state and a table. It keeps every subspace that is invariant under $H$ and all the $`V_{\mathsf{o}}`$. With $\mathbf{E}$ also summing over outcomes by their weight,

```math
\mathbf{E}\big[1_{\mathrm{stop}}+1_{\mathrm{no}\ \mathrm{stop}}\langle H+V-V^{\mathrm{tb}}\rangle_{\mathrm{after}}\big]\le\mathbf{E}\big[\langle H\rangle_{\mathrm{before}}+\zeta\big]+\frac{\bar{J}}{2}\bar{\ell}\,\mathrm{Clp}(h).
```

## 3. History named by an oracle

To rewind at a point $z$, we undo the run, redraw the challenge at $z$ and run forward again. Which challenges are bad depends on some data $Z$, such as the statement and its history, and we need those data to be classical. Measuring them is not always harmless. If the attacker asks $z$ and copies the challenge into $Z$, then measuring $Z$ measures the challenge too, and even an honest proof may no longer survive a redrawing.

Now suppose that $z$ holds an oracle digest of $Z$. A classical attacker would have to fix $Z$ before asking $z$, unless it were lucky with a digest. This section proves a quantum counterpart, which uses neither the order of the queries nor the content of $Z$. We apply it first to block proofs, and then name the whole history in a way that lets Section 4 apply it to wallet proofs.

### Reading the database

The reduction recovers $Z$ by following hash pointers. It looks up a digest in the database, finds more digests in the call that produced it, and looks those up in turn. A long history takes a great many lookups, and a new query might change the result by hitting any one of them. So we have each call $\mathsf{c}$ declare, as part of its tag, a *place* $\mathrm{pl}(\mathsf{c})$, such as the tree, height and index of a Merkle node. A place includes the kind of call, so calls of different kinds never share one. A query can then hit only the lookups that are made at its own place.

For a place $\pi$ and a value $y$, the *lookup* $(\pi,y)$ returns the least $\mathsf{c}$ of place $\pi$ with $`\mathsf{D}_{\mathsf{c}}=y`$, or $\bot$ if there is none. A *$`\Gamma`$-reading* $`\mathrm{Rd}_z`$ is a deterministic algorithm that may read challenge cells other than $`\mathsf{C}_z`$, sees $\mathsf{D}$ only through lookups, and on every $\mathsf{D}$ makes at most $\Gamma$ lookups at any one place. Its outcomes give projectors $`M_Z=[\mathrm{Rd}_z=Z]`$. They sum to 1, act as the identity on $\mathsf{A}$ and $`\mathsf{C}_z`$, and are diagonal elsewhere.

Measuring a reading nearly commutes with a query. This is a commutator bound like that of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280).

**Lemma 1 (names move little).** (i) If $S$ projects the cell that is asked on a set of $`\#S`$ values, then $`\lVert SO'(1-S)\rVert^2\le 8\,\#S\,p_0`$. (ii) For a $\Gamma$-reading and any vector $v$,

```math
\sum_Z\lVert(M_ZO'-O'M_Z)v\rVert^2\le 16\,\Gamma p_0\lVert v\rVert^2.
```

*Proof.* Put $\psi=|\bot\rangle-|+\rangle$. Then $`\mathsf{K}=1-\psi\psi^{*}`$, $\lVert\psi\rVert^2=2$ and $`\lVert S\psi\rVert^2=\#S\,p_0`$.

(i) These give $`\lVert S\mathsf{K}(1-S)\rVert^2\le 2\,\#S\,p_0`$. Insert $S+(1-S)$ beside $O$, which commutes with $S$. Each of the two terms has a factor $S\mathsf{K}(1-S)$.

(ii) Everything is block diagonal in the address $\mathsf{c}$, the challenge cells and the other name cells. Within one block, the reading is a function $Z(y)$ of the content $y$ of $`\mathsf{D}_{\mathsf{c}}`$. Run the reading with $`\mathsf{D}_{\mathsf{c}}=\bot`$. If $y$ is not among the values that it looks up at $\mathrm{pl}(\mathsf{c})$, then by induction every lookup returns the same with $`\mathsf{D}_{\mathsf{c}}=y`$. So the set $`S=\{y:Z(y)\ne Z(\bot)\}`$ has at most $\Gamma$ elements.

Let $W=\sum_Z|Z\rangle M_Z$ be the isometry that writes down the reading, so that our sum is $\lVert(WO'-O'W)v\rVert^2$. As $W$ commutes with $O$, we have $\lVert WO'-O'W\rVert\le 2\lVert X\rVert$, where

```math
X=\mathsf{K}W-W\mathsf{K}=W'\psi\psi^{*}-\psi\psi^{*}W',\qquad W'=\sum_{y\in S}\big(|Z(y)\rangle-|Z(\bot)\rangle\big)|y\rangle\langle y|.
```

Both $\lVert W'\psi\rVert$ and $`\lVert\psi^{*}W'\rVert`$ are at most $\sqrt{2\Gamma p_0}$. The operator $X$ maps $\psi/\sqrt{2}$ to $\sqrt{2}$ times the part of $W'\psi$ orthogonal to $\psi$, and it maps vectors orthogonal to $\psi$ to multiples of $\psi$. These two pieces have orthogonal ranges and norms at most $2\sqrt{\Gamma p_0}$, which therefore bounds $\lVert X\rVert$. ∎

The database also remembers what the validator asked. Let Cons say that, for every call $\mathsf{c}$ with answer $y$ in the log, the lookup $(\mathrm{pl}(\mathsf{c}),y)$ returns $\mathsf{c}$.

**Lemma 2 (recording).** $\langle 1-\mathrm{Cons}\rangle\le(4Q+29Q^3)p_0$.

*Proof.* The log holds the oracle's true answers, so given *out*, a cell logged with answer $y$ is in the state $\mathsf{K}|y\rangle$. Since $\langle y|\mathsf{K}|y\rangle=1-p_0$ and at most $2Q$ calls are logged, some cell differs from the log with probability at most $4Qp_0$.

Otherwise Cons can fail only if two cells hold the same value. Before the $j$-th name query, fewer than $j$ cells are filled. In a block where the cells other than the one asked have no repeat, take their values as $S$ in Lemma 1(i). The amplitudes that the $2Q$ name queries move into a repeat sum to at most $`\frac{2}{3}\sqrt{8p_0}\,(2Q)^{1.5}`$, whose square is below $29Q^3p_0$. ∎

### An operator for luck

We want an operator that recognizes a lucky proof, one that is accepted but would probably fail if its challenge were redrawn.

**Sites.** Fix a set $\mathcal{P}$ of points of one oracle, asked by at most $q_c$ classical queries, and a $\Gamma$-reading $`\mathrm{Rd}_z`$ for each. Fix also diagonal projectors $`\mathsf{X}_z`$ on $\mathsf{A}$, meaning "*out* shows $z$", with $`\sum_z\mathsf{X}_z\preceq\bar{r}`$ for some $\bar{r}\ge 1$.

A *site* $\mathsf{s}=(z,Z)$ is a point together with a value of its reading. It comes with a number $b$ of grinding bits, any threshold $`\tau_{\mathsf{s}}>0`$, and any diagonal projector $`\Pi_{\mathsf{s}}\preceq\mathsf{X}_z\mathsf{Z}`$, which stands for acceptance. Here $\mathsf{Z}$ says that the $b$ grinding bits of $`\mathsf{C}_z`$ are zero. Let $P$ project $`\mathsf{C}_z`$ on $|+\rangle$, and let $\bar{P}$ project it on the uniform superposition of the values with these zeros. The latter is our way to redraw a challenge. The two are related by $\mathsf{Z}P=\bar{P}\mathsf{Z}P$, an operator of squared norm $2^{-b}$.

**Frames.** To redraw the challenge at $z$ we must choose a moment to go back to. We allow $2q+1$ choices, called *frames*. Frames $k-$ and $k+$ go back to just before and just after the $k$-th superposed query. Frame $`*`$ goes back to just before the first classical query at $z$. If there is no such query, a frame stays at the end of the run.

To write this down, fix $z$. Let $`\mathsf{N}_t`$ say that no classical query up to $t$ asks $z$, and put $`\mathsf{N}=\mathsf{N}_{4Q}`$. Then $`\mathsf{F}_t=\mathsf{N}_{t-1}-\mathsf{N}_t`$ says that query $t$ is the first to do so. Let $`\mathsf{Q}_{k,t}`$ say that query $t$ is the $k$-th to this oracle with an unset flag, and put $I_t=[\text{query }t\text{ is a challenge query at }z]^{(t-1)}$. The projectors $`\mathsf{N}_t,\mathsf{F}_t,\mathsf{Q}_{k,t}`$ act on $\mathsf{A}$, and commute with $`\mathsf{U}_{t-1}`$, $`\mathsf{U}_t`$ and $I_t$. For an operator $X$ that does not act on $\mathsf{A}$, and for $k\le q$, put

```math
X^{(*)}=\sum_t\mathsf{F}_tX^{(t-1)}+\mathsf{N}X,\qquad X^{(k-)}=\sum_t\mathsf{Q}_{k,t}X^{(t-1)}+\Big(1-\sum_t\mathsf{Q}_{k,t}\Big)X,
```

and define $X^{(k+)}$ likewise with $X^{(t)}$. For each frame $\mathsf{f}$, the map $X\mapsto X^{(\mathsf{f})}$ is an orthogonal sum of conjugations, so it respects products and adjoints. It fixes every function of the challenge cells.

**Filters.** We give the frames weights that sum to 1:

```math
\Lambda=2q+\sqrt{q_c+\bar{r}},\qquad\varpi_{k\pm}=1/\Lambda,\qquad\varpi_{*}=1-2q/\Lambda.
```

Our bounds will grow as $\Lambda^2$, so they are quadratic in the superposed queries and only linear in the classical ones. For a site $\mathsf{s}$, and a tuple $\xi$ of one vector for each frame, define

```math
S_{\mathsf{s}}\xi=\Pi_{\mathsf{s}}\sum_{\mathsf{f}}\sqrt{\varpi_{\mathsf{f}}}\,\bar{P}^{(\mathsf{f})}\xi_{\mathsf{f}},\qquad\Phi_{\mathsf{s}}=\tau_{\mathsf{s}}(S_{\mathsf{s}}S_{\mathsf{s}}^{*}+\tau_{\mathsf{s}})^{-1}\Pi_{\mathsf{s}}.
```

An eigenvalue of $`S_{\mathsf{s}}S_{\mathsf{s}}^{*}`$ can be thought of as the probability of being accepted again when the challenge is redrawn in a random frame. So the *filter* $`\Phi_{\mathsf{s}}`$ is near 1 on lucky states, and near 0 where that probability is well above $`\tau_{\mathsf{s}}`$.

We evaluate filters after the reading has been measured, and write $\langle X\rangle_Z=\langle\varphi|M_ZXM_Z|\varphi\rangle$. The next lemma says that luck is rare even then. With $`\tau_{\mathsf{s}}=2^b\tau_0`$, the filters of all sites together weigh at most $\tau_0\Lambda^2+\varepsilon_Z$, where $\varepsilon_Z$ is the whole price of the measurement.

**Lemma 3 (forks).** Every site has vectors $`\xi_{\mathsf{s}}`$ and $`\varrho_{\mathsf{s}}`$ with $`\Pi_{\mathsf{s}}M_Z\varphi=S_{\mathsf{s}}\xi_{\mathsf{s}}+\varrho_{\mathsf{s}}`$, such that

```math
\sum_{\mathsf{s}}2^b\lVert\xi_{\mathsf{s}}\rVert^2\le\Lambda^2,\qquad\sum_{\mathsf{s}}\lVert\varrho_{\mathsf{s}}\rVert^2\le\varepsilon_Z=64\,\Gamma Q^3p_0.
```

Hence $`\langle\Phi_{\mathsf{s}}\rangle_Z\le\tau_{\mathsf{s}}\lVert\xi_{\mathsf{s}}\rVert^2+\lVert\varrho_{\mathsf{s}}\rVert^2`$.

*Proof.* We split the final state by the time at which $`\mathsf{C}_z`$ is touched, and in each piece we move the measurement back to that time. Write $M=M_Z$. The projector $`X_t=1-P^{(t)}\mathsf{N}_t`$ says that $z$ has been touched at time $t$, and $X_0\varphi=0$. Put $`\Delta_t=X_t-X_{t-1}`$, which is 0 at a name query. At a challenge query, $P^{(t-1)}-P^{(t)}$ vanishes off $I_t$, and $`I_t\mathsf{N}_t`$ vanishes when the flag is set, so

```math
\Delta_t=P^{(t-1)}\mathsf{F}_t+(P^{(t-1)}-P^{(t)})\sum_k\mathsf{Q}_{k,t}\mathsf{N}_tI_t.
```

At such a query also $M^{(t-1)}=M^{(t)}$. Both the query and $M$ are diagonal in the challenge cells, and for fixed values of these, one acts on $\mathsf{A}$ and the other on $\mathsf{D}$.

Now telescope twice: $\varphi=P\mathsf{N}\varphi+\sum_t\Delta_t\varphi$ and $`M=M^{(t)}+\sum_{j>t}(M^{(j)}-M^{(j-1)})`$. Since $M$ commutes with $P$, and $`\mathsf{X}_z`$ with $M$, $P$ and $\mathsf{N}$,

```math
\Pi_{\mathsf{s}}M\varphi=\Pi_{\mathsf{s}}\Big[PM\mathsf{N}\mathsf{X}_z+\sum_tM^{(t)}\Delta_t\Big]\varphi+\varrho_{\mathsf{s}},\qquad\varrho_{\mathsf{s}}=\Pi_{\mathsf{s}}\sum_j(M^{(j)}-M^{(j-1)})X_{j-1}\varphi.
```

*The main term.* Put $`Y_{*}=1-\mathsf{N}+\mathsf{N}\mathsf{X}_z`$ and $`Y_{k\pm}=\mp\sum_t\mathsf{Q}_{k,t}\mathsf{N}_tI_t`$. Terms with $k>q$ vanish on $\varphi$, so we may replace the bracket by $`\sum_{\mathsf{f}}(PM)^{(\mathsf{f})}Y_{\mathsf{f}}`$. As $`\Pi_{\mathsf{s}}=\Pi_{\mathsf{s}}\mathsf{Z}`$, the main term is $`S_{\mathsf{s}}\xi_{\mathsf{s}}`$, with components

```math
\xi_{\mathsf{f}}=\varpi_{\mathsf{f}}^{-1/2}(\mathsf{Z}P)^{(\mathsf{f})}M^{(\mathsf{f})}Y_{\mathsf{f}}\varphi.
```

The factor $\mathsf{Z}P$ cancels the $2^b$. The sum over $Z$ costs nothing, because the $M_Z^{(\mathsf{f})}$ are orthogonal with sum 1. Over $z$, the $`\lVert Y_{k\pm}\varphi\rVert^2`$ sum to at most 1 for each frame, and the $`\lVert Y_{*}\varphi\rVert^2`$ to at most $q_c+\bar{r}$. Dividing by the weights gives $\Lambda(2q+\sqrt{q_c+\bar{r}})=\Lambda^2$ in all.

*The remainder.* Only the $2Q$ name queries contribute to $`\varrho_{\mathsf{s}}`$. Cauchy–Schwarz and Lemma 1 give $`\sum_Z\lVert\varrho_{\mathsf{s}}\rVert^2\le 32Q\Gamma p_0\sum_j\langle X_{j-1}\rangle`$, with $j$ running over these queries. The projector $I_t$ commutes with $X_t$ and $`X_{t-1}`$, which agree off it. So $\langle X_j\rangle\le\sum_t\langle I_t\rangle$, and this sums to at most $Q$ over $z$. That gives $\varepsilon_Z$, and the last claim follows from (E1). ∎

Conversely, a state with a bad challenge is lucky. The filter does not depend on which challenges are bad, so we can fix it now and learn the bad set later, by rewinding.

**Lemma 4 (bad challenges).** Let Bad be a predicate on the challenge cells. Suppose that, for each value of the other cells, it has density at most $\varepsilon$ among the values of $`\mathsf{C}_z`$ whose grinding bits are zero. Then $`\mathrm{Bad}\,\Pi_{\mathsf{s}}\preceq(1+\varepsilon/\tau_{\mathsf{s}})\Phi_{\mathsf{s}}`$.

*Proof.* Frames fix Bad, so $`\lVert\mathrm{Bad}\,S_{\mathsf{s}}\rVert^2\le\varepsilon`$. For $`\chi=\Pi_{\mathsf{s}}\chi`$ and any $\xi$, we get $`\lVert\mathrm{Bad}\,\chi\rVert\le\lVert\chi-S_{\mathsf{s}}\xi\rVert+\sqrt{\varepsilon}\,\lVert\xi\rVert`$. Apply Cauchy–Schwarz and (E1). ∎

### Reading a block proof

The block proof is that of Section S2 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md). It chains a Fiat–Shamir *state* through numbered steps, and commits to columns in several *levels*. Its calls refer to one another through *fields* that hold digests. We add one rule, so that even a malformed proof cannot make us look up many values at one place.

**(Pl)** The *shape* of a block proof (its types, counts and levels) comes from a finite list and stands at step 0. The shape and the place of a call, never its data, give each of its fields a place of its own.

- The place of a state is its step. That of a node, also in a tree over records or tables, is its tree, height and index. That of a call in a column's hash chain is the level, the column's index and the position in the chain.
- Records may share one place, and a list has at most $N_1\le 2^{13}$ of them. A record holds one $G'$-digest, which is of data only, and these digests may share another place.
- A field that only repeats an earlier digest is not looked up again. The reading compares it with that digest, and so does the validator.
- One call lists, as data, each ty with its tables, and the string $G(pid)$. The validator asks this call and each ty, and tests the string against its cell.

A round $z$ of a block proof consists of a step, a state, a message and a nonce. Its reading $\mathrm{Pf}(z)$ follows the states down to step 0, through a capped number of steps. It gives $\bot$ if a state is missing or departs from a listed shape. It then looks up, once each, the fields that the shape lists up to this step, and reads the challenge cells of the earlier rounds. Any other ill-formed call reads as missing. Pf follows no digest out of the proof: the tables stand for ty, the records hold what $G$-digests name, and the history digest $zid$, defined below, is treated as data.

So Pf is an $N_1$-reading, whatever the database holds. Its value lists the shape, the types' tables, the records, the messages, the earlier challenges and the committed columns. What we need of the block proof is round-by-round knowledge soundness, with a round error $\epsilon$ that holds for every value of $G(pid)$.

**(RB)** Each site of Pf has a bad set of challenges, of density at most $2^b\epsilon$. The set is empty if the reading is $\bot$, or if its tables are not those that the family of types has for its string. Otherwise, if a transcript is accepted, its opened columns are among the committed ones, and none of its challenges is bad, then the reader computes, from Pf of the last round, bodies that pass Check and Tie.

This property involves no oracle. It is proved by Lemma S2.1 and Theorem S2.2 (without the paragraph *Log*) of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), with the lemma extended as in Section S7 of [our supplement on the clock](quantum-ledger-reductions-segments.md). For the block proof of set W, it is proved in Section S16 of [the supplement on that set](quantum-ledger-reductions-set.md). These results give the error of each shape as a formula in its parameters, and $\epsilon$ is the largest value over the list. A ledger that states a value for $\epsilon$ admits only shapes that meet it.

Validators here also ask and log the digest $st$ of each block proof's last round. Given $st$ and the step of that round, the procedure Bd looks up the round and runs the reader, to obtain the bodies.

### Naming the history

We describe the history digest for the ledger with pins, and Section 6 gives a simpler one for the key. It is a hash chain under $G'$ that starts at $G'(pid)$. Every block $l$, empty or not, extends it. For the $j$-th block proof, we hash in the step and the $st$ of its last round, at place $(l,j)$. Then, at place $l$, we hash in the number of these proofs, the transactions, their order and the lists. The result is $`zid_{l+1}`$.

These last data go in as injectively encoded bytes, and never as digests under $h$, which the database could not trace. When we speak of reading *blocks* we mean these bytes. Everything that we read of a block or a statement, signed data included, stands there or in a point, as bytes or as names.

The statement $x$ of a transaction with anchor $l$ gains $zid_l$. No constraint reads it, so its only effect on the proof is through the challenges. Validators keep it with $rt_l$ and their undo data. They test it in block headers, which are not themselves hashed into $zid$.

For a point $z$ of a wallet proof, $`\mathrm{Rd}_z`$ looks up ty and the digests of parts of $x$, at places of their own, and reads $G(pid)$. It then follows the hash chain down from $zid_l$, and applies Bd to each block proof. It gives $\bot$ rather than exceed $2^{25}$ blocks, $N$ block proofs or $N-1$ records. Its value $Z$ lists the tables, $x$, the string $G(pid)$, the blocks below $l$, and the ports of their transactions, marked as missing where Bd fails. This is an $N$-reading. It depends on $z$ only through $(\mathrm{ty},x)$, and it reads no challenge cell of a wallet proof.

We can now say what a good final state is. The projector $\Pi$ asks for four things.

1. The validator's tests hold on *out* and give its lists, with digests taken from the log, and challenges, grinding bits and links taken from the cells.
2. Cons holds.
3. There are at most $2^{25}$ blocks and $N$ transactions. The transactions have distinct first points, and types in the family.
4. Bd gives each transaction a body that passes Check and Tie.

Let $\Pi_0$ ask only for the first three. Lists are nonempty, so there are at most $N$ block proofs. The statements on an accepted chain differ, so under Cons their first points do too.

**Lemma 5 (the true history).** On a basis state in $\Pi$, the $Z$ of a transaction holds the chain's own blocks below its anchor, with the ports of the bodies that Bd gives.

*Proof.* By Cons, the lookups of ty, of the parts of $x$ and of every digest in the hash chain of $zid$ return the logged calls, and so the same $st$ and steps as *out* holds. Bd is one function of $st$, the step, $\mathsf{D}$ and the challenge cells. ∎

An accepted run almost always ends in $\Pi$, so the reduction has every proof body without rewinding. When superposed queries dominate, the main term of the error is about $4q^2\epsilon$.

**Theorem S (reading all bodies).** Assume (Pl) and (RB). Let $\Lambda'$ be the value of $\Lambda$ when $\mathcal{P}$ is the set of rounds of $G'$, and $\bar{r}$ bounds the number of rounds that *out* may list. Then

```math
\Pr[\text{accepted, with at most }2^{25}\text{ blocks and }N\text{ transactions}]-\langle\Pi\rangle\le\kappa,
```

```math
\kappa=\big(\Lambda'\sqrt{\epsilon}+8\sqrt{N_1Q^3p_0}\big)^2+(4Q+29Q^3)p_0.
```

*Proof.* On $\varphi$ the log and the verdict are true. So by Lemma 2, the probability of acceptance within the two caps exceeds $\langle\Pi_0\rangle$ by at most the last term of $\kappa$.

Take the reading Pf, with $`\Pi_{\mathsf{s}}=\Pi_0\mathsf{X}_zM_Z`$ and $`\tau_{\mathsf{s}}=2^b\tau_0`$. In $\Pi_0$, Pf of a round that *out* shows is the logged transcript, with the columns under its roots. Its tables are those of the family, since the types are in the family and Cons returns the logged calls for each ty and for their list. These columns are the same for later rounds, and they include the opened ones. So by (RB), a body can be missing only if some challenge is bad: $`\Pi_0-\Pi\preceq\sum_{\mathsf{s}}\mathrm{Bad}\,\Pi_{\mathsf{s}}`$. Lemmas 3 and 4 bound the mean of this sum by $(1+\epsilon/\tau_0)(\tau_0\Lambda^{\prime 2}+\varepsilon_Z)$, with $\Gamma=N_1$. Minimizing over $\tau_0$ gives $(\Lambda'\sqrt{\epsilon}+\sqrt{\varepsilon_Z})^2$. ∎

## 4. All transactions at once

We now bound the probability that the chain holds a false transaction. The argument knows nothing of notes or values, and Sections 5 and 6 will say what "false" means.

If the reduction guessed which of $N$ transactions is false, every error of its rewinding would be multiplied by $N$. So it picks one in superposition, and lets the energy sort them. Unless a term for $h$ is large, false transactions have little energy in the real run (Lemma 7), and yet any accepted state that we can prepare has energy near 1 or above (Lemma 9, with Fill). If false transactions were likely, we could keep the part of low energy and amplify it, so one of those terms would have to be large (Theorem Q).

### The wallet proof

A wallet proof has $r$ rounds. It commits to $\ell$ columns and opens $\ell'$ of them, each by a chain of $\bar{\ell}$ preimages from one of the top nodes of its Merkle tree. Its digests are $d_i=h_d(\mu_i)$, where $h_d$ is a truncation of $h$ and

```math
\mu_1=(\text{a key, the ports, the top nodes, a nonce}),\qquad\mu_i=(h(\mu_{i-1}),\ \text{message }i,\ \text{a nonce}).
```

Where types differ, $r,\ell,\ell',\bar{\ell}$ are maxima, and our games take the shortest truncation.

The challenge $\rho_i$ comes from the cell $`\mathsf{C}_{z_i}`$. It is uniform unless Derive fails, and a failure never counts as bad. We take $\rho_r$ to be the raw bytes that choose the columns. A point is *over* $z_1$ if the two share $(\mathrm{ty},x,d_1)$. From $z_i$ and the links in the cells of lower rounds, one can recompute $`z_1,\ldots,z_{i-1}`$.

The IOP has round-by-round knowledge soundness, with error $\varepsilon_i$ in round $i$. This is (CK) in Section 2 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md). We apply it to whatever columns the reduction has collected.

**(CK′)** Fix the tables, $x$, $\mu_1$ and any string col of $\ell$ columns. For $`i<r`$, let $`\mathrm{Bad}_i`$ be the set of bad challenges of (CK), which is fixed by these, $`\mu_{\le i}`$ and $`\rho_{<i}`$. Let $`\mathrm{Bad}_r`$ be the set of $\rho_r$ that are accepted on col if its density is at most $\varepsilon_r$, and otherwise empty. A transcript is *good* if it is accepted on col and no challenge is bad. Then (CK), for the set of all columns, decodes a witness $\mathsf{w}$ for $x$ and the ports, as rows of bits.

### Labels

The reduction follows one transaction, given by its first point $z_1$ and a history $Z$. The *local test* says that this transaction is accepted.

- *out* lists at most $N$ transactions, with all points made from their records and links. Their first points differ, and one is $z_1$.
- $Z\ne\bot$, and that transaction's record has the statement and type in $Z$. The type is in the family. The links and challenges are those in the cells, whose grinding bits are zero.
- Bd gives it a proof body bd that passes Check and Tie, with this record and the tables in $Z$.

By Lemma 5, $`\Pi\mathsf{X}_{z_1}M_Z`$ implies the local test. Let $\mathrm{Sel}(z_1,Z)$ be any predicate on basis states that implies this test, and call $z_1$ *selected* if $`\mathrm{Sel}(z_1,\mathrm{Rd}_{z_1})`$ holds. We suppose that *out* lists at most $N_0$ distinct *candidates*, among them every $z_1$ that has Sel for some $Z$.

We apply Section 3 to all points of wallet proofs. Let $`\mathsf{X}_z`$ ask for the conditions on *out* above, with $z$ among the points listed, so that $\bar{r}=Nr$. For $z$ over $z_1$, the reading depends only on $z_1$, and the site $\mathsf{s}=(z,Z)$ has $`\Pi_{\mathsf{s}}=\mathrm{Sel}(z_1,Z)\mathsf{X}_z`$. The error $\varepsilon_Z$ takes the $\Gamma$ of that reading.

A *label* $\lambda=(z_1,\mu_1,Z)$ is what the reduction will hold as classical data. It fixes the statement, the ports, the top nodes and the history. Put $`\Pi_{\lambda}=\mathrm{Sel}(z_1,Z)\,[\text{bd has }\mu_1]`$, and say that $\lambda$ *occurs* if $`\Pi_{\lambda}M_Z\varphi\ne 0`$. Let $\Theta$ be a set of labels, the false ones, which need not be decidable. We want to bound the probability $`p_{\Theta}`$ that a measurement of $\varphi$ has a selected transaction with a label in $\Theta$. For each key of $h$, it is at most $`\min(1,N_{\Theta})`$, where $`N_{\Theta}=\sum_{\lambda\in\Theta}\langle\Pi_{\lambda}\rangle_Z`$ is the expected number of these.

### The word

Whether a transaction is true will depend on a short part of its witness, its *word* $\Omega$. A word is *valid* for $\lambda$ if it passes an efficient predicate $\mathrm{Val}(\lambda;\Omega)$, and a false label is one with no valid word. The ledger must guarantee the following, where $`h_{\omega}`$ is the truncation of $h$ to $\omega$ bytes.

**(W)** If $\lambda$ occurs, a program Brk turns $\lambda$, any basis state in $`\Pi_{\lambda}`$ and any witness whose word fails Val into a collision of $`h_{\omega}`$.

We want to detect a valid word without extracting a whole witness. Imagine a prover that answers a challenge vector $\mathsf{a}$ of bits with the inner product $\mathsf{y}=\langle\mathsf{a},\Omega\rangle$. Put $\mathsf{a}$ in uniform superposition, run the prover, multiply by the sign $(-1)^{\mathsf{y}}$, and undo the run. As in the Bernstein–Vazirani algorithm, a Fourier transform now turns the register $\mathsf{a}$ into $\Omega$, on which we can run Val. So we ask the proof to contain such an inner product.

**(SY)** $\mathbb{F}$ is a finite field of characteristic 2, with $\varkappa=|\mathbb{F}|-1\ge 3$. The cell $`\mathsf{C}_{z_1}`$ holds a vector $\mathsf{a}$ over $\mathbb{F}$ in raw form, on bits other than the grinding bits. Efficient maps give a *symbol* $\mathsf{y}(\mu_2)\in\mathbb{F}$ and the word $\Omega(\mathsf{w})$. The tables and col fix a word $`\Omega^{*}`$, and a function $`\mathsf{y}_0`$ of $`\mathsf{C}_{z_1}`$ that does not read $\mathsf{a}$. On good transcripts, $`\mathsf{y}=\langle\mathsf{a},\Omega^{*}\rangle+\mathsf{y}_0`$ and $`\Omega(\mathsf{w})=\Omega^{*}`$.

The IOP in Section 6 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md) already sends one. In that section's letters, the witness rows are packed into polynomials $f_i$ of degree below $k$, over a subfield $\mathbb{B}$ of $\mathbb{F}$. We take coefficients in the basis of that packing, whose elements are $X^p$ times the basis element for entry $I$. The coefficient at $(p,I)$ is then $`\sum_ue_u\varphi_{up}[I]`$, which lists entry $I$ of the components $(u,p)$. The columns hold the values of these and of masks $U_p$. On the first challenge $(\alpha_i)$, the prover sends the whole polynomial $g=\sum\kappa_pU_p+\sum\alpha_if_i$, where $(\kappa_p)$ is a basis of $\mathbb{F}$ over $\mathbb{B}$.

**Lemma 6 (the symbol is already sent).** Take that IOP, with (CK) as Theorem L there proves it, or with larger errors. Fix up to $[\mathbb{F}:\mathbb{B}]$ positions $(p,I)$, and any set of indices $i$ for which all the components of $f_i$ in these phases $p$ are witness rows. Let $\Omega_i$ be the bits of these rows that the coefficients of $f_i$ at these positions list. Then (SY) holds.

*Proof.* Let $L_j(f)$ be the coefficient at the $j$-th position, extended $\mathbb{F}$-linearly, and put $L'=\sum\kappa_jL_j$. Take $\mathsf{a}=(\alpha_i)$ over the chosen $i$, and $\mathsf{y}=L'(g)$. By Lemma 2 of that page, at most one tuple $`(f_i^{*},U_p^{*})`$ over $\mathbb{B}$ fits $A$ columns of col, where $A\ge(\ell+k)/2$ is the IOP's agreement threshold. On a good transcript, the proof of Theorem L gives $A$ columns that fit both $g$ and this tuple, and decodes the tuple. As $A\ge k$, we get $`g=\sum\kappa_pU_p^{*}+\sum\alpha_if_i^{*}`$. Take $`\Omega_i^{*}=L'(f_i^{*})`$, and let $`\mathsf{y}_0`$ be $L'$ of the other terms. The element $`\Omega_i^{*}`$ and the bits that it lists determine one another, because $(\kappa_j)$ and $(e_u)$ are bases. The decoder takes the rows of $\mathsf{w}$ from the components of the $`f_i^{*}`$, so $`\Omega(\mathsf{w})=\Omega^{*}`$. If no tuple fits $A$ columns, then no transcript is good, and any $`\Omega^{*}`$ and $`\mathsf{y}_0`$ will do. ∎

Section S7 of [the supplement on the clock](quantum-ledger-reductions-segments.md) copies the word to such coefficients by linear equations, away from the entries that hold masks. This changes the tables and adds no message. It leaves Theorem L as proved, including its zero-knowledge property (Z1).

### Luck is rare

Let $\hat{\varepsilon}=\max 2^{-b_i}\varepsilon_i$ be the round error, and fix $\bar{\varepsilon}>\hat{\varepsilon}$. We give a site of round $i$ a threshold and a weight:

```math
\tau_{\mathsf{s}}=\frac{2^{b_i}\bar{\varepsilon}-\varepsilon_i}{1+[i=1]},\qquad\gamma_{\mathsf{s}}=\frac{2^{b_i}\bar{\varepsilon}}{\tau_{\mathsf{s}}}=1+[i=1]+\frac{\varepsilon_i}{\tau_{\mathsf{s}}}.
```

The first expression for the weight suits Lemma 3. The second is what Lemma 4 needs, with one unit to spare in round 1 for the read. Let $\gamma_i$ be its maximum over types, and $\bar{\gamma}=1+\sum\gamma_i$.

To measure the filter $`\Phi_{\mathsf{s}}`$, we run Test on the image of $`\Pi_{\mathsf{s}}`$, with

```math
\iota\chi=\chi\otimes|\varpi\rangle,\qquad|\varpi\rangle=\sum_{\mathsf{f}}\sqrt{\varpi_{\mathsf{f}}}\,|\mathsf{f}\rangle,\qquad Y=\sum_{\mathsf{f}}\bar{P}^{(\mathsf{f})}\otimes|\mathsf{f}\rangle\langle\mathsf{f}|.
```

We reach a frame by computing its time $t$ and rewinding. Let $`\tilde{\Phi}_{\mathsf{s}}`$ be the effect with which Test accepts. Here and below, effects are extended by 0.

The bad challenges depend on the prover's messages, so we measure those first. Put $`\Pi_{\mathsf{s},\mu}=\Pi_{\mathsf{s}}[\text{bd has }\mu_{\le i}=\mu]`$. As $(\mathsf{s},\mu)$ runs over the pairs of round $i$ that agree with $\lambda$, these projectors are orthogonal, with sum $`\Pi_{\lambda}`$. So $`\Phi_{\lambda,i}=\sum\Pi_{\mathsf{s},\mu}\tilde{\Phi}_{\mathsf{s}}\Pi_{\mathsf{s},\mu}`$ is an effect: copy the bit $`\Pi_{\lambda}`$, the point $z_i$ and $\mu$, and run Test. No oracle names these messages, so measuring them costs collapsing gaps.

**Lemma 7 (entry).** The total luck $`\Psi=\sum_{\lambda,i}\gamma_{\mathsf{s}}\langle\Phi_{\lambda,i}\rangle_Z`$ satisfies

```math
\mathbf{E}\Psi\le 1.03\,(\Lambda^2\bar{\varepsilon}+\varepsilon_Z\max\gamma_i)+N_0\sum_i\gamma_i\big(\mathrm{Clp}(h_d)+(i-1)\mathrm{Clp}(h)\big).
```

*Proof.* Let $`\psi_{i,j}`$ be the sum of $`\gamma_{\mathsf{s}}\langle\tilde{\Phi}_{\mathsf{s}}\rangle_Z`$ over the sites of round $i$, when $`\mu_i,\ldots,\mu_{i-j+1}`$ are measured first. Then $`\Psi=\sum\psi_{i,i}`$, while Lemma 3 and (E2) bound $`\sum\psi_{i,0}`$ by the first term. We pass from $j-1$ to $j\le i$ by a collapsing game, the *entry game* $(i,j)$.

Its first stage does the run, adds a uniform index among $N_0$, and keeps the branch where this candidate is selected. It writes down $z_i$ and erases the index, which $z_i$ and *out* determine. Measuring $z_i$ and the reading leaves $`\Pi_{\mathsf{s}}M_Z\varphi/\sqrt{N_0}`$. It goes on with probability $`\gamma_{\mathsf{s}}/\gamma_i`$, measures the last $j-1$ of $\mu_1,\ldots,\mu_i$, and outputs a copy of $`\mu_{i-j+1}`$. By Check, this is a preimage of $d_i$, or of the digest in $`\mu_{i-j+2}`$. The second stage erases the copy and runs Test. It accepts with probability $`\psi_{i,j}/(N_0\gamma_i)`$ if the copy was measured, and $`\psi_{i,j-1}/(N_0\gamma_i)`$ if not. ∎

### The read

A real prover may answer only a few challenges, so one Fourier transform would seldom show its word. We therefore run Test on the question "does the transform give a valid word?" The resulting effect $`E_{\lambda}`$ is the *read*. A transaction whose symbol matches a valid word is then either read or lucky, up to a small error.

**Lemma 8 (read).** One Test realizes an effect $`E_{\lambda}\preceq\Pi_{\lambda}`$, which is zero if no word is valid. For every valid $\Omega$ and every $`\mathsf{y}_0`$ as in (SY), the projector $`\mathrm{Tru}=[\mathsf{y}=\langle\mathsf{a},\Omega\rangle+\mathsf{y}_0]`$ satisfies

```math
\mathrm{Tru}\,\Pi_{\lambda}\preceq E_{\lambda}+\Phi_{\lambda,1}+\zeta'\Pi_{\lambda},\qquad\zeta'=0.03+\frac{2}{\varkappa-1}.
```

*Proof.* Put $\mathsf{s}=(z_1,Z)$, $`\tau=\tau_{\mathsf{s}}`$ and $`\mathrm{ph}(y)=(-1)^{\mathrm{tr}\,y}`$, and let $`P_{\mathsf{a}}\succeq\bar{P}`$ project $\mathsf{a}$ on the uniform state. With $\upsilon$ running over the nonzero elements of $\mathbb{F}$, and $\chi$ in the image of $`\Pi_{\lambda}`$, let

```math
\iota\chi=\varkappa^{-1/2}\sum_{\upsilon}\mathrm{ph}(\upsilon\mathsf{y})\chi\otimes|\upsilon\rangle|\varpi\rangle,\qquad Y_{\Omega}=\sum_{\upsilon,\mathsf{f}}\big(\mathrm{ph}(\upsilon\langle\mathsf{a},\Omega\rangle)P_{\mathsf{a}}\mathrm{ph}(\upsilon\langle\mathsf{a},\Omega\rangle)\big)^{(\mathsf{f})}\otimes|\upsilon,\mathsf{f}\rangle\langle\upsilon,\mathsf{f}|.
```

So $`Y_{\Omega}`$ says that in frame $\mathsf{f}$ the Fourier value of $\mathsf{a}$ is $\upsilon\Omega$. These projectors are orthogonal. We measure their sum $Y$ over valid words by rewinding, transforming $\mathsf{a}$, dividing by $\upsilon$ and running Val. Let $`E_{\lambda}`$ say that Test *rejects*. With $`\Phi'=\tau(\iota^{*}Y\iota+\tau)^{-1}`$, (E2) gives $`\Phi'\preceq 1-E_{\lambda}\preceq\Phi'+0.03`$. If no word is valid, then $Y=0$ and $\Phi'=1$.

Now fix a valid $\Omega$, and put $`S=\Pi_{\lambda}S_{\mathsf{s}}`$ and $`\mathrm{ph}_{\upsilon}=\mathrm{ph}(\upsilon(\mathsf{y}+\langle\mathsf{a},\Omega\rangle+\mathsf{y}_0))`$. The sign $`\mathrm{ph}(\upsilon\mathsf{y}_0)`$ commutes with $`P_{\mathsf{a}}`$, and frames fix functions of the challenge cells. So $`\iota^{*}Y\iota\succeq\tilde{S}\tilde{S}^{*}`$, where $`\tilde{S}\xi'=\varkappa^{-1/2}\sum\mathrm{ph}_{\upsilon}S\xi'_{\upsilon}`$.

For a unit $\chi$, let $\xi$ attain the minimum of (E1) for $`S_{\mathsf{s}}`$. Then $\psi=\chi-S\xi$ has $`\lVert\psi\rVert^2+\tau\lVert\xi\rVert^2\le\langle\chi|\Phi_{\mathsf{s}}|\chi\rangle`$. Try $`\xi'_{\upsilon}=\varkappa^{-1/2}\xi`$. With $X=1-\mathrm{Tru}$, the mean of the $`\mathrm{ph}_{\upsilon}`$ is $\mathrm{Tru}-X/\varkappa$, so

```math
\chi-\tilde{S}\xi'=\mathrm{Tru}\,\psi+X\big((1+1/\varkappa)\chi-\psi/\varkappa\big).
```

The second part has squared norm at most $\frac{\varkappa+1}{\varkappa-1}\lVert X\chi\rVert^2+\lVert X\psi\rVert^2$. So (E1) gives $`\Phi'\preceq X+\Pi_{\lambda}\Phi_{\mathsf{s}}\Pi_{\lambda}+2/(\varkappa-1)`$. ∎

### The energy

The *energy* of a label is $`H_{\lambda}=E_{\lambda}+\sum_i\gamma_{\mathsf{s}}\Phi_{\lambda,i}`$. With the label in a register, $`H=\sum|\lambda\rangle\langle\lambda|\otimes H_{\lambda}`$ treats all transactions at once. To realize the effect $H/\bar{\gamma}$, we choose one term, or none, with amplitude $(\text{its coefficient}/\bar{\gamma})^{1/2}$. A *pass* is a turn for this effect.

We run Fill with $`V_{\mathsf{o}}=\Pi_{\lambda}[\text{bd opens the chains }\mathsf{o}]`$, so that $`V=\Pi_{\lambda}`$. The ends of the chains in its table tb give col, with 0 elsewhere. A last procedure, *Find*, measures the basis state. If a chain of bd differs from that in tb, it outputs the first two preimages that differ. Otherwise it decodes on col and runs Brk. The projector Co says that Find outputs a collision of $`h_{\omega}`$.

Up to the error $\zeta'$, an accepted transaction must now be read, or be lucky, or open a column that the table lacks, or give a collision.

**Lemma 9 (cover).** Assume (CK), (W) at $\lambda$ and, unless Val is always false, (SY). If $\lambda$ occurs, then for every table

```math
\Pi_{\lambda}\preceq H_{\lambda}+V-V^{\mathrm{tb}}+\mathrm{Co}\,\Pi_{\lambda}+\zeta'\Pi_{\lambda}.
```

*Proof.* Let $D_i$ project, within $`\Pi_{\lambda}`$, on the event $`\rho_i\in\mathrm{Bad}_i`$. Within each $`\Pi_{\mathsf{s},\mu}`$ this event meets Lemma 4, as the earlier challenges lie in other cells, found from the point of $\mathsf{s}$. Compressing to each $`\Pi_{\mathsf{s},\mu}`$ and summing gives $`D_i\preceq(1+\varepsilon_i/\tau_{\mathsf{s}})\Phi_{\lambda,i}`$. Let Tru be that of $`\Omega^{*}`$ and $`\mathsf{y}_0`$ if $`\Omega^{*}`$ is valid, and otherwise 0.

Take a basis state in $V^{\mathrm{tb}}$, outside Co and all the $D_i$. Two different chains from one top node contain a collision, so bd agrees with col. The links are those in the cells, so the transcript is good. By (W), $`\Omega(\mathsf{w})=\Omega^{*}`$ is valid, and so Tru holds. Apply Lemma 8. ∎

### Keeping the low energies

We need two standard tools. *Cut* is phase estimation with a Chebyshev window, whose error falls exponentially in the number of turns. *Amp* is amplitude amplification with a random number of turns.

**Lemma 10 (Cut).** Let $`0\le\vartheta_1<\vartheta_2\le\pi/2`$, let $\mathsf{n}$ be even, and put $\delta=4(\mathsf{n}+1)e^{-\mathsf{n}(\vartheta_2-\vartheta_1)}$. A unitary of $\mathsf{n}+4$ turns with clean ancillas, followed by a projector, maps $\iota\chi$ to $\mathrm{cut}(\vartheta)\iota\chi$, for each eigenvector $\chi$ of $`\iota^{*}Y\iota`$ with eigenvalue $\sin^2\vartheta$. The function cut has values in $[0,1]$. It is at least $1-\delta$ on $[0,\vartheta_1]$, and at most $\delta$ on $[\vartheta_2,\pi/2]$.

*Proof.* Put $\Delta'=(\vartheta_2-\vartheta_1)/2$ and $`\hat{v}(\vartheta)=\mathrm{Cheb}_{\mathsf{n}}(\cos\vartheta/\cos\Delta')=\sum_{|j|\le\mathsf{n}/2}v_je^{2ij\vartheta}`$, where $v$ is real and even. Prepare $v/\lVert v\rVert$ in a register with $\mathsf{n}'>\mathsf{n}$ values, apply $\mathrm{Rot}^j$, and Fourier transform $j$ to $y$. Set a flag if $\pi y/\mathsf{n}'$ is within $\vartheta_1+\Delta'$ of $\pi\mathbb{Z}$. Undo the rest, and project on a set flag and a clean register.

On the eigenvalue $e^{\pm 2i\vartheta}$, the value $y$ has probability $\hat{v}(\pm\vartheta-\pi y/\mathsf{n}')^2/(\mathsf{n}'\lVert v\rVert^2)$. The flag has the same probability for both signs, and this is $\mathrm{cut}(\vartheta)$. In either range of $\vartheta$, the $y$ that give the wrong flag have $|\hat{v}|\le 1$, so they weigh at most $1/\lVert v\rVert^2$. Finally $(\mathsf{n}+1)\lVert v\rVert^2\ge\hat{v}(0)^2\ge e^{2\mathsf{n}\Delta'}/4$, because $\cos\Delta'\cosh\Delta'\le 1$. ∎

**Lemma 11 (Amp).** Let $\mathsf{U}$ be a unitary, $Y'$ a projector, and $\varsigma=\lVert Y'\mathsf{U}\varphi_0\rVert^2=\sin^2\vartheta$. Draw $`j<\mathsf{m}`$ uniformly, apply $\mathrm{Rot}^j$ for $(\mathsf{U}\varphi_0,Y')$ to $\mathsf{U}\varphi_0$, and measure $Y'$. Outcome 1 leaves $Y'\mathsf{U}\varphi_0/\sqrt{\varsigma}$.

(a) The probability of outcome 1 is at most $4\mathsf{m}^2\varsigma$, and at least 1/4 if $2\mathsf{m}^2\varsigma\ge 1$.

(b) Let $y>0$ be such that $\mathsf{b}=(4\mathsf{m}^2-1)/(3y)\le 1/4$, and put $\mathsf{b}'=\mathsf{b}(1-1.1\mathsf{b})$. Then the probability lies between $\mathsf{b}'\min(1,y\varsigma)$ and $\mathsf{b}y\varsigma$.

*Proof.* The probability is the mean of $\sin^2((2j+1)\vartheta)\le(2j+1)^2\varsigma$, and $(2j+1)^2$ has mean $(4\mathsf{m}^2-1)/3$. That gives both upper bounds.

(a) The mean equals $\frac{1}{2}-\sin(4\mathsf{m}\vartheta)/(4\mathsf{m}\sin 2\vartheta)$. If $\varsigma\le\frac{1}{2}$, then $\mathsf{m}\sin 2\vartheta\ge 1$. Otherwise $\vartheta'=\pi/2-\vartheta\le(\pi/4)\sin 2\vartheta'$, and $\sin v\ge-v/4$ gives at least $\frac{1}{2}-\pi/16$.

(b) If $\varsigma\le 1/y\le\frac{1}{4}$, then $\vartheta^2\le 1.1\varsigma$. So $v=(2j+1)\vartheta$ has $v^2\le 3.3\mathsf{b}$, and we use $\sin^2v\ge v^2(1-v^2/3)$. For larger $\varsigma$, either (a) applies, or $`\vartheta<\pi/(4\mathsf{m})`$ and every term is still rising. ∎

### The bound

The theorem cuts between two energies $`\mathsf{e}_1<\mathsf{e}_2`$, tries Amp up to $C$ times, and runs Fill with error $\zeta$.

**Theorem Q (one rewinding).** Assume (CK), (SY) and (W), and let no label in $\Theta$ have a valid word. Let $`0<\mathsf{e}_1<\mathsf{e}_2`$ and $`\zeta_0=1-\mathsf{e}_2-\zeta'-\zeta>0`$. Let $`\delta<1`$ be as in Lemma 10, for $`\sin^2\vartheta_j=\mathsf{e}_j/\bar{\gamma}`$. Let $y\ge N_0$ and $\mathsf{m},\mathsf{b},\mathsf{b}'$ be as in Lemma 11(b). For $C\ge 1$, put $`\mathsf{W}_0=1-(1-\mathsf{b}')^C`$. Then

```math
p_{\Theta}\le\frac{\mathbf{E}\Psi}{\mathsf{e}_1}+\frac{p_h}{(1-\delta)^2},\qquad p_h=\frac{\mathrm{Hash}+C\mathsf{b}y\bar{\gamma}\delta^2}{\zeta_0\mathsf{W}_0},\qquad\mathrm{Hash}=\frac{\bar{J}}{2}\bar{\ell}\,\mathrm{Clp}(h)+\mathrm{Col}(h_{\omega}).
```

- If $h$ has no key, no mean is taken over randomly drawn functions, and $`p_h<1`$, we may put $N_0p_h/y$ for $p_h$.
- If Val is always false, we may drop $E$, $\zeta'$, (SY) and the terms $[i=1]$.
- If (W) fails on some labels, and these have $`\mathbf{E}\sum\langle\Pi_{\lambda}\rangle_Z\le N_0\delta_W`$, we add $C\mathsf{b}y\delta_W$ to Hash.

By Lemma 7, the main term is $`1.03\Lambda^2\bar{\varepsilon}/\mathsf{e}_1`$, where $\Lambda\approx 2q$ when superposed queries dominate. The gaps of the entry games are multiplied by $N_0$. Hash is not, as we can keep $\mathsf{b}$ near a constant.

*Proof.* Fix the key. Let $\mathsf{U}$ do the run, write down $\lambda$ as in Lemma 7 without measuring it, and run Cut for $H/\bar{\gamma}$. Let $Y'$ ask for a selected candidate, Cut's flag and clean ancillas. Then

```math
\chi=Y'\mathsf{U}\varphi_0=\mathrm{cut}(H)\psi,\qquad\psi=N_0^{-1/2}\sum_{\lambda}|\lambda\rangle\,\Pi_{\lambda}M_Z\varphi.
```

*False transactions survive Cut.* The operator $H$ preserves labels, and $`E_{\lambda}=0`$ on $\Theta$. So the part of $\psi$ on $\Theta$ has weight $`N_{\Theta}/N_0`$ and energy at most $\Psi/N_0$. By Markov's inequality, it weighs at least $`(N_{\Theta}-\Psi/\mathsf{e}_1)/N_0`$ on eigenvalues up to $`\mathsf{e}_1`$. With $\varsigma=\lVert\chi\rVert^2$, this gives $`N_{\Theta}\le\Psi/\mathsf{e}_1+N_0\varsigma/(1-\delta)^2`$. Hence $`p_{\Theta}\le\Psi/\mathsf{e}_1+v/(1-\delta)^2`$ for $v=\min(1,y\varsigma)$.

*Amp enlarges what survives.* Try it up to $C$ times, from fresh starts. It succeeds with weight $\mathsf{W}\le C\mathsf{b}y\varsigma$, and $`\mathsf{W}\ge 1-(1-\mathsf{b}'v)^C\ge\mathsf{W}_0v`$ by concavity. Since $`\langle\chi|H|\chi\rangle\le\mathsf{e}_2\varsigma+\bar{\gamma}\delta^2`$, the result has energy at most $`\mathsf{e}_2\mathsf{W}+C\mathsf{b}y\bar{\gamma}\delta^2`$.

*Low energy gives an attack.* Measure $\lambda$, run Fill, which keeps the image of $`\Pi_{\lambda}`$, and run Find. Lemma 9 and (E3) give $\zeta_0\mathbf{E}\mathsf{W}\le\mathrm{Hash}+C\mathsf{b}y\bar{\gamma}\delta^2$, so $\mathbf{E}v\le p_h$.

If there is no mean and $`p_h<1`$, then $v=y\varsigma$, which gives the first further clause. For the last, let $N_0X$ be the sum of $`\langle\Pi_{\lambda}\rangle_Z`$ over the labels without (W), for the key that we fixed. After Amp these labels weigh at most $\mathsf{W}X/\varsigma\le C\mathsf{b}yX$, and $\mathbf{E}X\le\delta_W$. ∎

The reduction never decides which labels are false. Unless a term for $h$ is large, true transactions have energy near 1 or above because their word is read, and Cut removes them.

The last clause improves when the key alone decides whether (W) holds, as it does with pins once $G(pid)$ is treated as part of the key (Section 2). The probability of a key for which (W) fails, $2^{-63}$ with pins, may then replace $C\mathsf{b}y\delta_W$. This is because (E3) holds for the mean over all keys, Lemma 9 holds for the other keys, and $\mathsf{W}\le 1$.

The ledger needs a second rewinding, for transactions that an efficient test already shows to be at fault. The two can share $\Psi$, so we pay the main term once.

**Corollary Q′ (main term once).** Let $\mathrm{Sel}'=\mathrm{Sel}\cdot\mathsf{N}'$ for a predicate $\mathsf{N}'(z_1,Z)$. Give it its own $`N'_0,y,\mathsf{m},C,\mathsf{n}`$, and let it have (W) with Val always false. Let $p'$ be the probability that it selects a transaction with a label outside $\Theta$. If $\delta$ bounds the errors of both Cuts, then

```math
p_{\Theta}+p'\le\frac{\mathbf{E}\Psi}{\mathsf{e}_1}+\frac{p_h+p'_h}{(1-\delta)^2}.
```

The clauses of Theorem Q hold for each use. But the second keeps $`\tau_{\mathsf{s}}`$ and $`\gamma_{\mathsf{s}}`$, and has $`\mathsf{e}_j+0.03`$ for $`\mathsf{e}_j`$, in its Cut too. So $`p'_h`$ has $`\zeta_0=1-\mathsf{e}_2-0.03-\zeta>0`$.

*Proof.* Theorem Q uses only the part of $\Psi$ on $\Theta$. For $\mathrm{Sel}'$, run Test on the image of $`\mathsf{N}'\Pi_{\mathsf{s},\mu}`$, with $\mu$ as a control. Lemma 4 holds there. If $\xi$ is optimal for $`\chi=\Pi_{\mathsf{s},\mu}M_Z\varphi`$, then $`\lVert\mathsf{N}'\Pi_{\mathsf{s},\mu}(\chi-S_{\mathsf{s}}\xi)\rVert\le\lVert\chi-S_{\mathsf{s}}\xi\rVert`$. So by (E1) and (E2), the labels outside $\Theta$ start with at most 1.03 times their part of $\Psi$. The higher thresholds absorb this factor, and dropping $\zeta'$ leaves room for them. ∎

If the reduction can afford to decide which labels are false, as it can by a search in Section 6, it needs neither the read nor Cut.

**Theorem D (a decider on the label).** Assume (CK), and drop $E$, $\zeta'$, (SY), (W) and the terms $[i=1]$. Let a unitary, controlled by $\lambda$ and acting on fresh registers, surely raise a flag on $\Theta$. Wherever it can raise the flag, let $\lambda$ and any witness give a collision of $h$ with probability at least 1/4. Let $t_K$ bound the time for this, and also the time to do the run, write down the label and apply the unitary. Take $y=N_0\ge 4$ in Lemma 11(b), and put $`\mathrm{Hash}=\frac{\bar{J}}{2}\bar{\ell}\,\mathrm{Clp}(h)+4\,\mathrm{Col}(h)`$, for programs that reach Fill in time $2\mathsf{m}t_K$. Then

```math
(1-\zeta)(1-1.1\mathsf{b})\,p_{\Theta}\le\mathbf{E}\Psi+\mathrm{Hash}/\mathsf{b}.
```

If $h$ has no key and no mean is taken over drawn functions, we may instead take any $\delta_0>0$ and $\mathsf{m}=\lceil\sqrt{N_0/(2\delta_0)}\rceil$. Then $`p_{\Theta}\le\delta_0`$ or $`(1-\zeta-4\,\mathrm{Hash})p_{\Theta}\le\Psi`$.

*Proof.* Use this unitary in place of Cut. The flagged vector is $`N_0^{-1/2}\sum|\lambda\rangle\Pi_{\lambda}M_Z\varphi\otimes v_{\lambda}`$, where $`\lVert v_{\lambda}\rVert\le 1`$, with equality on $\Theta$. So $`p_{\Theta}\le\min(1,N_0\varsigma)`$, and the energy is at most $\Psi/N_0$. One Amp keeps a weight $\mathsf{W}$, of energy at most $\mathsf{W}\Psi/(N_0\varsigma)$. In Lemma 9, let Co say that a chain differs or a witness is decoded. Then $(1-\zeta)\mathbf{E}\mathsf{W}\le\mathbf{E}[\mathsf{W}\Psi/(N_0\varsigma)]+\mathrm{Hash}$. Apply Lemma 11(b) for the first claim, and Lemma 11(a) for the second if $N_0\varsigma\ge\delta_0$. ∎

### The programs and their times

The running times are estimates, made by counting steps on the machine of Section 2. Let $T$ bound the run with its flags, Sel and Val. Let $T'$ also cover one reading, an index of $Z$, the decoder and Brk. We center the powers of Rot at 0, which halves the time of Test and Fill. It changes neither the planes of rotation nor the distribution of the control register.

With $`K_0=\lceil 1.25/\mathrm{arsinh}\sqrt{\tau_{\mathrm{min}}}\rceil+2`$, a pass takes $T_1=(4K_0+8)T$. We choose $\mathsf{m}=\lfloor\sqrt{3y+4}/4\rfloor$, so that $\mathsf{b}>1/20$. The *entry*, which is everything before Fill, then takes $2C\mathsf{m}((\mathsf{n}+4)T_1+2T')$, where $\mathsf{n}$ is only logarithmic in $1/\delta$. Fill adds $\bar{J}$ epochs of about $14\pi(\bar{\gamma}+2)\bar{J}\ell/\zeta$ passes each, and $T_2$ is the total.

**Table 2.** The programs of Theorem Q, and the weight with which each one's gap or collision probability enters $`p_{\Theta}`$.

| Programs | Number and target | Time: first stage; second | Weight |
| --- | --- | --- | --- |
| Entry games $(i,j)$ | $r$ on $h_d$ (for $j=1$), $\binom{r}{2}$ on $h$ | $2T'$; $(2K_0+2)T$ | $`N_0\gamma_i/\mathsf{e}_1`$ |
| Games of Fill, by epoch and preimage | $\bar{J}\bar{\ell}$ on $h$ | $T_2$; $70(\bar{\gamma}+3)\bar{J}\ell\zeta^{-1}T_1$ | $`1/(2\zeta_0\mathsf{W}_0(1-\delta)^2)`$ |
| Find | 1 on $`h_{\omega}`$ | $T_2+T'$ | twice that |

Gaps add with their signs, exactly in Lemma 7, and with one constant below 1/2 in Fill (Section 1 of [the lemmas for logged proofs](logged-pcd-quantum-lemmas.md)). So a row needs only one program for each target. That program has the summed weight, and draws its index in proportion to $\gamma_i$ or uniformly. Corollary Q′ adds the last two rows once more, and Theorem D has its own weights.

To see how the time grows, fix a target $\delta_0\le\frac{1}{4}$ and suppose that $\Lambda^2\hat{\varepsilon}\le 1$. Take $\bar{\varepsilon}=\hat{\varepsilon}+\delta_0/\Lambda^2$, and in each use take $y=\max(N_0,4)$, or $y=N_0/\delta_0$ for the clause with no key. The bound is then $`1.03\Lambda^2\hat{\varepsilon}/\mathsf{e}_1+O(\delta_0+\varepsilon_Z/\delta_0)`$ plus the terms for $h$, with

```math
\bar{\gamma}=O(r/\delta_0),\qquad T_2=\tilde{O}\big((\ell\bar{\gamma}+\sqrt{y\bar{\gamma}})(T'+\Lambda T/\sqrt{\delta_0})\big).
```

If the steps of the run are addressable, the clock of Section S1 reduces the factor $\Lambda 2^{-b/2}$ in $T_1$ to about its square root, where $b$ is the least number of grinding bits. Section S4 of [the supplement on options](quantum-ledger-reductions-options.md) gives a faster rewinding, on its *flat energy*, and treats memory and advice.

## 5. The ledger with pins

Supply integrity needs transactions to agree with one another. The maker and the spender of a note must see the same value, and two spends of one note must compute the same nullifiers. In the flat ledger this agreement rests on $h$, and a disagreement shows only in two witnesses. Here we put everything that two transactions must agree on under pins, whose binding needs no assumption on $h$. Any other fault is exposed by one witness, set beside data that the reduction holds in the clear.

### What we start from

We recall what we need from Section 3 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md). A call $h^{\mathsf{t}}(y,y';\iota)$ hashes two strings and an integer under a tag $\mathsf{t}$, and $`[y]_j`$ is the first $j$ bytes of $y$.

- An account's digest $kd=h^{\mathsf{kd}}(h^{\mathsf{vk}}(vk),uw)$ covers its verification key $vk$ and an *upgrade word* $uw$, reserved for a later change of signature scheme. Each address has a blinded digest $ak=h^{\mathsf{ak}}(bl,kd)$, a nullifier key $nk$ and KEM keys $(dk,ek)$.
- A note has a value $v$, randomness $rcm$, an owner string $ow$ and an $\omega$-byte commitment $cm$, which we pad to a nonzero 64-byte $c$. It is output $j$ of a plan with identifier $a$, and its *opening* is $o=(kd,bl,nk,rcm,v,a,j)$. A key $kx$ comes from $nk$, $rcm$ and $c$. For epoch $f$, a call under the tag nf on $(kx,c,f)$ gives the 64-byte $y_f$, and a call under nm shortens that to the nullifier $nf_f$.
- A *plan* is a payment laid out for approval. It has $n$ inputs $c_i$ and $n$ outputs $`cm'_j`$, of which output 0 is the change. A dummy input has $c_i=0$, and computes its $y_f$ from a seed $s$ under the tag dm. A port $B$ hides the plan under a seed $\theta$: the $c_i$, the change's owner $ow_0$ and its value $w$ before the fee, the highest fee $cap$, the last anchor $`l_{\mathrm{max}}`$, and $id$, which identifies the first transparent input or is 0 if there is none. Shortening $B$ gives $a$.
- The device's procedure Approve signs the transaction id $m$. This is a hash, under tx, of data that include $a$, the payees' $`cm'_j`$, the encrypted *entries* from which their Scan finds these notes, and an amount $vbal$. That amount leaves the pool, along with a fee that must be positive. A negative $vbal$ is a deposit, and needs a transparent input. The change has no entry, and Scan finds it by a *trial* that recomputes it from the owner's keys.
- An anchor fixes an epoch $e$ and a bit $p$. Each input position, or *slot*, shows nullifiers $nf_i^d$ for the epochs $e+d$ with $d\le p$, and has their $y_i^d$ as ports. A type can prove absence from up to $K$ earlier epochs.

The relation has five clauses. (1) A real input is a leaf under $rt_l$, added in some epoch $\beta$, and gives the $y_i^d$. (2) Its nullifiers for $`\beta\le f<e`$ are absent from the *epoch trees*, which hold the sorted $F_f$ under roots $R_f$. (3) The outputs, the limits and the balance are right. (4) The plan gives $B$, and a signature $\sigma$ on $m$ verifies. (5) The ports encrypt $\sigma$ under a key $k$, which any real input's opening recovers.

### Pins

A pin is a commitment in [Naor](https://doi.org/10.1007/bf00196774)'s style. We stretch a seed with $h$ into a mask and a secret, multiply the secret by a public random matrix, and add the mask. The result is so much longer than the seed that, for almost every matrix, it determines the secret.

Let $`\mathsf{M}_{ij}=\xi_{i-j}`$ be the $9\times 8$ Toeplitz matrix over $\mathrm{GF}(2^{64})$ whose 16 entries are the string $G(pid)$. The identifier $pid$ covers this use and format. It must be fixed before any query, since we know no way to test a matrix that someone has chosen or searched for. Devices compute $\mathsf{M}$, the reduction reads it from $Z$, and the tables hold it as a constant, so no circuit evaluates $G$.

Take a tag $`\mathsf{t}\in\{\mathsf{nk},\mathsf{ow},\mathsf{cv},\mathsf{B}\}`$ and a 32-byte seed $y$. These tags give long outputs, whose first 64 bytes are $h$, and so do the tags D and st, which make pads. Split the first 136 bytes of $h^{\mathsf{t}}(y\Vert pid,0;0)$ as $\mathrm{hd}\Vert\mathrm{ky}\Vert\mathrm{sp}$, with 72, 32 and 32 bytes. The *pin* of $y$ is

```math
[\![y]\!]_{\mathsf{t}}=\mathrm{hd}\oplus\mathsf{M}(\mathrm{ky}\Vert\mathrm{sp}).
```

The seeds $nk,rcm,rv,\theta$ always take the tags nk, ow, cv, B. We say that $\mathsf{M}$ *binds* if, for each tag, seeds with the same pin have the same ky and sp.

**Lemma 12 (binding).** For any function $h$, a uniform $\mathsf{M}$ binds except with probability $2^{-63}$.

*Proof.* Let two seeds differ in $\mathrm{ky}\Vert\mathrm{sp}$ by $v\ne 0$, and let $j$ be largest with $v_j\ne 0$. Row $i$ of $\mathsf{M}v$ is $`\xi_{i-j}v_j`$ plus terms whose $\xi$ has a larger index. If we draw the $\xi$ from the largest index down, each row is uniform given the rows below it. So the pins agree with probability $2^{-576}$, and there are fewer than $4\cdot 2^{511}$ choices of a tag and two seeds. ∎

### The changes

A pin fixes ky and sp, so it also fixes anything that is sent beside it with these as a one-time pad. We use this for a note's owner, for its value, and for the plan. Section S7 of [the supplement on the clock](quantum-ledger-reductions-segments.md) gives the constraints, the layout of the word and the costs.

- *Address.* It is $(ad,ek)$, where $`ad=ak\Vert[\![nk]\!]`$ replaces the flat ledger's hash $pk$.
- *Note.* The owner string is $`ow=[\![rcm]\!]\Vert(ad\oplus h^{\mathsf{ow}}(\mathrm{ky}(rcm),0;1))`$, with a pad of 136 bytes. The value has the seed $rv=\mathrm{sp}(rcm)$, the pin $`tv=[\![rv]\!]`$ and the ciphertext $vx=v+\mathrm{ky}(rv)\bmod 2^{51}$, where $\mathrm{ky}(rv)$ is read as an integer. Then $`cm=[h^{\mathsf{cm}}(ow\Vert tv\Vert a\Vert j\Vert pid;vx)]_{\omega}`$. The key $kx$ takes $\mathrm{ky}(nk)$ and $\mathrm{ky}(rcm)$ in place of $nk$ and $rcm$. Openings are as before.
- *Plan.* $B$ consists of $`[\![\theta]\!]`$, then $`(w\Vert cap\Vert l_{\mathrm{max}})\oplus[\mathrm{sp}(\theta)]_{24}`$, and then $`(c_{2j-1}\Vert c_{2j})\oplus[h^{\mathsf{D}}(\mathrm{ky}(\theta),0;j)]_{128}`$ for each $j\le n/2$. A seed $\theta$ *opens* $B$ if its pin heads $B$, and it then reads these fields. The identifier is $`a=[h^{\mathsf{pn}}(B\Vert ow_0\Vert tv_0\Vert id;n)]_{32}`$, in the 254-bit format of nullifiers. The tag and $n$ fix the lengths of inputs under cm and pn.
- *Ports.* They gain $ow_j,tv_j,vx_j$ for $`j<n`$, of fixed widths. Tie still tests the nullifiers shown. It also tests $`vx_j<2^{51}`$, and computes $a$ and each $`cm'_j`$ from the ports, $id$ and $j$. So every leaf's call under cm is now made in the clear.
- *Relation.* The witness has $rv_j$ in place of $ow_j$. Clause 3 computes $tv_j$ and $vx_j$, rather than $`cm'_j`$, from $rv_j$ and the output's value $`v'_j`$. Clause 4 computes all of $B$, with $c_i=0$ for a dummy. Clauses 1 and 3 require $`0\le v,v'_j<2^{51}`$, and so do openings, Approve, Scan and its trial. The rest stays.
- *Draws.* A challenge that is drawn by rejection gets four tries. If all fail, which has probability at most $p_0$, so does Derive. Each opened column is drawn from a *stratum* of $j$ columns, where 32 bits $y$ choose number $\lfloor yj/2^{32}\rfloor$, each with probability at most $1/j+2^{-32}$. So $\varepsilon_r$, as a density over these bits, gains a factor $`\exp(\ell 2^{-32})<1+2^{-15.9}`$, at $\ell=2^{16}$. The zero-knowledge property (Z1) holds for all challenges, so it is unaffected.
- *Roles.* The device recomputes these calls and keeps no state. An unused output, or *filler*, has $v'=0$ and any $ow,rv$. Hosts test Tie. When Scan decrypts with the key $dk_u$ of address $u$, it tries only that address's $ad_u$ as the owner. Entries and the rest of the memo are unchanged.

The host's role changes a little more. The pads are one-time, so equal seeds must mean equal plaintexts. The one exception is the change's value. It varies with the fee, and the two ciphertexts then differ only by the public difference of the fees (Section S7). The host therefore derives its key for a plan, $ck_0$, from data that include whole openings, and derives $\theta$, the $rcm$ and the fillers from that key. Its key for a proof, $ck_1$, now also depends on all the $ow_j$.

One string of prover's randomness must never meet two sets of challenges, and a new block proof below the anchor gives new challenges even if the roots stay the same. So $ck_1$, the prover's randomness, caches and jobs for other provers all depend on $zid_l$.

### False transactions

A label's $Z$ gives the leaves with their ports, and the sets $F_f$. The label is *sound* if all of the following hold.

- $Z$ is well formed and fits in the trees, and Tie holds for every transaction in it.
- Its tables are those that the branch, $n$ and $l$ fix for its $\mathsf{M}$, and $e\le K$.
- $x$ passes the tests of format and range, with $m,id,e,p$ computed from it.
- $rt_l$ and the $R_f$ are the roots of the trees of $Z$, with each $F_f$ read as a set.

It is *plain* if also no $cm$ repeats. Both bits are functions of $Z$, which we compute once with it.

The word is $\Omega=(\theta;nk_i,rcm_i;rv_j)$, the seeds of all the pins that the transaction uses. A pair $(rcm,nk)$ *opens* a leaf if $`[\![rcm]\!]`$ heads its $ow$, the unmasked $ad$ ends in $`[\![nk]\!]`$, and $`tv=[\![rv]\!]`$ for $rv=\mathrm{sp}(rcm)$. The pair then gives $kx$ and the value $v=vx-\mathrm{ky}(rv)\bmod 2^{51}$. If $\lambda$ is not plain, every word is valid. Otherwise Val asks three things.

- **(v1)** $\theta$ opens $B$.
- **(v2)** Each $c_i$ is either 0, with $v_i=0$, or the $c$ of a leaf that $(rcm_i,nk_i)$ opens. In the second case $`y_i^d=y_{e+d}`$ for $d\le p$, and $nf_f\notin F_f$ for $`\beta\le f<e`$, where $\beta$ is the leaf's epoch.
- **(v3)** $`tv_j=[\![rv_j]\!]`$ for each output. With $`v'_j=vx_j-\mathrm{ky}(rv_j)\bmod 2^{51}`$, we have $`v'_0=w-\mathrm{fee}`$, $`\mathrm{fee}\le cap\le w<2^{51}`$ and $`l\le l_{\mathrm{max}}`$, and $`\sum v_i=\sum_{j>0}v'_j+w+vbal`$ in the integers.

**False** is the event that a mined transaction has a label with no valid word. The next lemma is (W).

**Lemma 13 (one witness is enough).** A label and a witness whose word fails Val give a collision of $`h_{\omega}`$.

*Proof.* The label is plain. Suppose that no call of the witness collides with a call in the trees or Ties of $Z$. Clauses 4 and 3 give (v1) and (v3). Descend from $rt_l$ and the $R_f$ along the witness's paths. Equal nodes have equal children, so a real input is a leaf, and $nf_f\notin F_f$ for $`\beta\le f<e`$. Its call under cm has the same output as the call in that leaf's Tie, and so the same input. Clause 1 then gives (v2). The ranges ensure that the values read from the ports are the witness's. So the word is valid. ∎

### The game

The game is that of Section 4 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), played by a quantum program. There are $U$ honest accounts, with $J$ addresses each. The attacker may ask an account's device for an address (Addr) or an approval (Approve), or have its seed revealed (Reveal). These calls are classical: each request is copied to a log, in which all later steps are diagonal. For an approval, the log also holds the signed data, $\theta$ and the input under pn.

The attacker wins only by exhibiting its event. It outputs a chain, and points to the slots, openings and account that show the event. For Frz it points to an approved payment, which the game then tries to prove and to put in a next block. That event has two guards. The payment must share no nullifier with the other payments of that block, and must pass the tests of capacity (*room*), expiry, branch and (Tr). And the next block must be allowed to cite its anchor, for which the branch and $n$ must fix a type with $e\le K$.

### Charges

Val says nothing about signatures, or about the nullifiers that dummies show. But to win by such a fault, the attacker must hand the game an opening whose nullifier some slot shows. We write this down as an accusation against one transaction.

A *charge* is a string that holds a transaction's position in *out* and $i,d,f,o,\theta^{\circ},vk^{\circ},uw^{\circ}$. The predicate Ref says that it refutes the transaction. It asks that $\lambda$ be sound, that $i\le n$, $d\le p$, $`f<2^{10}`$ and $y_i^d=y_f(o)$, and that one of the following hold.

- **(r1)** The epochs are wrong: $f\ne e+d$, or $`y_i^{d'}\ne y_{e+d'}(o)`$ for some $d'\le p$.
- **(r2)** The note is missing or spent: $cm(o)$ is no leaf of $Z$, or $`nf_{f'}(o)\in F_{f'}`$ for some $`\beta\le f'<e`$, where $\beta$ is the last epoch with such a leaf.
- **(r3)** The plan has another input: $\theta^{\circ}$ opens $B$ and reads $c_i\ne c(o)$.
- **(r4)** The signature is invalid: $kd(o)=h^{\mathsf{kd}}(h^{\mathsf{vk}}(vk^{\circ}),uw^{\circ})$ and $`\mathrm{Ver}(vk^{\circ},m,\sigma^{*})=0`$, where $`k^{*}`$ and $`\sigma^{*}`$ come from $o$ and the ports by clause 5.

**Lemma 14 (charges).** Let $\mathsf{M}$ bind. A label, any charge with Ref and any witness give a collision of $`h_{\omega}`$.

*Proof.* Suppose that there is none. The witness computes $y_i^d$ under nf or dm, and so on the same input as $y_f(o)$. Hence input $i$ is real, with $kx(o)$ and $c(o)$, and $f=e+d$, so (r1) fails. Descending the trees gives a leaf $cm(o)$ of an epoch $\beta'\le\beta$, with absence from $\beta'$ on, so (r2) fails. If $\theta^{\circ}$ opens $B$, it has the pin of the witness's $\theta$ and reads the same $c_i=c(o)$, so (r3) fails.

The two calls under cm have one input, so one $ow$. By binding they have one $\mathrm{ky}(rcm)$, and so one $ak$, $bl$ and $kd$. If the first condition of (r4) holds, then $vk=vk^{\circ}$. Also $`k=k^{*}`$ and $`\sigma=\sigma^{*}`$, so clause 4 denies the second. ∎

The run writes at most two charges, as its last act, into fixed fields of *out*. It takes the first of Sup, Dbl, Dev, Lost, Thf and Frz that holds. In Dbl, Dev or Thf it charges each slot that the attacker points to with an opening $o$. In Frz it charges the first slot that shows a nullifier of a note $o$ that the frozen payment spends.

The charge has the least $(d,f)$ with $nf_i^d=nf_f(o)$, if there is one. It takes $\theta^{\circ}$ from the first approval logged with the transaction's $m$, and $vk^{\circ},uw^{\circ}$ from the account that the attacker points to. Fields with no such source are left empty. **Flag** is the event that one of these charges has Ref.

### Counting

A *clear call* is a tagged call of $h$ that one run shows: a call of the unpruned validator, of Tie on the bodies that the reader gives, of a device, of Scan, of the game's host and prover, or of an opening that the attacker outputs or a charge evaluates. **Clear** is the event that two clear calls on distinct inputs agree on $\omega$ bytes, or on 254 bits under nm, pn or tx.

Three more events come from the proof of the flat ledger's Theorem A, which we call the classical proof. In **Forge**, $`\sigma^{*}`$ verifies for an account that was not revealed and never signed $m$. In **Miss**, an entry that a device made decrypts wrongly. In **Stop**, honest proving halts: a dummy's seed $s$ repeats, two nonces give one digest, the wallet or block prover runs out of nonces, or Derive fails.

**Lemma 15 (counting).** Assume (Tr), and branches as in Theorem A1. For Frz, with both its guards, assume also that Ver accepts the game's $\sigma$, that wallet and block proofs are complete outside Stop, and that the next header can meet any rule on timestamps. Take an outcome of the run that lies in $\Pi$, where $\mathsf{M}$ binds and Clear and False fail.

(a) No $cm$ or $m$ repeats, Sup fails, and Lost implies Miss. Dev can hold only because a slot $i$ shows a nullifier of an opening $o$ with $c(o)\ne c_i$.

(b) Suppose that Flag fails too. Then the first event that holds is neither Dbl nor Dev. If it is Thf, then Forge holds, and if it is Frz, then Forge or Stop holds.

*Proof.* The labels are the chain's own, so they are sound. Pick any valid word for each transaction. An *input* is a slot with $c_i\ne 0$ in a plain label.

(0) *The choice of words does not matter.* By binding, all pairs that open one leaf give the same $ad$, $v$ and $kx$. Any $rv$ with pin $tv$ gives this $v$, so it is the maker's $`v'_j`$ if the maker's label is plain. All $\theta$ that open $B$ read the same plan. If $cm(o)$ is a leaf, then the call of $o$ under cm is the one in its Tie, so $o$ opens it.

(1) *An id fixes the plan.* Among transactions and logged approvals, one $m$ means one string of signed data, and so one $a$ and $`cm'_1`$. One $a$ means one $n,B,ow_0,tv_0$ and $id$.

(2) *No $cm$ repeats, and no leaf is an input twice.* Take the first violation in the validator's order. The labels up to it are plain. If it is a repeated input, both slots have one leaf and one $kx$, and the first put its nullifier into some $F_f$ with $f\ge\beta$. If $f$ is below the second's $e$, this contradicts (v2). Otherwise the second shows that nullifier, and the validator refuses it, as in step (iii) of the classical proof.

If it is a repeated $cm$, the two Ties agree in $a$ and $j$, so two transactions have one $B$ and one $id$. Any $c_i\ne 0$ would be an earlier violation. With none, $`vbal\le-w\le-\mathrm{fee}<0`$, so $id\ne 0$ repeats, against (Tr). Hence all labels are plain, and no $m$ repeats.

*Sup.* By (v3), (0) and (2), the pool holds the total value of the leaves that are not inputs. An input has had a nullifier recorded, so it does not count as unspent. Two openings of one $cm$ have equal pins, ky and sp, and so equal hd. As Clear fails, they are equal.

*Dev and Lost.* A transaction with a logged $m$ reads the logged $`w,cap,l_{\mathrm{max}}`$ and $c_i$, and has the logged $ow_0$ and $tv_0$. So by Tie's range test, $`cm'_0`$ is the device's change, which its owner's trial finds. If $c(o)=c_i$, then slot $i$ shows the nullifiers of $o$, and $o$ is spent. The entries and the other $`cm'_j`$ are the device's.

(b) By Tie, a charged slot has the port $y_f(o)$, so (r1) to (r4) all fail. For Dbl, argue as in (2), with the failure of (r1) and (r2) in place of (v2). The remaining case of Dev is (r3). In Thf, $`\sigma^{*}`$ verifies. So outside Forge the account logged $m$, with this $B$, and (r3) gives $c_i=c(o)$. In Frz, outside Forge no slot shows a nullifier of a note that the frozen payment spends, and we go on as in the classical proof. ∎

### The theorem

Seeds and devices are inside the run. So are the game's wallet prover and its block prover, which is as specified in Section S2 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md). A chain has at most $2^{25}$ blocks and $N$ transactions, and two epochs hold at most $N_F\ge 2$ nullifiers. For each dummy slot, the game tries $N_F+1$ seeds $s$, against $F_e$ and $`F_{e+1}`$ only. The register *out* holds the attacker's chain, without the extra block of Frz. Only the charges, which ask no cell, follow the validator's replay.

The bound has these terms, besides $\kappa$.

- $`\varepsilon_{\exists}`$ pays for False. It is the bound of Theorem Q for the local test and all labels with no valid word, with $N_0=N$ and (W) from Lemma 13.
- $\varepsilon_1$ pays for Flag, and always stands beside $`\varepsilon_{\exists}`$. It is $`p'_h/(1-\delta)^2`$ of Corollary Q′, where $\mathsf{N}'$ says that a charge at this position has Ref. Here $`N'_0=2`$, and Lemma 14 gives (W) with $\delta_W=2^{-63}$. Any $y\ge 4$ will do. We take 4 in the keyed statement. The choice $2/\delta_0$, for the clause with no key, needs $\delta_0$ above about $2^{-56}$.
- $`\mathrm{Col}_j`$ is the probability that one run, with all readers, shows a clear collision on $j$ bits.
- $\mathsf{euf}$ is the success of a quantum forger with classical signing queries, in time $T$, which includes one block's reader and the simulation of both oracles. We take Definition 15 of [Hülsing and Kudinov](https://eprint.iacr.org/2022/346), for perfectly correct schemes.
- $\mathsf{cor}$ is the KEM's mean failure rate. If $q'$ superposed and $`q'_c`$ classical queries ask for the randomness of encryption, put $`\Lambda_1=2q'+\sqrt{q'_c+1}\le 2T+1`$.

**Theorem A1 (safety with pins).** Take [the flat ledger's assumptions](../systems/flat-ledger-premises.md), with (Tr) and a scheme whose signatures always verify, and assume the following.

- *Wallet proofs.* Every type ever admitted uses the IOP of Lemma 6 with the layout of Section S7, at half the code's distance (Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654)).
- *Correct circuits.* A type's constraints can be met exactly when the relation holds. We ask this for every $\mathsf{M}$, and every $x$ with that type's $n$ that passes format and range, with $e\le K$ and $m,id,e,p$ computed from it. That is all that Lemma R of the flat ledger's supplement uses.
- *Block proofs.* They are those of that supplement's Section S2, at half the distance, with (Pl). They have the constraints of our Section S7, which can be met exactly when Check and the new Tie pass.
- *Upgrades.* Branches are part of the fixed code. They meet that supplement's Lemma B(a), so they keep the timing, tree depths and room. They also keep the ports, Tie, $\mathsf{M}$ and the hash chain of $zid$. Across an upgrade, validators do not prune.
- *For Frz.* On lists that room admits, block proving fails only by running out of nonces. The next block's header can meet any consensus rule on timestamps.

Put $`\varepsilon_a=2^{-63}+\kappa+\varepsilon_{\exists}+\mathrm{Col}_{254}+\mathrm{Col}_{8\omega}`$. Even if the attacker holds every seed, the events that Lemma 15(a) excludes have probability at most $\varepsilon_a$ together, and

```math
\Pr[\mathrm{Sup},\ \mathrm{Dbl}\text{ or }\mathrm{Dev}]\le\varepsilon_a+\varepsilon_1.
```

The probability that any of the six events holds is at most $\varepsilon_a+\varepsilon_1+\varepsilon_u$, where

```math
\varepsilon_u=U(\sqrt{\mathsf{euf}}+T2^{-127})^2+UJ\Lambda_1^2\,\mathsf{cor}+\sum_i\mathrm{Col}_{|d_i|}+T^2N_F^2\,2^{-245}.
```

For one victim fixed in advance, we may take $U=1$.

The first two terms of $\varepsilon_u$ need not be small. In Section 8, $T$ covers $2^{64}$ calls of the permutation even for an idle attacker, and a Grover search for a 16-byte seed takes about as many. So for SLH-DSA-128f, the signer of our prototypes, no small value of $\mathsf{euf}$ holds for all forgers of time $T$, and the second bound says nothing at those sizes, even for $U=1$ (Section S13). [The page on our own signer](../signing/hash-signer-many-keys.md) replaces the first term by the success of one forger against all the keys, and computes how wide its values must be if its hash is taken as a random function. With the failure rate that FIPS 203 estimates for ML-KEM-768, the second term is about $2^{-36.8}$ per address at $q'=2^{63}$ (Section S8). It [reaches 1/2](../../code/quantum-proofs/quantum-ledger-reductions/readings/other_terms.py) at $UJ=2^{35.8}$, about a billion accounts of 64 addresses. The last term is $2^{-49.8}$ at $T=2^{67.6}$ and $N_F=2^{30}$, which is one nullifier for each input that room allows in two epochs.

*Proof.* Measure everything, which does not change the distribution of *out*. By Theorem S, the outcome of an accepted run lies in $\Pi$, except with probability $\kappa$. Apply Lemmas 5 and 15, and add the probabilities of the exceptions, each at the full budget of queries. Lemma 12 bounds a failure to bind, the two collision terms bound Clear, and Theorem Q and Corollary Q′ bound False and Flag. Their programs hold all seeds and run devices backward, so they meet no limit on signatures. It remains to bound Miss, Stop and Forge.

*Search.* The first two are searches for a rare oracle answer. Split the oracles afresh, so that chosen groups $z$ of answers are the challenge cells. Flags are as in Section 2, and $\Lambda$ counts each query to these cells. Let a value of $z$ be marked with probability $\delta$, by a rule that $z$ and the other cells fix. Then a run outputs a marked $z$ with probability at most $\Lambda^2\delta$. This is Lemma 3 with no reading, $b=0$ and $\bar{r}=1$. Let $`\Pi_{\mathsf{s}}`$ ask that $z$ be marked, so that $\lVert S\rVert^2\le\delta$. Bounds of this shape are due to [Rosmanis](https://arxiv.org/abs/2202.11443) (Theorem 2) for one marked input, to [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) (Theorem 5.1) for preimages under a random function, and to [Cojocaru, Garay and Song](https://eprint.iacr.org/2023/798) (Theorem 1) for any distribution of marks. The last is $(2\sqrt{q_c}+2q+1)^2$ times the largest probability that one input is marked, for $q_c$ classical and $q$ quantum queries.

*Miss.* Fix all keys, and mark the randomness on which decryption fails. For each of the $UJ$ addresses, apply Search with the density that its key gives, which has mean $\mathsf{cor}$ over the keys.

*Stop.* Outside Clear, each refused $s$ uses up a recorded nullifier. So a seed repeats only if two of $16(N_F+1)$ answers agree, all asked under one host key $hk$, $\theta$ and $m$. That group of answers has $\delta\le 128(N_F+1)^2p_0$. Two nonces with one digest are a collision. All the nonces of a round fail with $\delta\le 2^{1600}\exp(-2048)$, a sum over the states of the sponge $h$. Block proving fails with $\delta\le p_0$, and so does Derive. Apply Search with $\Lambda\le 2T+1$ to each of the four. For $T,N_F\ge 2$ the sum is below $(2T+1)^2(128(N_F+1)^2+3)p_0\le T^2N_F^2\,2^{-245}$.

*Forge.* Take one account, and stop the run if its seed is revealed. Let $\mathcal{S}$ be the points at which $G$ expands this seed. Give the devices the values of $G$ on $\mathcal{S}$ as an input, and simulate and measure the other uses of $G$ internally. Let $\hat{G}$ be $G$ with fresh values on $\mathcal{S}$, so that $\hat{G}$ and the input are independent of the seed. By Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), the square roots of the probabilities of Forge under $G$ and $\hat{G}$ differ by at most $2T\sqrt{p_0}$.

Under $\hat{G}$, only key generation reads its randomness. So a forger can take $vk$ from its own game, forward each new $m$ once, do the run once, measure, and output $`(m,\sigma^{*})`$. Sum over the accounts, using the concavity of the square root. ∎

Lemmas 13 to 15 also carry the flat ledger's classical results over to pins, with its clean runs in place of $\Pi$. These are Restore, by which a wallet that has lost its files can still spend, and Theorem A. For the latter, draw $G(pid)$ first, add $2^{-63}$, and include the tag pn in its event (Sc).

Sections S14 and S16 of [the supplement on set W](quantum-ledger-reductions-set.md) give other wallet and block proofs. Section S15 lowers the last term of $\varepsilon_u$ to $T^2 2^{-251}$, with $N_F+2$ tries and $N_F\le 2^{60}$. It also treats signature schemes that may refuse to sign, with changed hosts and further terms and assumptions.

## 6. The ledger with a searched key

Pins change what a note is. We can instead leave notes alone, and have each proof body carry the short part of its witness, encrypted under a 32-byte key, beside a hash of that key. Decrypting takes the key, which the prover never publishes. But unless two keys share a hash, the body fixes the plaintext, and a Grover search of about $2^{128}$ steps recovers it. A search needs only classical data, so unlike our rewinding it can be done twice.

Take again the note that is made with value 1 and spent with value 100. If either transaction has no key that decrypts to a valid witness, then it is false, and Section 4 deals with it. Otherwise the reduction guesses which input is at fault, searches for the spender's key and then for the maker's, and puts the two witnesses side by side, as the classical proof does. If the guess was right, it has a collision in the note commitment.

Each search takes $(\pi/2)2^{128}$ calls of $h$, so the two take $t=\pi 2^{128}$, or about $2^{130}$. A full chain has $2^{38}$ transactions, with two inputs and two outputs each, and the fault may lie in any of these. So the guess is right with probability $2^{-40}$. Against a random function, $t$ calls find a collision on $j$ bits with probability at most about $\frac{4}{3}t^32^{-j}$ (Lemma Y in Section S3). [This is](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py) $2^{-66.6}$ for the flat ledger's 456-bit commitment, and $2^{-90.6}$ for the 480 bits of set W. The argument depends on the difference between these figures and the price of the guess. Section 8 multiplies the time of the search by eight, which raises them to $2^{-57.6}$ and $2^{-81.6}$. Weighted by $2^{40}$ for the guess, they [give](../../code/quantum-proofs/quantum-ledger-reductions/readings/other_terms.py) terms of $2^{-17.6}$ and $2^{-41.6}$, however small the attacker (Section S3).

### The changes

Notes, addresses, devices and Tie are those of [the flat ledger](../systems/flat-ledger-theorems.md). Challenges are drawn as in Section 5, and no type reads $G(pid)$.

We add one clause to the flat ledger's five, which Section 5 recalls. A witness has three long parts: the signature $\sigma$, a Merkle path from each real input's leaf $cm\Vert\beta\Vert 1$ to $rt_l$, and the *absence proofs*, which show that its $nf_f$ is not in the epoch tree for $`\beta\le f<e`$.

**Clause 6.** The witness gains a 32-byte key $ke$. The ports gain a 64-byte hash $tg$ and a ciphertext $ce$, with

```math
tg\Vert pad=h^{\mathsf{st}}(ke,\nu;1),\qquad ce=sw\oplus pad.
```

Here $\nu$ is a salt that is already a port, and $h^{\mathsf{st}}$ is the call with long output, which clause 5 makes with the number 0 in place of 1. The *short witness* $sw$ is the witness without $\sigma$, $ke$, the paths and the absence proofs, in an injective encoding of fixed width. In it, the field $s$ for a dummy's seed holds the nullifier key $kx$ if the input is real, a dummy has $\beta=e$, and spare bits are 0.

**Hosts.** One pad must not hide two plaintexts. So the host derives $ke$, as a block of its own, from its key $ck_1$, which hashes the whole witness except $k$ and $ke$, unused fields included. A *Job*, which hands a witness to an outside prover, omits $ke$. Jobs and caches take $zid$ as an input.

**History.** Judging a decrypted witness takes only the leaves and the nullifiers, and no ports of earlier transactions. So here $zid_l$ is the digest of two hash chains under $G'$, together with their lengths. Both start from $pid$. One runs over the leaves below $l$, in order. The other runs over the sorted sets $`F_0,\ldots,F_{e-1}`$, with the $e$ of the transaction that cites the anchor. This chain has one link for each set, which holds the set's epoch, size and nullifiers.

Each call has a place of its own, so Rd is a 1-reading. It is capped by room, which limits the inputs and epochs. Its value $Z$ lists the tables, $x$, the leaves and the sets $F_f$, and Lemma 5 again follows from Cons.

### False transactions

A label $\lambda$ is *sound* if its statement agrees with its history, in three respects.

- The tables in $Z$ are those fixed by the branch, the number $n$ of inputs and the anchor $l$, and $e$ is at most $K$, the number of epochs that the circuit can check.
- The statement $x$ passes the tests of format and range, and its fields $m,id,e,p$ are computed from it.
- $Z$ has $e$ sets $F_f$. Its leaves, taken in order, and the $F_f$, taken as sets, fit their trees and give $rt_l$ and the $R_f$ by the validator's rule.

A *key* of $\lambda$ is any $ke$ that gives $tg$. It yields $sw$, and then $\sigma$ by clause 5. The key is *valid* if clauses 1 to 6 hold when we consult $Z$ for the missing parts. That is, "$`cm\Vert\beta\Vert 1`$ is a leaf of $Z$" stands for the path, and "$`nf_f\notin F_f`$" for an absence proof. The set $\Theta$ of false labels consists of the sound labels that have no valid key.

Let $T'$ also cover these tests and the readers of all block proofs. Counted in calls of $h$, one search then takes time

```math
t_K=(\pi/2)\,2^{128}+5T'.
```

**Lemma 16 (keys and witnesses).** Let $\lambda$ be sound.

- (a) A witness holds a key. If that key is not valid, the witness and $Z$ give a collision of $h$.
- (b) Suppose that each input's second nullifier port is zero when $p=0$, that is, when inputs show one nullifier each. Then a valid key gives a witness.
- (c) Two unitaries run in time $t_K$, not counting reflections. *Seek* outputs a key or $\bot$, and surely outputs the key if there is exactly one. *Seek′* is given a string, and if there is a key other than that string, it finds one with probability at least 1/4.

Tie tests the hypothesis of (b), and we apply (b) only to bodies that pass Tie.

*Proof.* (a) The key yields the witness's own $sw$, so it can fail to be valid only at a leaf or a nullifier. Descend from the root along the witness's path and along the tree of $Z$, as in step (i) of the classical proof (Section 4 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md)). Equal nodes have equal children, or they give a collision.

(b) Nullifiers lie strictly between the end markers of an epoch tree, so the paths and absence proofs exist. The hypothesis is the relation's own rule for those ports.

(c) Both searches draw $ke$ in uniform superposition and test it with one call of $h$. For Seek, put $\sin\vartheta=2^{-128}$, and let $j$ be least with $(2j+1)\vartheta\ge\pi/2$. One more qubit, suitably rotated, lowers $\vartheta$ to $\pi/(2(2j+1))$, so that $j$ turns land exactly on a sole key. This is the first method for Theorem 4 of [Brassard, Høyer, Mosca and Tapp](https://arxiv.org/abs/quant-ph/0005055). For Seek′, use Lemma 11(a) with $\mathsf{m}=\lceil 2^{127.5}\rceil$, keeping its $j$ in a register. ∎

So Theorem D applies to the local test, with $N_0=N$ and the flag "$`\lambda`$ is sound, and Seek gives no valid key". This flag surely rises on $\Theta$. Wherever it can rise, a witness leads to a collision. Either the witness's key is invalid and (a) applies, or there is a second key with the same $tg$, which Seek′ can find.

### Comparing witnesses

Once every transaction has a witness, the classical proof turns an attack into a collision. We need to know more exactly where that collision lies, because the reduction must guess which transactions to decrypt. Guessing two costs a factor $N^2/2$. The next lemma shows that we pay this only for full 64-byte outputs, and that one guess is enough for the shorter $cm$.

Recall that a call of $h$ is *clear* if the reduction sees it without any witness. The classical proof sets aside an event Short, which consists of Forge, Miss, Stop and (Sc). The last says that two distinct clear calls, under the tags nm or tx, which make nullifiers and ids, agree on the 254 bits that are compared. The *first maker* of a leaf value is the first output on the chain that has this $cm$.

**Lemma 17 (where the collision lies).** Assume (Tr), branches that meet Lemma B(a) of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), and, for Frz, what Lemma 15 assumes. Let all mined transactions have witnesses, on ports that pass Tie. Then each of Sup, Dbl and Dev implies (Sc) or one of the following, and each of Lost, Thf and Frz implies Short or one of the following.

- **(X1)** Two distinct calls, clear or in witnesses, have the same 64-byte output.
- **(X2)** A call under cm gives a leaf value, and differs from the call of that value's first maker.

*Proof.* Go through the comparisons in the classical proof, which are listed in Section S7 of [the supplement on the clock](quantum-ledger-reductions-segments.md). Under nm and tx it compares only clear calls, and that is (Sc). Apart from $cm$, it evaluates the other truncated values but never compares them. Calls under cm meet at the commitment of an output, of a real input, or of an unspent note that the attacker exhibits. Outside (X1), each of these is a leaf value. Of two distinct calls that meet there, one is not the first maker's. Forge, Miss and Stop enter that proof only in its paragraphs on Lost, Thf and Frz. ∎

Our collision finders will guess correctly with some probability $1/y$. We may pay that factor $y$, or trade some of it for time by amplification. For a finder of time $t$ that is aimed at $f$, take $\mathsf{b}$ and $\mathsf{b}'$ as Lemma 11(b) defines them from $y$ and $\mathsf{m}$, and put

```math
\mathrm{Lv}(y,t;f)=\min_{\mathsf{m}:\ \mathsf{b}\le 1/4}\ \mathrm{Col}(f)/\mathsf{b}',
```

where $\mathrm{Col}(f)$ is that of the amplified finder, of time $(2\mathsf{m}-1)t$. At $\mathsf{m}=1$ and large $y$, the ratio is about $`y\,\mathrm{Col}(f)`$.

**Theorem A2 (safety with a searched key).** Take the game and assumptions of Theorem A1, without the layout and the matrix $\mathsf{M}$, with the flat ledger's Tie, and with clause 6 in all types. Let $N\ge 4$. Let $N'$ bound the number of inputs on the chain, dummies included, and so also the number of outputs. With $\mathsf{a}_N=\lceil\sqrt{N}\rceil$, put

```math
\mathrm{Lev}=\mathrm{Lv}(2N',2t_K;h_{\omega})+\mathrm{Lv}(16N,2t_K;h)+\min\big(\mathrm{Lv}(N^2/2,2t_K;h),\ \mathrm{Lv}(4\mathsf{a}_N,(2.5\mathsf{a}_N+1)t_K;h)\big).
```

Then

```math
\Pr[\mathrm{Sup},\ \mathrm{Dbl}\ \text{or}\ \mathrm{Dev}]\le\kappa+\mathrm{Col}_{254}+p_{\Theta}+\mathrm{Lev},
```

where $`p_{\Theta}`$ is bounded by Theorem D and Lemma 7, with $\Gamma=1$. The probability that any of the six events occurs is at most this bound plus $\varepsilon_u$.

The conditions of Theorem A1 on freezing and on upgrades apply here too, as they do to Lemma 17 and Theorem E.

*Proof.* Except with probability $\kappa$, all bodies pass Tie and all labels are sound. Except with a further $`p_{\Theta}`$, each label has a valid key. We build three finders. Each is a unitary that holds all seeds, does the run once from $\varphi_0$ and tabulates the clear calls. Each succeeds with at least $1/y$ times the probability of its case, so Lemma 11(b) bounds that probability by a term of Lev.

*Some transaction has two keys.* Guess the transaction and run Seek′ twice. This gives $y=16N$. In every other case Seek is exact, so Lemma 16(b) gives each transaction a witness, and Lemma 17 applies.

*Case (X2).* Guess an input or an output, and decrypt its transaction and the first maker's. This gives $y=2N'$.

*Case (X1).* The two calls lie in at most two transactions. Guessing both gives $y=N^2/2$. Alternatively, split the chain into $`\mathsf{a}_N`$ batches of at most $`\mathsf{a}_N`$ transactions, decrypt a random batch, and search all transactions for the other call by Lemma 11(a), with $\mathsf{m}=\lceil\sqrt{N/2}\rceil$. This gives $`y=4\mathsf{a}_N`$, and uses Seek at most $`\mathsf{a}_N+2\mathsf{m}-1\le 2.5\mathsf{a}_N+1`$ times.

That leaves Short. The event (Sc) costs $`\mathrm{Col}_{254}`$, which completes the first bound. Forge, Miss and Stop cost $\varepsilon_u$, as in the proof of Theorem A1, whose bounds on them do not use the format of notes. For Stop we work outside (Sc) and (X1). ∎

### The price of the search

However small the attacker, the three finders are charged at least $2t_K=\pi 2^{128}+10T'$ calls, and the games of Fill at least $t_K$. For $T'\le 2^{121}$ these are about $2^{129.7}$ and $2^{128.7}$. Seek [is](../../code/quantum-proofs/quantum-ledger-reductions/readings/other_terms.py) more than $2^{128.6}$ calls deep, and Seek′ about $2^{128.5}$. The weights go up to $N^2/2$, which is $2^{75}$ at $N=2^{38}$. So Theorem A2 speaks of concrete sizes, and has no asymptotic counterpart.

No PRF with a 32-byte key is secure against programs that slow. It therefore matters that the programs behind $\mathsf{euf}$, $`\mathrm{Col}_{254}`$, the entry games of Lemma 7 and the PRF terms of Section 7 run no search.

In return, Theorem D asks only (CK) of the IOP. It also holds with the clock (Section S1), for parallel queries (Section S2), and with the faster rewinding of Section S4, where it becomes Theorem K1 of [the supplement on set W](quantum-ledger-reductions-set.md).

**Remark (reading the key).** The read of Section 4 can take the search out of the rewinding. Under the assumptions of Theorem A2, let all types lay out $ke$ as the word $\Omega$, in four 64-bit lanes, as in Section S7. That layout needs the six-round IOP at half the code's distance, with its challenge $\alpha$ held raw. Compute the bit *sound* once, with $Z$, and let Val say "$`\lambda`$ is unsound, or $\Omega$ is a valid key". The time $T$ must now cover a signature verification.

The labels with no valid word are then exactly $\Theta$. Lemma 6 gives (SY), and Lemma 16(a) gives (W). So Theorem Q bounds $`p_{\Theta}`$, with $N_0=N$, $\Gamma=1$, and $\mathrm{Col}(h)$ in place of $`\mathrm{Col}(h_{\omega})`$. Only Lev still searches. Theorem K2, in Section S15, does the same for the faster rewinding and the seven-round proof of set W.

**Long signature keys.** As defined, $sw$ contains the signature key $vk$, which suits only short keys. In Section S15 it drops $vk$, the upgrade word $uw$ and $k$, and holds $kd$, a digest of the first two. The first bound then needs of the signature check only that its constraints have the right form and that the block proof checks them correctly, and not that they verify a signature. Theft and freezing take one charge, as in Section 5, and so a second rewinding with no search. Theorem E, in Section S13, combines this with the smaller proofs of Sections S14 and S16.

## 7. Privacy

Theorem B of [the flat ledger's theorems](../systems/flat-ledger-theorems.md) compares the real ledger with an ideal one, whose simulator is told only a *leak*. Section 5 of that page defines it: a function $L$ of the wallets' releases and disclosures, which gives public numbers, symbols that can only be tested for equality and the values marked open, together with the simulator's powers to read posted blocks and report credits. That page describes the consequences that we know of in seven *lines of leak*. An *environment*, which directs the honest wallets and plays everyone else, tells the two apart with advantage at most $\Delta+\varepsilon$.

The term $\Delta$ pays for a sequence of game hops, which replace honest parties' keyed hashes, ciphertexts and proofs by simulated ones. It includes $`6\,\mathsf{prf}+\mathsf{spr}`$, where $\mathsf{prf}$ is an advantage against the pseudorandomness of the keyed hash, and $\mathsf{spr}$ one in telling entries from sampled fillers with a decryption oracle. The term $\varepsilon$ bounds the probability of a *halt*, a bad event such as a forged payment, at which all the games stop.

The hops run the environment only once, so they suit a quantum one. Only the bound on the halt rewinds. For an observer who turns quantum after everyone has finished, the halt lies in the classical past. For an environment that is quantum throughout, a forgery involves at most two transactions, which the game can point to, and Sections 3 to 6 apply to those.

[The page on privacy](quantum-ledger-privacy.md) proves Theorem B1 and sketches Theorem B2. Its Lemma P3 carries [the last step](../zero-knowledge/privacy-theorem-last-step.md), which identifies the last game with the ideal ledger, to quantum environments on the unchanged ledger. For the changed ledgers that step is part of the sketch.

**Theorem B1 (later readers).** Take the unchanged flat ledger, under the hypotheses of Section 1 of the page on privacy. These are Theorem B's, and a rule on *hidden keys*, the secrets from which honest accounts derive values by $G$: each is read only in the key field of a point of $G$, points parse uniquely, and the tag and the rest of a point fix the kind of key used there. Let the environment be classical up to the last move of any party. Let it then hand its state to a quantum observer, the *later reader*, who makes $Q$ queries to $G$ and $G'$ in $D_q$ parallel layers of fixed widths. Let $C_k$ bound each of three counts: the addresses; the planned inputs, planned outputs and posted outputs, added together; and the releases and Jobs, failed or not. This bound, and the bound $T$ on the work of all parties, must hold whatever answers the environment gets. Then Theorem B and its Corollary hold with two changes to $\Delta$.

- The advantages $\mathsf{prf}$ and $\mathsf{spr}$ are those of programs that run the observer once and simulate its oracles. They can do so exactly, with a table of the classical answers and a $2Q$-wise independent function. On plain circuits that takes $\tilde{O}(Q(T+Q))$ more gates, times the length of a query with its answer. Or they can use a quantum-secure PRF, which adds four times the advantage against it.
- There is a further term $4D_qQC_kp_0$, for queries at hidden keys (Lemma P1 of that page).

No hop rewinds the observer. All other terms stay classical, for an $h$ with no key. The simulator holds both oracles as whole functions, and we give no bound on its running time. For the programs above, the exact way to simulate the oracles is slow. At the $T=2^{73}$ that the flat ledger allows its fullest chain, an assumption that holds up to time $2^{128}$ [covers](../../code/quantum-proofs/quantum-ledger-reductions/readings/other_terms.py) only $Q\le 2^{55}$.

**Theorem B2 (the changed ledgers; a sketch).** With a searched key, Theorems B and B1 hold as stated. With pins, they hold with $`7\,\mathsf{prf}`$ in place of $`6\,\mathsf{prf}`$, a further term $3\cdot 2^{-63}+T2^{-319}$, and the leak that the page on privacy defines for pins. It has two more lines. A released proof identifies the blocks below its anchor, and a decryption key $dk$ together with a proof body reveals the address $ad$.

On either ledger, under the hypotheses of Section 1 of the page on privacy and the assumptions of Theorem A1 or A2, Theorem B also holds for an environment that queries $G$ and $G'$ in superposition throughout and makes its moves classically. The advantages $\mathsf{prf}$ and $\mathsf{spr}$ become those of quantum programs that call their challenger classically. Then $\Delta$ gains terms for queries at hidden keys and for reprogramming the oracle. The second is $2\sqrt{N_R\delta_1}$ for $N_R$ simulated releases, where $\delta_1$ includes an advantage against the keyed hash. The halt is bounded by Theorem S, by $`U\,\mathsf{euf}`$ and collision terms, by terms for repeated randomness and for paying an address before it is shown, and by a rewinding of the two transactions. With pins this is Theorem Q, used once for False and once for a charge. With the key it is Theorem D, together with two finders that search for the keys and compare the witnesses, so it is leveraged as in Section 6.

The programs behind $\mathsf{prf}$ and $\mathsf{spr}$ now take time $\tilde{O}(T)$ on the machine of Section 2. On plain circuits they would take about $T^2$. An assumption on 32-byte keys is then vacuous from $T=2^{64}$, below the $2^{67}$ that Section 8 allows a full chain before wallets' scans.

Sections S14 to S16 of [the supplement on set W](quantum-ledger-reductions-set.md) carry both results to that set, as sketches. There, if an address's blinding value $bl$ is disclosed, Theorem B2 gains the bound of Theorem S4.6 for one charge. Set W also ties each encrypted note to its payment, which adds three terms and, under further conditions, narrows the credits that the simulator may report, which removes most of one line of leak (Section S17 of [the supplement on memos](quantum-ledger-reductions-memos.md)).

The advantages $\mathsf{prf}$ and $\mathsf{spr}$ are for many keys at once. Passing to one key loses a factor, which is the number of keys for $\mathsf{prf}$ and up to $C_k^2$ for $\mathsf{spr}$. The page on privacy has figures for single terms only. Its figure for the PRF term of Theorem B1 takes $h$ as a random function under each of $2^{16.1}C_k$ keys, a count that costs Theorem B's $\Delta+\varepsilon$ once more, and it ignores the time to simulate the oracles. The term for $\mathsf{spr}$ is larger, and with a Poly1305 tag it exceeds 1 at $C_k=2^{35}$.

Like Theorem B, both theorems cover only wallets that validate the chain. They do not cover superposed calls to wallets or devices, adaptively chosen disclosures, a seed revealed later, advice, timing, recorded private channels, devices that make proofs, or the tags of Section S5.

## 8. Numbers

How many queries do the theorems cover, and how wide must the digests be? To find out, we take the keyed bounds and put in the values that Clp and Col would have for an ideal hash. Payments have two inputs, and the attacker makes $q$ queries to each oracle. We add all terms except $\varepsilon_u$, and tune the free parameters by search. So the figures do not bound Lost, Thf or Frz. The first two terms of $\varepsilon_u$ depend on the signature scheme and the KEM, and need not be small (Section 5). For set W the other two are [below $2^{-115}$](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py). The figures are for the machine of Section 2, and do not carry over to plain circuits.

### Hash bounds and honest work

Our $h$ is TurboSHAKE256, a sponge on twelve rounds of the Keccak permutation. In its place we use four *hash bounds*, from Sections S3 and S20. Let the hash have $j$ output bits, and let a program's two stages make $t_1$ and $t_2$ calls.

- **Y** is our bound for a random function, of order $(t_1^3+t_2^2)2^{-j}$. The cube matches the collision search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002), which takes about $2^{j/3}$ queries (see [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847)).
- **R** takes the gap to be $t^{1.5}2^{-j/2}$, for $t=t_1+t_2$, and collisions as in Y. [Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the gap against a random function by $1251\,t^32^{-j}$. R is a cautious value, which that bound implies whenever $t^32^{-j}\le 2^{-20.6}$.
- **M** is [our bound for a sponge](sponge-collapsing-bound.md) on an ideal permutation. With a capacity of 512 bits, it is of order $(t_1^3+t_2^2)2^{-j}+(t_1+t_2)^3p_0^2$.
- **M₂** is M with twice the calls, and with each stage given the time of both, since the published definitions have a single time.

Our programs rerun everybody, so $T$ includes the honest parties. We take a chain that is filled to its limit of $N=2^{38}$ transactions, with eight or more to a block proof. A *step* is one call of the permutation, or the 1,875 operations on 64-bit words that such a call takes. We allow $2^{26}$ steps for each transaction, and $2^{70}$ for reading all block proofs. [The counts](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/) for our three sets of parameters are about $2^{25}$ and $2^{63}$ (Section S3). Each step of the attacker adds one call, and we allow it $q$ steps in all. So $q$ counts its whole work, calls of $h$ included, and not only its queries. We then multiply by eight, as a conventional allowance for reversal, control and memory, on $2^{75}$ to $2^{81}$ addressable qubits. So $T$ is about $2^{67}$ even for an idle attacker, and $T'$ is about $2^{73}$. The factor of eight also applies to the key search, so the finders of Section 6 take about $2^{133}$. Further work counts in $T$ too. Beside $2^{60}$ queries, W's bound with the key [stays](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py) within 1/2 for $2^{70}$ further classical steps on R, the worst of the four (Section S20).

Few of these steps are queries. Grinding the wallet proofs makes $q_c=N\sum_i2^{b_i}$ classical ones, or $2^{59.3}$. This is a mean, which is all that the proof of Lemma 3 uses, and the attacker's own queries all count in $q$. The strict bounds $T$ and $Q$ need a cap on the tries, which Section S18 sets just above this mean. We allow $2^{22.5}$ queries for each transaction in all, so $Q=q+2^{60.5}$. The middle set below is allowed $2^{23.5}$ (Section S3), which moves no entry of Table 4. For small $q$ this gives $\varepsilon_Z=2^{-68.5}\Gamma$, which is $2^{-30.5}$ with pins, where $\Gamma=N$, and the terms in $p_0$ make $\kappa$ about $2^{-55}$.

### Three parameter sets

The *base* set is the flat ledger's own. The *middle* set lowers its round errors to about $2^{-130}$. For the wallet proof, this means opening more columns and drawing the first challenge $(\alpha_i)$ over $\mathrm{GF}(2^{128})$ in place of $\mathrm{GF}(2^{112})$. It opens 151 of 65,232 columns, one from each stratum of 432, with 19 masking entries. A column then has one more test over $\mathrm{GF}(2^{16})$ than a constraint of the block proof holds, so the block proof weights the test on $z$ by one more challenge of its first step. Both sets work at half the code's distance. Set W, from Section S13 of [its supplement](quantum-ledger-reductions-set.md), also widens the digests, and it shortens the proofs with the two coding results of Section 1. The supplements also use a *wide* set (Section S9), whose format is partly a sketch and lies outside Theorem A1.

**Table 3.** The sets, for a chain that is twenty years old and with no memo. The middle set and W include the key, which would add 0.7 kB to the base set's body. We compute [the wallet proofs' errors and bodies](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py) from their formats, and [the bytes on chain](../../code/quantum-proofs/quantum-ledger-reductions/readings/varying_fill.py) from [the mean sizes of block proofs](../../code/shared/keccak-block-proof/means.out). Each $\epsilon$ is what the set requires of every shape of block proof. [W's seven shapes](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/formats.py) for that age meet it (Section S16), and so do [those of the other sets](../../code/shared/keccak-block-proof/entries.out).

| | Base | Middle | W |
| --- | --- | --- | --- |
| Columns opened | 128 | 151 | 62 |
| Digests in the stub | six of 52 bytes | six of 52 bytes | seven of 59 bytes |
| Note commitment | 57 bytes | 57 bytes | 60 bytes |
| Round error $\hat{\varepsilon}$ of a wallet proof | $2^{-113.9}$ | $2^{-130.5}$ | $2^{-130.9}$ |
| Round error $\epsilon$ of a block proof | $2^{-116}$ | $2^{-130}$ | $2^{-134}$ |
| Proof body | 710 kB | 815 kB | 366 kB |
| On-chain bytes per payment, at 910 per block | 908 | 962 | 870 |
| The same, at 75 per block | 3,935 | 4,505 | 2,398 |

W's 870 bytes are 673 for the transaction and its stub, and a share of a 179 kB block proof. If the number of payments per block is geometrically distributed with mean 910, the same script gives 947–949 bytes, against 1,037–1,042 for the base set. The memo that the ledger requires [adds 1,168 bytes](../systems/flat-ledger-theorems.md#bytes-on-chain) with ML-KEM-768. The body grows with the chain's age, from 334 kB at ten years to 430 kB at forty.

We [estimate](../../code/shared/tachyon-sizes/) that a merged Tachyon payment, likewise with two inputs, two new notes and no memo, leaves 0.77 kB on chain at 910 per block and 0.99 kB at 75. So W comes close in full blocks, and takes 2.4 times as much in light ones. Its upload is far larger than a Tachyon payment's, which we estimate at about 7.0 kB whether or not the payment is to be merged.

### How far the bound reaches

**Table 4.** The values of $\log_2q$ at which the bound reaches 1/2, $2^{-10}$ and $2^{-20}$, and its least value, as we [compute](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py) them. With the key, the bound is that of Theorem E(b), without $\varepsilon_u$. The reduction searches for the key, except in the entries marked †, where it reads it.

| Set and ledger | Hash bound | 1/2 | $2^{-10}$ | $2^{-20}$ | Least value |
| --- | --- | --- | --- | --- | --- |
| W, key | R | 63.3 | 56.0 | 44.3† | $2^{-32.9}$† |
| | worst of Y, M, M₂ | 63.3 | 58.5 | 52.2 | $2^{-31.3}$ |
| W, pins | R | 63.0 | 55.8 | 44.3 | $2^{-29.9}$ |
| | worst of Y, M, M₂ | 62.9 | 57.5 | 50.0 | $2^{-29.8}$ |
| Middle at W's widths, key | R | 62.8 | 56.1 | 44.5† | $2^{-32.9}$† |
| | worst of Y, M, M₂ | 62.8 | 58.1 | 52.1 | $2^{-31.3}$ |

For these sets the round errors decide where the bound reaches 1/2. There the hash bounds agree, and pins and the key nearly tie. For the parameters worked out in Section S13, at $q=2^{63}$, the main term is $`10.6\,q^2\hat{\varepsilon}`$, or about 1/3, and $\kappa\approx 4q^2\epsilon$. At smaller $q$ the hash terms matter more. They do not vanish with $q$, because the honest work and the search remain. Without the read of the key, the bound on R never falls below $2^{-19.8}$.

The last two rows show that the coding results save bytes, and are not needed to reach about $2^{63}$. The widened middle set has an 815 kB body. Its six digests and two commitments add 48 bytes on chain, which makes 1,010 bytes at 910 per block and 4,553 at 75.

The widths do matter. With the key and at their own widths, the base and middle sets [reach 1/2](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) at $2^{55.2}$ and $2^{62.9}$ queries on Y, but both at $2^{48.8}$ on R. With pins and the rewinding of Section 4, both stop at $2^{51.0}$ on Y. The clock of Section S1 makes the programs faster, and raises all these figures to $2^{55.2}$ for the base set and about $2^{63}$ for the middle one.

The honest work matters too. If every transaction has a block proof to itself, we allow $2^{28}$ steps for it, and W's first two entries on R become 62.9 and 54.2. With a factor of 64 or 512 in place of eight, W's 63 bits fall to 62.4 or 60.3 on R, and its least value on M₂ rises to about $2^{-22}$ or $2^{-13}$. Counted in two-input gates rather than word operations, a transaction takes $2^{26.6}$ steps, and W's three entries on R [become](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/bounds.py) 63.2, 55.4 and 43.6.

These counts leave out wallets' scans, mining and work that other nodes repeat, and a run that contains such work pays for it in $T$. On the full chain and the worst hash bound, the same script finds that the scans of a million wallets leave 62.4 bits if each has one address, and 57.5 if each has 64. For a billion wallets the first figure is 53.5, and with 64 addresses the bound is vacuous. The game grants every block its proof of work. If the run contains the miners instead, Equihash at $10^6$ or $10^8$ solutions a second leaves 60.6 or 54.1 bits, and the bound is vacuous from about $10^9$. If the proof of work is a third random oracle, miners draw a fresh random nonce for each try and publish only a try that wins, and the rule on difficulty limits the blocks that they can be led to find on any fork, their work can be taken out of $T$, for a further term of about $2^{-32}$ at $2^{64}$ tries and $2^{63}$ queries (Claim (mining) in Section S3). Counting calls of $h$ by tag, as below, is kinder to scans and does not see mining at all.

### Why the digests are so wide

A stub spends 59 bytes on each digest in order to cover $2^{63}$ queries. The reason is that our programs run far longer than the attacker, and that the bound multiplies their success by large weights.

**Table 5.** The programs for set W, at the same parameters of Section S13, with the key searched for, as we [compute](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py) them. A program's term reaches $2^{-8}$ when its gap or probability reaches the threshold. The next columns give the bits of output that keep it below that threshold.

| Program | $\log_2$ of $t_1$, $t_2$ | Threshold | Bits on R | On Y | On M₂ | Bits in W |
| --- | --- | --- | --- | --- | --- | --- |
| Entry game, on a stub's digest | 74, 126 | $2^{-50.4}$ | 479 | 307 | 432 | 472 |
| Fill, on $h$ | 155, 152 | $2^{-22.5}$ | 511 | 488 | 492 | 512 |
| Find, on $h$ | 155 | $2^{-16.4}$ | 482 | 482 | 485 | 512 |
| Find for a charge, on $cm$ | 155 | $2^{-13.2}$ | 478 | 478 | 481 | 480 |
| $`\mathrm{Col}_{254}`$ | 73 | $2^{-8}$ | 228 | 228 | 231 | 254 |
| Two keys, on $tg$ | 133 | $2^{-50}$ | 449 | 449 | 452 | 512 |
| (X2), on $cm$ | 133 | $2^{-48}$ | 447 | 447 | 450 | 480 |
| (X1), on $h$ | 133 | $2^{-83}$ | 482 | 482 | 485 | 512 |

The entry game on $h$ itself has the threshold $2^{-52.5}$, and on M₂ Fill also needs a capacity of 496 bits. Two entries, 479 and 481, slightly exceed W's widths, since W is sized for the sum of the terms.

### Other ways to count

**Parallel queries.** If the $q$ queries come in $D_q$ layers, on a schedule fixed in advance, then $q^2$ becomes $qD_q$ (Sections S2, S15 and S20). On M, with the key searched for, the bound on Sup, Dbl and Dev [reaches 1/2](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py) at $qD_q=2^{123.5}$, $2^{125.7}$ and $2^{126.8}$, for $D_q=2^{32}$, $2^{40}$ and $2^{48}$. With the further term of Theorem E(b), as in Table 4, the exponents are 122.4, 124.3 and 125.7. With pins, where $\Gamma=N$, those for Sup, Dbl and Dev are 104.9, 112.8 and 120.5, or 117.2, 122.5 and 124.3 after two changes to the format of block proofs (Section S2). Hash bound R has no form for layers. All this allows the honest parties a depth of $2^{55}$ (Section S3), and the reduction's searches remain about $2^{128.6}$ deep. We count queries, so these figures do not place the ledger in one of NIST's categories, which count gates (see [Jaques, Naehrig, Roetteler and Virdia](https://eprint.iacr.org/2019/1146)).

**Calls by tag.** The game lets the attacker ask for up to $2^{64}$ approvals under each key, and our allowance of time has no room for so many. Section S18 of [the supplement on memos](quantum-ledger-reductions-memos.md) counts queries to the ideal hash instead, tag by tag, and has figures for $2^{64}$ approvals over all accounts together, though not for that many per key.

**Classical attackers.** The flat ledger's classical theorem also holds for set W. Hash bound L (Section S9) takes the collision resistance that follows from Claim 1 of [Bertoni et al.](https://eprint.iacr.org/2023/342) for TurboSHAKE. With that claim taken as it stands, and with ideal oracles, the ledger's bound on Sup, Dbl and Dev [has](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py) 120.2 bits for W and 112.1 for the base set.

## 9. Limits, related work, Lean and the prototype

### Limits

**The changes must be there from the start.** Every type admitted since block 0 must comply, and the errors and digest widths are the worst over all of them. Section S10 of [the supplement on options](quantum-ledger-reductions-options.md) relaxes this for the key in one case, against an attacker whose early stages are classical. Section S11 treats a device that approves with a proof, which the theorems here do not cover.

**Pins expose more.** With pins, $B$, $ow$ and $vx$ are ciphertexts that relays see and that partly reach the chain, and the pins themselves are unsalted. For this ledger, Section S6 of [the supplement on the clock](quantum-ledger-reductions-segments.md) sketches how to do without $zid$ and its drawbacks, by [Unruh's](https://eprint.iacr.org/2016/508) collapsing game with many sessions (Definition 8). That takes two more games and puts the reader into $T$. For a full chain at the base widths, on the clock, we [compute](../../code/quantum-proofs/quantum-ledger-reductions-segments/readings/six_round_tables.py) that the bound then reaches 1/2 at $2^{55.1}$ queries on hash bound Y, but on R is above 1/2 already at $2^{30}$. With $zid$ it reaches 1/2 at $2^{55.2}$ on both.

**The entry games count $N$ times.** No oracle names a payment's own messages before its challenges are drawn, so we cannot measure them as cheaply as its history.

**The ledger does less than Tachyon.** Like the flat ledger, it has no merging, sync service, light wallets or small proofs, and no [signing and proving in either order](../../goals.md#r6).

Is there an asymptotic version of Theorem A1? Its slowdown is polynomial, so we may hope that $\varepsilon_a+\varepsilon_1$ becomes negligible when all widths grow and $h$ comes from a family whose truncations are collapsing. We know no family that serves all of the ledger's uses of $h$.

### Related work

The forks, flags, energy, filter, read and Fill come from [our quantum bound for logged proofs](logged-pcd-quantum-bound.md). Section 3 builds on [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracles, their commutator bound by [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280), and their extension to parallel queries by [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305). Theorem S is in the line of the proofs for succinct arguments by [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), for commit-and-open protocols by [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270), and for succinct reductions by [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). Lemma 3 telescopes as the measure-and-reprogram technique of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282) does. [Cojocaru, Garay and Song](https://eprint.iacr.org/2023/798) and [Cojocaru, Garay, Liu and Song](https://eprint.iacr.org/2025/1743) also charge classical queries less than quantum ones. Our $\Lambda^2$ has the shape of the first paper's bound for search, which we quote at the step *Search* in the proof of Theorem A1.

[Unruh's](https://eprint.iacr.org/2010/212) rewinding records a constant number of a quantum prover's answers, and [Ambainis, Rosmanis and Unruh](https://eprint.iacr.org/2014/296) show that rewinding can fail relative to an oracle. [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) showed how to rewind the quantum prover of an interactive succinct argument as often as needed, by alternating two measurements after Marriott and Watrous, and [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543), [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) and [Chiesa et al.](https://eprint.iacr.org/2025/947) develop this further. [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) treat the classical counterpart of our setting, with a random oracle for the challenges and a commitment that needs none. The read is a relative of the quantum Goldreich–Levin lemma, as in Lemma B.12 of [Coladangelo, Liu, Liu and Zhandry](https://eprint.iacr.org/2021/946). Amp follows [Boyer, Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9605034) ("Tight bounds on quantum searching", 1998), and Cut uses [Dolph](https://doi.org/10.1109/jrproc.1946.225956)'s Chebyshev window (Proceedings of the IRE, 1946).

Pins follow the statistically binding commitments that [Baum et al.](https://eprint.iacr.org/2026/164) use in FAEST (their Lemma 26), which go back to Naor. [Katsumata, Nishimaki, Yamada and Yamakawa](https://eprint.iacr.org/2021/306) use a related kind of leverage, a quantum simulator against classical attackers, after [Kalai and Khurana](https://eprint.iacr.org/2018/1118). They use it in place of the complexity leveraging of Garg, Rao, Sahai, Schröder and Unruh (CRYPTO 2011), whose reduction spends super-polynomial time to extract a hidden message, much as ours searches for the key. We bound queries at hidden seeds by the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3). [Choudhuri et al.](https://eprint.iacr.org/2026/015) build a private token system that withstands observers who turn quantum later.

Set W uses the coding results named in Section 1, and its block proof draws on our [tests for folded codes](../short-proofs/folded-tower-openings.md) and [masked aggregation](../recursion/masked-wallet-aggregation.md). [Haböck](https://eprint.iacr.org/2025/2110), [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) and [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) also work beyond unique decoding. [Carolan](https://eprint.iacr.org/2025/1734) and [Kim](https://eprint.iacr.org/2026/2135) bound quantum collision search in a sponge with compressed permutation oracles.

### Lean

[The Lean proofs](../../lean/quantum-proofs/quantum-ledger-reductions/) cover Lemmas 1 to 17 (Lemma 5 for abstract readings), Theorems S, Q and D, Corollary Q′, and the finders of Theorem A2. The quantum results are inequalities for explicit operators, which lead from the real run with random functions to valid collapsing games. They assume (RB), (CK′), (SY), (W), the clauses of Check, and that logs and flags are true. In Lean the hypothesis of Lemma 16(b) is part of a key's validity, which comes to the same for bodies that pass Tie.

Lean composes these into the first two bounds of Theorem A1 (`supply_bound_first`, `supply_bound_second`) and the first of Theorem A2 (`win_bound_form`). These are the keyed bounds, without the clock, in Lean's own layouts and at the base widths, except that Theorem A2 allows any width of $cm$ from 64 to 488 bits. Their hypotheses include (RB), true logs and flags, the compiler's clauses, the distribution of challenges, correct circuits, the tests of the validator, Tie and Approve, (Tr), that labels are the chain's own, that the run names two inputs that show Dbl or Dev if any two do, and bounds on the games and finders. Parsers, decoders and the key's encryption and decryption are arbitrary functions, so the assumed bounds on finders are plausible only when these read the run alone.

Lean also builds the system: a history digest with one link for each transaction, the compiled wallet proof with its trees and grinding bits, and the validator's tests, among which it counts (Tr), the tests of Approve and the ranges of named openings. There the same two bounds of Theorem A1 hold for the six-round proof at the base set's sizes (`supply_bound_first_sys`, `supply_bound_sys`), and the first bound of Theorem A2 for any wallet proof with (CK) (`win_bound_sys`). They hold for every program, hash and family of constraints, given correct circuits, (RB) for the compiled block proof, a true log, the query budgets, the conditions on the free parameters, and bounds on the games and finders. With pins, the block proof's claim must also say that the reader of earlier ports agrees with the reader of bodies. Parsers, readers and the key's encryption are arbitrary functions here too. For one choice of the free parameters, with the base set's grinding bits, $N\le 2^{38}$ and $2^{49}$ queries, the second bound of Theorem A1 is 0.142 plus the weighted hash terms (`supply_figure`). Under the load of Section 8, ideal values [put it at](../../code/quantum-proofs/quantum-ledger-reductions/readings/lean_choice.py) 0.21 on Y and M, 0.69 on M₂, and above 1 on R. Our instances of all the hypotheses are toys: a deposit and its spend with the wallet proof at full size, but no real block proof, a circuit that tests a few bits, a toy hash, zero gaps and a signature scheme that accepts 0.

From the supplements, Lean has the main inequalities for the clock, parallel queries, hash bound Y and the faster rewinding (Sections S1 to S4), as well as Theorem K1 and parts of Sections S5, S6, S12 and S14. Theorems K1 and K2 are composed with the ledger for short signature keys, the second under (SY°) of Section S14 (`win_bound_flat`, `win_bound_read`). The others are not, and S5.3 and S12.1 have no instance with a bound. [Set W](quantum-ledger-reductions-set.md), with Theorem E(a), and [the sponge bound](sponge-collapsing-bound.md) have their own Lean. Theorem E(b), (RB), the real circuits, time and fixed code, $\varepsilon_u$, upgrades, pruning, the privacy theorems and the figures of Section 8 are not formalized.

### The prototype

[Small programs](../../code/quantum-proofs/quantum-ledger-reductions/) test the lemmas on tiny state spaces, and model the ledger with pins. [The prototype of set W](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/) implements $zid$ with pins or with clause 6, in wallets, validators and the block proof's constraints (Section S21). [One block prover](../../code/shared/keccak-block-proof/) serves all the sets of Table 3. These programs are classical. They supply our sizes and times, and no theorem rests on them.

Section S21 records where the prototype falls outside the theorems' hypotheses. The prototype uses real hashes as its oracles. Its circuits have been tested, but the theorems assume them to be correct. Its block circuit, moreover, ignores the second nullifier field when $p=0$. Check tests that field and no parsed transaction fills it, so the circuit can be correct only on parsed transactions.

