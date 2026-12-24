# Reducing supply integrity to hash collisions for a validator written in Lean

A security proof for a ledger is usually about a model, in which blocks arrive already parsed and circuits say what their authors meant. A real validator is a program that reads bytes. This page proves *supply integrity*, that no value is created, about such a program.

The ledger is [the logged design](logged-design.md), a hash-based shielded ledger, in its first stage, which merges no proofs. Wallets prove their payments, but only digests of these *wallet proofs* stay on chain. The validator derives the challenges from the digests, and a *block proof* shows that the wallet proofs answer them. We wrote such a validator in Lean, with its parser, its ledger rules and its verifier for block proofs. It compiles, and it runs on the blocks of [our prototype chain](../../code/systems/logged-design/chain/).

Lean checks a reduction for this code. Except with small probability, a classical attacker who gets it to accept an inflated chain reveals a collision on 255 or on 480 output bits of the real hash function $H$, which is [TurboSHAKE256](https://eprint.iacr.org/2023/342). A second hash $G$, which supplies the challenges and which no circuit computes, is modeled as a random oracle. On the hypothesis that those collisions cost about as much as a birthday search, the bound stays below 1/2 up to $2^{120}$ work. The Lean statement counts queries and reruns, and we bound the reduction's running time on paper.

## Where the collision comes from

It would be empty to conclude that $H$ has a collision, since every hash function has one. As [Rogaway](https://eprint.iacr.org/2006/281) explains, a theorem about an unkeyed hash should say how to get the collision from the attacker. So our statement includes a *finder*, which runs the attacker and collects strings, and it concludes that two of those strings collide.

Suppose that one payment creates a note (a shielded coin) worth 10, and a later payment spends the same commitment as a note worth 100. Unless a proof is itself forged, the two circuits hashed different openings to the same digest. The collision is there, but it is hidden inside the proofs, and the finder has to get it out.

Each proof commits to a table that records at least one internal state for every call that its circuit makes to the permutation of $H$. The permutation's rounds are invertible, so any one such state determines the call's input and output. The table's rows are encoded with a Reed–Solomon code, and the resulting columns go into a Merkle tree. Given enough columns, the finder decodes the table and collects every string whose calls all appear in it.

**Block proofs take one run.** Their Merkle trees are built with $G$, so the finder reads the columns straight from the attacker's oracle queries. To the strings that it decodes it adds the *public* ones, which anyone can compute from the chain and from the notes that the attacker reveals.

**Wallet proofs take many runs.** Their trees are built with $H$, so that a block proof can check them. A wallet proof opens 40 of its $2^{16}$ columns. The block proof's circuit hashes those columns and their Merkle paths, so they are among the strings that the finder decodes in one run. To see more, the finder rewinds the attacker to the query that drew the proof's first challenge. It reruns the attacker with fresh answers until those 40 columns have all been opened again. An attacker who can open only a few columns is unlikely to be asked for just those, so by then the finder very probably has enough to decode. It also rewinds to each of the proof's six later challenges, until one rerun completes the proof again.

The number of reruns is easy to bound. If a run opens some column with probability $p$, then the finder needs that column with probability $p$, and waits $1/p$ reruns for it. Each column therefore costs at most one rerun on average, and all of them together cost at most $2^{16}$. But a query gives a valid challenge only if 18 fixed bits of its answer are zero (20 in the last round). The prover has to grind for those bits, while the finder simply programs them into the oracle. So the average query costs at most $2^{16}\cdot 2^{-18}=1/4$ of a rerun.

An attacker who does work $T$ thus becomes a finder that does work up to about $T^2/4$, and this is why the design has two widths of hash. Values that are compared across reruns have at least 480 bits, to withstand the squared work. A *nullifier*, the value published to mark a note as spent, keeps only 255 bits. It can afford to, because the block proof hashes it down from a wide value, so a collision in that step shows up in the first run.

## The theorem

First we fix the validator's code, the chain's *genesis record* (its parameters, such as the block subsidy) and the *circuit files* (the tables, programs and rules that the validator loads). Only then do we draw $G$, and the randomness with which the validator tests those files.

The attacker plays every wallet and miner. It has unlimited computation and may see the validator's randomness. It makes $T$ queries to $G$, counting those that the validator needs. It outputs a chain from genesis, as bytes, and reveals a list of well-formed notes, with the secrets that determine their commitments and nullifiers.

Anyone can read the *pool balance* from the chain. Notes minted in a block's reward add to it after a fixed delay. Deposits of transparent (public) coins add to it too, and withdrawals and fees subtract from it. A note has a different nullifier in each *epoch*, a fixed span of blocks. We call it *live* if its commitment has entered the pool and no epoch from then on has recorded its nullifier. (The definitions cover epochs 0 to 1,023. The validator stops taking payments and mints one mint delay before epoch 1,023 or block $2^{25}$, whichever is first.) The attacker *wins* if the validator accepts the chain and one of the following holds:

- The revealed notes are distinct and live, and together are worth more than the pool balance.
- Two spends show nullifiers of the same revealed note, or some commitment is created twice.
- The chain does not parse.

Let the finder make at most $N$ reruns from any one query, and let $R$ be its expected number of reruns in all. Let $`\varepsilon_{\mathrm{short}}`$ be the probability that two distinct strings from the first run have hashes that agree on the 255 bits that a nullifier keeps ([`short_bits`](../../lean/systems/lean-supply-reduction/Validator/ShortBits.lean)). Let $`\varepsilon_{\mathrm{wide}}`$ be the probability that two distinct strings, from any of the runs or from the decoded wallet proofs, have hashes that agree on their first 480 bits.

**Theorem 1 (supply integrity).** For every genesis record, all circuit files, every classical attacker with $T$ queries and every $N\ge 1$, we have $R\le T/4$ and

```math
\Pr[\text{the attacker wins}]\le\frac{T}{2^{130}}+\frac{32(T+1)^2}{2^{256}}+2^{-120}+\frac{T}{4N}+\varepsilon_{\mathrm{short}}+\varepsilon_{\mathrm{wide}}.
```

Moreover, every accepted chain parses, and spends only existing transparent coins, each at most once. Its unspent transparent coins, its pool balance and its minted notes still in their delay add up to at most the subsidy times the number of blocks.

The proof is `supply` in [the Lean folder](../../lean/systems/lean-supply-reduction/). The first four terms of the bound cover, in order, an unlucky challenge, a coincidence among digests made with $G$, a bad circuit file that passes the validator's tests, and the finder running out of reruns.

A long enough list of strings would hold a collision for free, so Lean also bounds the finder's lists. An accepted chain has at most $2^{33}$ block proofs, and each yields at most $2^{44}$ states. (The count on paper in Proposition 3 is finer, and gives $2^{35}$.) The theorem [`listed`](../../lean/systems/lean-supply-reduction/Validator/Lists.lean) adds that the public strings are few. And a string is determined by its last state unless there is a collision to be found, as step 5 of Proposition 3 shows.

The theorem holds for *all* circuit files, so it does not assume that the circuits are correct. The validator checks them itself when it loads them. It runs a mechanical check on the wallet proof's tables, and tests the block proof's programs at a random point, with error $2^{-120}$ for each fresh draw. These tests look only for the constraints that this proof uses. A file without the constraints for spend authority, canonical encodings or hiding passes them, and the theorem holds equally for that ledger.

The game has one validator. If the files are loaded $M$ times and the attacker may aim at any of the validators, only the term $2^{-120}$ grows, to $M2^{-120}$. We argue this on paper: the randomness serves only the test, whether the files are bad does not depend on it, and the proof bounds the other terms for each draw.

Together the two parts say that, unless the attacker wins, the subsidy covers the transparent coins, the delayed mints and any list of distinct live notes that it reveals. Burned value and unclaimed subsidy leave slack in this total, and forgery up to that slack is not excluded. Since only revealed notes count, value sent to an owner that nobody can open could also drain away unseen.

The game simplifies the oracle in two ways: a query returns many blocks of output at once, and the genesis constants are independent of $G$. In the prototype, $G$ maps 128 bytes to 64, and the constants are derived from it. The Lean theorems `extra`, `serial` and `whole` remove both simplifications. They let $k$ setup queries, calls of the kinds that derive those constants, have arbitrary answers, on which the genesis record and the files may depend. The probability bound then has one more term, $kT/2^{256}$, and holds for runs in which the validator stays within a fixed share of the $T$ queries. Its collision terms are those of Theorem 1, for an attacker that also makes the validator's queries. These theorems do not restate the bound on $R$ or the corollary below.

## From the reduction to 120 bits

To get a number we must say how hard the two collisions are to find. There is one hypothesis for each, and Lean checks the arithmetic, as the clause `Level` of `supply`.

**Corollary 2 (120 bits, given the cost of collisions).** Let $T\le 2^{120.2}$ and $N\ge 2^{140}$. If for a given attacker

```math
\varepsilon_{\mathrm{short}}\le\frac{T}{2^{127}}\qquad\text{and}\qquad\varepsilon_{\mathrm{wide}}\le\frac{T(1+R)}{0.7071\cdot 2^{240}},
```

then that attacker wins with probability at most 1/2.

Both hypotheses say that average work $W$ finds a collision on $n$ bits with probability at most about $`\sqrt{2}\,W/2^{n/2}`$, where one run counts as work $T$. This is linear in $W$, unlike the usual birthday bound, because $W$ is only an average: a finder may run a full search with small probability. The factor $\sqrt{2}$ is the cost of passing from strict to average time. By Lemma 4(ii) of [the ledger theorem with no oracle in circuits](ledger-theorem-no-oracle.md), each hypothesis holds if a certain program, which repeats the finder for $2^{n/2}$ steps, succeeds with probability at most 1/2. A birthday search of that length succeeds with probability 0.39.

At the largest $T$ the finder's average work is up to $2^{238.4}$, against about $2^{240}$ for a birthday search on 480 bits. The wide term is then at most 0.467, the short term 0.009, and the other four together 0.002 ([script](../../code/systems/lean-validator-trust/bits.py)). So the hypotheses account for 99.6% of the bound. What the theorem adds is that every other way to win, through the parser, the ledger rules, the circuits or either proof system, fits in the remainder.

The hypotheses are about one attacker at a time. They are false for an attacker with a suitable collision written into its code, so they cannot be assumed of all attackers. They hold outright, for every $T$, for an attacker that outputs the empty chain and reveals nothing (`empty_level`). So they do for one that outputs our example block of one mint, under the example's genesis record and any header, and reveals its note (`mint_any`). In both cases the kernel computes that the public strings do not collide. For an attacker that makes proofs, they are reasonable only if no collision is supplied in advance and one run of the finder costs at most $T$.

### What the finder costs

In Lean the finder is the definition of a set of strings, so the step from reruns to work is made on paper. We count as one step a call to the permutation of $H$, a query to $G$ with its entry in a table of queries and digests, a multiplication and addition in the proofs' field of $2^{128}$ elements, or a lookup in a hash table. Any other computation, the attacker's above all, is charged one step for each amount of work equal to a call to the permutation.

**Proposition 3 (the finder as an algorithm).** Let an attacker and the validator together take at most $W$ steps in every run, where we charge $2^{15}$ steps for each revealed note, to hash and look up its strings. There is an algorithm that takes at most $(1+\rho)(W+2^{115})$ steps, where $\rho$ is the number of reruns that the finder makes. It outputs a collision on a nullifier's 255 bits whenever the event of $`\varepsilon_{\mathrm{short}}`$ occurs, and one on 480 bits whenever the event of $`\varepsilon_{\mathrm{wide}}`$ occurs. For the first it needs no reruns.

So Corollary 2 may be read with $T=W+2^{115}$, and $T\le2^{120.2}$ allows $W$ up to $2^{120.1}$. To bring the count of queries up to $T$, let the attacker end by repeating its first query. That changes no event and causes no rerun, and the algorithm skips it. The $2^{115}$ is for the longest chains, and with it the term $T/2^{127}$ keeps the bound above $2^{-12}$. An attacker whose chains are shorter is charged less, at $2^{82}$ steps per block proof, $2^{46}$ per wallet proof and $2^{11}$ per mint. Memory is of the same order as time. The number of reruns is at most $T/4$ on average, and $TN$ in the worst case.

*Proof.* [A script](../../code/systems/lean-supply-reduction/finder_cost.py) evaluates the counts below for the 105 shapes of block proof in [the validator's table](../../lean/systems/lean-validator-trust/Validator/ValidatorParts/Ents.lean), which are the only ones that its code reports. In these shapes the table has $w\le50$ rows, each a polynomial of degree below $k$, and $n<2^{26}$ columns.

1. *Reading a block proof.* If two queries have one digest, the definition reads nothing from this run's block proofs. Otherwise each column is a walk down from the root, which takes under $2^{31}$ lookups for a whole table.
2. *List decoding.* We need every table that agrees with $t$ columns, where $t^2>\frac{257}{256}nk$. Decode each row by the Guruswami–Sudan algorithm, with multiplicity $s$ and degree $\ell$ in $y$, chosen so that there are more than $ns(s+1)/2$ monomials $x^iy^j$ with $j\le\ell$ and $i+(k-1)j<st$.
   - *Interpolation.* Let $u(x)$ interpolate the row, and write $Q=\sum_jq_j(x)(y-u)^j$. Then $Q$ vanishes to order $s$ at a point $x_i$ exactly when $(x-x_i)^{s-j}$ divides $q_j$ for all $j<s$. Kötter's iteration keeps $\ell+1$ polynomials with different leading powers of $y$, and imposes these conditions one coefficient at a time. It subtracts the polynomial of least weighted degree that violates the condition from the others that do, and multiplies it by $x-x_i$. Take the conditions at $x_i$ in order of the power of $x-x_i$. A polynomial that has just been multiplied satisfies the other conditions of that power, so all the steps at $x_i$ form a matrix of degree at most $s$. As [Nielsen](https://arxiv.org/abs/1406.0053) observed, the steps for a set of points depend only on the $q_j$ modulo the $s$-th power of its vanishing polynomial. So halve the set, find the matrix for the first half, apply it, and find the matrix for the second. With products by fast Fourier transforms, the cost is about $4\ell^3sn$ at each of $\log_2n$ levels, and $\ell^2s^3n/2$ at the points.
   - *Roots.* The recursion of [Roth and Ruckenstein](https://doi.org/10.1109/18.817522) finds the coefficients of the roots $y=f(x)$ one at a time. It visits at most $\ell$ nodes at each of $k$ levels, and shifts $y$ by a constant in each of at most $st$ coefficients of $x$. In characteristic 2 a shift takes $(\ell+1)\log_2(2\ell+2)$ steps.
   - *Joining rows.* Add one row at a time, and keep the partial tables that still agree with $t$ columns. Two of them agree on fewer than $k$ columns, so Johnson's bound keeps them below $2^{14}$.

   The worst shape takes $2^{81.6}$ steps, with $s=243$ and $\ell=8{,}148$.
3. *Unique decoding.* The definition also takes, for each row, the fraction $P/D$ through the columns that pass a test of the validator's. All such fractions are equal, and the extended Euclidean algorithm finds one in at most $6n^2$ steps. The test refuses every column unless the block proof has a single tree, and then $n<2^{21}$. The test calls neither hash, and takes $2^{37.1}$ multiplications for all columns.
4. *Public strings.* They number at most $105a+2^{13}(c+6)$ for $a$ mints and actions and $c$ revealed notes (`listed`), because the trees are sparse. The validator accepts at most 1,024 mints in each of $2^{25}$ blocks, and at most $2^{44}$ wallet proofs of two actions. So apart from the notes' share this is below $2^{53}$, and the strings are computed from the leaves up. The bound for a note is loose. A well-formed note has four strings for its commitment and two for its nullifier in each of 1,024 epochs, and it takes two more calls to derive the key of its nullifiers. Each of these is one block long, which makes 2,054 calls.
5. *Spelled strings and the pair.* At these shapes a block proof yields fewer than $2^{35}$ states. Invert each to the input of its call, and compute the output. Put these calls, and the calls that hash the public strings, into one table for all runs. Call $b$ can precede call $a$ if the output of $b$ and the input of $a$ have the same 512 capacity bits, and $a$ can come first if those bits are zero. Search forward from the calls that can come first. Suppose that the search reaches two calls whose outputs have the same capacity bits, or one whose output has them zero. Then two different prefixes lead to states that differ only where the next block is added, so one more block makes the states equal, and we output a full collision. Otherwise the calls reached form a forest, a string is determined by its last call, and a table of the digests at last calls shows any two strings that collide. The same search within one run, run before the merge, gives that run's strings. A call costs at most eleven steps: two to invert and compute it, one for the pointer of step 6, and in each of the two searches an entry, a lookup of its successors, a lookup of its capacity bits and one of its digest. So a revealed note costs under $2^{15}$ steps, and a mint under $2^{11}$.
6. *Choosing reruns.* The validator lists at most $2^{41}$ sets of up to eight wallet proofs. Their columns and messages are looked up by digest among the run's strings. A digest with two openings is a collision on 480 bits, which ends the algorithm. Only the first 104 blocks of a string are ever read, so each call keeps a pointer to its ancestor at that depth, and all lookups take under $2^{61}$ steps.
7. *Wallet proofs.* These are decoded once, after the reruns, from columns looked up in the table for all runs. That finds every column that the definition uses. For each of at most $2^{44}$ proofs, the validator's second test takes under $2^{35}$ multiplications for all $2^{16}$ columns, and at most 2,048 rows are decoded as in step 3. Their states join the table of step 5. This is $2^{89.6}$ steps in all.

With $2^{33}$ block proofs, steps 1 to 6 take at most $2^{114.6}$ steps per run, nearly all in step 2. Adding step 7 leaves the total for the first run below $2^{115}$. A collision on all 512 bits or on 480 is also one on the 255 bits. ∎

The two tests of steps 3 and 7 belong to the validator's code, and a test that searched could plant a collision among the decoded strings. Ours are fixed formulas in the field; [a scan](../../lean/systems/lean-supply-reduction/CodeScan/CodeScanRun.lean) shows that they reach neither hash, in our forms or in those of [note 000014](../../../000014-standards/).

We [ran a part of the finder](../../code/systems/lean-supply-reduction/) on one honest wallet proof. It took 6,758 reruns to open every column of the first run again. All 252 rows decoded, and the hash calls of both spent notes were among them.

## Does the statement say the right thing?

Lean's kernel checks Theorem 1, Corollary 2 and every other theorem named on this page from the three standard axioms, with no compiled evaluation. It cannot check that the definitions say what we mean. For that, someone has to read four files.

| File | What the reader should confirm |
|-|-|
| [`Prim.lean`](../../lean/systems/lean-validator-trust/Validator/Prim.lean) | $H$ is TurboSHAKE256 as [note 000014](../../../000014-standards/) defines it, read on this file's strings and states, and a query to $G$ is a 128-byte call without its output counter. |
| [`Spec.lean`](../../lean/systems/lean-supply-reduction/Validator/Spec.lean) | Commitments, nullifiers and amounts are read from the bytes, and the ways to win are the failures that we care about. |
| [`Sig.lean`](../../lean/systems/lean-supply-reduction/Validator/ValidatorParts/Sig.lean) | The validator gives the finder only plain data and its two tests of a column. |
| [`Statement.lean`](../../lean/systems/lean-supply-reduction/Validator/Statement.lean) | The game, the decoding, the reruns and the two collision events are the ones described here. |

Apart from these files and what the validator passes to the finder, the statement depends only on Lean's core, Mathlib, the definitions of note 000014 and the instances for the proofs' finite field. The compilers enter only when the validator is run. Whoever runs it trusts Lean's compiler, the C compiler and the program that loads the files and feeds in the blocks.

Another way to probe a statement is to try it on faulty validators, and Lean confirms that several of them fail it. A toy validator that accepts everything violates the bound (`all_fails`). Accepting our example chains that mint too much, deposit coins from nowhere or spend a transparent coin twice violates the second part (`overs`, `twice`).

Two more toys each leave out one check. The one that ignores proofs accepts a chain that mints 10 and then creates a note worth 100. The one that ignores repeated nullifiers accepts a chain that mints 10 and spends it twice. Both violate the bound (`noProof_loses`, `noName_loses`). The proofs need the values of $H$ on all the public strings of each chain, to see that none collide, and the kernel computes them. Most of these are the two strings behind the revealed note's nullifier in each of 1,024 epochs.

Some bad validators do satisfy Theorem 1, and two of them show what has to be established by other means.

### A validator that refuses everything

No attacker wins against a validator that accepts no block. That ours accepts real blocks is a matter of testing. We [compared it](../../code/systems/lean-validator-trust/) with the prototype's two validators on 29 chains that have one type of wallet proof and no upgrades or merges. Of 9,886 blocks, all three accepted 9,342, including 846 with block proofs, and refused the rest. They also agreed on 19,068 altered blocks. On honest chains we also opened the wallets' notes, and the live ones summed to the pool balance, which is evidence that the statement's notes are the wallets' notes.

Further chains reach 82 of the 105 shapes of block proof, and an epoch of 1,222 nullifiers. A block proof opens columns from up to three Merkle trees. For the algebraic tests on those columns, we made 36 block proofs with correct Merkle paths to a wrong table, in each tree in turn, and all three validators refused them.

### A validator that recognizes the real oracle

Consider a validator that makes one fixed query to $G$. If the answer equals a stored value, it accepts any chain that meets the second part of the theorem, without looking at proofs or nullifiers. Otherwise it refuses. Against a random $G$ it almost never accepts, so it satisfies Theorem 1 (`oracle_supply`). But if we store BLAKE2b's answer and then run it with BLAKE2b as $G$, it accepts forgeries. The same trick works on the validator's randomness, if that comes from a fixed seed (`coin_supply`). [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011) go further, with schemes that are secure for a random oracle and fail for every hash put in its place.

So it matters that the game draws $G$ after the code and the files. Our prototype uses plain BLAKE2b for $G$, and the theorem gives no bound for that choice. We tested the code and read it. To see that it does not *need* a stored answer, we ran 3,011 blocks with $G$ under a salt drawn after the code was written, and found no difference. To see that it does not *skip a check* on a stored answer, we read the [six places](../../code/systems/lean-validator-trust/scan.out) where it consults $G$, and found no such branch.

Neither check rules out a value hidden in the circuit files. In this theorem their untested parts are protected only by being fixed before $G$, apart from the setup queries. For this validator, no theorem lets the digests in the genesis record take the place of that order. [The companion theorem](lean-validator-trust.md), for its own validator, lets the files depend on $G$ in any way. Whatever stands in for $G$ must also not be built on the permutation of $H$.

## Where it stops

The theorem is about supply alone. It says nothing about who may spend, about privacy, or about whether funds stay spendable. For transparent coins it bounds totals, and does not cover signatures, maturity or the balance of each transaction. It does not need headers to link blocks. It takes the genesis record as given, so a record with a raised subsidy lets larger mints pass. The companion theorem, for another Lean validator, treats altered payments as well, and theft up to terms for pseudorandomness and for the choice of genesis. It does not replace this one, since its validator almost never loads files that are fixed before $G$. Quantum attackers are considered outside Lean, in Section S9 of [the sharper bounds for the logged design](logged-ledger-theorems-stages.md).

The validator replays the whole chain under one set of rules, with no pruning, upgrades or merged proofs. Past an upgrade it would keep applying the old rules, and so refuse valid blocks. It supports one type of wallet proof, and a type fixes how many epochs of history an input can prove. The design's epochs last $2^{15}$ blocks, about 28 days. So with 128 epochs, its first type, payments end after the chain's year 10, and with 256 after year 20. The validator parses only the prototype's byte format, which departs from the design's Appendix A.

It takes over nine minutes on one core to check a full block of 910 payments, where the prototype's second validator takes under two seconds, so it is a reference checker rather than a node. The theorem does not carry over to those faster validators. They lack checks that the proof uses, among them the tests of the circuit files and a record of every transparent coin ever spent.
