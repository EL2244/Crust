# What it costs to record quantum queries in a short tower of proofs

This page continues [the main page on a short tower](short-proof-tower.md), a fixed stack of hash-based proofs, and keeps its notation and numbering. The reduction there models one level's hash as a random function, and removes that level by simulating the function and recording every quantum *query* and classical *call* to it. The reduction then becomes the attacker on the level below, so the gates that it spends weaken the final bound.

Here we count those gates, with [programs](../../code/recursion/short-proof-tower-recording/README.md) for the counts. In the cases that we tabulate, all with a very large quantum RAM, recording one query or call costs roughly one to seven times as much as a textbook circuit for the hash. We also set out the load that the ledger itself puts on the reduction, and prove Proposition 3 and Lemma 6(b).

## 1. Classical calls touch the quantum memory

It is tempting to answer calls from a cheap classical log, and keep the quantum memory for queries. But suppose that an attacker queries a superposition of two points. A simulator that can extract must remember which point was asked. The attacker now calls both points, and uses the answers to undo its query. A true function would keep no trace, so the simulator must have forgotten the point by then, and it cannot forget without touching its memory. [Zhandry](https://eprint.iacr.org/2018/276) observed that a simulator must be ready to forget when a second query undoes the first. Here calls do the undoing.

Consider a machine whose whole state is an append-only classical log and a quantum memory. The log, the point called and fresh randomness decide whether a call touches the memory.

**Proposition 3 (calls touch the memory).** Let such a machine be $\varepsilon_1$-indistinguishable from a random function on inputs of $\lambda>256$ bits. After one query on a uniform $x$ and $j$ calls at uniform points, let it return $x$ from the 256-bit digest of the query's answer, except with probability $\varepsilon_2$. Then the event $\mathcal{E}$ that two more such calls leave the memory untouched has probability

```math
P_{\mathcal{E}}\le 4\sqrt{\varepsilon_1}+2\varepsilon_1+\varepsilon_2+2^{256-\lambda}.
```

*Proof.* Draw uniform $x_0,x_1$ and query $(|0,x_0\rangle+|1,x_1\rangle)/\sqrt{2}$. Make the $j$ calls, and then call $x_0,x_1$ to get $y_0,y_1$. Controlled on the first qubit, erase the query's input and answer, and test for $|+,0,0\rangle$. A function always passes, so the machine fails with probability at most $\varepsilon_1$.

The qubit was only a control. So the purified state before the test is $(|0\rangle\Psi_0+|1\rangle\Psi_1)/\sqrt{2}$, where $\Psi_b$ is the state of a run that queries $x_b$. The outcome $|-\rangle$ has probability $\Vert\Psi_0-\Psi_1\Vert^2/4$, so the two states are within $\varepsilon_3=2\sqrt{\varepsilon_1}$.

Let $\mathsf{L}$ be the log before the last two calls, which has the same distribution in both states. In $\Psi_1$ it is independent of $x_0$, and in $\Psi_0$ the pair $(\mathsf{L},x_0)$ is independent of $x_1$. So in $\Psi_0$ the triple $(\mathsf{L},x_0,x_1)$ is $\varepsilon_3$-close to independent. As $\mathcal{E}$ depends only on this triple and fresh randomness, it has probability at least $`P_{\mathcal{E}}-\varepsilon_3`$ there.

Now ask whether $\mathcal{E}$ holds and the machine, given $\mathsf{L}$, its memory and the digest of $y_0$, returns $x_0$. In $\Psi_0$ the erasure succeeds, and so $y_0$ is the query's answer, except with probability $2\varepsilon_1$. The answer is therefore yes with probability at least $`P_{\mathcal{E}}-\varepsilon_3-2\varepsilon_1-\varepsilon_2`$. In $\Psi_1$, the log and memory before the two calls are independent of $x_0$. Each of the $2^{256}$ digests then yields $x_0$ with probability at most $2^{-\lambda}$, for a total of $2^{256-\lambda}$. The two probabilities differ by at most $\varepsilon_3$. ∎

As a lower bound on cost the proposition is weak. With tiny errors it forces one gate on the quantum memory for every two calls, while the table of Section 3 spends more than $2^{17}$ gates on each call.

## 2. The product tree of Lemma 6(b)

Lemma 6 ties a proof's public list to its committed values through a product of $M$ factors $`\alpha+\mathsf{b}_j(u_j+\beta w_j)`$ in $\mathrm{GF}(2^{128})$, with $M$ a power of two. Part (b) turns a false value of the product into a false value of $`\sum_j\mathrm{eq}(\mathbf{z},j)\,\mathsf{b}_j(u_j+\beta w_j)`$ at a random $\mathbf{z}$, with error $2^{-127}$ per round and no further commitment. Here $\mathrm{eq}$ is the multilinear extension of equality. Following [Thaler](https://eprint.iacr.org/2013/351), we multiply in a binary tree and chase the false claim down it, with one sumcheck per layer.

*Proof.* Let $`F_{\log_2M}`$ list the factors and put $`F_i(x)=F_{i+1}(x0)F_{i+1}(x1)`$ for $`x\in\{0,1\}^i`$, so that $F_0$ is the product. The multilinear extensions satisfy

```math
F_i(\mathbf{z})=\sum_x\mathrm{eq}(\mathbf{z},x)F_{i+1}(x0)F_{i+1}(x1).
```

Take the variables in turn, and let $`z_{\ast}`$ be the current entry of $\mathbf{z}$. The prover sends the round's polynomial $h$ without the $\mathrm{eq}$ factors of this and earlier variables, as [Gruen](https://eprint.iacr.org/2024/108) does, so $h$ is quadratic. The claim must equal $`(1+z_{\ast})h(0)+z_{\ast}h(1)`$, and the next claim is $h$ at a fresh challenge. A false claim forces a false $h$, which is true at two challenges at most.

At the resulting point $\mathbf{z}'$ the prover sends $`F_{i+1}(\mathbf{z}'0)`$ and $`F_{i+1}(\mathbf{z}'1)`$, whose product must equal the claim. The line through them, at a fresh challenge, gives the next layer's claim, and a false line is true at one challenge at most. Finally $\sum_j\mathrm{eq}(\mathbf{z},j)=1$, so $`F_{\log_2M}(\mathbf{z})`$ is $\alpha$ plus the stated sum. ∎

## 3. Gate counts for Lemma 5

Lemma 5 gives a hash table in quantum memory that records up to $2^{\mu}$ queries and calls, or *steps*. It has $2^{\mu+\theta}$ buckets of $B$ slots. Each bucket is ordered by a $K$-bit *sort key*, because any trace of the order of insertion would spoil interference. A step meets a full bucket or a repeated key with probability at most $\rho$.

For inputs of $\lambda$ bits and values of $\lambda'$ bits, the lemma gives the gates per step, $s$, in terms of the cost $s_h$ of finding the bucket. We find it by adding up words from random tables. Two passes over 64-bit chunks shorten the input to $\lambda_0$ bits, and expand those into the key and $A$ addresses, $w=A(\mu+\theta')+K$ bits in all. The words at these addresses sum to the bucket's number. Adding a $j_2$-bit word from a $j_1$-bit address costs $2j_1+3j_2$ gates, and everything is undone after the step, so a hand count gives

```math
s_h=2\bigl(\lceil(\lambda-\lambda_0)/64\rceil(128+3\lambda_0)+\lceil\lambda_0/64\rceil(128+3w)+A(5\mu+2\theta'+3\theta)+3\lambda_0+2w+2\mu+2\theta\bigr).
```

A slot holds a flag, the key, a bit for "called", the input and the value, in $W=\lambda+\lambda'+K+2$ bits. The rest of a step is [built from gates](../../code/recursion/short-proof-tower-recording/step_circuit.py) and tested at small sizes.

| Part of a step | Gates |
| --- | --- |
| Swap the bucket in and out | $2(\mu+\theta+BW)$ |
| Mark the slots whose keys are below ours, before and after | $B(12K+2)$ |
| Test whether the next slot holds our key, before and after | $B(4K+20)+12K+14$ |
| Rotate that slot out to a spare one, and back | $B(2W+8)$ |
| Clear its key and input, and set them again | $4K+2\lambda+2$ |
| Apply the reflection $S$ twice | $8\lambda'+6$ |
| Add the value to the answer | $\lambda'$ |

The empty symbol is encoded as a slot of zeros. $S$ is Hadamards on the value under the flag, then a flip of the flag if the value is zero and the cell has not been called, then the same Hadamards again. A call is cheaper: it applies $S$ once, measures the flag and the value, and sets the bit.

The top's mode $G$ is one BLAKE2b call, and in it each key of the cipher has only one point on the slice (Section 2 of the main page defines the slice and the background). If the attacker calls the cipher, the table's last row in this mode is $12\lambda'+4$. We match the state that the attacker supplies against the fixed input on a forward step, and against the cell's value on a backward one. When they agree, we add the other one to the answer and reroute the background's answer to a register in uniform superposition.

The proof of Lemma 5 ends with a *last reading* of the table. It measures the class and digest of each entry, and files a pointer to the entry in an array or, if the address is taken, in a trie. By a hand count, which [the same script](../../code/recursion/short-proof-tower-recording/step_circuit.py) adds up, this takes 1,500 gates per entry to form the class and digest, and $7\mu+3\theta+100$ to file the pointer. The buckets' first flags take under $2^{\theta+1}$ gates per step. For a class and digest of $\lambda_1$ bits, the trie has $\lceil\lambda_1/20\rceil$ levels, each of which takes $8\mu+72$ gates, for two swaps at an address of $\mu+16$ bits. It receives at most $Q/16$ entries. Half of them are first fetched from their slots again, in under $4(W+\mu+\theta)$ gates. The trie and these fetches together come to under $1{,}200\le 2^{\theta+1}$ gates per step, on top of the cost per entry above. The array and the trie take under $2^{\mu+28}$ further bits of memory. In every row below, the sum of these parts and $s_h$ is at most the $s$ of Lemma 5(a).

Two jobs search the record by output: answering *inverse* queries to the cipher inside the hash, and *walking* down Merkle trees while the attacker is still running. Each takes a further index, from $\lambda_1$-bit words to $\lambda_2$-bit points, with slots of $W_1=\lambda_2+K+1$ bits. Lemma 5 of [graded towers](graded-proof-towers.md) bounds what an index adds to $s$ at the lower levels. The highest needs only the index for walks, and the condition in [the lemma's proof](graded-proof-towers-proofs.md), $K+1510\le\lambda+2\lambda_1+2\lambda'$, holds at its widths too. The bound is

```math
2\bigl(s_h(\lambda_1)+B(3W_1+14K+20)+2(\mu+\theta+W_1+\lambda_1+\lambda')+4K\bigr).
```

The widths depend on the level. Wallet proofs are gathered by one *seal*, or by *batches* under one *top*. An attacker who calls the cipher sees whole states, whose width is in parentheses where it differs.

| Level | $\lambda$ | $\lambda'$ | $\lambda_1,\lambda_2$ for inverses | For walks | [Textbook circuit](../../code/recursion/short-proof-tower-recording/table_search.py), $\log_2$ gates, rounded down |
| --- | --- | --- | --- | --- | --- |
| seal or top (mode $G$) | 1024 | 512 (1024) | no index needed | 320, 1024 | BLAKE2b: 17.65 |
| batch | 774 | 512 | 1024, 262 | 518, 774 | BLAKE3: 15.85 |
| wallet proof | 1336 | 1344 (1600) | 1600, 1336 | 320, 1336 | Keccak-f: 17.22 |
| history proof | 816 | 512 | 1024, 304 | 320, 816 | BLAKE3: 15.85 |

A wallet proof may also verify a *history proof* that a note has stayed unspent. [We evaluate these formulas](../../code/recursion/short-proof-tower-recording/table_counts.py), rounding up, for tables of at most $2^{\mu+30}$ qubits. *Graded* rows serve the main page's variant with smaller round errors at lower levels. The last row serves the case of Section 4 in which validators check any number of proofs. The last column is the value of $\rho$ that the main page's bounds charge, and the computed values lie 0.9 to 2.2 bits below it.

| Table | $\mu,\lambda_0,\theta,\theta',A,K,B$ | $\log_2s$ | $\log_2\rho$, as charged |
| --- | --- | --- | --- |
| $G$: outputs; states | 66, 216, 10, 19, 8, 138, 12 | 17.48; 17.73 | −146 |
| the same with walks | 66, 216, 10, 19, 8, 138, 12 | 18.58; 18.71 | −146 |
| batch | 67, 218, 10, 19, 8, 139, 12 | 17.32 | −146 |
| batch with inverses | 67, 218, 12, 19, 8, 137, 11 | 18.42 | −146 |
| wallet proof | 68, 219, 12, 19, 8, 137, 11 | 18.00 | −146 |
| wallet proof with inverses | 68, 219, 13, 19, 8, 136, 10 | 19.10 | −146 |
| history proof with inverses | 69, 244, 12, 18, 10, 161, 12 | 18.67 | −170 |
| graded: wallet proof | 68, 225, 12, 20, 8, 143, 11 | 18.02 | −152 |
| graded: wallet proof with inverses | 68, 225, 12, 18, 9, 143, 11 | 19.17 | −152 |
| graded: history proof with inverses | 72, 247, 12, 18, 10, 161, 12 | 18.68 | −170 |
| uncapped checks: wallet proof with inverses | 74, 249, 12, 18, 10, 161, 12 | 19.32 | −170 |

Lemma 5 asks for $Q>2^{\mu-1}$, and most of the main page's figures have [fewer steps](../../code/recursion/short-proof-tower/ladder_bits.out). We then take the least $\mu$ with $Q\le 2^{\mu}$ and keep the row's other parameters. This only lowers $s$, $\rho$ and the memory. The sum of the parts stays within $s$, because the only terms in $\mu$ that $s$ does not share belong to the last reading, and they fall too.

## 4. Loads for Theorem 3

Besides what it spends on running the attacker, the reduction of Theorem 3 spends $sc+t_1+t_2$ gates on the ledger. Making and checking proofs takes $c$ calls and $t_1$ other gates, and walking and decoding accepted proofs takes $t_2$. Section 6 of the main page adds these loads up over 50 years, under the assumptions listed there.

We take the loads from a count of the hash calls and gates in each protocol, given its sizes and caps on the sizes of its programs (Section 6 of [the supplement to graded towers](graded-proof-towers-proofs.md)). An *item* is the fact that one wallet proof proves. At 100 payments per second a block has 7,500 payments, or 15,000 items. It takes one seal with 8,192 slots, each for a payment's two items, or one top over 16 batches, and one history proof per payment. We divide these costs by the number of items, and add the cost of the smallest proof that serves 75 payments as a load per block. Calls are means, raised by a quarter. This covers their sum over the whole load, except with negligible probability, if every prover, the history prover too, caps its attempts and roots them in fresh randomness (Lemma 10 there). The seal is that of [the page on the masked seal](masked-wallet-aggregation.md). The table gives $\log_2$ of [the results](../../code/recursion/short-proof-tower-recording/loads.py), rounded up, with the load per block in parentheses.

| Load | Seal | Top | Batch | Wallet proof | History proof |
| --- | --- | --- | --- | --- | --- |
| $c$ | 15.1 (24.5) | 12.9 (24.3) | 15.1 (24.9) | 19.7 | 23.5 |
| $t_1$ | 36.6 (44.6) | 32.2 (43.5) | 36.9 (46.8) | 39.2 | 42.1 |
| $t_2$ | 33.5 (42.5) | 30.7 (41.5) | 34.2 (44.1) | 39.9 | 40.9 |
| $c$, simulated | 13.8 (23.4) | 11.3 (23.4) | | 17.0 | |
| $t_1$, simulated | 31.2 (39.8) | 27.8 (40.0) | | 32.6 | |
| $c$, graded | 15.1 (24.5) | 12.9 (24.3) | 15.6 (25.4) | 20.4 | 25.1 |
| $t_1$, graded | 36.6 (44.6) | 32.3 (43.5) | 37.0 (46.9) | 39.3 | 44.0 |
| $t_2$, graded | 33.5 (42.5) | 30.8 (41.5) | 34.5 (44.4) | 39.9 | 42.7 |

The counts are for wallet proofs that verify a history proof, and we charge them also where there is none. The history proof's hash is priced as BLAKE3. The gates $t_1$ include one check of each seal, top, batch and wallet proof, however many validators see it. One is enough, because the hash fixes the verdict on a list and a string. So we may let the real Check store its verdicts, as the box does, and a repeated check costs the reduction nothing.

The decoder behind $t_2$ [runs](../../code/shared/wallet-proof/batch/extract.out) on real batches, within the number of products that the count allows. A simulator makes no calls for masks or unopened columns. We charge it for the later trees in full and, as an estimate for sampling the messages, for a second run of the verifier. Under $G$, decoding costs at most $2^{6.8}$ times what the attacker pays, at a quarter of the textbook price, for the fewest columns that can be decoded. The main page allows $2^8$.

An attacker can increase the load by submitting proofs for validators to check. If the number of checks is not capped, each bit of the opened columns and their paths, in the shortest format, costs the attacker one gate of its original budget. Since the cost of each check has to stay bounded, we assume that validators reject any list longer than the ledger's limits on a block permit. So that a short string cannot buy a check, we also assume that they take each proof whole and uncompressed, padded if need be to the length in the first row below, and drop a shorter one unread. Rules R1 and R2 of [graded towers](graded-proof-towers.md) are of this kind. The reduction is charged for the most expensive format, with the longest such list. The entries are again $\log_2$.

| One check | Seal | Top | Batch | Wallet proof |
| --- | --- | --- | --- | --- |
| bits sent, rounded down | 18.7 | 19.0 | 21.0 | 18.2 |
| calls | 14.9 | 14.9 | 13.8 | 9.4 |
| other gates | 35.1 | 36.1 | 34.0 | 31.6 |

The main page's bound reaches 1 by a budget of about $2^{65}$ textbook Keccak-f circuits. Spent on having wallet proofs checked, that budget brings $c$ to about $2^{73.4}$. When there is no history proof, we record these calls with the last row of Section 3, on $2^{104}$ qubits. The bound then needs Lemma 4(b), where $c$ calls contribute only $\sqrt{c}$ to the search for a bad challenge.
