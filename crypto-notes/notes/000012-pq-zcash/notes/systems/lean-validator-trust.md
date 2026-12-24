# A validator in Lean, and what its safety theorem leaves to trust

We wrote a validator in Lean for the first stage of [the logged design](logged-design.md), a hash-based shielded ledger in which a signing device approves a payment by proving that it knows an AES key. (A second stage, from a scheduled height, adds a public log of merged proofs.) The validator, $V$, is a program that runs on the blocks of [our prototype chain](../../code/systems/logged-design/chain/). It reads them as bytes, tests its circuits as it loads them, and verifies the proofs. A security proof for a ledger usually takes the parser and the circuits to be right, and here they are inside the theorem.

Lean's kernel checks a reduction about this very code, for classical attackers and a random oracle. The attacker may write the chain's parameters and circuits itself, after querying the oracle, though before it sees the randomness with which $V$ tests them. If $V$ accepts a chain with inflation, a double spend or an altered payment, then rewinding the attacker produces, except with small probability, a hash collision on 255 or on 480 bits. Theft is bounded in the same way, for device keys that are never revealed and that the attacker sees only after it has picked the matrix used to commit to them, with further terms for the pseudorandomness of the hash and of AES, and for the choice of genesis. If collisions cost what they would for a random function, the first bound gives 120 bits. The second gives 114, if no attack on those pseudorandom functions beats guessing a key and the genesis is not chosen from many tries.

The same theorem is true of some bad validators, such as one that refuses every block. So it matters just as much what has to be read or tested beside it.

## The game

There are two hashes. $H$ builds commitments, nullifiers and the Merkle trees of the ledger, the wallets and the devices. It is the TurboSHAKE256 of [Bertoni et al.](https://eprint.iacr.org/2023/342), as [note 000014](../../../000014-standards/) defines it in Lean from RFC 9861. $G$ supplies the Fiat–Shamir challenges, seeds the devices' randomness, and builds the Merkle trees of the *block proof*, which vouches for the wallets' proofs in a block. We model $G$ as a programmable random oracle. It must not be built on $H$'s permutation, and our runs use BLAKE2b.

A chain is defined by a *genesis record* of parameters and by *circuit files*, which hold its constraint tables, proof programs and rules. Each upgrade begins a new *branch* with its own files. A branch has one or two *proof types*, which differ in how many *epochs* (fixed runs of blocks) of history a spend can cover. The genesis record also determines, through $G$, a matrix with which devices commit to their public keys. $V$ refuses files that name any other matrix, so files that load are always made with access to $G$.

The attacker chooses all of this, in three moves.

1. It picks the matrix, after trying at most $M$ genesis records.
2. It sees the public keys of $U$ honest devices, whose secrets are uniform. It picks a genesis record, and circuit files that name its matrix.
3. It sees the randomness of $V$'s *load tests*, which check the files. It outputs blocks, along with well-formed openings of any notes, accounts, transaction ids (txids) and *plans* (payments as laid out for approval).

From the second move on, it can have any device approve any txid. $T$ counts all queries to $G$, including those that $V$ needs and 15 for each approval.

A shielded chain shows no amounts or owners, so the attacker uses its openings to exhibit the damage. It wins if $V$ accepts blocks that do not parse, or in which one of these happens.

- **Inflation.** Distinct unspent notes are worth more than the shielded pool's public balance.
- **A double spend.** Two inputs show nullifiers of one note, or a note commitment is created twice.
- **An altered payment.** A transaction departs from an opening of its txid or plan, shares its txid with another, or is mined after it or its anchor (the state it was proved against) has expired.
- **Theft.** A note is spent although too few of its account's keys approved that txid, even if every key outside the honest $U$ counts as approving.

We call a win of the first three kinds $\mathsf{Broken}$, and of the last $\mathsf{Thf}$. Blocks that do not parse count for both.

## The theorem

A wallet's proof commits to an encoded table and opens a few of its columns. The chain keeps only the proof's digests, and the block proof shows that the rest would pass. Since the block proof commits with $G$, our collision finder can read its contents from the queries, and so sees the opened columns. To collect enough of them to decode a witness, it reruns the attacker with fresh challenges, at most $N$ times from any one query. It then lists the strings that the chain, the openings, the proofs and the witnesses feed to $H$. If no two collide, and no proof passed by luck, the ledger's accounting goes through.

Let $R$ be the mean number of reruns. Let $\mathsf{short}$ be the probability that two strings from the original run collide on 255 bits, as in a nullifier, and $\mathsf{wide}$ the probability that two from the whole list collide on 480 bits.

For theft, the proof first changes the devices in six steps, until their approvals are simulated and their public keys are uniform 47-byte strings. Such a string almost never has a 32-byte secret key, so a forged approval would prove a false statement. We write $R'$, $\mathsf{short}'$ and $\mathsf{wide}'$ for this last game, in which the finder rewinds approvals too. Let $\theta_i$ be the probability of theft after $i$ steps. Lean bounds the first, third and fifth steps itself, the third up to a term $2\sigma$, which leaves

```math
\Delta = \lvert\theta_1-\theta_2\rvert + 2\sigma + \lvert\theta_3-\theta_4\rvert + \lvert\theta_5-\theta_6\rvert.
```

Here $\sigma$ is the probability, after three steps, that a query to $G$ contains a digest made under a fresh random prefix that is never shown. Lean calls the sum `gaps`, and [`gap_games`](../../lean/systems/lean-validator-trust/Authority/GapGames.lean) writes each term as an advantage in a game on $H$ or AES alone, with a fresh 32-byte key for each challenge.

| Term | The distinguisher must tell from uniform | Challenges that it reads |
|-|-|-|
| $\lvert\theta_1-\theta_2\rvert$ | the randomness that $H$ expands from a key | at most $T/15$ |
| $\sigma$, less $T^2/2^{480}$ | $H$ of a key followed by a chosen message, on 480 bits | at most $T$ |
| $\lvert\theta_3-\theta_4\rvert$ | the same on 512 bits | at most $1{,}024\,T/15$ |
| $\lvert\theta_5-\theta_6\rvert$ | AES-256 on three fixed blocks | $U$ |

The theorem `gap_games` belongs with Theorem 1 below, since the bound alone would also hold if the first steps were defined to leak the key, by making $\Delta$ large. Each distinguisher runs the game once, with the challenges in one place of the device's code, and is defined without the keys of its own game. By the switching lemma, the last term is at most a PRP advantage at $U$ keys plus $3U/2^{128}$.

**Theorem 1 (safety of the validator).** For every classical attacker and every $N\ge1$, we have $R\le T/4$ and $`R'\le 1025\,T`$, and

```math
\Pr[\mathsf{Broken}] \le \frac{T}{2^{130}} + \frac{32(T+1)^2}{2^{256}} + \frac{1}{2^{110}} + \frac{T}{4N} + \mathsf{short} + \mathsf{wide},
```

```math
\Pr[\mathsf{Thf}] \le \frac{T}{2^{125}} + \frac{128(T+U+1)^2}{2^{256}} + \frac{1}{2^{110}} + \frac{1025\,T}{N} + \mathsf{short}' + \mathsf{wide}' + \Delta + \frac{MU}{2^{119}}.
```

The first four terms of each bound pay for a lucky challenge, a coincidence among values of $G$, bad files passing $V$'s test, and the reruns running out. For theft, the second also pays for a query that hits a device's secret. The term $MU/2^{119}$ pays for a matrix that lets a commitment to an honest key open to another key.

In Lean this is part of the clause `Bounds` of the theorem `joined`. The other clauses are conclusions too. `Few`, `Always` and `Listed` bound the finder's lists, since a long enough list would hold a collision for free. `Always` also says that transparent (public) coins are spent once, and that they and the shielded pool together stay within the subsidy. `Apart`, `Reals` and `Calls` tie the game's oracle, which has long answers, to one random function on 128-byte inputs, for attackers whose every query is one such call. `Plain` says that accepted files name the matrix that $G$ gives, so $V$ refuses a zero matrix, which would bind nothing.

The last clause, `Takes`, shows only that an acceptable payment exists. Say that a wallet *fits* if, chiefly, its amounts, fee and heights suit the first branch and proof type. The following holds for all but $2^{-110}$ of $V$'s randomness, after any setup of at most $2^{40}$ queries, none for a challenge. If $V$ accepts the empty chain, the files pass some further tests and the wallet fits, then $V$ accepts the wallet's payment with probability at least 1/2 minus the probability of a collision. This is one single-key payment without a memo, on a chain with no other. The payer in this clause hides nothing, and sends a blinding key that the prototype's reference device refuses. It computes by plain formulas, at over $2^{43}$ multiplications for its first message alone ([script](../../code/systems/lean-validator-trust/bits.py)). The block prover is only shown to exist, and may know the key.

## From a reduction to bits

Collisions of $H$ exist, and an attacker could have one written into its code. So the cost of finding them has to be a hypothesis about the attacker at hand, which Lean calls `Priced`:

```math
N\ge2^{140},\qquad \mathsf{short}\le\frac{T}{2^{127}},\qquad \mathsf{wide}\le\frac{T(1+R)}{0.7071\cdot2^{240}}.
```

Here 0.7071 stands for $1/\sqrt2$, so both bounds say that mean work $W$ finds an $n$-bit collision with probability at most $W/2^{(n-1)/2}$, where one run counts as work $T$. [The supply reduction](lean-supply-reduction.md#from-the-reduction-to-120-bits) relates this to a birthday search. For attackers that output the empty chain, open nothing and ask for no approval, both collision terms are zero, so `Priced` is a theorem once $N\ge2^{140}$ (`empty_holds`).

**Corollary 2 (120 and 114 bits).** If `Priced` holds and $T\le2^{120.2}$, then $\Pr[\mathsf{Broken}]\le1/2$. If it holds for the primed quantities, $U\le2^{100}$ and $T\le2^{114.2}$, then $\Pr[\mathsf{Thf}]\le1/2+\Delta+MU/2^{119}$.

Lean checks this too. Nearly all of each 1/2 comes from the hypothesis: rewinding does about $T^2/4$ work, which reaches half of $2^{239.5}$ near $T=2^{120.2}$. Theft needs about $2^{12}$ times as many reruns, and so loses six bits.

Lean counts queries and reruns, and its finder is the definition of a set of strings. [Proposition 3 of the supply reduction](lean-supply-reduction.md#what-the-finder-costs) turns such a finder into an algorithm. Here it is cheaper, because a block proof's trees are decoded uniquely, from the last to the first, and no list decoding is needed. [Its script](../../code/systems/lean-supply-reduction/finder_cost.py) gives $2^{57.2}$ steps per block proof, and under $2^{91}$ per run for all decoding. So $T$ may be read as the running time of all parties in their longest run, key generation included, plus $2^{91}$. This includes the time of $V$ on the attacker's files. Each approval is charged $2^{14}$ steps and each opening $2^{15}$, or eleven steps for each block that it hashes if that is more. Memory is of the same order as time. For an attacker that makes proofs, `Priced` is plausible only if $T$ bounds the cost of one run in this way. The $2^{91}$ is for the longest chains, and there [we compute](../../code/systems/lean-validator-trust/bits.py) that the two bounds under `Priced` never fall below $2^{-36}$ and $2^{-34}$.

The other two terms of the bound on theft have the following sizes, which the same script computes, along with the figures below.

- **Pseudorandomness.** Suppose that guessing one of the keys is the best attack on each game. Then $\Delta<2^{-21}$ at $T=2^{114.2}$ and $U=2^{100}$, and the 114 bits stand. This is an assumption about $H$ and AES at many keys. Let $\varepsilon$ bound the advantages at one key and time about $T$, with AES compared to a random permutation. A hybrid over the challenges, in the order in which they are first read, bounds each term by their number times $\varepsilon$, plus the terms $T^2/2^{480}$ and $3U/2^{128}$ above. At these sizes it gives $\Delta<2^{120.4}\,\varepsilon+2^{-26}$, which does not recover the $2^{-21}$. For a fixed function and $2^{256}$ keys we expect even the first output bit to have a bias near $2^{-129}$, so the hybrid gives about $2^{-9}$ at best.
- **The matrix.** A setup that tries one genesis record has $M=1$, and the term is $U/2^{119}$ (`set_bounds`). If whoever writes the record spends their work on trying records, $M$ can be as large as $T$, and with $2^{30}$ keys the bound gives at most 88 bits.

For success probability $2^{-20}$ in place of 1/2, we compute 106.8 bits for $\mathsf{Broken}$, 104.0 for $\mathsf{Thf}$ and 103.8 for either, rounded down, under `Priced` and leaving out $\Delta$ and $MU/2^{119}$. Theft as defined in [the design's written proof](logged-ledger-theorems.md) implies one of the two, provided that every approved txid comes with an opening of its whole plan. That proof gets 104.5, because it takes a maximum over rounds where Lean takes a sum.

At this probability the term $MU/2^{119}$ limits the number of keys. With $M=1$ and $\Delta$ as above, the 104.0 and 103.8 stand for $U\le2^{90}$, and from $U=2^{99}$ the term alone reaches $2^{-20}$. With $M=T$ the bound on theft gives 98.9 bits for one key, and at most 69 for $2^{30}$ keys.

## What must be read or tested

The theorems rely on Lean's kernel, its three standard axioms and the definitions of Mathlib and of note 000014, with no compiled evaluation. (The code's hash tables use one opaque library function, `mixHash`, and the theorems hold whatever it computes.) Running $V$ also trusts the Lean and C compilers, and the program that hands files and blocks to it.

That program supplies the randomness of the load tests, which the theorem takes to be $2^{26}$ uniform field elements. Ours [expands them](../../code/shared/lean-native/Oracle.lean) from a fresh 32-byte seed by BLAKE2b, on 40-byte inputs, a length that $G$ never uses. If BLAKE2b is a random oracle there too and $T$ counts these calls, this adds $T/2^{256}$. The elements are uniform and independent of the files unless a call made before the files were fixed starts with the seed. The term $1/2^{110}$ is for one draw. Over $L$ loads, by many nodes or after restarts and upgrades, bad files pass some test with probability at most $L/2^{110}$, provided that each load draws afresh after its files are fixed.

The kernel cannot check that the definitions mean what we have said. The main ones are in five files of 53 kB in all, out of 2.3 MB in the three subfolders of [the Lean folder](../../lean/systems/lean-validator-trust/) that state and prove this theorem. Its README says what to look for in each file. The code of $V$ and the device also enters $\mathsf{short}$, $\mathsf{wide}$ and $\Delta$.

One probe is to try the statement on faulty validators. Toys that ignore proofs, repeated nullifiers, approvals or a plan's fee cap violate it on small explicit chains, for which the kernel computes the values of $H$ (`mute_loses`). So does a toy that waives these checks when an answer of $G$ equals a value stored in the circuit files (`file_loses`), since the attacker can store it. Each way of altering a payment that we listed, and the repeated commitment, is also stated as a lemma of its own ([`Ways.lean`](../../lean/systems/lean-validator-trust/Witness/Ways.lean)).

Right definitions are still not enough. A validator that keeps the constants of $V$ and refuses everything satisfies every clause, since `Takes` asks nothing of one that refuses the empty chain (`none_logged`). We expect the same of one that refuses any payment after the first.

A subtler one accepts only when $G$'s answer at some point equals a constant in its code, and then checks no nullifier, proof or approval. For a random oracle that almost never happens. With BLAKE2b in the oracle's place, its author can make it happen every time. [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011) go further, with signature and encryption schemes that are secure with a random oracle and insecure under every implementation of it. Lean shows that such a validator satisfies the theorem (`lit_logged`), as does one triggered by its own randomness (`coin_logged`). Code that searched for a collision could likewise plant one in the finder's list, and make the bounds vacuous.

What separates $V$ from these is [testing](../../code/systems/lean-validator-trust/) and reading. Our prototype is that of Appendix B of [the logged design](logged-design.md). Its byte format, which $V$ shares, differs from the written proof's.

| Claim | Evidence |
|-|-|
| $V$ accepts honest blocks | Its verdicts matched those of the prototype's two validators on 13,824 blocks of the first stage, holding 1,125 block proofs, and on 25,652 altered blocks, about a third of which reach the block proof. These chains had at most 109 nullifiers per epoch, and one further chain had 1,222. |
| `Takes` is not vacuous | The files of all 36 test chains pass, and a wallet fits on each. |
| The theorem's notes, accounts and plans are the wallets' | They agree on 13 chains, four of which cross to another branch and proof type, and on each the unspent notes sum to the pool's balance. |
| The theorem's device proves as the prototype's does | Their approvals agree byte for byte in 81 trials. |
| $V$ holds no value of $G$ | The verdicts also matched on 5,119 blocks made with $G$ salted after the code was fixed. [Eight places](../../code/systems/lean-validator-trust/scan.out) in the code read $G$, and on our reading none waives a test. Files are run only as circuits. The code's tables of constants are fixed by stated rules or by the proofs that use them, which leaves no room for a value of $G$. The exception is [`ApprovalRefRows.more`](../../lean/systems/lean-validator-trust/Authority/ApprovalTables/ApprovalReference.lean), a list of constraints that no proof uses. Its only large constants are seven 64-bit words of tags and padding for $H$, and $V$ compares it with nothing but the circuit files. |
| No code searches for collisions | [A scan](../../lean/systems/lean-validator-trust/CodeScan/ScanRun.lean) finds no use of the axiom of choice and no partial, opaque or unsafe definition in the code, and shows that the tests of columns reach neither hash, in our forms or in those of [note 000014](../../../000014-standards/). The two retry loops end on answers of $G$. The worst running time on malicious files is open. |

## Where the theorem stops

**Whoever writes the genesis record sets the rules.** $V$ loads any subsidy, in any branch, so a user must compare the record that $V$ reports with the one intended. That the digest naming a branch binds the record's numbers is proved for the extended validator of [the further theorems](validator-further-theorems.md) only. The bounds are averages over $G$, and say nothing about the bytes of any one chain.

**The load tests do not check everything.** They miss the removal of any of [219 constraints](../../code/systems/validator-further-theorems/), those of the design's condition 6, which encrypts part of the witness under the prover's own key. We also made files that pass although no payment can satisfy them beyond the first branch and proof type.

**Transparent coins count only in total.** When they are deposited into the shielded pool, a missing approval or signature, or a changed payee, does not count as a win.

**The device is only its prover.** Its seed, parser, checks, screen and firmware are outside the model, as are physical attacks. An approval counts as consent to spend any of the key's notes under that txid. Keys that are revealed, used elsewhere or made before the matrix are not covered. One case follows on paper: the attacker has keys revealed as it goes, and steals from an account whose one key is never revealed. We guess the victim, run the other devices as part of the attacker, and stop if the guessed key is asked for. This multiplies the bound for one key by the number of keys. Under the same hypotheses for the new attacker and with $M=1$, we compute 93 bits among $2^{30}$ keys. With the $2^{91}$ above, this bound never falls below $2^{-4}$. Theorem A(d) of [the written proof](logged-ledger-theorems.md) also treats shared accounts.

**$`V`$ is a checker, and would not serve as a node.** It starts from an empty state, cannot undo a block, and takes new files only by replaying the chain. It is 47 to 439 times slower than the second of the prototype's two validators, which has no load tests. A full block needs a stack of over 128 MB. It parses a block before testing its size, so a junk block of 50 MB takes up to 9.1 GB of memory before it is refused. It keeps the chain's timing fixed and checks the first stage only. A genesis record that schedules the second stage does not load, and with the schedule left out, $V$ refuses the last block before the scheduled height.

**The theorem is about safety.** It says nothing of privacy, forks, pruned nodes, the maturity of transparent coins, fees below a plan's cap, or value that nobody can open. Nor does it say that owners can find their notes and go on spending them. [Further Lean theorems](validator-further-theorems.md) take up several of these limits, some on an extended validator. Outside Lean, Section S9 of [the supplement on the two stages](logged-ledger-theorems-stages.md) sketches a quantum bound.

## Two neighboring theorems

Since $V$ insists on the matrix that $G$ gives, files fixed before $G$ almost never load (`fixed_game`), and Theorem 1 says nothing useful about them. Two other Lean theorems, each with its own validator that takes the matrix as given, are about such files. They are `supply`, [the supply reduction](lean-supply-reduction.md), and `spends`, a variant with devices.

| Theorem | Circuit files | Chain | Covers | Error of the load test |
|-|-|-|-|-|
| `supply` | fixed before $G$ | one branch, one proof type | inflation, double spends, totals | $2^{-120}$ |
| `spends` | fixed before $G$ | one branch, one proof type | also altered payments and theft | $2^{-120}$ |
| `joined` | chosen with access to $G$ | several branches, up to two types each | also one honest payment | $2^{-110}$ |

The theft bound of `spends` carries $\Delta$ as well, with its own `gap_games`. In place of $MU/2^{119}$ it has the probability that the given matrix fails to bind, which is bounded only on average over matrices, as in Lemma 2 of [the written proof](logged-ledger-theorems.md).
