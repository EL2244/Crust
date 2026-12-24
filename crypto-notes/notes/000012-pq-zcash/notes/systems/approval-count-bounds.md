# Signing without a counter: the logged design's bounds after $2^{64}$ approvals

A hash-based signature scheme comes with a limit on how often a key may sign, which for SLH-DSA is $2^{64}$. But we want [signing devices that hold only a seed](../../goals.md). Such a device may be cloned or restored from a backup, so it cannot count its signatures.

[The logged design](logged-design.md) is our shielded ledger in which validators derive every proof's challenges from digests on chain. It runs in two stages, of which the second lets anyone merge proofs. On each *approval*, the user's consent to a payment, its device replies with a small zero-knowledge proof that it knows an AES key. Nothing gets used up, so one would hope that the number of approvals does not matter. We test that hope at $2^{64}$ approvals in all, on one key or many. This is generous: $2^{30}$ devices that approve every 3.2 seconds for 80 years make only $2^{59.6}$.

The number does come back, because a reduction has to run the honest parties along with the attacker. How much that matters depends on the bound.

- **Against classical counterfeiters and thieves, it hardly matters.** With ideal oracles, the first stage's bound on supply integrity, which says that no value is created, still gives 120 bits. Its bound on theft from victims fixed in advance still gives 114. Both give 111 in the second stage.
- **Against quantum attackers, it matters a lot.** Our bound covers the first stage, with victims fixed in advance and devices called classically. If the devices' time is counted, it is vacuous from $2^{61}$ approvals. We sketch a finer analysis. At $2^{64}$ approvals of up to 16 actions each, and with an ideal hash, it gives 63 bits for supply integrity and 59 or 60 for theft if only queries to hashes and ciphers are counted, or 50 to 52 if time is.
- **For privacy, the count meets the wallet's random values.** These have 16 bytes, and begin to repeat after $2^{64}$ draws. Widening them to 30 bytes adds 28 bytes to a typical payment with memos. If every published wallet format uses these widths, the birthday terms of our privacy bound, whose proof is a sketch, can then count the draws as ordinary work.

The first two results change only the analysis, and cost the design nothing. The programs behind the figures are described in [the code folder](../../code/systems/approval-count-bounds/README.md).

## What an approval costs a reduction

We start from [the ledger's theorems](logged-ledger-theorems.md): Theorem A on safety, Theorem B on privacy, and Theorem M, which extracts witnesses from merged proofs. We use their notation and [their assumptions](logged-design-premises.md). Among these are correct circuits, genesis parameters that were tried only once, and ideal random oracles $G$ and $G'$. The latter serves *block proofs*, which vouch for a block's payments. The second stage's rules are fixed before genesis and keep the ledger's timing (Lemma S6.4(a) of [the supplement on pruning](logged-ledger-theorems-pruning.md)).

The bounds are functions of $T$, the total work of all parties. Every call to a device counts, even one that it refuses. There are two ways to price an approval.

*In calls*, we count only evaluations of hashes and ciphers. Making an approval proof [takes 4,588 calls](../../code/systems/logged-design/chain/approval/test.out) to the ledger's hash $H$, and with [the device's tests of the request](../../code/systems/approval-count-bounds/request_calls.py) that comes to $2^{12.3}$. *Timed*, we count all work, in [steps of one such call or as much other work](../quantum-proofs/quantum-ledger-reductions-segments.md). We convert by time, at [$2^{25.7}$ steps to a core-second](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out). On an x86 core the proof [takes 4 ms](../../code/systems/approval-count-bounds/steps.cpp), so an approval comes to $2^{18}$ steps. So $2^{64}$ approvals add $2^{76}$ to $T$ in calls, or $2^{82}$ timed.

By comparison, [we estimate](../../code/systems/approval-count-bounds/honest_work.py) the honest work behind a full chain at $2^{68}$, leaving out mining and wallets' scans for their payments. Most of it is the reduction's own reading of up to $2^{31}$ block proofs, at $2^{67.4}$ field products. Proving and checking the chain's payments takes under $2^{65}$ steps.

These prices, and our classical figures for safety, are for the devices' work on short requests of two or three *actions*, each an input and an output. The device tests every action, so a longer request costs more.

We report two things about a bound. Its *bits* are the $\log_2$ of the attacker's own work at which it reaches 1/2, or some smaller probability that we name. Its *floor* is its value when the attacker does next to nothing, which is where honest work shows first. Bits are rounded down, and floors are given to within a factor of two.

## Classical attackers

No term of Theorem A counts approvals. Its proof simulates those of the victims, runs the others, and never extracts a witness from any. They enter only through $T$, and adding $2^{82}$ to an attacker's $2^{114}$ changes nothing that we can see.

The floor does move. At these values of $T$, the bound on theft is about $T\cdot 2^{-125}$, mostly because any query might draw a lucky challenge for a forged approval proof. So the timed approvals raise its floor from $2^{-57}$ to $2^{-43}$. For supply integrity in the first stage, the floor goes from $2^{-59}$ to $2^{-45}$.

That is harmless until the thief may choose its victim as it goes. Theorem A(d) handles such a thief by guessing the victim. Among $2^{30}$ *solo* accounts, which have one key each, the guess multiplies most of the bound by $2^{30}$, and the floor becomes $2^{-13}$. We can then no longer show that even an idle attacker succeeds with probability below $2^{-20}$. That guarantee is lost at about $2^{57}$ approvals timed, or $2^{63}$ in calls.

But the bound is being too cautious. It charges every step of an honest device as an attempt at a forgery, though only a query for a challenge can be one. An approval proof makes three of those. So we count them separately, as the last clause of Theorem M allows. A query $q_i$ asks for the challenge of round $i$. It is used if $b_i$ grinding bits of the answer are zero, and it then incurs that round's *charge*, which is its soundness error plus terms for collisions.

**Lemma 1 ($Q$ for $T$).** Let $Q$ be the mean number of queries $q_i$ that Theorem M's game samples, as opposed to programs. Let $Q'$ be the number of queries to $G'$, and $`\varepsilon_{\mathrm{s}}`$ the block proofs' error per query. The last term of $\varepsilon_M$, which is $`T\max(\varepsilon_{\mathrm{s}},\,2^{-b_i}\cdot\text{charge})`$, may be replaced by

```math
\varepsilon_{\mathrm{s}}\,\mathbb{E}Q'+Q\max\big(2^{-b_i}\cdot\text{charge}\big).
```

The charges themselves still depend on $T$. In Theorem A, the mean is taken in the last game of the proof. There the sampled $q_i$ are those of the attacker, the hosts and the mergers, with all their tries at nonces, those that a validator or another honest party is the first to ask, on digests posted without them, which we count as the attacker's work, those of the game's own provers, which complete an approved payment in the event Frz (a frozen note), and three for each new reply of a device whose key is not simulated.

*Proof.* The factor $T$ comes from Lemma 2 of [the analysis of merging](../recursion/merging-cutting-proofs.md), which counts all queries to $G$. But its proof charges only the points at which the extractor may rewind. These are new sampled queries $q_i$, and the argument holds in the mean. The block proofs' error is paid once, on the run that is not rewound. Theorem A applies Theorem M to its last game, in which the simulated devices program their queries. ∎

A simulated approval proof adds nothing to $Q$, and a real one adds three. A full chain's honest provers add about $2^{60}$, mostly by grinding, and we allow $2^{62}$. That gives $Q=2^{65.7}$ at $2^{64}$ approvals. We put block provers' share of $Q'$ at $2^{68}$, with $`\varepsilon_{\mathrm{s}}=2^{-133}`$. The floor for a solo victim of the thief's choice falls back to $2^{-29}$.

The table gives the bits at probability 1/2, and in parentheses at $2^{-20}$. The work is timed, and a dash means that the floor is already higher than that probability.

| Bound | A full chain | With $2^{64}$ approvals | The same, by Lemma 1 | With $2^{64}$ whole payments |
| --- | --- | --- | --- | --- |
| Supply integrity, first stage | 120 (106) | 120 (106) | 120 (106) | 120 (106) |
| Theft from fixed victims, first stage | 114 (104) | 114 (104) | 114 (104) | 114 (104) |
| Either of these, second stage | 111 (101) | 111 (101) | 111 (101) | 111 (101) |
| Theft from any of $2^{30}$ solo accounts | 94 (75) | 94 (–) | 94 (75) | 94 (–) |
| From any of $2^{26}$ 9-of-16 accounts, at 1/2 | 84 | 84 | 84 | – |
| From any of $2^{30}$ such accounts, at 1/2 | 80 | – | 80 | – |

[We compute these figures](../../code/systems/approval-count-bounds/tables.py) for $2^{30}$ keys, with the terms for the PRF and AES at the values that ideal primitives would give. Collisions of $H$ are priced at their generic cost of $2^{127.5}$ on 255 bits and $2^{240}$ on 60 bytes, and we use the latter for wider digests too. The first row uses Lemma S9.2 of [the supplement on the two stages](logged-ledger-theorems-stages.md), and does not need Lemma 1. Building the oracles from BLAKE2b, in an ideal model of its cipher, costs up to two bits (Section S5 of [the supplement on soundness](logged-ledger-theorems-soundness.md)).

The column for Lemma 1 also holds if we add the scans for a billion accounts. An account tries eight KEM keys on each memo part, at $2^{11}$ steps a trial. That comes to $2^{78}$ steps for forty years of full blocks of reference payments, and $2^{83}$ for a chain filled to its caps. The last column, which also uses the lemma, shows where it stops helping. If every approval also gets a *wallet proof* that the payment is valid, then $T=2^{89}$, and each of these grinds through about $2^{21}$ queries that really do ask for challenges.

Theorem A also bounds the probability that a payee cannot find an output, and there the approvals can matter. That bound has a further term for the KEM's failure rate, taken at the worst parameter set in any published wallet format. FIPS 203 estimates the rates of ML-KEM-512, -768 and -1024 at $2^{-138.8}$, $2^{-164.8}$ and $2^{-174.8}$. With only solo accounts, the term is $2^{33}T$ times the rate, so the timed approvals give it floors of $2^{-23.8}$, $2^{-49.8}$ and $2^{-59.8}$.

With shared accounts it is $T^2$ times the rate, and Lemma 1 does not help. On ML-KEM-1024 this term allows only 86 bits, and the timed approvals raise its floor from $2^{-38.8}$ to $2^{-10.8}$. On the two smaller sets, they alone take it past 1/2.

These floors are for the term's form in $T$. Theorem A also has [a form](logged-ledger-theorems.md#9-figures-and-prototype) that counts only the queries for KEM keys and encapsulations. An approval asks for no key pair, and for at most one encapsulation for each output but the change. So with $2^{33}$ key pairs and $2^{65}$ encapsulations, that form [starts](../../code/systems/approval-count-bounds/kem.py) at $2^{-40.8}$, $2^{-66.8}$ and $2^{-76.8}$, for solo and shared accounts alike. With shared accounts it gives 68, 81 and 86 bits.

The attacker chooses the requests, and the design allows up to 4,095 actions in one. At that length we estimate an approval at $2^{19.2}$ calls or $2^{24}$ steps, so the timed approvals add $2^{88}$ in place of $2^{82}$. In the table's column for $2^{64}$ approvals, the first three rows stay as they are, and so does the whole column for Lemma 1. Without the lemma, the floor for theft from fixed victims rises to $2^{-37}$, and the bound for $2^{26}$ 9-of-16 accounts becomes vacuous. With shared accounts, the KEM's term in $T$ passes 1/2 even on ML-KEM-1024. The form that counts queries does not: with $2^{76}$ encapsulations it starts at $2^{-29.8}$, $2^{-55.8}$ and $2^{-65.8}$ for the three sets.

### Beyond $2^{64}$ in all

SLH-DSA's limit applies to each key. To match it we need $2^{64}$ approvals on each of $2^{30}$ keys, and their work begins to rival the attacker's. It helps that the reduction simulates the victims' approval proofs, and that simulating can be cheaper than proving.

An approval proof commits to 1,024 columns in a Merkle tree and opens 37 of them. Nearly all of the prover's hashing goes into parts of the tree that nobody sees. A simulator can draw the roots of those parts at random, and then it hashes only what the verifier does.

**Lemma 2 (cheap replies).** At the cost of four more PRF terms, the simulator in Theorem A can answer each approval that it simulates, those of the keys in $\mathcal{K}$ whose seeds are never revealed, with the verifier's 351 calls to $H$, plus the tests of the request and any signatures for the transparent pool (Zcash's public coins). The eight PRF terms and $T^22^{2-8d}$ keep the real time. The other terms of Theorem A(b) are evaluated at the shorter time.

*Proof.* We add four hops between the second and the third of Theorem A's proof. The second simulates each approval proof once, draws its challenges first, and makes the hashes of unopened columns uniform. The tree has four layers of nodes, of which the highest is the 64 subroots that $cr$ hashes. Call a node *hidden* if no opened column lies below it. A reply shows the siblings of the opened paths and the subroots. The children of a hidden node are neither, so they are never shown.

For $k=1,\ldots,4$, replace each hidden node of height $k$ by a uniform value. Its left child is by then uniform, and is read only as the prefix of this one call, so the hop costs one PRF term. The calls that remain are the verifier's. The third hop, Theorem M and the finders for the excepted events all run this last game. The first hop's share of $T^22^{-254}$ counts only queries to $G$, against seeds and the keys $tn$ of the provers' tapes. An approval proof makes [46 one-block calls](../../code/systems/logged-design/chain/approval/test.out) to $G$ and needs at most one new $tn$, which is less than the 351 calls that we charge, so this share too is bounded at the shorter time. ∎

The 64 strata from which columns are opened are the subtrees below the subroots. So the 37 paths are disjoint, every sibling that is shown is hidden in this sense or an unopened column, and 812 nodes are replaced. The proof's wire form leaves out what the verifier recomputes, so the simulated reply is simply the commitment $rk$ among uniform bytes (*Simulation* in Section S3 of the supplement on soundness). [Our simulator](../../code/systems/approval-count-bounds/steps.cpp) draws these and the challenges, and unpacks the reply as the verifier does to get the three digests. It takes 0.24 ms, and with the tests of a short request we charge $2^{9.5}$ calls or $2^{15}$ steps. For our [shorter replies](../signing/shorter-device-replies.md), which have no strata, the same argument takes five layers.

With both lemmas we can go as far as dropping the count altogether, and giving the attacker a free approval for each unit of its own work. Here are the bits for theft from fixed victims, when all the approvals are theirs:

| Approvals | First stage, in calls | Timed | Second stage, in calls | Timed |
| --- | --- | --- | --- | --- |
| $2^{64}$ on each of $2^{30}$ keys | 114 (104) | 114 (–) | 111 (99) | 110 (–) |
| One per unit of the attacker's work | 109 (97) | 106 (91) | 106 (96) | 103 (91) |

These figures again take requests of two or three actions. Lemma 1 alone, which covers approvals on any seeds, gives 104 (88) and 101 (88) for the timed entries of the second row, and without either lemma they are 96 (86) and 93 (83). For a victim of the thief's choice, the bound is vacuous at $2^{64}$ approvals per key, since only the guessed key is simulated.

Two other counts remain. Each key adds $2^{-119}$ to the bound on theft. So a new key at each of $2^{64}$ approvals would add $2^{-55}$, and would leave far too many victims to guess among. And the device signs with SLH-DSA when it spends from the transparent pool. There the limit of $2^{64}$ signatures per key is still an assumption, and our figures leave out the work of those signatures.

## Quantum attackers: a sketch

Theorem S9.6 of the supplement on the two stages bounds a quantum attacker who calls devices classically. It covers only the first stage, with victims fixed in advance. We keep its hypotheses. Its clause on theft and most of our changes are sketches, and the figures here are what they would give on estimated running times.

The theorem allows the attacker about $2^{63}$ queries, so honest work of $2^{82}$ is no longer lost in the attacker's. It dominates. Worse, the number of queries is cubed in quantum bounds on collisions. One term of the theorem is $`2^{19}Q^3\,2^{-256}`$, where $Q$ now counts every step that might query an oracle. If each step of a device is counted there, this term alone reaches 1/2 at about $2^{61}$ approvals.

Again the bound treats the device as an accomplice, and this time as a quantum one. Three observations take most of its work back out. [Appendix A](#appendix-a-further-lemmas) turns them into lemmas.

**Most honest calls are irrelevant to any one term.** Each call to $H$ carries a tag that says what it is for. If $H$ is a random function, calls under one tag say nothing about another. So a term for collisions among column hashes need count only the honest calls that hash columns, and a simulated approval proof makes just 37 of those. The oracles can be divided in the same way. The term above concerns block proofs, whose oracle a device never queries, so approvals drop out of it altogether (Lemmas 0, 3 and 4).

**Honest calls are classical.** A program with $t$ quantum queries can find a collision on $s$ bits with probability about $`t^3\,2^{-s}`$. If only $x$ of its queries are in superposition, and it queries the two colliding inputs classically, the probability is at most $`18(2x+\sqrt{t})^2\,t\,2^{-s}`$. For $s=255$, $t=2^{85}$ and $x=2^{60}$, the first is 1 and the second is about $2^{-44}$ (Lemma 6). This helps the reductions that run the game once. Those that rewind it run the honest parties in superposition too, and still pay for all of $t$.

**The simulator's points are hard to guess.** To simulate an approval proof, the reduction programs the oracle at a point that contains a digest made under a fresh key. The attacker might notice if it had asked about that point before. The theorem bounds this through the security of $H$ as a PRF, which weakens with all the work done. For an ideal $H$ we can count directly, since very few keys give any one digest (Lemma 5).

### Three ways to count

The theorem reduces safety to finding collisions of $H$ and to breaking its *collapsing* property, which is [Unruh's](https://eprint.iacr.org/2015/361) quantum strengthening of collision resistance. To get figures, we put in the advantages that the reductions would have against an ideal hash, and likewise for the PRF and AES. That is a heuristic, since circuits compute $H$ and AES and so neither can be an oracle. We report the worst of [four bounds for the hash](../quantum-proofs/flat-ledger-quantum-variants.md), two for a random function and two for an ideal sponge.

The advantages depend on how long the reductions run, which we measure in three ways.

- *Timed.* All work counts, and a reduction that rewinds the game repeats all of it. As in Theorem S9.6, the reductions keep their dictionaries and garbage in quantum-addressable memory, which [takes](../../code/systems/approval-count-bounds/honest_work.py) about $2^{93}$ qubits at $2^{64}$ approvals. On plain circuits the ideal values would exceed 1.
- *Clocked.* All work counts, but every party's steps and state lie in such memory too. A reduction can then rewind a short segment of the game at a time, which makes it much faster (Lemma 7).
- *In calls.* Time is free. The attacker makes up to $q$ queries to each of $H$, the oracles and AES, and honest calls are counted by tag, as estimated in [Appendix B](#appendix-b-honest-calls-by-tag).

The table gives $\log_2 q$ where the bound reaches 1/2, $2^{-10}$ and $2^{-20}$, [as we compute it](../../code/systems/approval-count-bounds/quantum_table.py). A dash means that the bound is past that probability at $2^{30}$ queries. For supply integrity the attacker knows every seed. For theft, it matters whether the approving devices' seeds stay secret, because then their replies are cheap to simulate. The last column is the highest of the three floors.

| Count | Honest load | Supply integrity | Theft, approving seeds secret | Theft, any approving seeds | Floor |
| --- | --- | --- | --- | --- | --- |
| Theorem S9.6, timed | $2^{44}$ approvals | 63, 56, 45 | 60, 55, 45 | 60, 55, 45 | $2^{-31}$ |
| Timed | $2^{64}$ approvals | 50, 39, – | 52, 41, – | 50, 39, – | $2^{-16}$ |
| Clocked | $2^{64}$ approvals | 63, 58, – | 61, 56, – | 61, 56, – | $2^{-16}$ |
| **In calls** | $2^{64}$ approvals | **63, 57, 46** | **60, 54, 46** | **59, 53, 42** | $2^{-29}$ |
| In calls | The same, on a busy network | 62, 56, 46 | 59, 52, 44 | 59, 52, 42 | $2^{-28}$ |
| In calls | $2^{64}$ whole payments | 53, 42, – | 52, 42, – | 52, 42, – | $2^{-11}$ |
| Timed | $2^{64}$ whole payments | 43, –, – | 43, –, – | 43, –, – | $2^{-2}$ |

Counted in calls, then, $2^{64}$ approvals leave us about where the original theorem stood with $2^{44}$. Timed, they cost 8 to 13 bits at probability 1/2, and leave no figure at $2^{-20}$. The busy network has $2^{30}$ accounts scanning a full chain, and 16 times as much proving as is ever mined. Scans weigh on the timed figures too: $2^{83}$ steps of them, on top of the approvals, leave 49 bits.

Whole payments have two actions, and in the other rows for $2^{64}$ a request has at most 16 actions and 1 kB of transparent data. At about 2,100 actions, roughly half the most that the design allows, we get 60 bits for supply integrity and 56 for theft in calls, or 45 timed. No row counts mining or KEM failures.

The count cannot be dropped here as it was classically. Even in calls, the bound on theft is vacuous from $2^{80}$ approvals, well short of $2^{64}$ on each of $2^{30}$ keys.

### From oracles to a real hash

The design builds its oracles from chains of one-block BLAKE2b calls. Lemma 0 carries the quantum bound down to the single call, which it treats as a random oracle. Against classical attackers we can go one step further, to BLAKE2b's cipher, and [a quantum proof of that step](hash-modes.md) is an open problem.

[Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) prove such a step for sponges, and Theorem 1 of [our page on it](../quantum-proofs/sponge-quantum-indifferentiability.md) sharpens the bound. We expect the figures in calls to survive if the oracles are built from a sponge with a permutation of its own, though the timed figures would be much lower.

## Privacy: wider random values

A wallet with no state cannot number its payments or its addresses, so it tells them apart with random bytes. Each *plan*, a payment laid out for approval, gets 16 bytes $r$, which the ledger's theorems call $iv$. Each address gets a 16-byte *locator* $\mathsf{lb}$. Both travel in the payment's memo, which has one *part* for each output, and a wallet that finds them there can derive its keys again.

Here the count is more than an artifact of the proof. If two plans of one account draw the same $r$, it shows on chain, and their records of what was sent are encrypted under the same pad. Theorem B has two birthday terms for accidents of this sort, $`N_c^2\,2^{-127}`$ and $`N_c^2\,2^{-128}`$, where $N_c$ counts plans, parts, addresses and the like. A full chain has $N_c=2^{40}$. The bound passes $2^{-20}$ near $N_c=2^{53}$, and is vacuous near $2^{63}$.

We therefore try both values at 30 bytes. Memos are outside consensus, so only wallets and devices change:

- A payee's part masks $\mathsf{lb}\Vert 0^3$, the locator and three zero bytes, with a pad of 33 bytes.
- Part 0, which is for the payer, splits $r$ into $r_1$ of 14 bytes and $r_2$ of 16. It holds $r_1$, the records of what was sent, the masked change $w$, and $r_2$, in that order.
- The pad of $w$ is derived from $\psi\Vert r_2$, where $\psi$ is the 32-byte value that ties an output to the payment that made it. Everything else uses the whole of $r$.

[Our prototype](logged-design.md) uses these widths.

A wider value still has a birthday bound, but now we can fold it into the bound on work. Nobody makes a plan or an address for free. If each costs at least 16 units of work, there are at most $T/16$ of them, and so at most $T^2/2^9$ pairs that might repeat. A posted part costs much more, since every account tries it under eight KEM keys. Putting a price on each event in this way leaves birthday terms in $T$ alone.

**Statement (Theorem B with 30-byte values).** Let every published wallet format use these widths. As in Theorem B, let $U$ bound the number of keys and the number of pairs of an account and a format. Let $T$ cover all work, and also the sum of these charges:

- 16 for each plan or address;
- 1 for each address string given to a wallet;
- $2^{10}$ for each *group* proved, a group being the two actions that one wallet proof covers;
- $U$ for each note minted by a miner;
- $8U$ for each part posted on any fork.

Then in Theorem B the term $`N_c^2\,2^{-127}`$ becomes $`T^2\,2^{-248}`$, the term $`N_c^2\,2^{-128}`$ becomes $`T\,2^{-132}+T^2\,2^{-246}`$, and $N_g$ counts only the groups that are proved.

Lemma 8 does the counting. The rest is the proof of Theorem B, which is a sketch for classical attackers. It reaches the second stage under the assumptions in Section I.7 of [the page on its last step](../zero-knowledge/privacy-theorem-last-step.md).

[Evaluating the bound](../../code/systems/approval-count-bounds/coin_widths.py) for $U=2^{30}$, as in the classical section and without the KEM's terms, gives these bits of charged work:

| Width of $r$ and $\mathsf{lb}$ | Bytes added to a two-action payment | First stage | Second stage |
| --- | --- | --- | --- |
| 16 bytes | 0 | 66 (56) | 66 (56) |
| 24 bytes | 16 | 98 (88) | 98 (88) |
| **30 bytes** | 28 | **114 (104)** | **111 (101)** |

At 30 bytes, privacy gets the same figures as theft, and loses one bit if the oracles are built from BLAKE2b. Narrower values get these figures too, [under a cap on the count](../../code/systems/approval-count-bounds/plans.py): 16 bytes on one full chain, and 24 bytes at $2^{64}$ plans. What the widening buys is the removal of that cap from the birthday terms. A width of 29 would do for this table, but would cost the first stage one bit if digests wider than 60 bytes were credited with their full collision resistance.

The floor is $2^{-52}$ for one full chain, where a posted part is charged $2^{33}$, or $2^{-41}$ if we time its trial decryptions at $2^{44}$ steps. It is $2^{-35}$ with $2^{64}$ whole payments that are never posted. If they are all posted on forks it is $2^{-26}$, and timed it is $2^{-11}$ in the first stage and $2^{-4}$ in the second.

### What it costs

Each action and each address string grows by 14 bytes. With ML-KEM-1024, the memo of a two-action payment then [adds 1,730 bytes](../../code/systems/approval-count-bounds/lengths.py) in place of 1,702. With ML-KEM-768 it adds 1,250, and with ML-KEM-512 it adds 930. These are [the on-chain bytes](../../code/systems/approval-count-bounds/kept_bytes.py) of the whole payment, with its memo under ML-KEM-1024:

| Payments per block | First stage | Second stage |
| --- | --- | --- |
| 910 | 2,676 | 2,632–2,760 |
| 75 | 3,345 | 2,960–3,083 |

The second stage ranges from one party merging the whole block to a separate one for every four payments.

### What is still counted

The KEM's terms are multiplied by $8UN_c$ or more, which is $2^{99}$ at $2^{64}$ plans, since their parts and addresses bring $N_c$ to $2^{66}$. For decryption failures, the FIPS 203 rates then give $2^{-39.8}$, $2^{-65.8}$ and $2^{-75.8}$ with ML-KEM-512, -768 and -1024.

The KEM's other terms stay assumptions, and the count makes them much stronger. Read each of its three advantages as $T/2^{\lambda}$, as [Section 7](logged-ledger-theorems.md#7-privacy) of the ledger's theorems does. Times $2^{99}$, they [reach 1/2](../../code/systems/approval-count-bounds/kem.py) at $\log_2T=\lambda-101.6$. That is 26, 90 and 154 bits for the key searches that define the three sets' categories, and 80 at the core-SVP estimate for ML-KEM-768. The approvals themselves take $2^{82}$ steps, and whole payments $2^{89}$, so only ML-KEM-1024 leaves much room. The bounds on IND-CCA security cited in S10 of [the supplement on the two stages](logged-ledger-theorems-stages.md) charge the failure rate at least once for each hash query, and leave at most 74 bits even there. With no cap on the count, the charges allow $N_c=T/16$, and the three categories give at most 48, 80 and 112 bits, below the first stage's 114.

The AES term is paid once for each group and each key. The charge for posted parts grows with the number of keys, and on a full chain the table's figures for 30 bytes hold up to $2^{57}$ keys, or $2^{45}$ timed.

Miners are paid at *handles*, short addresses whose random value stays at 12 bytes. Among $N$ handles, two repeat with probability at most $`N^2\,2^{-97}`$. A repeat shows whether two payouts go to the same account, but loses no funds. The corollary to Theorem B has a term for it. Widening handles to 30 bytes would cost 18 bytes per minted note, and has to be decided at genesis.

Finally, a wallet that restores from its seed must scan under every format ever published. So publishing one with shorter values brings its birthday terms back for good.

## Appendix A. Further lemmas

Lemmas 0 and 3 to 7 adapt [our quantum reductions for a ledger](../quantum-proofs/quantum-ledger-reductions.md), which we call *the reductions*. Each uses the notation of the proof that it adapts, and $p_0=2^{-256}$. Of the reductions' supplements, we need S1 on [the clock](../quantum-proofs/quantum-ledger-reductions-segments.md), S4 and S12 on [faster rewinding and classical queries](../quantum-proofs/quantum-ledger-reductions-options.md), S14 and Theorems K1 to K3 on [one parameter set](../quantum-proofs/quantum-ledger-reductions-set.md), and S18 on [counting by tag](../quantum-proofs/quantum-ledger-reductions-memos.md). Section S9 of [the supplement on the two stages](logged-ledger-theorems-stages.md) carries all this to the logged design.

We also use Lemma P1 and Proposition V of [the quantum analysis of privacy](../quantum-proofs/quantum-ledger-privacy.md). Lemma P1 is a one-way-to-hiding bound. If two oracles differ only on a hidden set that contains each point with probability at most $\delta$, then $Q$ queries in $d$ layers tell them apart with advantage at most $4dQ\delta$.

### Oracles made of one-block calls

The reductions keep the oracle's answers in two kinds of register. A *challenge cell* holds the challenge at a Fiat–Shamir query, or *point*, and is what rewinding redraws. *Name cells* hold digests, and form a [compressed oracle](https://eprint.iacr.org/2018/276) in Zhandry's sense, a database in which a digest can be looked up to find its preimage. Starting from a point, a *reading* Rd follows such lookups down to the statement and its history, $Z$. A new query can disturb the reading by hitting a value that it looks up. So each query declares a *place* as part of its tag, and a lookup searches only the queries with one given place. The bounds then depend on the most lookups $\Gamma$ at any one place.

There a query of any length is one call. Here $G$ is a chain of calls to a one-block function $R$, as in Section S5 of [the supplement on soundness](logged-ledger-theorems-soundness.md). Each call takes a 40-byte *chaining value* from the one before, and has a *letter* that names its oracle. Points have a letter of their own, 4.

**Lemma 0 (the chain of one-block calls).** Let $R$ be a quantum random oracle, and let the block proofs' single calls go to another. Let long inputs carry no places, and let $Q$ count one-block calls.

- (a) Sections 3 and 4 of the reductions, S4, S14.3, Theorems K1 to K3 and the bound Search of S9 hold with $\Gamma=6.1$ for Rd, and with $1.01p_0$ in place of $p_0$ in Lemma 2 of the reductions. Where Search bounds the event Stop, that an honest prover gets stuck, it costs $2\varepsilon_Z$ more.
- (b) The steps that use Lemma P1 on $N_G$ hidden keys hold with $`32N_Gp_0+T\,2^{-290}`$ in place of $N_Gp_0$, and with $`29Q^3\,2^{-320}`$ added. Each key must either stand first in the input, behind a header fixed by the query's role and arity, or lie whole in one call at a fixed offset from the end.
- (c) Hop (3) of Proposition V, which programs the challenges of $N_R$ simulated proofs, holds for proofs of $r$ rounds with $rN_R$ in place of $N_R$ and $`r\,2^{-240}`$ in place of $2^{-8d}$. We add $`2^7\sqrt{T}\,2^{-160}`$ to $\sqrt{\delta_1}$, and $`Col_{8d}`$ to the bound. Here $d=60$ is a digest's width in bytes, and $`Col_{8d}`$ is the probability that one run shows a collision on $8d$ bits.

*Proof sketch.* (a) We first assign cells, with one place for each letter. An inner call of a chain is a name cell of 40 bytes. A point is a last call $z'$ of letter 4. Its link to the next round is its name cell, and the rest of its answer is its challenge cell. Under the other letters, block 0 of the answer is a name cell, looked up by its first 32 or 40 bytes.

Lemma 1 of the reductions uses only the density of the values looked up. So $\Gamma p_0$ becomes the largest sum, over the lookups at one place, of $2^{-\text{bits}}$. Its Lemma 2 logs whole cells.

From $z'$, Rd follows chaining values to a first call, then the link to the previous point, and so on down to the digests ty, $nx$ and $zid$ of the proof type, statement and history. On the way it tests roles, numbers, prefixes, that positions decrease, and caps on length. It makes $2^{42}$ lookups on 320 bits, and at each place six on 256 bits, which gives $\Gamma=6.1$.

As in S12, a site lists $Z$ and distinct points $`z'_i,\ldots,z'_1`$. The selector Sel tests that lookups return the logged calls, where the simulator's tries and the game's provers also log theirs. When the test passes, Rd has the site's value at $`z'_i`$ exactly if it gives $Z$ at $`z'_1`$.

The later proofs use only three facts. The sectors' projectors are diagonal and sum to the label's. Lemma 3 of the reductions applies, since no reading touches a challenge cell. And bad sets and reads depend only on cells that the site names. On the event Cons, that lookups agree with the log, distinct statements have distinct $nx$ and so distinct last calls. For Search, we group the last calls that differ only in a dummy input's counter $tr$, the digest $d_i$ or the nonce. The marked answers range over all keys and chaining values, and read the cells below through Rd.

(b) We hide keys in layers, by kind and position. Honest calls on requests and on a shared account's founding digest $Wd$ are dropped first, and the last member's share ends that account's roster. The difficulty is a leading key that straddles two blocks. We then hide from the second call on. Except with probability $2^{-1650}$, no 33 such first calls share a chaining value, over all $2^{16}$ roles and all lengths and data, which gives the factor 32. The chaining values for new indices are uniform and never shown, so we can list $T$ of them in advance for each of $2^{30}$ layers.

(c) Let $X$ say that all calls that show 30 bytes of a possible first digest $d_1$ are still in their initial state. The last call of round 1 is such a call, and the chains of later rounds pass through an inner one. A chaining value read from a cell in its initial state is uniform and independent of the rest, in which at most $T$ chaining values have a call that has been set. So we project onto the others and continue, $2^6$ times. The prover's own calls preserve this, and both provers abort if a try repeats an earlier digest. Now apply hop (3) round by round. ∎

### Counting by tag

Lemma 2 carries over to quantum attackers, as a sketch on the steps of Theorem S9.6(b). Its four hops come after the challenges are programmed and the salted columns made uniform, and before the hop on AES and any rewinding. Each distinguisher runs the game once, and calls the keyed $H$ classically, as reading (Qt) in S7 of [the supplement on pruning](logged-ledger-theorems-pruning.md) asks. So the hops cost four PRF terms at the real time. For an ideal $H$ we value them like the term for the 1,024 salts, on 812 further keys in each reply. The drawn nodes are randomness of the simulator and touch no cell of an oracle, so the later reductions rerun the cheap game unchanged, and pay for its 351 calls as queries in superposition.

The next two lemmas sort the remaining honest calls into classes, first for $H$ and then for the oracles. A *class* of inputs to $H$, which S18 calls a part, has one tag and, where it applies, one round or height in a tree.

**Lemma 3 (calls by class).** With ideal values put in, Lemmas S18.1 and S18.2(a) and (b) hold for Theorem S9.6, so that each game counts only the honest calls that Appendix B lists for it. Here $q$ bounds the unlisted calls to each of $H$, $R$, $G'$ and AES.

The AES term is valued by Lemma P1 on an ideal cipher. The PRF terms are valued by Lemma P1 on the calls in the key's class, or for a sponge by Theorem K of [the collapsing bound for sponges](../quantum-proofs/sponge-collapsing-bound.md) on all calls. The search Who, which finds the victim's public key in a forged approval, makes no call to $H$, so its success probability $\varkappa$ may be taken as 1. A classical call is free if its input has already been asked classically.

*Proof sketch.* Lemma S18.1 needs only that each call's class is recorded classically, and Lemma S18.2 only that the classes are disjoint. By the verifier's checks, each hash input that Lemma S9.4 hands to a collapsing game has the tag and number of the position that was drawn. Lemma S9.5 lists the calls that the collision finders compare. Repeated calls are served from a dictionary. The output keeps its distribution, the log stays true, and Sel recomputes what it needs. ∎

So all validators together count once, and mining is free if it calls none of these functions.

The next lemma bounds $\varepsilon_Z$, the error from queries that disturb a reading. We refine the places by letter and by whether a call is an inner one, a last one or the only one of its chain. Let $w_j$ be the density of the values looked up at place $j$, and $w$ the largest of these. Let $y_j$ count the classical queries to name cells there, and put $Q_n=2q+\sum y_j$. Let $q_c$ count the classical queries at points.

**Lemma 4 (cells).** Lemma S18.3 holds on the chain of Lemma 0, with

```math
\varepsilon_Z=16(q+q_c)\Big(2q\sqrt{w}+\sum_j y_j\sqrt{w_j}\Big)^2.
```

The failure of Cons costs $3.7Q_n^3p_0$, counted over the 32-byte fields that are looked up, plus $`3.7Q^3\,2^{-320}`$. The term $\kappa$ for extracting from block proofs counts only their calls. Simulated approvals query no challenge cell, and failed tries at grinding that are not logged query no name cell.

*Proof sketch.* As in Lemma 0(a), a query moves a reading according to the density at its own place. Under letters 1 and 4, Rd refuses points, ty and $nx$ that consist of a single call, so such calls are never looked up. An approval proof has no grinding bits, so the simulator can swap the whole challenge cell into its workspace. Honest code never reads the link of a failed try. ∎

### A fresh key

An approval proof's first digest is one call to $H$, on a fresh 32-byte key, the transaction id, the root $\mathsf{cr}$ of its columns and the group's index $g$. These take 128 bytes and the call's number, which is one block of the sponge. Programming the proof's challenges is safe unless the try is *stale*, meaning that the oracle's database already shows 30 bytes of that digest. Let $\delta_1$ be the probability of this. The test for it draws the key last, after the database has been read.

**Lemma 5 (fresh key).** Let $H$ be a random function, or a sponge on a random permutation. If all parties make $Q_4$ calls of letter 4, classical or not, then $`\delta_1\le 3Q_4\,2^{-238}+2^{-10^5}`$.

*Proof.* A chain cuts its input into pieces of 80 bytes, so the 60-byte digest meets at most two calls, and one of them holds 30 of its bytes. The lengths of the fields fix which bytes these are, for each of the three rounds. So a call shows at most three strings to compare.

Put $j=2^{18}$, and fix a round, a transaction id, $\mathsf{cr}$, $g$ and a 30-byte value. For a random function, or for one block of a random permutation, the probability that $j$ keys all give this value is at most

```math
\binom{2^{256}}{j}\big(1.01\cdot 2^{-240}\big)^j<0.69^j.
```

There are under $2^{1020}$ cases, so except with probability $2^{-10^5}$ this happens in none of them. A uniform key then gives any one value with probability below $2^{18-256}$. The test compares it with at most $3Q_4$ strings, all read before the key is drawn. ∎

For approval proofs this bound takes the place of the whole of $\delta_1$ in Lemma 0(c), so programming $N_A$ of them costs $2\sqrt{3N_A\delta_1}$. At $2^{64}$ approvals, with about 40 calls of letter 4 for each, $Q_4$ is $2^{69.4}$ with the attacker's and the groups' calls, and the cost is below $2^{-49}$. For a fixed hash, this step still rests on the PRF assumption.

### Few quantum queries among many classical ones

Parts (c) to (e) below are in the notation of [the collapsing bound for sponges](../quantum-proofs/sponge-collapsing-bound.md). The permutation has $n$ points. A random state has a given digest with probability $p$, and a given inner part with probability $p_c$, and $\nu=7(t+1)^{1.5}/\sqrt{n}$. Theorem K there bounds the advantage against a sponge keyed by a prefix, in K(b) for inputs of one block and in K(c) for any length.

**Lemma 6 (one run).** Let a program make $x$ queries in superposition and $y$ classical ones, with $x+y\le t$. For a random function:

- (a) Two distinct inputs that it queried classically have outputs that agree on $s$ fixed bits with probability at most $`18(2x+\sqrt{t})^2\,t\,2^{-s}`$.
- (b) Its advantage in Lemma P1 is at most $2(2x+\sqrt{t})^2\delta$.

For a sponge on an ideal permutation, with $t\le n/2^{12}$ and $t(p+p_c)\le 2^{-10}$:

- (c) Two inputs whose blocks were all queried classically share a digest with probability at most $1.001\big(4.6t\sqrt{(x+1)p}+3.1t^{1.5}\sqrt{p_c}+1.6t^2(p+p_c)+\nu\big)^2$.
- (d) Theorem K(b) holds with $2(2x+\sqrt{t})^2$ in place of $4dQ$.
- (e) Theorem K(c) holds with $6x+2\sqrt{t}$ in place of $2\sqrt{dQ}$, and with $\lambda$ and $\nu$ evaluated at $(x+1)t$ queries.

*Proof of (a), (b) and (d).* (a) Apply Lemma S12.1, which bounds the weight of a repeat in the database and uses only densities, to $x+y$ cells. The two inputs were queried classically, so they are logged, and logged cells keep their values.

(b) Let the two oracles be $G$ and $\hat{G}$, and let a hybrid $G^{\circ}$ answer classical queries by $\hat{G}$ and the others by $G$. By Lemma S18.1, the program becomes one with $x$ queries, so Lemma P1 puts $G^{\circ}$ within $4x^2\delta$ of $\hat{G}$. And $G^{\circ}$ agrees with $G$ until a classical query meets the hidden set, which has probability at most $(\sqrt{y\delta}+2x\sqrt{\delta})^2$. Add the two.

(d) The proof of Theorem K(b) applies Lemma P1 to a patched permutation. Use (b) there. ∎

*Proof sketch of (c).* The sponge's page simulates the permutation by a superposition of *records* $D$, each a list of input–output pairs, and calls a record Bad if it contains a collision. We compare the true run with one that is rigged never to become Bad. Amplitudes from quantum queries may add up coherently. But classical queries leave a log, which makes many of their contributions orthogonal.

*The true run.* A classical query's flag, direction, input and answer are never put in superposition again. Together with the kind of each query, they form the *log*. We define a run $U$ on records. If a query's row or column has a logged pair, it reads the log, which is exact. Otherwise a superposed query applies the recorded query $O'$. A classical query applies $\mathsf{K}$, which swaps the empty cell $|\bot\rangle$ with the uniform superposition $|{+}\rangle$, and then copies the cell to the log, discarding $|\bot\rangle$. These steps are contractions, and by Lemma 3 there, their errors stay under $0.8\nu$. Logged pairs stay in $D$, so a winning record is Bad.

*The rigged run.* Let $S$ project on the values that Lemma 5(a) there excludes to keep a record from becoming Bad. They have mass $m\le 1.001t(p+p_c)$. The run $U^{\circ}$ applies $(1-\mathrm{Bad})O'$ in place of $O'$. In place of $\mathsf{K}$ it applies $\mathsf{K}^{\circ}$, which swaps $|\bot\rangle$ with the uniform superposition outside $S$. Since $\mathsf{K}^{\circ}$ fixes the values in $S$, this run is never Bad. So it suffices to bound the difference of the final states,

```math
\psi_U-\psi^{\circ}=\sum_j U_{>j}\,(U_j-U_j^{\circ})\,\psi_{j-1}^{\circ}.
```

Put $\mu=S|{+}\rangle$, $\zeta=|\bot\rangle-|{+}\rangle$ and $\zeta'=(1-S)\zeta$. Then $`\mathsf{K}-\mathsf{K}^{\circ}=\mu\zeta^{*}+\zeta'\mu^{*}`$, plus a remainder of norm at most $1.5m$.

*An invariant.* Let $u$ count the pairs that are in the record but not in the log. Let $u'$ count the forward pairs that, when they were logged, had the digest of an earlier logged pair. In the rigged run, an answer in $S$ must have been in its cell already. So $u+u'$ is at most the number of superposed queries so far. The events "query $j$ is the $i$-th of its kind" and "query $j$ raises $u'$ to $k$" can be read from the log. Later steps therefore preserve them, and for one $i$ or $k$ they are orthogonal for different $j$.

*The sum.* It falls into five pieces, with these bounds on their norms:

1. The superposed queries give $x\sqrt{3.003t(p+p_c)}$, by Lemmas 4 and 5 there.
2. The part of $`\mu\zeta^{*}`$ that hits the digest of a logged pair raises $u'$ to one of $x+1$ values. For each value the terms are orthogonal, and all their squared norms sum to at most $2.002y^2p$. This gives $y\sqrt{2.002(x+1)p}$.
3. The rest of $\mu$ has density at most $xp+tp_c$, and gives $y\sqrt{2.002(xp+tp_c)}$.
4. The term $`\zeta'\mu^{*}`$ is at most $`\sqrt{2m}\,\lVert S\psi^{\circ}\rVert`$ at each classical query. That query lowers the mean of $u$ by $\lVert S\psi^{\circ}\rVert^2$, and a superposed query raises it by at most its weight. So these squares sum to at most $x$, which gives $\sqrt{2mxy}$.
5. The remainder gives $1.5my$.

The terms in $\sqrt{p}$ come to at most $`\sqrt{t(x+1)p}\,(4.25\sqrt{y}+1.74\sqrt{x})`$, and Cauchy–Schwarz gives the constant 4.6. ∎

*Proof sketch of (e).* We follow the proof of Theorem K(c), in its notation, with $\upsilon^2=\mu 2^{-\kappa}$. Fix the times of the superposed queries by Lemma S18.1. Let a classical query abort the run if it hits a first row, that is, a first block that holds a key. Let the aborted runs have weight $h^2$ in all. Since $\chi$ is independent of the keys, these aborts move $\langle\chi|\iota\varphi\rangle$ by at most $`\sqrt{y}\,\upsilon h`$, and $h\le e$. So $E=\max e_j$ satisfies

```math
E^2\le 2\lambda+4x\upsilon(\upsilon+E)+2\sqrt{y}\,\upsilon E,
```

which gives $`E\le E^{*}=\sqrt{2\lambda}+(6x+2\sqrt{y})\upsilon`$. The two parts of the advantage are at most $`E^{*2}/2`$ and $(E^2-h^2)/2$, and the aborted runs add $h^2/2$. ∎

The bold row of the quantum table does not depend on this lemma. Without it the bits are the same, on a floor of $2^{-21}$. But the busy network would lose its figures at $2^{-20}$, and whole payments would lose all of theirs. Of the timed and clocked figures at $2^{64}$ approvals, only those for theft with secret seeds would remain, at 52 and 59 bits for probability 1/2.

### The clock

**Lemma 7 (clock).** On the machine (M) of S1, whose steps can be addressed in superposition, Theorem S9.6 holds with Theorem S4.7 in place of S4.6 in K1, in K2 and in the term $p_a$ for forged approvals. The last square root in $\Lambda_c$ gains a factor of 1.58, and the main term is paid once.

*Proof sketch.* S1 splits a run into a head and a tail. The head is the last game, on the oracle $R$. We compile it once by Lemma S18.1, keeping its registers, and a step includes the lookup among the programmed points. The projectors $`\mathsf{X}_z`$ go by kind of proof and by round, and $\delta_c\le 16$. The tail is Sel. We estimate $T_0\le 2^{20}$ and take segments of $2^{28}$ steps, and [our script](../../code/systems/approval-count-bounds/quantum.py) tests condition (Wt) and the condition on $`\mathsf{e}_0`$ numerically. Six things change.

1. Approval proofs have no grinding bits. Lemma S1.1 still holds, but the factor 1/8 in Lemma S1.2 becomes 1, and $`3^{-1/2}+1<1.58`$.
2. A query's input does not show the type of its proof. So $`\mathsf{Z}_z`$ tests 18 nested grinding bits at the sites of groups and none at those of approvals, at the largest weight $\pi$.
3. Queries to name cells are bounded by Lemma 4 for each prefix of the run, which is itself a run.
4. Lists and marks are built on the label. Only the read, the penalty and Find see the group's index $g$, and the second square root in Theorem S4.7 meets each label once.
5. K2 is Theorem S4.7 with the sketch after Lemma S14.3. The proof of K1 uses S4.1, S4.2, one Cut and Dephase, all of which Theorem S4.7 supplies. Its term Hash stays doubled.
6. The filter's marks are paid in one sum over the sites of both kinds, and its hops separately for each kind. ∎

### The counts for privacy

**Lemma 8 (30-byte values).** Against a classical attacker, and under the widths and charges of the Statement, the events behind Theorem B's term $`N_c^2\,2^{-127}`$ have probability at most $`T^2\,2^{-248}`$. Those behind $`N_c^2\,2^{-128}`$ have probability at most $`T\,2^{-132}+T^2\,2^{-246}`$. We may take $N_g\le T/2^{10}$.

*Proof.* The events are defined in Section I.2 of [Theorem B's last step](../zero-knowledge/privacy-theorem-last-step.md). Take $P$ plans, $A$ addresses and $F$ posted transactions, or *bundles*. A valid bundle has at least two parts, so the charges give $P+A+FU\le T/16$.

The first term covers a repeat of $r$ or $\mathsf{lb}$, and an $r$ that someone posts before it is revealed. There are at most $T^2/2^9$ such pairs, each of probability $2^{-240}$, which is half of $`T^2\,2^{-248}`$. The other half pays for a ciphertext that is moved to another output and happens to unmask a locator and its three zero bytes there.

The second term covers guesses. Each bundle is one guess at the 16-byte pad of $w$, which gives $T/16$ guesses at $2^{-128}$. A repeat of $r_2$ does not help, because the pad also depends on a new $\psi$. The repeat could be used only under that plan's own $\psi$, and reusing that already halts the game. The $A$ addresses meet at most $T-16A$ parts or strings that might guess a locator. That is at most $T^2/64$ pairs, each of probability $2^{-240}$.

The terms in $N_g$ pay for replacing $rk$, the commitment to a signer's key, by a random string. That is hop (4) of S8, which touches only closed plans. A device's reply carries $rk$, but in Theorem B's model (Section I.1 there) the links to honest devices are unseen, the move Reply serves only open plans, and the move Plan answers with a bit from the device's tests of the request, which do not read $rk$. So a closed plan's $rk$ is read only in its group's proof and approval proof, and these leave the wallet only inside a release.

After hop (0), bytes are computed only when they are told or tested. The halt Stale tests group proofs that are still untold, but those belong to releases, and it tests an approval proof only when that proof is told (Section I.2). The run on which S8 bounds the halts tells every release at its end, and a plan with no release has nothing to tell. So a plan that is approved and never released has no $rk$ in any game after hop (0), and hop (4) pays nothing for it. Every other $rk$, one for each plan and group, belongs to a group that some release proves. So it suffices to count the groups that are proved, and their charge gives $N_g\le T/2^{10}$. ∎

The charges are a function of the attacker's view. So they are not multiplied by the simulator's overhead when the oracles are built from BLAKE2b.

## Appendix B. Honest calls by tag

These are the loads behind the figures in calls. The counts 351 and 4,588 are measured. For requests and scans, the entries for all blocks of a sponge and for the oracle lie above [the calls that the prototype's device and wallet make](../../code/systems/approval-count-bounds/request_calls.out), those inside ML-KEM included. The rest are estimated from the formats. A full chain holds at most $2^{38.4}$ groups, two for every three inputs, and each is checked eight times. A scan tries eight keys on each part, and we charge two parts for every group.

In the table, $b$ is a round's number of grinding bits, $k$ a height in a Merkle tree, and $n$ the number of actions in a request. An *octet* is a set of up to eight groups whose digests share a small tree. Short names such as dg and cm are tags of $H$.

| Term | Calls that count | Per group | Per approval: simulated; real | Tests of its request | Scan, per account and part |
| --- | --- | --- | --- | --- | --- |
| Collapsing a group's digest | top of the octet's tree | $2^b+16$ | 0 | 0 | 0 |
| Collapsing an approval's digest, or an untruncated hash below a digest | dg, ms, cr, rest of the octet's tree | 16 | 1 | 0 | 0 |
| Collapsing while gathering columns | columns; nodes by height | $2^{16-k}+320$, and a real approval | 37; $2^{10-k}$ for $k\le 4$ | 0 | 0 |
| Collisions from a group's witness | these and the ledger's tags | $2^{18.2}$ | 185; 1,984 | $20n+16$ | 8, and 4 per minted note |
| Collisions from a forged approval | columns, nodes to height 4 | $2^{17}$ | 185; 1,984 | 0 | 0 |
| Collisions of note commitments | cm | $2^7$ | 0 | $2n$ | 2 |
| Two keys fit one encrypted witness | st | 8, and the search for the key | 0 | 0 | 0 |
| Collisions on 255 bits | nm, tx, fm, bn, en, ch | $2^{13}$ | 0 | $6n+3$ | 6 |
| Collisions of digests | tops of octets, dg | $2^{21.3}$ | 3 | 0 | 0 |
| Any term, for a sponge | all blocks | $2^{23}$ | 351; 4,588 | $48+9n+135(n-1)$ | $8\cdot 2^6$, and 1 per bundle and 4 per minted note |
| Oracle | last calls | $2^{21.3}+64$ | 3 | $6n+12$ | 26 |
| Oracle | inner calls | $2^{10}$ | 40; $40+25n$ | $25n$ | 10 |
| AES | calls in one hybrid step | 16 | 16 | 0 | 0 |
| Block proofs | calls to $G'$ | $2^{22.5}$ looked up once, $2^{10}$ up to $2^{13}$ times | 0 | 0 | 0 |

## Appendix C. Related work

Lemma 6 belongs to the study of *hybrid* algorithms, which mix classical and quantum queries. The closest work is that of [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360), who give tight bounds for finding collisions in a random function, using a compressed oracle that records both kinds of query. [Hülsing, Kudinov and Majenz](https://eprint.iacr.org/2025/633) extend that framework and apply it to randomized hash-and-sign. The tight bound for hybrid search, whose shape Lemma 6(b) has, is due to [Rosmanis](https://arxiv.org/abs/2202.11443). [Cojocaru, Garay and Song](https://eprint.iacr.org/2023/798) extend it to many solutions, and [Cojocaru, Garay, Liu and Song](https://eprint.iacr.org/2025/1743) give a theorem that lifts classical bounds to hybrid algorithms. Lemma S18.1, which fixes in advance when the queries of one kind are served, is akin to the compiler of [Don, Fehr and Huang](https://eprint.iacr.org/2022/773), which makes an algorithm's choice among several oracles static while controlling the queries to each.

Lemma 0 follows hash pointers through a compressed oracle, as [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) do for succinct arguments and [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) for commit-and-open protocols. The simulator of Lemma 2 draws the challenges itself and programs the oracle to return them, like that of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). Lemma 5 bounds the min-entropy of a first message, the quantity on which the adaptive reprogramming of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) rests.
