# Extracting from Merkle trees without repairing the prover's state

A hash-based proof commits to long strings with Merkle trees, and opens a few positions of each. To show that it is sound, an extractor has to recover those strings. If the tree hash is a random oracle, the extractor reads them off the prover's queries. But suppose that many such proofs are merged into one, as wallet proofs are in [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol. The merge checks Merkle paths inside a circuit, so their hash can no longer be an oracle. The challenges can still come from an oracle, if validators [derive them outside the circuit](../recursion/native-challenge-aggregation.md). For the strings we turn to rewinding.

The provers here are quantum, and reading their openings disturbs them. The known remedy is to measure and then repair the prover's state. We instead couple the prover weakly to an empty table and fill it with measurements that preserve an energy, as [the page on Kilian's protocol](quantum-kilian-rewinding.md) does for interactive proofs. What Fiat–Shamir adds is a term in the energy that keeps the challenges fresh. The number of times that the extractor and the reductions run the prover grows linearly with the length of the strings, up to logarithms.

The bounds of Theorems 1 and 2, and the counts of steps behind their times, are proved in Lean. All the constants are explicit, so we can ask how wide a hash this reduction needs at real sizes. Consider an attacker of $2^{60}$ steps, each of which may be a query, with quantum RAM at unit cost, and value the hash's advantages as for a random function. The *round errors*, the probabilities that a round's challenge is lucky enough for a prover with no witness to pass it, are taken to sum to $2^{-122.4}$, with 12 bits of grinding in addition. The answer is then about 400 bits for each node of a tree, and the guarantee at that width is weak: from a prover that is accepted with probability 0.45, we extract a witness for at least one accepted proof in 1,000. That is enough to rule out forgery at nearly even odds, where a false statement can be recognized, and no more. Reaching provers that succeed with probability $2^{-20}$ takes about 450 bits, and round errors that sum to $2^{-141.3}$. If the tree hash could be treated as an oracle, 193 and 212 bits would do.

## The idea

A classical extractor reruns the prover on the same commitment with fresh challenges. Each accepted run opens a few positions, which go into a table. Once a further run is unlikely to open anything new, the table can stand in for the committed string, since an opening that disagreed with it would give a collision.

Against a quantum prover we keep the whole run in superposition, challenges included. We give this state an *energy*: a penalty that grows if the proof opens positions that the table lacks, or if its challenges stop looking fresh. Measuring which positions are opened would reveal the challenges, and so cost a lot of energy. We want to fill the table while spending little.

The procedure Fill, from Lemma 3 of the page on Kilian's protocol, does this for any energy that a circuit can test. It gives each position an empty quantum register, adds to the energy a weak term that swaps "empty" with the Merkle path that the prover opens there, measures the energy precisely, and then measures the registers. Measuring an observable leaves its mean unchanged, and the weak term can hold only a small part of it. Each such *epoch* fills about half of the positions that matter, and logarithmically many epochs are enough.

The hash comes in because the prover may hold a superposition of several valid paths for one position, and the register could then stay empty. But such a prover can tell whether its path has been measured. A *collapsing* hash, in the sense of [Unruh](https://eprint.iacr.org/2015/361), is one for which nobody can efficiently tell whether a superposition of preimages has been measured.

In an interactive proof the reduction supplies the challenges itself, so they are always fresh. Under Fiat–Shamir a challenge is an oracle's answer, which the prover may have picked from many, and it is no longer clear what a fresh one looks like. The *clock test* of Section C decides this, by looking at all moments of the prover's run at once. The prover's real state usually passes it, and a state whose challenge is confined to a small set usually fails. So we put the probability of failing into the energy, and fill the table of each round before measuring that round's challenge. As long as the energy stays low, the challenge is unlikely to be bad for the table. One test costs on the order of $\sqrt{q}$ runs for a prover that makes $q$ queries, and we count the extractor's work in these tests.

## The theorem

Take a public-coin interactive oracle proof with $r$ rounds, whose verifier may choose its queries adaptively. Each round commits to at most one string, and $\Lambda\ge 1$ bounds their total length. At most $t\ge 1$ positions of each string are opened, and a path has at most $k$ hashes. The tree hash is keyed, and $\mathrm{cl}(\tau)$ and $\mathrm{cr}(\tau)$ bound its collapsing and collision advantages at time $\tau$. Throughout, $\log$ means $\log_2$.

The *round-by-round knowledge error* of a round is the probability of a challenge lucky enough to let a prover without a witness through. Under Fiat–Shamir, $g$ bits of *grinding* make each challenge dearer: an oracle answer counts only if it starts with $g$ zero bits.

**Theorem 1.** Work in the model of Section A, which has a quantum random oracle for the challenges and quantum RAM at unit cost. Let the round-by-round knowledge errors sum to $e$, and let each challenge need $g$ bits of grinding. Suppose that a prover takes $T\ge 4000$ steps, checking included, makes at most $q\le T$ queries in expectation, and is accepted with probability at least $b$. Put

```math
J=\lceil\log_{5/4}(8rt)\rceil,\qquad K=1550\,r(r+1)J^2\Lambda.
```

If running one of the prover's steps inside a test costs $c$, then one test takes time $`t_L=c\big(3T+\big\lceil\sqrt{(2+\frac{1}{2}\ln r)\Phi}\,\big\rceil\big)`$, with $\Phi$ and $\kappa$ as defined in Section C. An extractor that uses at most $K$ tests finds a witness, given acceptance, with probability at least

```math
\frac{1}{2}-17\kappa\Phi e-\frac{Jrk\,\mathrm{cl}(Kt_L)}{2b}-\frac{\mathrm{cr}(Kt_L)}{b}-\frac{4r\,\mathrm{cl}^{\mathrm{dig}}(2cT,t_L)}{3b}.
```

Here $\mathrm{cl}^{\mathrm{dig}}$ is the collapsing advantage of the hash that digests each round's messages for the oracle. Its two arguments are the times before and after the superposition of preimages is handed over. For large $q$ and $g\ge 2$, $\Phi$ lies roughly between 5 and 10 times $T^2q2^{-g/2}/b$, and $\kappa\Phi\approx 10qT2^{-g}/b$. So the term in $e$ has the shape of a Grover search for a lucky challenge, with $qT$ in place of $q^2$, since the times of the queries are not fixed.

The prover chooses the statement, after the setup and after any of its queries. The extractor measures the statement and the first round's direct data before anything else, so these are distributed as in a real accepted proof, and the witness is for that statement. (Lean's `values_kept` is the inequality that we use: the final proof has these values in a given set no more often than the prover's accepted proof.) The challenges, the later messages and the prover's other registers need not keep their distribution. The extractor is given $T$, $q$ and $b$, simulates $G$, and applies the prover's steps and their inverses under an index in superposition.

For a fixed hash and a prover without advice, the reduction can restart the prover until it is accepted. The three advantages are then no longer divided by $b$, but the time of the restarts is added to their times (Section D).

Compiling an oracle proof with Merkle trees and Fiat–Shamir is the BCS transformation of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). In its interactive form the verifier sends the challenges itself, no random oracle is needed, and Theorem 1 of the page on Kilian's protocol applies.

## How wide a hash the reduction needs

The theorem holds for any hash, and asks that its advantages be small at a stated time. To turn that into a width, we bound the advantages against a random function with $\sigma$-bit outputs by about $2\tau^3/2^{\sigma}$. In a collapsing game this is the price of the time before the preimages are handed over, and a time $\tau_2$ after that adds only $68\tau_2^2/2^{\sigma}$. This *cubic bound* is Lemma 6. A hash that a circuit computes is not a random function, so for such a hash these widths are only a guide.

We evaluate Theorem 2, the form of Theorem 1 with free parameters, after tuning them ([widths.py](../../code/quantum-proofs/table-filling-extraction/widths.py)). We take $r=2$, one tree, $t=70$, $g=12$, $b=0.45$ and $c=3$ (Section A), and ask for extraction with probability 0.001. Every step of the attacker counts as a query, so a column also bounds its time, and a year of honest proving is added to $T$ (Section F). Each triple is for strings of length $2^{14}$, $2^{16}$ and $2^{18}$.

| | $2^{60}$ queries | $2^{64}$ queries | $2^{128}$ queries |
|-|-|-|-|
| Bits per node | 392 / 398 / 404 | 402 / 408 / 414 | 688 / 694 / 700 |
| Bits per round digest | 206 | 211 | 401 |
| Sum $e$ of the round errors | $2^{-122.4}$ | $2^{-128.0}$ | $2^{-255.5}$ |

Time counts as well as queries. For $2^{60}$ queries within $2^{70}$ steps, the entry 398 becomes 420, with digests of 227 bits and $e=2^{-129.5}$ ([assumptions.py](../../code/quantum-proofs/table-filling-extraction/assumptions.py)).

The table supposes an oracle proof with these errors. An error of $2^{-122.4}$ from 70 openings asks about 1.75 bits of each. Unique decoding gives less than one, and the cube-root bound about two at rate 1/64 ([Chapter 6](../../06-short-proofs.md#what-a-check-is-worth)). At 1.75 bits, the second column's error calls for 74 openings and the error $2^{-141.3}$ of the next section for 81, which leaves the widths for length $2^{16}$ unchanged. The last column's error calls for about 150, which adds about one bit.

The entry 398 shows where the bits go. One test takes time $2^{93.5}$, and the longest game against the tree hash makes $2^{35.8}$ tests before it hands over a path, so it has run for $2^{129.2}$. The bound cubes this time, which accounts for 388 bits, and the rest pays for the small advantage that each game is allowed. The digests are much narrower, because their game hands over its preimage after one run of the prover and makes its one test afterward.

At 398 bits the 70 paths and the top of the tree take 38 kB, against 24 kB with 256-bit nodes. The opened symbols and the salts come on top. These widths measure the loss of our reduction, and no attack stands behind them. With 256-bit nodes, the reduction simply proves nothing at these parameters.

## Where it stops

At these widths the theorem speaks only of provers that succeed with probability 0.45 or more. Reaching those that succeed with probability $2^{-20}$ takes 439 to 451 bits at $2^{60}$ queries, with digests of 239 bits and $e=2^{-141.3}$. The low extraction probability is cheaper to fix: raising it to 1/2 adds 10 bits to the entry 398.

To get soundness, the reduction must recognize false statements efficiently, so that it can count only those as successes. It can do so, for example, when the statement says that a ciphertext holds a valid witness, and the reduction has the trapdoor that decrypts it. The price is the ciphertext and the proof of its encryption. A check of up to $2^{40}$ steps does not move the widths if it runs on one proof only. If the reduction must run it on each of a year's proofs to find a false one, it adds 1 bit at $2^{20}$ steps and 53 bits at $2^{40}$. If the key is a public random string, there is also a switch to a key with a trapdoor, which preserves only events that can be checked without the trapdoor (Corollary 3 and the remarks after it). Without such a check, extraction with probability 0.001 shows only that at most 99.9% of accepted statements are false.

Quantum RAM at unit cost is a real assumption. At $2^{60}$ queries the reduction may use up to $2^{130}$ cells of it. We estimate that building its database from addressable memory adds 15 bits (Section A). If it has to scan its memory instead, and that time is charged against the hash, the entry 398 becomes about 740 (Section F).

Honest parties run inside the rewound machine, so the extracted witness may be one of theirs. The theorems therefore do not give simulation extractability, which an argument against theft would need. They concern one proof over Merkle trees, such as a merge would check, and do not themselves cover recursion, merging or zero knowledge. Another page [applies them to merges](keeled-merges-quantum-game.md), under further hypotheses.

## Related work

[Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) introduced state repair, and with it proved Kilian's protocol secure against quantum provers. [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543) give guaranteed and state-preserving extraction, two properties that our extractor lacks. [Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889) rewind through many rounds, and [Gunn, Ju, Ma and Zhandry](https://eprint.iacr.org/2022/1358) extract quantum information. [Chiesa et al.](https://eprint.iacr.org/2025/947) prove interactive BCS secure by a polynomial-time reduction, for any collapsing vector commitment, if the verifier's queries to one string do not depend on answers from a later one. Classical rewinding of these protocols is analyzed by [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737), [Chiesa et al.](https://eprint.iacr.org/2024/1434) and [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209). When the tree hash is an oracle, [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) need no rewinding (Section F). Nor do [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270), who extract online from commit-and-open protocols over Merkle trees.

For a fixed number of rounds there is also a generic route. The theorem of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282) turns a Fiat–Shamir prover into an interactive one, to which interactive rewinding applies. It divides the success probability by about $q^{2r}$, which is $2^{240}$ for two rounds and $2^{60}$ queries, and planting only valid answers gives back $2^{rg}=2^{24}$. The round errors would have to sum to less than about $2^{-216}$, where we ask for $2^{-122.4}$, and the rewinding would have to work at that success probability.

Four of our other pages are close. [The page on Kilian's protocol](quantum-kilian-rewinding.md) supplies Fill and treats the interactive case. Another develops [the clock test for a single challenge](clock-test.md), which proves soundness only and has no tree to fill. [The bound for logged proof-carrying data](logged-pcd-quantum-bound.md) also fills tables under Fiat–Shamir, at any depth of merging. Its test for fresh challenges costs on the order of $q$ runs, or $\sqrt{q}$ with a clock of its own if the queries are spread evenly over the run (its Lemma 10). The page on [wallet proofs that encrypt their witnesses](../recursion/registered-escrow-leaves.md) gives a Fiat–Shamir extractor that measures and repairs, in about $625\ell^{2.5}$ tests for a string of length $\ell$. We call it the *retry loop*.

[The Lean development](../../lean/quantum-proofs/table-filling-extraction/) proves Theorems 1 and 2 in both forms, with these constants (`fixed_parameters`, `fixed_parameters_hash`, `free_parameters`, `fixed_hash`), and Corollary 3 (`soundness`). Its provers have finite registers, start in a pure state and choose when to query. It counts the passes of the extractor and of both stages of each game (`passes`, `passes_fixed`), and the clock steps in a pass (`clock_steps`). The advantages enter as bounds on those of the named programs. The cost $c$ of a clock step, the compressed oracle and quantum RAM are argued on paper. Fill comes from [the folder of the page on Kilian's protocol](../../lean/quantum-proofs/quantum-kilian-rewinding/), and the bound behind Lemma 4(a) from [the clock test's folder](../../lean/quantum-proofs/clock-test/). The two-time bound of Lemma 6 is `game_gap_bound` in [the ledger reductions' folder](../../lean/quantum-proofs/quantum-ledger-reductions/).

A small oracle proof over a tree with one root satisfies the hypotheses for the parameters of the worked example in Section F, under a digest that separates the prover's messages, with the terms for the hashes at 0 (`worked_instance`, `worked_meets`). Its statement consists of two lists of $2^{16}$ targets for a function, the honest prover holds preimages of every target, and a witness holds preimages of 29% of one list. Its 70 openings have error $2^{-125}$; if the function misses a value, hypothesis (R) of Section A fails for every smaller error (`error_needed`). A single query breaks a constant tree hash or a constant digest (`broken_tree`, `broken_digest`).

## A. Model and games

We identify a predicate on basis states with its diagonal projector. Measurements split a state into branches, so we work with *mixtures*: families of vectors indexed by classical histories. The *weight* of a mixture is the sum of its squared norms, and $\langle O\rangle$ is the sum of $\langle\psi|O|\psi\rangle$ over its vectors. We write $`\mathrm{T}_N`$ for the Chebyshev polynomial and an upright $\mathrm{e}$ for Euler's number. Letters introduced in a lemma or proof are local to it.

**The oracle proof.** In round $j=1,\ldots,r$ the prover sends *direct data*, which the verifier reads whole, and possibly a string $\pi_j$ with $\ell_j$ positions. It then receives a uniform challenge $\rho_j$. After the last round it sends one more direct message. The verifier $\mathcal{V}$ is deterministic, given the statement $x$, the direct data and the challenges. It queries the strings adaptively and in any order, reading at most $t_j$ positions of $\pi_j$, where $1\le t_j\le\ell_j$. Put $t=\max t_j$.

**Trees.** The string $\pi_j$ is committed by a tree under a hash $h$, and the top nodes of the tree are sent as direct data. Write $\mu_j$ for all the direct data of rounds up to $j$. A *path* for position $p$ is a list $u=(u_1,u_2,\ldots)$ of at most $k$ hash inputs, from the top down, whose number is fixed by $(j,p)$. It is *valid* if $h(u_1)$ equals a value fixed by $(\mu_j,p)$, and each $`h(u_{i+1})`$ equals a value fixed by $(u_i,p)$. The symbol at $p$ is a function of $u$. Two different valid paths for one $(\mu_j,p)$ give a collision at the first index where they differ. With depth counted below the top nodes, and a salted leaf of two hashes, $k$ is the greatest depth plus 2.

For each tree, a proof lists the sorted set $`\mathcal{Q}_j`$ of positions that $\mathcal{V}$ asks for when it is answered from the openings. It gives one path for each of them, and nothing else.

**Fiat–Shamir form.** Challenges come from a random oracle $G$ on a finite domain, which no circuit evaluates. The direct data reach it only through public digests:

```math
d_j=h^{\mathrm{dig}}(\mathrm{ctx},\mu_j),\qquad y_j=(\mathrm{ctx},j,x,d_1,\ldots,d_j),\qquad G(y_j)=(0^g,\rho_j).
```

The point $y_j$ is encoded injectively and queried in full. The answer holds the whole challenge, which is 1,120 bits for 70 positions of 16 bits. An answer is *valid* if its first $g$ bits are zero, which has probability $\varpi=2^{-g}$. The prover *grinds*, trying nonces until it gets a valid answer. The nonce is the last direct datum of round $j$, so each try recomputes $d_j$. Honest grinding gives up after a fixed number of steps, since $T$ is a strict bound.

The context ctx is fixed by consensus. It names the network, the protocol, the relation and the exact verifier. It also holds the digest of the reference string, the keys or names of $h$ and $h^{\mathrm{dig}}$, and all parameters: $g$, $r$, every $\ell_j$ and $t_j$, the tree shapes, the hash widths and the domain tags.

**Setup and round-by-round error.** A setup value (reference string, trapdoor and hash key) is sampled before time 0, and is used only as a control. The time to sample it counts in $T$, as idle steps. We use round-by-round knowledge soundness in this form.

*Hypothesis (R).* For each setup value there are sets $`\mathrm{Bad}_j(y_j,\mu_j,\pi_{\le j},\rho_{<j})`$, of density at most $e_j$ among challenges, and an algorithm $\mathsf{Ext}$ with the following property. If $\mathcal{V}$ accepts a transcript and no $\rho_j$ is in $`\mathrm{Bad}_j`$, then $\mathsf{Ext}$ of the transcript is a witness for $x$. Put $e=\sum e_j$.

Two common shortcuts in drawing challenges change the errors $e_j$. If $a$ integers are each reduced from a string with $s$ more bits than the range needs, no value is more than $(1+2^{-s})^a$ times as likely as under the uniform law, so $e_j$ grows by at most that factor. If $\rho_j$ is a seed of $\lambda$ bits, let $G$ expand it at points that belong to no round, separately for each $j$. Those cells are only ever controls, so they count as part of the setup, with no time to sample. For fixed earlier data, a Chernoff bound shows that more than $2e_j2^{\lambda}$ seeds are bad with probability at most $`\exp(-e_j2^{\lambda}/3)`$. By a union bound over all such data, of $n$ bits, $e_j$ at most doubles except with probability $`2^n\exp(-e_j2^{\lambda}/3)`$ over the expansion, and the bounds lose that probability divided by $b$. This is negligible for a 256-bit seed at $e_j=2^{-142}$, and the argument gives nothing at $2^{-255.5}$.

**The adversary.** We purify the oracle: each point $y$ has a *cell*, a register that holds $G(y)$ and starts in the uniform state $|+\rangle$. The adversary $\mathcal{A}$ is a sequence of unitary steps $`U_0,\ldots,U_{T_0-1}`$ on the space $\mathcal{S}$ of work registers and cells. It has two query registers, each holding a flag and a point, and its steps use them alternately. A step is controlled on its query register, and leaves that register unchanged. If the flag is set, the step is also controlled on the cell of that point. It touches no other cell. The number $q$ bounds the expected number of set flags in a run, so the times of the queries need not be fixed.

At the end $\mathcal{A}$ has written one proof to its registers, with all the $y_j$, $\mu_j$, $`\mathcal{Q}_j`$ and paths. Call its final state $\phi$. The predicate $\Pi$ says that the answers, digests and paths are valid, that $\mathcal{V}$ accepts, and that a given efficient extra predicate holds. For a pair $\mathsf{b}=(j,y)$ of a round and a point, $`\Pi_{\mathsf{b}}`$ says in addition that $y_j=y$.

We append the check to the run. The *tail* $`U_{T_0},\ldots,U_{T-1}`$ computes $`\Pi_{\mathsf{b}}`$ reversibly into a flag, on ancillas that start at zero, using $\mathcal{S}$ and a copy of $\mathsf{b}$ only as controls. Put $\bar{T}=T+1$, and assume $q\le T$, $T\ge 4000$ and $b'=\Vert\Pi\phi\Vert^2\ge b$. Honest parties run inside $\mathcal{A}$ and count in $T$, as does whatever picks out the proof to be extracted.

The extra predicate is what gives soundness (Corollary 3). The theorems hold however a prover grinds. Zero knowledge asks more of an honest prover that keeps its randomness fixed while it tries nonces, since two clones could answer different challenges with the same randomness. Such a prover must derive it from a secret key, fresh bits and all its inputs, and take the least valid nonce.

**Games.** In the collapsing game, a machine outputs a classical value and a register supported on its preimages. The register is measured or not, and the machine then outputs a bit. This is Definition 22 of [Unruh](https://eprint.iacr.org/2015/361), or Definition 3 of [Czajkowski et al.](https://eprint.iacr.org/2017/771) when there is an oracle. The functions $`\mathrm{cl}(\tau_1,\tau_2)`$ and $`\mathrm{cl}^{\mathrm{dig}}(\tau_1,\tau_2)`$ bound the difference between the two probabilities of output 1, for $h$ and $h^{\mathrm{dig}}$, if the *first stage*, up to handing over the register, takes strict time $\tau_1$ and the *second stage* takes $\tau_2$. With one argument, $\mathrm{cl}(\tau)$ bounds it whenever $\tau_1+\tau_2\le\tau$. Likewise $\mathrm{cr}(\tau)$ bounds the probability of finding a collision of $h$.

The results come in two forms. In the *keyed form* the challenger samples the key, and all probabilities include it. The hashes $h$ and $h^{\mathrm{dig}}$ have one key or independent keys, the rest of the setup is independent of these, and a reduction samples the parts that its challenger does not. Machines may hold quantum advice that is independent of the key and of $G$. A random function falls under this form, and so does a key drawn from $G$ at a point that belongs to no round. In the *fixed form* the functions are fixed, $\mathcal{A}$ has no advice, and the reduction samples the rest of the setup itself. Either way, each theorem gives an explicit reduction at one size.

### Cost

The unit of time is one hash call. A step of $\mathcal{A}$ is worth at most one unit, that is, one call of a hash or of $G$. Reductions simulate $G$ with the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which stores only the cells that have left the uniform state. This *database* is kept in a history-independent layout, and grows by at most one entry per step.

The database lives in quantum RAM, which holds quantum data and is read and written at addresses in superposition. We assume that the cost of an access does not grow with the database. (Lemma 17 of [the page on encrypted witnesses](../recursion/registered-escrow-leaves.md) builds such a database from addressable quantum memory, at a cost logarithmic in its size and linear in the bit length of an entry.)

Our figures charge one unit for taking a cell out by its point and putting it back, as an associative memory could. From addressable memory, Lemma 6 of [the quantum tower theorem](tower-quantum-theorem.md) does this for the $2^{128}$ entries of the longest game at length $2^{16}$, within an error of $2^{-20}$, in about 27 million gates. At $2^{18.2}$ gates to a unit (Section F) that is about 90 units, and we estimate that the entry 398 becomes 413 ([assumptions.py](../../code/quantum-proofs/table-filling-extraction/assumptions.py)). Most of those gates evaluate the table's own hash function. If a keyed hash may serve instead, as a pseudorandom function, about 9 units are left, and the entry is 404.

A *clock step* applies $`U_{\tau}`$ or $`U_{\tau}^{*}`$ for an index $\tau$ in superposition, or a reflection on one cell or flag. It costs $c$ units, where $c$ is a parameter of the model. Gates are exact.

We do not charge for work that makes no hash call and does not depend on $\mathcal{A}$. That covers copies, control gates and the counters of Fill. In each pass (Section C), it covers one access to a register of Fill, at most $rt$ lookups in the extractor's tables, and reading a list of coefficients that depends only on the parameters and is computed beforehand. The algorithm $\mathsf{Ext}$ runs once, at the end, and in no game.

### The cost of a clock step

The value of $c$ depends on what is counted and on how $\mathcal{A}$ is stored. Write a step as $`U_{\tau}=B_{\tau}OA_{\tau}`$, where $`A_{\tau}`$ and $`B_{\tau}`$ make no call, and $O$ adds the answer of $h$, $h^{\mathrm{dig}}$ or $G$, or nothing, to a register by exclusive or. Then $O^2=1$ and $`U_{\tau}^{*}=A_{\tau}^{*}OB_{\tau}^{*}`$. So a clock step applies $`A_{\tau}`$ or $`B_{\tau}^{*}`$ according to its direction, then $O$ once for both directions, and then $`B_{\tau}`$ or $`A_{\tau}^{*}`$.

- *Calls only.* A clock step makes one hash call, so $c=1$. This is the count for a bound against a random function.
- *A RAM program.* The program counter is part of the state, and the tail keeps its own among its ancillas. So $`U_{\tau}`$ depends only on the parity of $\tau$, which names the query register, and on whether $\tau\ge T_0$, which names the counter. Nothing has to be fetched by $\tau$. Let a share $w\in[0,1]$ of a step's unit go to $A$ and $B$, and the rest to the call. A clock step runs $A$, $B$ and their inverses, each under a control, for $2w$. It makes the hash call, for $1-w$, taking $h$ and $h^{\mathrm{dig}}$ to share one circuit. It also takes one cell out of the database and puts it back, since some branches query $G$, and we charge one unit for that. The sum is $c=2+w\le 3$, and we take $c=3$. If calls and other work fill separate steps, of a unit each, a clock step runs both kinds and $c$ is 4. It is 3 again when that work consists of self-inverse instructions, which a clock step runs once, in an order set by its direction.
- *A list of gates on three wires.* For each gate, the clock step fetches its description, swaps the three wires into a fixed register, applies the gate or its inverse, swaps them back and undoes the fetch. That is 8 accesses for each gate, so $c$ is about 8 if an access costs as much as a gate.
- *The same, with accesses charged by the bit.* An address into a memory of $2^{64}$ wires has 64 bits. At one gate for each address bit, $c$ is about $8\cdot 64=2^9$.

All times are proportional to $c$, so under the cubic bound each doubling of $c$ adds 3 bits to a width.

## B. Tools

This section collects two operator inequalities, a polynomial that smooths a step, and a bound on what one query can do.

For an operator $Z\ge 0$, the *potential* $\langle u\rangle_Z$ of a vector $u$ is the least $C$ with $|\langle\psi|u\rangle|^2\le C\langle\psi|Z|\psi\rangle$ for all $\psi$. If $Z$ is invertible this is $\langle u|Z^{-1}|u\rangle$, so a vector of small potential has little weight on small eigenvalues. That is part (a) below. Part (b) says that if a test $M$ rarely accepts the states of some subspace, then a state that passes the test has little weight there.

**Lemma 1.** (a) If $u=\sum\alpha_lb_l$ in an eigenbasis of $Z$ with eigenvalues $\lambda_l$, then $\sum|\alpha_l|^2/\lambda_l\le\langle u\rangle_Z$, with $0/0=0$.

(b) If $0\le M\le 1$, $\Xi$ is a projector, $\Vert\Xi M\Xi\Vert\le e'$ and $\chi>0$, then $\Xi\le(1+\chi)(1-M)+(1+1/\chi)e'$.

*Proof.* (a) Taking $\psi=b_l$ settles the terms with $\lambda_l=0$. Then take $\psi=\sum\alpha_lb_l/\lambda_l$.

(b) We have $\Vert\Xi u\Vert\le\Vert(1-M)u\Vert+\Vert\Xi Mu\Vert$, with $(1-M)^2\le 1-M$ and $\Vert\Xi M\Vert^2=\Vert\Xi M^2\Xi\Vert\le e'$. Now use $(\alpha+\alpha')^2\le(1+\chi)\alpha^2+(1+1/\chi)\alpha^{\prime 2}$. ∎

The next polynomial, $Y_L$, vanishes at 0 and levels off near 1 once $\xi$ is well above $1/L^2$. It drives the clock test. For odd $L$ it is the success probability of the fixed-point search of [Yoder, Low and Chuang](https://arxiv.org/abs/1409.3305), which is Fact Y of [the page on encrypted witnesses](../recursion/registered-escrow-leaves.md).

**Lemma 2.** Let $L$ be an integer and $2\le A\le L$. Put

```math
Y_L(\xi)=1-\frac{\mathrm{T}_L\big(\cosh(A/L)\sqrt{1-\xi}\big)^2}{\cosh^2A},\qquad\vartheta_L=\frac{L\tanh A}{\tanh(A/L)},\qquad c_A=\max_{0\le X\le A^2}\frac{X\sinh^2\sqrt{A^2-X}}{\cosh^2A}.
```

On $(0,1]$ we have $Y_L\le\vartheta_L\xi$ and $1-Y_L\le\cosh^{-2}A+c_A/(L^2\xi)$. Also $c_A\le A/2.718$.

*Proof.* Put $\alpha=A/L$ and $\varsigma=(1-\xi)\cosh^2\alpha$. If $`\varsigma<1`$, then $1-Y_L\le\cosh^{-2}A$ and $\vartheta_L\xi>L\tanh\alpha\tanh A\ge 2\tanh 1\tanh 2>1$, so both bounds hold.

Otherwise write $\varsigma=\cosh^2\alpha'$, so that $1-Y_L=\cosh^2(L\alpha')/\cosh^2A$. The polynomial $`\mathrm{T}_L(\sqrt{\varsigma})^2`$ in $\varsigma$ has all its roots in $[0,1)$, so it is convex on $\varsigma\ge 1$. Hence $1-Y_L$ lies above its tangent at $\xi=0$, which has slope $-\vartheta_L$. This is the first bound. For the second, $\sinh^2\sqrt{X}$ has derivative at most $\sinh(2\alpha)/(2\alpha)\le\cosh^2\alpha$ on $[0,\alpha^2]$. So $\xi\cosh^2\alpha=\sinh^2\alpha-\sinh^2\alpha'\le(\alpha^2-\alpha^{\prime 2})\cosh^2\alpha$, that is, $L\alpha'\le\sqrt{A^2-L^2\xi}$. Now take $X=L^2\xi$ in $c_A$. Finally, $\sqrt{A^2-X}-A\le-X/(2A)$ gives $c_A\le\max X\mathrm{e}^{-X/A}$. ∎

The last tool limits how fast queries can move a cell away from the uniform state and into a given set of answers.

**Lemma 3 (one query).** Let $P=|+\rangle\langle+|$ on a cell, let $\Xi$ project on a set of answers of density $I$, and let $O$ be a unitary controlled on the cell. Then

```math
\Vert\Xi(1-P)O\psi\Vert^2\le\Vert\Xi(1-P)\psi\Vert^2+\min(1,2\sqrt{I})\Vert\psi\Vert^2,
```

and

```math
\Vert\Xi(1-P)O\psi\Vert\le\Vert\Xi(1-P)\psi\Vert+2\sqrt{I}\Vert\psi\Vert.
```

*Proof.* The unitary $O$ commutes with $\Xi$, and $\Vert\Xi P\Vert=\sqrt{I}$. So the second bound follows from $\Xi(1-P)O=O\Xi(1-P)+O\Xi P-\Xi PO$.

For the first, put $R=\Xi-(1-P)\Xi(1-P)=\Xi P+P\Xi-IP$. The increase to be bounded is $\langle\psi|R|\psi\rangle-\langle O\psi|R|O\psi\rangle$. On the span of $|+\rangle$ and $\Xi|+\rangle$, $R$ has trace $I$ and determinant $-(I-I^2)$, and it vanishes on the complement. So its spectrum lies in an interval of length $\sqrt{4I-3I^2}\le 2\sqrt{I}$. The left side is also at most $\Vert\psi\Vert^2$, which gives the minimum. ∎

## C. The clock test

We want a test that the prover's successful state usually passes, and that a state usually fails if its challenge is confined to a small set. As long as the extractor's state keeps passing, its challenge is then unlikely to be bad for the table, whatever the table turns out to be.

The difference between the two lies in the past. No step changes the value in a cell, so a cell that is confined to a small set stays confined when we run the prover backward. In the real run, every cell began uniform. A single rewind turns this difference into an advantage of order $1/q$ (Theorem 1(c) of [the clock test for a single challenge](clock-test.md)). We need a constant, and get it by putting the time itself in superposition, as in quantum algorithms built from span programs.

Fix a pair $\mathsf{b}=(j,y)$. On the cell of $y$, let $P=|+\rangle\langle+|$, let $V$ project on the valid answers, and let $P^v$ project on their uniform superposition. Then $VP=P^vVP$ has norm $\sqrt{\varpi}$. The times $\tau\le T_0$, up to the start of the tail, are called *marks*. Put $p_0=0.499$ and

```math
Q=\Big(\sqrt{\min(1,2\sqrt{\varpi})\big(q-q^2/(2\bar{T})\big)}+\sqrt{r\varpi}\Big)^2,\qquad\kappa=\frac{(2q+r)\varpi}{\bar{T}Q},
```

```math
p_g=2p_0\kappa,\qquad\Phi=\bar{T}^2\big(\sqrt{5.02\,Q/b}+1.16\sqrt{r}\big)^2+1000r.
```

As $Q\ge(2q+r)\varpi/4$, we have $`p_g\le 4/\bar{T}<0.001`$.

**The clock operator.** Add a clock register $\tau\in[0,T]$, and let $`E_{\tau}`$ project on the vectors $`|\tau\rangle\psi-|\tau+1\rangle U_{\tau}\psi`$. Let $\Pi^0$ and $\Pi^1$ be the sums of $`E_{\tau}`$ over even and over odd $`\tau<T`$. To the one that lacks $`E_{T-1}`$, add $|T\rangle\langle T|\otimes[\mathrm{flag}=0]$. Let $\Pi^g$ be the sum of $|\tau\rangle\langle\tau|\otimes P^v$ over the marks. All three are projectors, and we put

```math
\mathcal{H}_{\mathsf{b}}=p_0(\Pi^0+\Pi^1)+p_g\Pi^g\le 0.999.
```

This operator is easier to read in another frame. Conjugate it by the unitary that, controlled on $\tau$, moves a state from time $T_0$ to time $\tau$, which costs at most $T$ clock steps. The subspace with the tail's ancillas at zero is then invariant, since the marks precede the tail and the flag at time $T$ equals $`\Pi_{\mathsf{b}}`$. A vector of that subspace is a list $`(\psi_{\tau})`$ of vectors in $\mathcal{S}$. Write $`\Delta_{\tau}=\psi_{\tau+1}-\psi_{\tau}`$, and write $X^{(\tau)}$ for the conjugate of $X$ by $`U_{T_0-1}\cdots U_{\tau}`$. Then

```math
\langle\psi|\mathcal{H}_{\mathsf{b}}|\psi\rangle=\frac{p_0}{2}\sum_{\tau<T}\Vert\Delta_{\tau}\Vert^2+p_0\Vert(1-\Pi_{\mathsf{b}})\psi_T\Vert^2+p_g\sum_{\mathrm{marks}}\Vert P^{v(\tau)}\psi_{\tau}\Vert^2.
```

The first term vanishes if the list is the history of a single state, and the second if that history ends in acceptance. The third measures how nearly uniform the challenge is along the way. The history of a state $u$ is the constant list $u/\sqrt{\bar{T}}$, which we call $\mathsf{J}u$. The setup value is a control register with a purifying copy, so every weight and sum here is an average over the setup.

The next lemma separates our two cases. A confined challenge gives a history on which $`\mathcal{H}_{\mathsf{b}}`$ is tiny. The prover's real history has bounded potential, and so has little weight on eigenvalues far below $1/\Phi$.

**Lemma 4 (clock).** (a) $`\sum_{\mathsf{b}}\langle \mathsf{J}\Pi_{\mathsf{b}}\phi\rangle_{\mathcal{H}_{\mathsf{b}}}\le(\Phi-1000r)\,b'`$.

(b) If $`u=\Pi_{\mathsf{b}}u`$ has the cell of $y$ in a fixed set of density $e'$ among valid answers, then $`\langle \mathsf{J}u|\mathcal{H}_{\mathsf{b}}|\mathsf{J}u\rangle\le\kappa e'\Vert u\Vert^2`$.

*Proof.* (a) We follow the part of the state in which the cell is valid and has left the uniform state, $`\mathsf{w}_{\tau}=V(1-P^{(\tau)})\phi`$. It starts at $`\mathsf{w}_0=0`$. Since $V$ commutes with every step, $`\mathsf{w}_{\tau}`$ changes only when $y$ is queried.

In the conjugated frame, let $`X_{\tau}`$ say that step $`\tau<T_0`$ queries $y$, let $`X_{T_0}`$ say that $y_j=y$, and put $`X_{-1}=0`$. Points of different rounds differ, so $`\sum_{\mathsf{b}}X_{\tau}\le 1`$ for $`\tau<T_0`$. Also $`\sum_{\mathsf{b}}X_{T_0}\le r`$ and $`\sum_{\mathsf{b},\tau<T_0}\Vert X_{\tau}\phi\Vert^2\le q`$. Off $`X_{\tau}`$ the step does not touch the cell, so $`P^{(\tau)}-P^{(\tau+1)}=(P^{(\tau)}-P^{(\tau+1)})X_{\tau}`$.

We adjust $`\mathsf{w}_{\tau}`$ so that its increments are ones that the marks can see. Put $`\mathsf{w}'_{\tau}=\mathsf{w}_{\tau}+VP^{(\tau)}X_{\tau}\phi`$ for $\tau\le T_0$, keep it constant afterward, and put $`\mathsf{w}'_{-1}=0`$. For $\tau\le T_0$ the increment is

```math
\mathsf{g}_{\tau}=\mathsf{w}'_{\tau}-\mathsf{w}'_{\tau-1}=VP^{(\tau)}(X_{\tau}-X_{\tau-1})\phi,
```

which lies in the range of $P^{v(\tau)}$. A step keeps its query register, so $`X_{\tau}`$ and $`X_{\tau-1}`$ are both diagonal at time $\tau$. Hence $`(X_{\tau}-X_{\tau-1})^2\le X_{\tau}+X_{\tau-1}`$, and $`\sum_{\mathsf{b},\tau}\Vert\mathsf{g}_{\tau}\Vert^2\le(2q+r)\varpi`$.

Splitting the state along $`X_{\tau}`$, Lemma 3 gives $`\sum_{\mathsf{b}}\Vert\mathsf{w}_{\tau}\Vert^2\le\min(1,2\sqrt{\varpi})\min(\tau,q)`$. As $`\sum_{\tau\le T}\min(\tau,q)\le\bar{T}q-q^2/2`$, Minkowski's inequality gives $`\sum_{\mathsf{b},\tau\le T}\Vert\mathsf{w}'_{\tau}\Vert^2\le\bar{T}Q`$.

Now put $`u=\Pi_{\mathsf{b}}\phi`$. Since $`\Pi_{\mathsf{b}}=\Pi_{\mathsf{b}}V=\Pi_{\mathsf{b}}X_{T_0}`$ and $`X_{T_0}`$ commutes with $VP$, we have $`u=\Pi_{\mathsf{b}}\mathsf{w}'_T`$. For any list $\psi$, summation by parts gives

```math
\langle\psi_T|u\rangle=\sum_{\tau<T}\langle\Delta_{\tau}|\mathsf{w}'_{\tau}\rangle+\sum_{\tau}\langle P^{v(\tau)}\psi_{\tau}|\mathsf{g}_{\tau}\rangle-\langle(1-\Pi_{\mathsf{b}})\psi_T|\mathsf{w}'_T\rangle.
```

Each of the three parts matches a term of $`\langle\psi|\mathcal{H}_{\mathsf{b}}|\psi\rangle`$. By Cauchy–Schwarz, $`|\langle\psi_T|u\rangle|^2\le R_{\mathsf{b}}\langle\psi|\mathcal{H}_{\mathsf{b}}|\psi\rangle`$, where $`\sum R_{\mathsf{b}}\le 2\bar{T}Q/p_0+(2q+r)\varpi/p_g=2.5\,\bar{T}Q/p_0`$.

Last, we pass from the final entry of the list to the whole of it, by $`\langle\psi|\mathsf{J}u\rangle=\sqrt{\bar{T}}\langle\psi_T|u\rangle-\bar{T}^{-1/2}\sum_{\tau<T}(\tau+1)\langle\Delta_{\tau}|u\rangle`$. So the square root of the potential of $\mathsf{J}u$ is at most $`(\bar{T}R_{\mathsf{b}})^{1/2}+\bar{T}\sqrt{2/(3p_0)}\,\Vert u\Vert`$. Sum over $\mathsf{b}$ by Minkowski's inequality, with $\sum\Vert u\Vert^2=rb'$ and $b'\ge b$.

(b) Only the marks contribute on $\mathsf{J}u$. The projector $\Xi$ on the set commutes with every step, and $\Vert P^v\Xi\Vert^2\le e'$. There are at most $\bar{T}$ marks, and $p_g\le\kappa$. ∎

**The test.** We now have to tell eigenvalues near $\kappa e'$ from those above about $1/\Phi$. The step $Y_L$ does this with $L$ of order $\sqrt{\Phi}$, if $\kappa\Phi e'$ is small. The test has parameters $(L,A)$ with $2\le A\le L$, and applies $Y_L$ as follows.

Add a four-valued register in a state $|\mathsf{v}\rangle$ with weights $p_0$, $p_0$, $p_g$ and $1-2p_0-p_g$. Put $B=|\mathsf{v}\rangle\langle\mathsf{v}|$, and let $\mathrm{Acc}$ apply $\Pi^0$, $\Pi^1$, $\Pi^g$ or 0 according to that register. Then $`B\,\mathrm{Acc}\,B=\mathcal{H}_{\mathsf{b}}`$ on the range of $B$. Put $R_B=2B-1$ and $`R_A=1-2\,\mathrm{Acc}`$. The reflection $R_A$ is one clock step, because $`1-2E_{\tau}=|\tau+1\rangle\langle\tau|\otimes U_{\tau}+|\tau\rangle\langle\tau+1|\otimes U_{\tau}^{*}`$ on its two times. By Jordan's lemma, an eigenvector of $`\mathcal{H}_{\mathsf{b}}`$ with eigenvalue $\sin^2\theta$ lies in a plane that $R_BR_A$ and $R_AR_B$ rotate by $\pm 2\theta$, and orthogonal eigenvectors give orthogonal planes.

We take a weighted average of such rotations. Write $`\mathrm{T}_L(\cosh(A/L)\cos\varphi)=\sum_{n=0}^L\mathsf{t}_n\mathrm{e}^{i(2n-L)\varphi}`$, so that $`\sum\mathsf{t}_n=\cosh A`$. All the $`\mathsf{t}_n`$ are nonnegative. To see this, expand $`\mathrm{T}_L(X+\gamma X)`$ for $\gamma\ge 0$ by Taylor's formula, and note that differentiation and multiplication by $X$ keep Chebyshev coefficients nonnegative.

On input $u$, the test prepares $\mathsf{J}u$, $|\mathsf{v}\rangle$, and a register in the state $`\sum_n\sqrt{\mathsf{t}_n/\cosh A}\,|n\rangle`$, the last from a list of partial sums. It makes $L$ rotations, the $i$-th forward if $i\le n$ and backward otherwise. It rejects if that last register is still in its initial state. On both eigenvectors of a plane, the amplitude of rejection is $`\mathrm{T}_L(\cosh(A/L)\cos 2\theta)/\cosh A`$. So the test takes $T+L$ clock steps. On the range of $`\Pi_{\mathsf{b}}`$, where we use it, the probability that it accepts is the mean of its *accepting operator*

```math
\Pi_{\mathsf{b}}\mathsf{J}^{*}\,Y_L\big(4\mathcal{H}_{\mathsf{b}}(1-\mathcal{H}_{\mathsf{b}})\big)\,\mathsf{J}\Pi_{\mathsf{b}}.
```

**The energy.** To test round $j$ without knowing its point, copy $y_j$ first. This gives $M_j$, the sum of the operators above over $y$. The extractor will also measure the direct data, so we copy $\mu_j$ as well. That gives $`\tilde{M}_j=\sum_{\mu}\Pi_{\mu}M_j\Pi_{\mu}`$, where $`\Pi_{\mu}`$ says that $\mu_j=\mu$. For a state in the range of $\Pi$, the energy of round $j$ is the probability of failing this test, $`F_j=\Pi-\tilde{M}_j`$. Put $\vartheta=4\kappa\vartheta_L$. A *pass* is $3T+L$ clock steps, enough for one test and two tails, and takes time $t_L=c(3T+L)$.

**The start.** Every reduction begins by preparing the successful state $\Pi\phi/\sqrt{b'}$. In the keyed form it runs $\mathcal{A}$ once and measures $\Pi$, in time $2cT$. If that fails, it forfeits its game by submitting a classical preimage with its image and outputting 0. For this form put $\hat{b}=b$ and $t_0=0$.

In the fixed form the reduction repeats this up to $\lceil 35/b\rceil$ times, with fresh registers, a fresh setup and a fresh oracle, and goes on from the first success. The tries are independent, so all fail with probability at most $`\mathrm{e}^{-35}<2^{-50}`$. For this form put $\hat{b}=1-2^{-50}$ and $t_0=2cT\lceil 35/b\rceil$. In both forms the start succeeds with probability at least $\hat{b}$.

The extractor needs three facts about $F_j$. It can measure the direct data and the earlier challenges for free, the energy is low at the start, and low energy makes a bad challenge unlikely.

**Lemma 5.** (a) $F_j$ commutes with the values of $`y_{\le j}`$, $`\mu_{\le j}`$, $`\rho_{<j}`$ and the setup.

(b) On $\Pi\phi/\sqrt{b'}$,

```math
\sum_j\langle F_j\rangle\le\mathcal{E}_0=r\cosh^{-2}A+\frac{c_A\Phi}{4L^2}+\frac{r\,\mathrm{cl}^{\mathrm{dig}}(t_0+2cT,\,t_L)}{\hat{b}}.
```

(c) Take $\chi>0$ and a vector in the range of $\Pi$ with fixed $y_j$ and $\mu_j$. Its weight on $\rho_j$ lying in a fixed set of density $e_j$ is at most $(1+\chi)\langle F_j\rangle+(1+1/\chi)\vartheta e_j\langle 1\rangle$.

*Proof.* (a) The point $y_j$ fixes the earlier points, and $\mu_j$ contains the earlier data. The operators $`\mathcal{H}_{\mathsf{b}}`$, $\mathsf{J}$ and $`\Pi_{\mathsf{b}}`$ use other cells only as controls.

(b) On $(0,0.999]$ we have $1/(\lambda(1-\lambda))\le 1/\lambda+1000$. So Lemmas 2, 1(a) and 4(a) bound $\sum\langle\Pi-M_j\rangle$ by the first two terms. The third pays for copying $\mu_j$, through a collapsing game on the digest. Its first stage starts, measures $y_j$, and submits $d_j$ and the register $(\mathrm{ctx},\mu_j)$. Its second stage runs the test. The difference between the two games is $`\langle M_j-\tilde{M}_j\rangle`$ times the probability of a successful start.

(c) For these fixed values, Lemma 2 gives $`\tilde{M}_j\le 4\vartheta_L\Pi_{\mu}\Pi_{\mathsf{b}}\mathsf{J}^{*}\mathcal{H}_{\mathsf{b}}\mathsf{J}\Pi_{\mathsf{b}}\Pi_{\mu}`$. Apply Lemmas 4(b) and 1(b), both of which survive tensoring with other registers. ∎

## D. Filling the tables

We fill the tables round by round, with the clock tests as part of the energy. Each challenge is measured only after the table before it is fixed, and low energy then makes it unlikely to be bad for that table.

### Fill

We restate Lemma 3 of [the page on Kilian's protocol](quantum-kilian-rewinding.md), with the remarks that follow its proof. A program has produced some classical outcomes and a state, of total weight at most 1. An isometry $\iota$ applies a unitary to the state and clean ancillas, and $`\hat{X}=\iota^{*}X\iota`$. The *transcripts* $\omega$ have mutually orthogonal projectors $`V_{\omega}`$ on the target of $\iota$, with sum $V$ (not the $V$ of Section C), and $\omega$ can be written to a register coherently. There are $N$ positions. Each $\omega$ opens at most $t'$ of them, where $1\le t'\le N$, to valid paths of at most $k$ hashes whose first digest is fixed by the outcomes and the position. For a table tb, $V^{\mathrm{tb}}$ sums the $`V_{\omega}`$ whose opened positions are all in tb. Last, $H$ is $\nu$ times the accepting operator of a unitary test on the whole space.

**Fact (Fill).** Let $`0<\zeta\le 1`$ and $`J=\lceil\log_{5/4}(2t'/\zeta)\rceil`$. Let $n$ be the least power of two with $n\ge 66(\nu+\frac{8}{7})JN/\zeta$, and $n_0$ the least integer with $(3/4)^{n_0}\le\zeta/(9J)$. Fill runs $J$ epochs of at most $n+2n_0$ calls, and $J(n+2n_0)\le(160+132\nu)J^2N/\zeta$. A call costs $\iota$, the test for $H$, and their inverses. Fill either *stops*, or outputs a state and a table whose entries are paths opened by some $\omega$. The probability of a stop, plus $\langle H+1-\hat{V}^{\mathrm{tb}}\rangle$ on the other histories, is at most

```math
\langle H+1-\hat{V}\rangle_{\mathrm{before}}+\zeta+0.461\sum(\text{signed differences of }Jk\text{ collapsing games}).
```

Each epoch has $k$ games. Their first stage runs the program and Fill through that epoch's calls, and applies $\iota$. Their second stage makes at most $1+63(\nu+\frac{3}{2})JN/\zeta$ calls of twice the cost. Until it stops, Fill preserves every subspace that is invariant under $H$ and all the $`\hat{V}_{\omega}`$.

### The extractor

Fix $\chi>0$, and an error $`0<\zeta_j\le 1`$ for each round that has a tree. The *table* $S_j$ is a classical list of positions of $\pi_j$ with their paths. Let $`\mathrm{Out}_j`$ say that some $`\mathcal{Q}_{j'}`$ with $`j'<j`$ has a position outside $`S_{j'}`$. The extractor starts on $\Pi\phi$, and for $j=1,\ldots,r$ does the following.

1. Measure $y_j$ and $\mu_j$.
2. If round $j$ has a tree, run Fill as set up below to get $S_j$, and give up if it stops.
3. Measure $\rho_j$.

Then it measures everything, lets $`\pi_j^{*}`$ hold the symbols of $S_j$ with a default elsewhere, and runs $\mathsf{Ext}$.

In round $j$, the isometry $\iota$ copies $(j,y_j)$ as $\mathsf{b}$ and runs the tail, so that its flag equals $\Pi$. A transcript $\omega$ is a value of the registers that hold the points, the direct data, the sets $`\mathcal{Q}_{j'}`$ and the paths, such that $\omega$ extends the measured values, its paths are valid and $`\mathrm{Out}_j`$ fails. The projector $`V_{\omega}`$ says that the flag is set and the registers hold $\omega$. The positions are those of $\pi_j$, so $N=\ell_j$ and $t'=t_j$. We take error $\zeta_j$ and

```math
H=(1+\chi)\sum_{j'\ge j}F_{j'},\qquad\nu_j=(1+\chi)(r-j+1),
```

where each $`F_{j'}`$ vanishes off the range of $\Pi$.

The test for $H$ chooses $j'\ge j$ in uniform superposition, copies $`(j',y_{j'})`$ and $`\mu_{j'}`$, runs the tail and copies its flag. It then prepares the clock and runs backward from time $T$ to time $\tau$, which leaves $\mathsf{J}\Pi\psi$ where the copied flag is set, and makes the $L$ rotations of Section C. It accepts if the copied flag is set and the clock test rejects. Its accepting operator is the mean of the $`F_{j'}`$, and it takes at most $2T+L$ clock steps. With $T$ more for $\iota$, a call of Fill takes $6T+2L$ clock steps, or two passes. These passes are the tests that Theorem 1 counts.

Let $J_j$ be the number of epochs for tree $j$, and number all the epochs in order. For epoch $i$, let $`n_i`$ and $`n_{0,i}`$ be the numbers $n$ and $n_0$ of its tree $j$. The passes of the extractor through epoch $i$, and of the second stage in that epoch's games, number at most

```math
\mathcal{X}_i=1+2\sum_{i'\le i}(n_{i'}+2n_{0,i'}),\qquad K_i=4+252\Big(\nu_j+\frac{3}{2}\Big)\frac{J_j\ell_j}{\zeta_j}.
```

The first pass pays for the keyed start and for reading the $r\le T$ challenges. The first stage of a game needs one more pass, for $\iota$. So put $`\mathrm{cl}_i=\mathrm{cl}\big(t_0+(\mathcal{X}_i+1)t_L,\,K_it_L\big)`$, and let $\mathcal{X}$ be the last $`\mathcal{X}_i`$.

**Theorem 2 (free parameters).** Assume (R). In either form, given a successful start, the extractor outputs a witness with probability at least

```math
1-(1+\chi)\mathcal{E}_0-\sum_j\zeta_j-\frac{0.461k}{\hat{b}}\sum_i\mathrm{cl}_i-\Big(1+\frac{1}{\chi}\Big)\vartheta e-\frac{\mathrm{cr}(t_0+\mathcal{X}t_L)}{\hat{b}}.
```

The five subtracted terms pay for the energy at the start, the positions still missing, the collapsing games, a lucky challenge and a collision.

*Proof.* Condition on a successful start. The state is then $\Pi\phi/\sqrt{b'}$, of weight 1, and we count the setup, which is only ever a control and holds the key in the keyed form, among the outcomes. A game that forfeits after a failed start has its difference multiplied by the probability of success, which is at least $\hat{b}$. So each difference in the conditioned process is at most $`\mathrm{cl}_i/\hat{b}`$, and likewise for the collision. Nothing is repeated or reflected about the initial state in the keyed form, so one key and one copy of the advice are enough.

*The state stays accepted.* In round $j$, the range of $\Pi$ and the subspaces of the measured values are invariant under the $`\hat{V}_{\omega}`$, which are diagonal, and under $H$, by Lemma 5(a). So Fill preserves them. On their intersection $`1-\hat{V}=\mathrm{Out}_j`$, and $`1-\hat{V}^{\mathrm{tb}}=\mathrm{Out}_{j+1}`$ for the table $S_j$. The entries of $S_j$ are valid paths for $\mu_j$.

*The energy stays low.* By Lemma 5(a), measuring $y_j$ and $\mu_j$ keeps $`\langle F_{j'}\rangle`$ for $j'\ge j$, and measuring $\rho_j$ keeps it for $j'>j$. Both keep the diagonal terms. Let $\varphi_j$ be $\langle F_j\rangle$ just before $\rho_j$ is measured, on the histories that have not stopped. Since $`\mathrm{Out}_1=0`$, chaining the Fact over the rounds from Lemma 5(b) gives

```math
(1+\chi)\sum_j\varphi_j+\Pr[\text{stop or }\mathrm{Out}_{r+1}]\le(1+\chi)\mathcal{E}_0+\sum_j\zeta_j+\frac{0.461k}{\hat{b}}\sum_i\mathrm{cl}_i.
```

*The tables yield a witness.* The set $`\mathrm{Bad}_j(y_j,\mu_j,\pi_{\le j}^{*},\rho_{<j})`$ is classical before $\rho_j$ is read, so by Lemma 5(c) it contains $\rho_j$ with probability at most $(1+\chi)\varphi_j+(1+1/\chi)\vartheta e_j$. The final outcome satisfies $\Pi$. If an opened path differs from its table entry, the two give a collision. Suppose that none does, and that $`\mathrm{Out}_{r+1}`$ fails. By induction on its queries, $\mathcal{V}$ then asks for the same positions of $`\pi^{*}`$, gets the same symbols and accepts. By (R), some challenge is bad or $\mathsf{Ext}$ gives a witness. Add up the failures. ∎

*Proof of Theorem 1.* Apply the keyed form of Theorem 2 with $\chi=1/3$, $\zeta_j=1/(4r)$, $A=2+\frac{1}{2}\ln r$ and $L=\lceil\sqrt{A\Phi}\rceil$. Then $J_j\le J$, $\nu_j\le 4r/3$ and $J\ge 10$. So $\mathcal{X}\le 1+(1280r+1408r^2)J^2\Lambda$, and $`K_i\le 4+(152r+135r^2)J^2\Lambda`$, which gives $`\mathcal{X}_i+1+K_i\le K`$. There are at most $Jr$ epochs. We have $`r\cosh^{-2}A<0.0733`$, $`c_A\Phi/(4L^2)<0.092`$ and $`\vartheta\le 4\kappa L(L/A+1)<4.1\kappa\Phi`$. Finally, $1-\frac{4}{3}\cdot 0.1653-\frac{1}{4}>0.52$. ∎

### A fixed hash

The same choices in the fixed form give Theorem 1 with $1-2^{-50}$ in place of $b$ in its last three terms, and with $t_0$ added to their times (for the digest, to the first time). The success probability $b$ then enters only through $\Phi$ and $t_0$.

This stronger statement is false for keyed families, because a prover can live on a few weak keys. Let $h$ be constant on a set of keys of density $10^{-6}$, and a wide random function on the others. Take an oracle proof with tiny $e$, in which a prover can always win by picking its symbols after the challenges. Such a prover wins on a false $x$ with $b\approx 10^{-6}$, while all three advantages are at most about $10^{-6}$. Without the factors $1/b$ the bound would be close to $1/2$, although no witness exists. Lemma 6 averages over a random function, which is a key in this sense. So a width for the fixed form rests on an assumption about the one hash in use: that the programs of Theorem 2 do no better against it than Lemma 6 allows against a random function.

### Soundness

**Corollary 3 (soundness).** Let the extra predicate in $\Pi$ imply that $x$ is false. If the bound of Theorem 1 or 2 is positive at some $b$, then $`\Vert\Pi\phi\Vert^2<b`$.

*Proof.* Otherwise the theorem applies, and the extractor outputs a witness with positive probability. Its final outcome satisfies $\Pi$, so $x$ has no witness. ∎

For an encrypted witness, the statement is a pair of $x'$ and a ciphertext, and it is true if the ciphertext encrypts a witness for $x'$ under a key in the setup, with coins that the relation admits. Suppose that all such encryptions decrypt correctly. The extra predicate says that the decryption under the trapdoor is not a witness for $x'$, which implies that the statement is false.

The predicate is part of the tail, so its time counts once in $T$. At the load of Section F, a check of $2^{40}$ steps changes $T$ by a factor below $1+2^{-22}$, and a width by less than $10^{-5}$ bits. This supposes that $\mathcal{A}$ picks out the proof without the check. If it has to decrypt and check each of $2^{40.5}$ proofs to find that one, the time counts once for each. The entry 398 then becomes 399, 401 or 451 for a check of $2^{20}$, $2^{22}$ or $2^{40}$ steps, with digests of 207, 208 or 259 bits and $e=2^{-122.7}$, $2^{-123.2}$ or $2^{-140.0}$ ([assumptions.py](../../code/quantum-proofs/table-filling-extraction/assumptions.py)).

There are other costs. The proof carries a ciphertext as long as the witness and proves the encryption, which [the page on encrypted witnesses](../recursion/registered-escrow-leaves.md) prices for one scheme. And if the key is a public random string, the reduction first switches to a key with a trapdoor. That step costs one advantage against the pseudorandomness of keys, for a single run of $\mathcal{A}$ with $G$ simulated. At the load of Section F the run takes time up to $cT=2^{64.5}$, or $2^{114.8}$ at that section's price of scans. If the string is a value of $G$, the reduction plants the key there before time 0, at a point that belongs to no round, and keys must then look uniform as bit strings. The switch preserves only events that can be checked without the trapdoor. So it serves an application whose attacker wins in public, and in which a win implies the predicate for the proof that $\mathcal{A}$ picks out.

## E. Bounds for a random function

To turn the theorems into widths, we need values for cl and cr. For a random function, the next lemma bounds both advantages with the same leading term. The reason is that the measurement in the collapsing game does nothing if the oracle's database holds just one preimage of the submitted value. So either the first stage has found a collision, or the second stage must remove one preimage from the database and add another. Each of these two moves has a small amplitude, and the advantage is their product.

**Lemma 6 (the cubic bound).** Take a uniform function with $\mathsf{N}=2^{\sigma}$ outputs, where $\sigma\ge 16$, and count time in queries. Then $\mathrm{cr}(\tau)\le 2\tau^3/\mathsf{N}$ for $\tau\ge 10$, and

```math
\mathrm{cl}(\tau_1,\tau_2)\le\frac{2(\tau_1+2)^3+68(\tau_2+1)^2}{\mathsf{N}}.
```

In particular, $\mathrm{cl}(\tau)\le 2(\tau+3)^3/\mathsf{N}$ for $\tau\ge 30$.

*Proof.* *Collisions.* We use Zhandry's compressed oracle. Purify the function, and add to each cell a vector $|\bot\rangle$, which means "no entry". Apply to each cell the reflection $`\mathsf{C}=1-zz^{*}`$ with $z=|+\rangle-|\bot\rangle$, which swaps these two states. After $i$ queries the basis states are databases with at most $i$ entries. A query acts as $\mathsf{C}O\mathsf{C}$, with $O$ and $P$ as in Lemma 3.

Take a block in which the queried input is fixed, and the rest of the database is fixed and has no collision. The answers that would make one form a set $\Xi$ of density at most $i/\mathsf{N}$, and $\Xi\mathsf{C}=\Xi(1-P)$ on answers. By Lemma 3 and Minkowski's inequality, the norm on databases with a collision is at most $`\sum_{i<\tau}2\sqrt{i/\mathsf{N}}\le\frac{4}{3}\tau^{1.5}/\sqrt{\mathsf{N}}`$.

If the machine outputs distinct inputs $\xi_1,\xi_2$, let $\Sigma$ say that their cells are equal. Then $`\Vert\Sigma-\Sigma(1-P_{\xi_1})(1-P_{\xi_2})\Vert\le 2/\sqrt{\mathsf{N}}`$, and the second term is dominated by the databases with a collision. Finally, $(\frac{4}{3}\tau^{1.5}+2)^2\le 2\tau^3$.

*Collapsing.* The bound with two times is Lemma Y(b) of [a supplement to the ledger reductions](quantum-ledger-reductions-segments.md), for one digest and one query at a time. It is convex along $\tau_1+\tau_2=\tau$, and at both ends it is at most $2(\tau+3)^3/\mathsf{N}$. ∎

## F. The widths in detail

This section explains the widths in the opening and varies our choices. All its figures are in the output of [widths.py](../../code/quantum-proofs/table-filling-extraction/widths.py) or of [assumptions.py](../../code/quantum-proofs/table-filling-extraction/assumptions.py).

**From advantages to widths.** What Theorem 2 asks of any hash is a limit on its advantage at given times. At $2^{60}$ queries the longest game against the tree hash takes $2^{127}$ to $2^{131}$, nine tenths of it in the first stage, and it is allowed an advantage of about $2^{-9}$. The game against the digest takes $2^{65.5}$ in its first stage and $2^{93.5}$ in its second. Lemma 6 turns these times into widths. [Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the collapsing advantage against a random function by $1251\tau^3/2^{\sigma}$ for the total time $\tau$, which would add about 10 bits to a node and 93 to a digest.

A real hash may not follow the cubic bound down to small advantages, or may not price the two stages so differently. So the table of variations also gives widths for a more cautious *square-root value*, $\mathrm{cl}(\tau)=\sqrt{2\tau^3/2^{\sigma}}$ at the total time of both stages. Up to a constant, this is hash bound R of [the same supplement](quantum-ledger-reductions-segments.md). By this value the digests need 298, 308 and 594 bits for the three columns of the opening table. Strictly, Lemma 6 counts queries, so that $c=1$ and quantum RAM is free. We read $\tau$ as time, as one would against a real hash.

**The load.** For the honest work in $T$ we take a year at 50,000 transactions per second, which is $2^{40.5}$ proofs. We choose to charge each one $2^{22.2}$ steps, for proving, grinding and checking, and $r2^g=2^{13}$ queries. Building the tree takes about three hash calls for each position, so this one charge covers all three lengths of the opening table, where the tree takes at most $2^{19.6}$ steps. With an attacker of $2^{60}$ steps, all of them queries, this gives $T=2^{62.9}$ and $\Phi=2^{184.2}$. More honest work costs about 3 bits per doubling of $T$.

Because honest work dominates $T$, assuming a weaker attacker improves the bound only a little. At the widths for $2^{60}$ queries, we bound the success of an attacker that does no work at all only by $2^{-5.2}$. We also assume that $\mathcal{A}$ itself picks out the proof to be extracted. Guessing it among $n'$ proofs would divide $b$ by $n'$. At $n'=2^{40.5}$ the entry 398 becomes 499, with digests of 282 bits and $e=2^{-162.9}$.

**The parameters.** The opening table is for a proof with one tree, in round 1. The tree has 128 top nodes and a salted leaf takes two hashes, so that $k=9$, 11 or 13 for the three lengths. Both rounds' digests are sized so that $`r\,\mathrm{cl}^{\mathrm{dig}}/\hat{b}\le 0.02`$. We set $e=2^{g-11.5}/(qT)$ at $b=0.45$, and proportionally less at smaller $b$. A search on a grid picks $\chi$, $\zeta_1$, $L$ and $A$, and we evaluate Theorem 2 as stated, taking $c_A$ as a grid maximum with a margin of $10^{-4}$.

**A worked example.** The entry 398, for a string of length $2^{16}$, has $\chi=0.12$, $\zeta_1=0.368$, $`4L^2=3\Phi`$ and $A=2.45$. Fill runs 27 epochs with $n=2^{30}$, so the extractor makes $\mathcal{X}=2^{35.8}$ passes of time $t_L=2^{93.5}$. The energy at the start costs 0.377 and the term in $e$ costs 0.087. With $\zeta_1$ and the 0.001 asked for, this leaves 0.167 for the 297 collapsing games and the collision.

At this length, 70 paths of depth 9 and the top nodes come to at most $70\cdot 9+128=758$ nodes. They take 24, 38 or 49 kB at 32, 50 or 64 bytes per node.

**Hashing in a circuit.** Checking the paths takes $tk=770$ hashes at any width. TurboSHAKE256 absorbs 135 bytes of input in one call of its permutation, which holds two nodes of up to 64 bytes and a 7-byte tag. So on the paths of a binary tree, the widths for $2^{60}$ and $2^{64}$ queries cost a circuit no more calls than 256-bit nodes do. But one call also holds four 256-bit nodes, and the paths of a tree of that arity with 256 top nodes take 420 calls and 35 kB, against our 770 calls and 38 kB. Hashing the top nodes into a digest comes on top: 48 calls for our 128 nodes of 50 bytes, 31 at 32 bytes, and 61 for the 256 nodes of the wider tree.

TurboSHAKE256 has no key input, and in the analysis its permutation plays the part of the key. The theorems take $G$ to be independent of that key, so they do not cover a $G$ that uses the same permutation under another tag. For the one real permutation, the widths rest on an assumption about that hash, as in Section D, and cover no prover whose advice depends on it. On a random permutation, [the collapsing bound for sponges](sponge-collapsing-bound.md) prices the two stages in the same way, and adds a term of order $\tau^3/2^{512}$ for its capacity, which is small beside the term for a 400-bit output. The widths for $2^{128}$ queries need a capacity of about 700 bits, which leaves a rate of about 900, and so two calls for each inner node.

**Variations.** The next table gives bits per node for other choices, in the keyed form, at $2^{60}$ queries and length $2^{16}$. Where a change requires more hash calls from an honest proof, we add them to its steps.

| Change | Cubic bound | Square-root value |
|-|-|-|
| None | 398 | 409 |
| Extraction probability 0.1, 0.2 or 0.5 | 399, 401, 408 | 410, 412, 420 |
| Cost of a clock step $c=1$, 8 or $2^9$ | 393, 402, 420 | 404, 413, 431 |
| $2^{35}$ honest proofs | 389 | 399 |
| Grinding $g=18$, with $2^{22.5}$ steps and $2^{19}$ queries per honest proof | 395 | 406 |
| Rounds $r=1$, 3, 6 or 16, with one tree | 396, 399, 402, 406 | 407, 410, 413, 417 |
| A tree in both rounds | 406 | 417 |
| 150 openings | 399 | 410 |
| Length $2^{20}$ or $2^{24}$, with $2^{22.9}$ or $2^{25.7}$ steps per honest proof | 412, 433 | 423, 444 |
| Success probability $b=2^{-10}$ or $2^{-20}$ | 420, 445 | 440, 475 |
| No quantum RAM | 742 | 753 |

Of the choices that keep quantum RAM, the success probability and the length matter most. Each halving of $b$ costs 2.5 bits by the cubic bound or 3.5 by the square-root value, and halves the allowed $e$. At $b=2^{-20}$ the digests need 239 or 364 bits, and $e=2^{-141.3}$. The row with more grinding has $q=2^{60.8}$ and relaxes $e$ to $2^{-117.4}$. Doubling the length adds roughly 3 bits at a fixed load, with up to 3 more once tree building dominates the honest work. At $2^{24}$ the digests need 216 or 308 bits, and $e=2^{-125.7}$. In that row the tree is the only addition to proving. If all the honest work grows in proportion to the length, the nodes at $2^{24}$ need 446 or 458 bits.

**Without quantum RAM.** A clock step must then scan the database, which has at most $i$ entries at step $i$. At $\varsigma$ units per entry, $S$ clock steps take time $cS+\varsigma S^2/2$, and the scans of the attacker's own memory and of the tables are small beside this. A scan spends at least one gate on each bit of an entry's point, which has 300 bits or more. Computing and uncomputing Keccak-f[1600] takes $2\cdot 24\cdot 6400=2^{18.2}$ gates, so we take $\varsigma=300/2^{18.2}=2^{-10}$ as a low value. The longest game has $S=2^{127.5}$ and takes time $2^{244}$, which gives the last row of the table. The digests need 360 bits by the cubic bound. At $\varsigma=1$ all these widths grow by 30.

**The tree hash as an oracle.** If no circuit computes the tree hash, [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove an error of $O(q^2e+q^3/2^{\sigma})$ without rewinding. With constants, Theorem 1(b) of [the page on depth-bounded attackers](depth-bounded-quantum-soundness.md) bounds the probability that an accepted proof yields no witness by $6T^2e2^{-g}+6.02T^32^{-\sigma}+2T2^{-\sigma}$, where every step now counts as a query. That theorem is for the same oracle proof in that page's format, which tags each hash input with its position and chains the rounds' digests. At our load and our $e$, this is below $0.999b$ from 193 bits for $b=0.45$, and from 212 bits for $b=2^{-20}$.

**Against the retry loop.** The loop is the extractor of Theorem H1 of [the page on encrypted witnesses](../recursion/registered-escrow-leaves.md). For a string of length $\ell$ it takes $625\ell^{2.5}(1+22.4/\sqrt{\ell})$ tests and asks for $`3\ell\,\mathrm{cl}+\mathrm{cr}<0.93`$. We estimate its widths by putting these counts on our clock test, with $`4L^2=12.9\,\Phi`$. That theorem assumes correct circuits and a database at unit cost. It is stated only up to $\ell=2^{16}$, so we extrapolate it to $2^{18}$. The loop restarts the prover until it succeeds, so like the fixed form it rests on the assumption about one hash in Section D.

Here are the bits per node by the cubic bound at $2^{60}$ queries, for lengths $2^{14}$, $2^{16}$ and $2^{18}$. For Theorem 1 we let its two terms in the tree hash sum to 0.2, which leaves an extraction probability of 0.14.

| Reduction | $b=0.45$ | $b=2^{-20}$ |
|-|-|-|
| Retry loop (estimate) | 434 / 451 / 468 | 463 / 479 / 496 |
| Theorem 2, fixed form | 391 / 397 / 403 | 419 / 425 / 431 |
| Theorem 2, keyed form | 392 / 398 / 404 | 439 / 445 / 451 |
| Theorem 1 | 408 / 414 / 420 | 455 / 461 / 467 |

In the fixed form, the restarts happen during the first stage of the game against the digest. Theorem 2 in that form therefore needs digests of 223 and 280 bits, whereas the keyed form needs 206 and 239.

**Using the witness.** An application that turns the witness against another hash inherits the extractor's cost. In the worked example that is time $\mathcal{X}t_L=2^{129.2}$, for a success probability of $0.001b=2^{-11.1}$. If the witness gives a collision, it contradicts Lemma 6 once $\sigma>3\cdot 129.2+1+11.1$, that is, from 400 bits. If it gives a preimage of one target, it contradicts a search bound of $4\tau^2/2^{\sigma}$ from 272 bits. A preimage of any of $n'$ targets adds $\log n'$ bits, which gives 313 for one target in each of a year's proofs. All three widths suppose that every witness breaks the hash whenever $\Pi$ holds, since the few that are extracted could otherwise all be harmless.

**Profiles.** Our [two profiles](../../conventions.md#security-bounds) for hash-based proofs are P1, with round error $2^{-128}$ and 256-bit digests, and P2, with $2^{-256}$ and 384 bits. They are meant for about $2^{64}$ and $2^{128}$ queries, and there this reduction covers neither. Counting the bits of grinding, it asks that the round errors sum to $2^{-140}$ and $2^{-267.5}$, and every node width in the opening table is above 384 bits.

**Checks at toy sizes.** [One script](../../code/quantum-proofs/table-filling-extraction/clock_checks.py) checks Lemma 2 on grids, Lemma 3 on random unitaries, and the arithmetic in the proof of Theorem 1. It builds the rotations of the clock test and matches them to their accepting operator within $10^{-12}$. On random three-step provers with two points, the left sides of Lemma 4 reach 0.03 of the bound (a) and 0.80 of the bound (b). [Another](../../code/quantum-proofs/table-filling-extraction/energy_checks.py) runs the test for $H$ on random two-round provers whose digest has a collision. It accepts with the mean of the $F_j$, these commute with the values named in Lemma 5(a), and a confined challenge passes at most 0.72 times as often as the proof of Lemma 5(c) allows. Fill has [tests of its own](../../code/quantum-proofs/quantum-kilian-rewinding/).

## Open questions

Might a sharper reduction shrink the nodes to 256 bits? None of our results exclude it. In the worked example, a game runs $2^{66}$ times as long as the prover itself. That factor is the product of the number of tests, $2^{36}$, and the length of each test.

The cube may also be more than a tree has to pay. It prices any collision that is found while the table fills. But the top nodes are fixed after one run, and after that only a new preimage of one of the $2\ell$ nodes of the tree should matter. Is there a game for the whole tree, with the top nodes handed over first, whose later time $\tau$ costs only about $2\ell\cdot 68\tau^2/2^{\sigma}$ on a random function? The entry 398 would then fall to about $2\cdot 129+17+6+6=287$, where the last 6 bits pay for the number of games. The assumption would be about trees, and no longer about $h$ alone.

We rely on two Merkle paths giving a collision. For a general vector commitment, Lemma 4 of the page on Kilian's protocol bounds the openings that differ from the table in the interactive case. Whether it carries over to Fiat–Shamir is open.
