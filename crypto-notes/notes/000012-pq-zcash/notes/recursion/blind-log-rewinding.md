# Blind logs: extraction at any depth without seeing the tree

[Tachyon](../../01-tachyon.md) merges proofs by recursion: a *merge proof* shows that its children would verify, and then takes their place. With hash-based proofs there is a catch. A child's challenges come from a hash that we model as a random oracle, and the parent's circuit has to compute that same hash. This leaves the random-oracle model, so [recursive designs](../../07-recursion.md) assume that witnesses can be extracted. Can a ledger prove extraction instead, at any depth, without publishing the intermediate proofs or the tree that they form?

Our idea is to leave the oracle to the validators. Provers take their challenges from a public log, validators recompute them, and no circuit calls the oracle. The log holds no proofs, and it is *blind*: it need not say which proof was merged into which. Besides what fixes the shared challenges, it holds just 32 bytes for each proof, one random evaluation of the witness.

Theorem 1 shows that these evaluations are enough. An extractor recovers the witnesses beneath a block by rewinding and reading the log, and its loss depends on the size of the log rather than on the depth. The price is a verifier that reads the whole log, eight round trips per proof and a very slow extractor.

The theorem covers classical attackers, with ideal random oracles and a collision-resistant hash; quantum security is open. It asks the proof system for a soundness property, (D). Section 5 proves it for a merge proof on Keccak that can check its own kind, for predicates that fit its layout, and gives a short *final proof* to end each block, for block predicates that are affine in bits (Proposition 3). For zero-knowledge types, (D) and the final proof are assumptions. Our figures assume 64-byte digests, whose collisions take $2^{255}$ work, a capped log and 24 to 30 bits of proof of work on the challenges. Over $2^{32}$ blocks, the bound then reaches 1/2 at 102 to 105 bits of work, or at 111 to 114 if every chain of merges has to reach a block within two epochs, about a week. It reaches $2^{-20}$ at 76 to 82 bits, which a better read raises to 92 to 99.

## 1. The idea

### Challenges from a clock

Start with an interactive proof of eight rounds. In each round, up to 64 provers send a hash of their messages to a *clock*, which can be anyone. The clock puts the hashes in a Merkle tree and makes one oracle query, on the root and on links to earlier queries. We call this query a *tick*, and its answer is the challenge for all of these provers. The clock has to try nonces until the answer begins with $b$ zeros, the *grinding bits*, so each tick costs about $2^b$ queries, for an attacker too.

The provers who pass through the same eight ticks are a *cohort*. Each has its own *place* among the leaves, and each proof made in this way is a *step*. The ticks go into the log, and validators ask the oracle on every one, so they know the roots and challenges of every cohort. [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) share challenges in this spirit across each level of a recursive argument, and [Ambrona, Beunardeau, Schmitt and Toledo](https://eprint.iacr.org/2022/1352) share them across a batch of PlonK proofs, at depth two.

Now suppose that Bob wants to prove that Alice's proof verifies. His statement depends on the roots and challenges of her cohort. So his own cohort begins by announcing a list of recent cohorts. Validators compute a *table* with one entry for each of them, which holds what Bob's verifier needs to know about that cohort, and they hash the table to a Merkle root. Bob's proof points to one entry and includes the path to it.

Checking Bob's proof against his cohort's roots and challenges now takes only arithmetic and Merkle paths under an ordinary hash. A circuit can do that. So Carol can prove in the same way that Bob's proof verifies, and so on, with proofs of one size.

The log holds the list, which the whole cohort shares, and does not name Bob's choice from it. His proof shows Alice's cohort and her *ports*, the values that her proof passes up to his. It does not name her place, and only Carol needs to see it. All this supposes an honest list: a malicious clock can offer a list with a single candidate, and then the log does name the child. Leaving the child unnamed is also less than hiding it, which takes the masks and zero knowledge of Section 4.4.

### Reading a witness from the log

Ordinary rewinding would be hopeless here. To extract Alice's witness we need many accepted proofs from her, under different challenges. Each of them sits in a witness of Bob's, which takes many reruns to extract, and so the cost multiplies at every level.

We therefore have each prover show a little of its witness in public. The witness is a matrix $\Omega$ over a large field $K$. After the prover has committed to it, a tick draws two vectors $a$ and $a'$, and the prover logs the value $a\Omega a'$. Its proof shows that the value is right.

To see how this helps, shrink the witness to a pair $(x_1,x_2)$, with logged value $a_1x_1+a_2x_2$. The extractor works from the top down, so it already has Bob's witness, and in it Alice's proof. It can therefore trust the value $\omega_0$ that she logged in the real run. It rewinds everyone, honest provers included, to the tick that drew her point. It adds a random $\eta$ to $a_1$, lets the run play out, and reads the value $\omega$ at her place in the new log. If that value is true, then

```math
\frac{\omega-\omega_0}{\eta}=x_1.
```

The value may be a lie, since the extractor opens no proof in a rerun. So it treats the slope as a vote, and waits until two reruns agree. All true values vote for $x_1$. Two lies agree only if they line up with the real run's value, and a rerun gives no hint of where on the line the real run was: it just sees a uniform $a_1$. Two lies at different points of the line therefore agree with probability at most $1/|K|$, and a cap on the log limits the number of lies. Decoding along lines through one known point is a technique of [Sudan, Trevisan and Vadhan](https://doi.org/10.1006/jcss.2000.1730).

Waiting is cheap on average. If the true value reaches the log with probability $\vartheta$, the wait for two takes $2/\vartheta$ reruns. But we wait only if the real run logged the true value, and since the real run is distributed like a rerun, that has probability $\vartheta$ too. That makes two reruns per line for each place that was ever given a challenge, whatever its depth.

It remains to show that commitments bind. For this we build a collision finder, which compares a proof from the real run with proofs at the same place in reruns, and gets those by running the extractor inside each rerun. Rewinding thus nests two deep and no deeper, and it costs one more factor, the number of logged steps.

### The bound

Over the life of a chain that factor grows large, so we divide the log by *labels*. A step may take children only under its own label, and a label expires after two epochs.

Let the witness be a $k_1\times k_2$ matrix, with $K$ of characteristic 2. Let proofs have property (D), with $r$ rounds of soundness errors $\varepsilon_i$ and a commitment to $\ell$ columns, of which at most $t$ are opened. Let every run take time at most $T$ and make at most $Q$ queries, and let ticks have $b$ grinding bits and $n$ places per round. Let an accepted log hold at most $N$ steps, and at most $N_1$ under each of $U$ labels.

Then an attacker gets challenges for at most $Q'=Qn2^{-b}$ places in each round, on average, and reading one witness takes $n_0=(k_1+1)(k_2+1)-1$ lines. For any integer $\nu\ge 2$, Theorem 1 gives an extractor that finds a valid witness for every proof beneath the blocks of one accepted chain, apart from any that a simulator made. It fails with probability at most

```math
\kappa+\frac{1.5QT}{2^{\mu}}+2Q'\sum_i\varepsilon_i+\frac{2n_0N}{\nu-1}+\frac{2n_0Q'\nu^2}{|K|}+\Big(2U+2(r+\ell)Q'+8n_0Q'\big(1+(r+t)N_1\big)\Big)\frac{T}{W}.
```

Here $\kappa$ is the error of the final proof, and the second term is for accidents among the $\mu$-bit links. The third is for lucky challenges. The next two are for lies: the extractor gives up on a line after $\nu$ values, and before that two lies may agree. The last term is for collisions, and $W$ is the work that we assume our finder needs to get one. The extractor makes at most $W/(2T(1+(r+t)N_1))$ reruns per label. Depth enters only through $N_1$ and $N$.

Our figures use these *running parameters*, which Section 10 completes and varies.

| Part | Value |
|-|-|
| Witness | $k_1=64$, $k_2=378$, $\vert K\vert=2^{256}$ |
| Rounds and opened columns | $r+t=40$ |
| Ticks | one per second, with $n=64$ and $b=30$ |
| Cap per block | 4,800 steps, one clock's full rate for 75 seconds |
| Label | two epochs of 4,096 blocks, so $N_1=2^{25.2}$ |
| Chain | at most $2^{32}$ blocks, so $N=2^{44.2}$ and $U=2^{20}$ |
| Collisions | $W=2^{255}$, for 64-byte digests |

The collision term is then $`2^{24.1}\,QT/W`$. At $Q=T=2^{114.8}$ and $\nu=2^{69.5}$ it makes up 0.42 of a total of 0.45. So [we compute](../../code/recursion/blind-log-rewinding/bits/unit_directions.py) 114.8 *bits*, by which we mean the logarithm of the work at which the bound reaches 1/2. With a single label the figure is 105.4, and $b=24$ costs three bits in either case.

Small errors are harder to reach. Below $T=2^{105}$ the two terms in $\nu$ dominate, and with the best $\nu$ they fall only as $T^{1/3}$. Error $2^{-20}$ leaves 82.0 bits. At $2^{68}$ queries, which is just the honest grinding of $2^{32}$ blocks, the bound is still $2^{-24}$. A better way to choose lines (Proposition 1) improves these figures to 99.2 bits and $2^{-31}$.

### What it costs

**The log.** It takes 32 bytes per step, and 76 or 77 bytes and $2^{24}$ to $2^{30}$ hashes per tick. Validators repeat every logged query and compute the tables, so their work grows with everyone's steps. Giving up a succinct verifier is what makes room for the result: [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) prove barriers to succinct recursion from a random oracle, and Section 8 goes through these and others. Our estimates show no clear saving in on-chain bytes over a design without merges (Section 9).

**Proving.** A step takes eight round trips to the clock. A prover can avoid them by making its own ticks, at 576 bytes of log (Section 6). A proof can be merged only while its cohort is on a list, and the clock's common lists keep it for 13 to 63 seconds, less than one block (Section 5). Without zero knowledge, a proof takes 159 to 174 kB (Section 5).

**The clock.** Theorem 1 counts the clock as part of the attacker, so soundness does not trust it. But it can stall, censor, isolate a prover and see who posts. It can also play the extractor against a prover that reuses its randomness, such as a clone of a running machine, and so read the witness and any key in it (Section 7).

**Wide hashes.** At $T=2^{114.8}$ the extractor's expected time is up to $2^{223}$. A ledger's security proof turns extracted witnesses into collisions, so hash values in statements, such as note commitments, need 56 to 58 bytes to withstand that much time (Corollary 1).

### The closest scheme

The logged evaluation, the votes, Lemmas 1 to 4 and the shape of the finder all come from [merging and cutting proofs](merging-cutting-proofs.md). That scheme needs no round trips, and unlike this one it can drop part of a merge without a new proof. But its finder must see the tree, to know which reruns use a given merge. So a proof carries 421 bytes for each merge beneath it, or 453 in [the form with no cap on depth](uncapped-merge-ladder.md), and anyone can bloat it. Our finder learns which merges a rerun uses by running the extractor on it.

The uncapped form also has a better bound than our Theorem 1, and needs no labels. On assumed errors for its wallet proofs and final proof, its Theorem L gives 112.4 bits with two children per merge, as here. That is for 62-byte digests, and at our 64 bytes [the same calculation](../../code/recursion/blind-log-rewinding/bits/ladder_comparison.py) gives 115.2. It grinds 20 bits per merge, which for a tick of 64 places is $b=26$. With that and its cap of $2^{14}$ per block, our Theorem 1 gives 112.0 bits with labels and 102.5 without. The cheaper finder of Theorem 2 raises these to 116.9 and 107.8.

## 2. Proof-carrying data relative to a log

We use two kinds of hash. $G$ and $G'$ are independent random oracles, for the ticks and the final proof, and no relation calls them. The function $h$ is fixed, circuits do compute it, and each use of it has its own tag. Merkle trees are under $h$, with untruncated digests and a fixed shape, so two different openings of one leaf give a collision. $K$ is a finite field of characteristic 2.

An instantiation must keep $G$ distinct from $h$, since circuits compute the roots that $G$ reads. [Bartusek et al.](https://eprint.iacr.org/2019/997) and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show ways in which Fiat–Shamir can fail once a concrete hash replaces the oracle.

A fixed function has collisions, so we follow [Rogaway](https://eprint.iacr.org/2006/281) and build an explicit *collision finder*. We call $W$ a *work factor* for the finder if its success probability is at most its expected time divided by $W$. Lemma 4 of [the ledger theorem with no oracle in any circuit](../systems/ledger-theorem-no-oracle.md) derives a work factor from bounds on strict running time.

### Proofs and logs

We start from an interactive oracle proof (IOP), in which the prover sends a long string and the verifier reads only a few positions of it.

**Definition 1 (types).** There are finitely many *types* of proof. A type fixes a public-coin IOP of $r\ge 2$ rounds, with *slots* $c=1,\ldots,\bar{c}$ for its children. For use below, it also fixes a predicate $\varphi$, efficient maps $`\mathsf{Nat}_c`$, the types allowed in each slot, a class size and the depths of its trees.

- In round 1 the prover sends *ports* $z$, a *pointer* $\chi_c$ for each slot, which is a bit string of fixed length, and an oracle $f\in\Sigma^{\ell}$ of $\ell$ columns. In the later rounds it sends messages $m_2,\ldots,m_r$.
- Round $i$ ends with a challenge $\rho_i$, uniform in a finite set. The last challenge names a set $\mathrm{pos}(\rho_r)$ of at most $t$ positions, and only those columns are read.
- In one round $`i^{\circ}<r`$, the challenge holds a uniform *point* $(a,a')\in K^{k_1}\times K^{k_2}$, a row vector and a column vector, independent of the rest of the challenge. The next message holds an *evaluation* $\omega\in K$.
- The verifier also takes a *table value* $`\mathsf{nv}_c`$ for each slot.

One tick can serve several cohorts at once, each in a different round. So its leaves are divided into ranges, which we call classes.

**Definition 2 (ticks, cohorts, logs, rows).** A *tick* is a query $q=(\mathrm{id},\text{links},\mathsf{hd},\mathsf{tr},w,\text{nonce})$, where id names the network, the types and the caps. The answer $G(q)$ consists of $b$ grinding bits, a $\mu$-bit *link* and an independent challenge for each class. The *header* $\mathsf{hd}$ fixes $b$, the depth of the tree with root $\mathsf{tr}$, and the classes.

- A *class* has a type, a *label*, a round $i$ and an aligned range of leaves, its *places* $j$. A tick's ranges are disjoint and hold at most $n$ places per round. A class is named by its tick's link and an index.
- A class of round $i>1$ names a *predecessor*, a class of round $i-1$ with the same type, label and size.
- A class of round 1 names, for each slot, a *child list* $A_c$ of bounded length. Its entries are cohorts with the same label and with types that the slot allows. Each list starts with a fixed *empty entry*, for a slot with no child, and is padded by repeats, so that every pointer names an entry.
- A *cohort* $\gamma$ is a chain of $r$ classes, one for each round. The chain may end with one more, a *closing class*, which holds only $w$. Provers send nothing in it, and it has no sites in the sense of Section 3. A cohort is named by the last class of its chain, which is the closing class if there is one.
- The cohort's *evaluation list* $`w_{\gamma}`$ gives each place a tagged element of $K$ or a blank. It stands in the field $w$ of one of the cohort's ticks, in a round after $i^{\circ}$ that the type fixes.
- A *log* is a set of classes, with their ticks, that is closed under predecessors and child lists. The verifier V asks $G$ on every tick, and tests the grinding bits, the headers and the caps.
- V computes a *log row* $\mathsf{Row}(\gamma)$ for each cohort. It holds the type, the roots, depths, ranges and challenges, and the root $\mathsf{wr}$ of $`w_{\gamma}`$. For each slot it also holds the root $`\mathsf{nr}_c`$ of the *table*, whose entries are $`\mathsf{Nat}_c(\mathsf{Row}(\gamma'),\rho_1,\ldots,\rho_r)`$ for $\gamma'\in A_c$. The empty entry has a fixed log row.

To keep each try at grinding short, a tick may be split into an inner query on its fields and an outer query on that answer, $b$ and the nonce. Inner answers then count as links, as in Lemma S6 of [the instance of merging and cutting proofs](merging-cutting-proofs-instance.md). The header of an outer query is that of the inner query that it names, V tests that their values of $b$ agree, and an outer query that names no earlier inner query has no header.

A hash gives bits, and the bounds take each challenge to be exactly uniform. The point and the elements of our fields are strings of bits, and rejection sampling makes the others exact. If a challenge is instead reduced from a fixed string, then $\varepsilon_i$ grows by the largest ratio of a value's probability to the uniform one. For the last round of Section 5, [that costs](../../code/recursion/blind-log-rewinding/bits/side_terms.py) up to 1.3 bits of $\varepsilon_8$ with 16 bits per position, and less than 0.001 with 32.

A further domain of $G$ that expands the whole query, nonce included, just gives a long answer. One that expands only the inner answer would show the challenges before the grinding is paid. The answer may also hold a $\sigma$-bit seed for each class, which a further domain expands, and which is uniform given the past and the rest when the program M of Definition 4 programs it. The extractor must then program that domain too. Let M stop, as at a clash, when the seed of a tick that passes its grinding equals an earlier seed or was already queried there. Counting as in Lemma 2, this adds at most $`2(rQ'+Q_{\mathrm{p}})T2^{-\sigma}`$ to the error, where $`Q_{\mathrm{p}}`$ bounds the programmed ticks. At the running parameters, with nothing programmed and $T=2^{114.8}$, [that is](../../code/recursion/blind-log-rewinding/bits/side_terms.py) below $2^{-46}$ for seeds of 256 bits, and above 1 for seeds of 128.

A cohort's log row is all that one needs in order to check its proofs.

**Definition 3 (proofs).** Let $\mathsf{rt}$ be the root, or an upper layer, of a tree over the columns. The transcripts are $\tau_1=(z,\chi,\mathsf{rt})$ and $`\tau_i=(\tau_{i-1},m_i)`$. A prover at place $j$ *posts* $h(\tau_i)$ as leaf $j$ of its class of round $i$. It may instead post any string whose openings to two values of $\tau_i$ give a collision. Any salts, of posts or of opened columns, are then part of the body.

A *body* consists of $\tau_r$, the table values, the opened columns and the Merkle paths, and a *proof* is a triple $(\gamma,j,\text{body})$. The test $\mathrm{Check}(\mathsf{Row}(\gamma),j,\text{body})$ calls no oracle, and requires that:

1. $j$ is a place, and paths at this one $j$ put each post under its root and the tagged $\omega$ under $\mathsf{wr}$;
2. each $`\mathsf{nv}_c`$ lies at position $\chi_c$ under $`\mathsf{nr}_c`$, and the opened columns lie under $\mathsf{rt}$;
3. the IOP verifier accepts.

A *witness* $\Omega\in K^{k_1\times k_2}$ is parsed into local data and, for each nonempty slot, a place $j_c$ and a *child body*. Parsing may read $z$ and the log rows that $\chi$ names, and may fail. The witness is *valid* for $(A,z,\chi)$ if it parses, each child body passes $\mathrm{Check}(\mathsf{Row}(A_c[\chi_c]),j_c,\cdot)$, and $\varphi$ holds of $z$, the local data, and the children's types and ports. For an empty slot $\varphi$ sees a constant.

A *block* adds classes to the log, and shows public values and *tops*: pairs $(\gamma,j)$ in logged cohorts, from which extraction starts. For each top it shows the body, on which V tests Check and a predicate, or a *final proof* that names it. A final proof is an argument over $G'$ that some of the tops have bodies that pass Check and the predicate. Its first challenge query holds id, the public values, and those tops' names and places. It comes with a deterministic extractor, Unseal, which recovers the bodies from the oracle queries without rewinding.

To extend or merge proofs, anyone joins a cohort whose child lists hold their cohorts, proves that a witness is valid, and drops the old bodies. For the result to be accepted, every class on which it depends must be relayed and logged, within the caps and the label's life.

Proposition 3 gives a final proof for the merge proof of Section 5 and a predicate that is affine in the bits of the ports, by adapting the one in Part 9 of [the instance of merging and cutting proofs](merging-cutting-proofs-instance.md), which uses the compiler of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). It takes 28 kB for one top. For its error, in the sense of Definition 4, our figures take the value from Appendix A of [merging and cutting proofs](merging-cutting-proofs.md), which is slightly above the bound:

```math
\kappa=T2^{-120}+T^2(2^{-249}+2^{-255}).
```

This term caps all our figures at 119 bits, and those at error $2^{-20}$ at 100.

From the IOP we need a form of round-by-round soundness ([Canetti et al.](https://eprint.iacr.org/2018/1004)), in which the witness is already determined when the point is drawn. It is the counterpart, for a whole step, of the slot-by-slot property in merging and cutting proofs.

**Property (D).** A *prefix* $`\mathsf{pre}_i`$ consists of the type, $\tau_i$, $f$, the log rows that $\chi$ names, and $`\rho_1,\ldots,\rho_{i-1}`$. Each prefix determines a *bad set* of challenges $\rho_i$, of density at most $\varepsilon_i$. There is also a map $`\Omega(\mathsf{pre}_{i^{\circ}})`$, not necessarily efficient. If the verifier accepts with the table's values and no $\rho_i$ is bad, then $\Omega$ is valid and $\omega=a\Omega a'$.

### The experiment

The extractor rewinds the whole world, so we gather the whole world into one program. It may include a simulator, which makes childless proofs without a witness by programming $G$.

**Definition 4 (experiment).** M is a probabilistic program without input. It runs the attacker, all clocks, the honest parties, a simulator, V and Unseal. It stores $G$ and $G'$, tests the tops' bodies, and ends with one accepted chain of blocks, which orders the tops.

- *Queries.* $G$ gets at most $Q$ distinct queries. For a new one, M first decides whether to *sample* the answer, grinding bits first, or to *program*. Programming answers, in one step and on new queries, all the ticks of a cohort, failed tries included. That cohort has one class per tick, one place and empty slots. The answers have the usual form, and the links are uniform given the past and the rest. M then holds a body that passes Check.
- *Clashes.* A *clash* is a new link that equals an earlier link, or a field parsed as a link in this or an earlier query to $G$ or $G'$. M stops at a clash.
- *Good runs.* A run is *good* if it has no clash and the bodies of all tops pass Check and the predicate. We write $\kappa$ for the probability that a run has no clash and is not good.
- *Caps.* A *step* is a pair $(\gamma,j)$ of a logged cohort and a place that is not blank. In every run the log has at most $N$ steps, at most $N_1$ of them under one label, and labels lie in a fixed set of size $U$.
- *Time.* $T\ge Q$ bounds the time of a run, counting its parsed fields, the storing of its values and, for each step, one test of a witness and the extractor's comparisons and votes. A program replays on stored randomness at the cost of its time. Long answers of $G$ are filled in on demand and shared by replays that start later. Memory is not counted.

Consensus rules enforce the caps. A class of label $e$ can be logged, or be a top, only in epochs $e$ and $e+1$. A block logs a capped number of steps, counted again for each cohort that shares an evaluation list, and V refuses chains past a last height. With one label, $N_1=N$. Logs accepted off the chain would count too, with no cap, and our figures exclude them.

Proofs under different labels do not merge, so the depth is at most the number of ticks under one label, divided by $r$. Corollary 2 lets an older statement enter a new label.

**Definition 5 (explanation).** An *item* is a pair $u=(C,j)$ of a class $C$ of round 1 and a place. It is *fresh* if the tick of $C$ was sampled. An *explanation* of a good run consists of:

- a set of items, which includes the items of all tops;
- a string $\tau_1(u)$ for each item in the set;
- for each fresh item in the set, a witness that is valid for its child lists, ports and pointers, and whose children are items of the set.

Every child body, body of a top and simulated body that belongs to an item $u$ of the set must show $\tau_1(u)$.

An explanation is thus a finite acyclic graph, with one assignment of ports on which the predicates of all fresh items hold. Simulated proofs keep the ports that the simulator gave them. V sees only the tops, so $\varphi$ must pass up whatever V is to test in public.

## 3. Extraction

Let $k_1,k_2,r,t,\ell$ and $\varepsilon_i$ be maxima over the types, which all have the same $i^{\circ}$. Put $n_0=k_1+k_2+k_1k_2$, and let $Q'$ be the maximum of $Qn2^{-b}$ over the allowed headers, so that the cheapest header decides it. For an integer $\nu\ge 2$, put

```math
X=2n_0Q',\qquad y=\big(1+(r+t)N_1\big)\frac{T}{W},\qquad\epsilon=Q'\sum_i\varepsilon_i+\big(U+(r+\ell)Q'\big)\frac{T}{W},
```

```math
Z=\frac{n_0Q'\nu^2}{|K|},\qquad E=\frac{2N}{\nu-1}.
```

$X$ bounds the mean number of replays when nothing goes wrong, and $y$ is what each replay costs in the collision bound. The term $\epsilon$ covers bad challenges and the finder's other work. $Z$ is for lies that agree and other accidents on a line, and $E$ is for lines with too many lies, in one direction.

**Theorem 1 (extraction at any depth).** Fix $\nu$ and $\delta\ge 2yX>0$, and put $B=X/\delta$. Assume (D), and that $W$ is a work factor for the finder of Lemma 6 with this $B$. There is an extractor that runs M once, outputs that run, makes at most $B$ replays per label, and outputs an explanation except with probability

```math
\kappa+1.5\,QT2^{-\mu}+\delta+2(\epsilon+yX+Z)+n_0E.
```

Its expected number of replays is at most $X+2(\epsilon+yX+Z)B$, which is at most $4X$ for $\delta=\max(2yX,\epsilon+Z)$.

The bound of Section 1 is the case $\delta=2yX$. The proof also lets each round have its own grinding. Let $`Q'_i`$ be the maximum, over headers, of $Q2^{-b}$ times the number of places of round $i$. Then $X$ and $Z$ may use $`Q'_{i^{\circ}}`$, and $`\epsilon=\sum_iQ'_i(\varepsilon_i+T/W)+(U+\ell Q'_1)T/W`$.

### Three lemmas on replays

First, links force ticks to be made in order.

**Lemma 1 (order).** A clash has probability at most $`1.5\,QT2^{-\mu}`$. Without one, each link that V follows has one preimage, which was answered before any query that holds it as a link. So a logged class fixes its predecessors, its child lists and, by induction, all the log rows named. Listed cohorts end before the class of round 1 that lists them is asked. A cohort whose first tick was sampled has only sampled ticks.

*Proof.* The $x$-th link is uniform given the past, and has to miss fewer than $x$ earlier links and at most $T$ fields. Sum over $x\le Q\le T$. The rest follows from the definition of a clash, and because a programmed tick names a programmed predecessor. ∎

Think of the runs of M as paths in a finite probability tree. A *fork point* is a vertex $s$ at which the grinding bits of a new sampled query, with an allowed header, have just come out zero. The query is fixed there, and its challenges are not yet drawn. We write $\Pr[s]$ for the probability that a run passes through $s$. A *draw* from $s$ is a random run through $s$, made by a replay.

A *site* of round $i$ is a triple $(s,C,j)$: a fork point, a class $C$ of round $i$ in its query whose predecessors lead back through fork points, and a place. A good run *holds* the site if one of its steps $(\gamma,j)$ has $C$ at $s$ in its chain. A site fixes its label, and a run holds at most $N$ sites of each round, at most $N_1$ of them under one label. If a link that $C$ leads to has no preimage yet at $s$, no good run holds the site. Otherwise its child lists and their log rows are functions of $s$, as M stops at a clash.

**Lemma 2 (budget).** Summed over all sites of one round, $\sum\Pr[s]\le Q'$.

*Proof.* The past fixes a sampled query's header, and the query then becomes a fork point with probability $2^{-b}$. ∎

The third lemma is the general form of the cancellation $\vartheta\cdot 2/\vartheta=2$ from Section 1. Suppose that we keep drawing only while the real run has something that the draws so far lack. The real run is no more likely to have it than the next draw is. So if only a few draws can ever bring something new, we pay for only a few on average.

**Lemma 3 (exchange).** Let $\mathcal{E}$ be an event for a random $H$. Let the *tape* $H_1,H_2,\ldots$ consist of samples of $H$ given $\mathcal{E}$, independent of each other and of $H$. Let New be a predicate such that every tape has at most $`j^{*}`$ indices $x$ with $`\mathrm{New}(H_{<x},H_x)`$. Suppose that a program pays $\mathrm{cost}(H_x)\ge 0$ at most once for each $x$, and only if $\mathcal{E}$ and $`\mathrm{New}(H_{<x},H)`$ hold. Then in expectation it pays at most $`j^{*}\,\mathbb{E}[1_{\mathcal{E}}\,\mathrm{cost}(H)]`$.

*Proof.* Given $\mathcal{E}$ and $`H_{<x}`$, the runs $H$ and $H_x$ are independent and identically distributed. So index $x$ contributes at most $`\Pr[\mathcal{E}]\Pr[\mathrm{New}(H_{<x},H_x)]\,\mathbb{E}[\mathrm{cost}(H_x)]`$. Sum over $x$. ∎

### Reading one witness

The procedure **Read** works at a site of round $i^{\circ}$. It starts from the run's own point $`(a_0,a'_0)`$, the *base point*, and a value $\omega_0$. Along the line through the base point in direction $(v,v')$, the evaluation of a matrix is a quadratic in $\eta$:

```math
(a_0+\eta v)\,\Omega\,(a'_0+\eta v')=a_0\Omega a'_0+\eta\,(v\Omega a'_0+a_0\Omega v')+\eta^2\,v\Omega v'.
```

Read takes $n_0$ directions made of unit vectors, in three stages, so that each line has only one unknown coefficient.

| Stage | Directions $(v,v')$ | A value $\omega$ at $\eta$ votes for | The results form |
|-|-|-|-|
| 1 | $`(\mathbf{e}_x,0)`$ | $(\omega-\omega_0)/\eta$ | $o_1$, meant to be $`\Omega a'_0`$ |
| 2 | $`(0,\mathbf{e}_{x'})`$ | $(\omega-\omega_0)/\eta$ | $o_2$, meant to be $a_0\Omega$ |
| 3 | $`(\mathbf{e}_x,\mathbf{e}_{x'})`$ | $(\omega-\omega_0-\eta(vo_1+o_2v'))/\eta^2$ | $\Omega$ |

On each line it repeats the following.

1. Pick $\eta$ uniformly in $K$. Draw from $s$, with the point of the site's class set to $`(a_0+\eta v,a'_0+\eta v')`$ and everything else drawn afresh.
2. The *values* of a good draw are the distinct $`w_{\gamma}[j]`$ over its steps through the site. There can be several, since a class can have several successors. Skip a draw that has none.
3. *Fail* if the values on this line now number more than $\nu$, or if $\eta$ is 0 or occurred in an earlier draw with values.
4. Let each value vote. The first element to get votes from two draws is the line's *result*. If there are several, take the least.

The attacker in a draw sees a point on the line, but not $\eta$. To express this, fix a coordinate on the line that does not depend on the base point, and call a position in it a *spot*.

**Lemma 4 (votes).** Fix a matrix $`\Omega^{*}`$. Let $`\omega_0=a_0\Omega^{*}a'_0`$, and in stage 3 let $`o_1=\Omega^{*}a'_0`$ and $`o_2=a_0\Omega^{*}`$. Take a value at $\eta\ne 0$ that differs by $\omega'$ from the evaluation of $`\Omega^{*}`$. According to the stage, it votes for $`v\Omega^{*}a'_0`$, $`a_0\Omega^{*}v'`$ or $`v\Omega^{*}v'`$, plus $\omega'/\eta^{\iota}$, where $\iota=2$ in stage 3 and $\iota=1$ otherwise. Given two spots $\eta_1\ne\eta_2$ and errors $`\omega'_1,\omega'_2\ne 0`$ there, the two votes agree for at most one spot $\eta_0$ of the base point.

*Proof.* The first claim is the expansion above. Agreement means $`\omega'_1(\eta_2-\eta_0)^{\iota}=\omega'_2(\eta_1-\eta_0)^{\iota}`$. In characteristic 2 this is a linear equation in $\eta_0^{\iota}$, and squaring is injective. If $`\omega'_1\ne\omega'_2`$ it determines $\eta_0$, and otherwise it has no solution, since $\eta_1\ne\eta_2$. ∎

**Lemma 5 (one line).** Fix a site, a direction, and a matrix $`\Omega^{*}`$ that is independent of the run after $s$ and of the draws. Call a value *true* if it is the evaluation of $`\Omega^{*}`$ at its run's point, and call a run true if one of its values is. The *ideal* read of the line starts from a true run, with the true value as $\omega_0$, the right $o_1$ and $o_2$, and no limit on draws. Given $s$, and counting 0 on runs that are not true:

- (a) it makes at most 2 draws on average;
- (b) it exceeds $\nu$ values with probability at most $2\psi/(\nu-1)$, where $\psi$ is the mean number of false values of a run;
- (c) it otherwise fails, or returns a wrong result, with probability at most $\nu^2/|K|$.

*Proof.* The lines of one direction partition the points, so we condition on the line and average at the end. On its line the run is distributed like a draw, is independent of the draws, and is at a given spot with probability $1/|K|$.

Two true draws end the line, by Lemma 4 or by a failure. So draw $x$ is made only if at most one earlier draw is true. Apply Lemma 3 with $`j^{*}=2`$, where New means "true, after at most one true draw". A cost of 1 gives (a). If the cost is the number of false values, its mean is at most $2\psi$. At most two values are true, so exceeding $\nu$ takes $\nu-1$ false ones, and Markov's inequality gives (b).

For (c), consider the first draws, as far as they have at most $\nu$ values in all. They are a function of the tape alone, and three things can go wrong among them.

- A draw with values is at the base point's spot. This has probability at most $\nu/|K|$.
- Two draws with values share a spot. Let a run be true with probability $\vartheta$, and have values with probability $\vartheta'\ge\vartheta$. A draw with values is at a given spot with probability at most $1/(\vartheta'|K|)$. As the run must be true, this case has probability at most $\vartheta\binom{\nu}{2}/(\vartheta'|K|)$.
- The result is wrong. True values vote correctly, so two false values must agree, and by Lemma 4 that has probability at most $\binom{\nu}{2}/|K|$.

The sum is at most $\nu^2/|K|$. ∎

### Walking the graph

The extractor **Ext** works in a good run, on each label separately. It keeps a queue of proofs, which starts with the tops. Write $\mathrm{rec}(u)$ for the first proof that it meets for an item $u$.

1. At $\mathrm{rec}(u)$, it compares $\omega$ and each $`\mathsf{nv}_c`$ with V's evaluation list and tables. If they agree, $u$ is *visited*.
2. If $u$ is fresh, it runs Read at the site of round $i^{\circ}$ of $\mathrm{rec}(u)$, with that proof's $\omega$ as $\omega_0$. It tests that the witness is valid and queues its children. If $u$ is not fresh, it compares $\tau_1$ with that of M's simulated body.
3. At any later proof of $u$, it compares $\tau_1$ with that of $\mathrm{rec}(u)$.

A difference in any comparison gives an *immediate collision*, even where sampled ticks follow a programmed first one. Ext stops at an immediate collision, at a failure of Read, at an invalid witness, or before draw $\lfloor B\rfloor+1$. A visited item has a body that passes Check on V's values. So $\mathrm{rec}(u)$ is a step, and the run holds its sites.

### The collision finder

Lemma 5 needs a matrix $`\Omega^{*}`$ that is fixed before the point is drawn. Property (D) supplies one for each prefix, but a fork point fixes only a hash of the prefix. So in the analysis we define the prefix by sampling, as the first one that independent reruns show. If the real run shows another, the two give a collision.

An *extended run* $H$ is a run together with the randomness of Ext, which is independent for each site and direction. Its *entry* at a site of round $i$ is the $\tau_i$ of $\mathrm{rec}(u)$, if $u$ is visited and $\mathrm{rec}(u)$ passes through the site. Otherwise it has no entry there. A *probe* is an extended draw with fresh randomness. Give every site of the probability tree an independent tape of probes; claims about tapes hold almost surely. Ext reads no tape, so a probe is distributed like $H$ given $s$.

The tapes then determine a prefix, as follows.

- The first entry on a site's tape is its *listed* entry.
- At a site of round 1, each entry $\tau_1$ has a *column table*. At position $p$ it holds the column from the first probe that has this entry and whose $\mathrm{rec}(u)$ opens $p$, or a fixed column if none does.
- The *candidate* at a site of round $i$ is the prefix made of the listed $\tau_i$, the column table of its $\tau_1$ at the site of round 1 behind it, and what $s$ fixes by Lemma 1.
- At round $i^{\circ}$, put $`\Omega^{*}=\Omega(\text{candidate})`$, or 0 if the tape has no entry.

All of these depend only on $s$ and the tapes. A visited fresh item can escape its candidates in three ways. It is in Dev if one of its entries is not the listed one. It is in Col if its $\tau_1$ is listed and a column that $\mathrm{rec}(u)$ opens differs from the column table. It is in Bad if some $\rho_i$ is bad for the candidate.

Call a label *caught* if it has such an item or an immediate collision. Let $\pi$ be the expected number of caught labels, and $\bar{D}\le UB$ the expected number of draws that Ext makes.

**Lemma 6 (the finder).** If $W$ is a work factor for the finder below, then $\pi\le\epsilon+y\bar{D}$.

*Proof.* Each $\rho_i$ is uniform given $s$ and the tapes, so by Lemma 2, Bad contributes at most $Q'\sum\varepsilon_i$.

The finder runs M, picks one of the $U$ labels at random and runs Ext for it. For each visited fresh item, it reads the tape of each of the item's sites up to the first entry. If $\tau_1$ is listed, it reads on in the tape of round 1 until probes with that entry have opened all of $\mathrm{pos}(\rho_r)$. An unlisted entry gives two openings of one leaf under $\mathsf{tr}$, and a differing column gives two under $\mathsf{rt}$. So the finder succeeds with probability at least $(\pi-Q'\sum\varepsilon_i)/U$.

We sum its costs over all labels, using Lemma 3 with $\mathcal{E}$ the event that the run passes through $s$. Drawing a probe costs $T$. The search for a first entry has $`j^{*}=1`$. The search for columns has $`j^{*}=\ell`$, where New means "has the listed entry and opens a position not yet opened". By Lemma 2, drawing probes costs at most $(r+\ell)Q'T$.

To learn a probe's entry, the finder runs Ext on the probe, for that label. It does so only if the probe holds the site. In the search for columns it also requires a step through the site whose $\mathrm{pos}(\rho_r)$ includes a wanted position, which the log shows. So we apply Lemma 3 with $`j^{*}=1`$ to each site, and to each pair of a site of round 1 and a position $p$. The cost is that of Ext on probes that hold the site and, for a pair, name $p$. In any single run, at most $N_1$ sites of each round and $tN_1$ pairs are charged to one label's Ext. These costs therefore sum to at most $(r+t)N_1T\bar{D}$.

Adding Ext on the main run, the finder's expected time is at most

```math
T+\frac{T\bar{D}+(r+\ell)Q'T+(r+t)N_1T\bar{D}}{U}.
```

Its success probability is at most this divided by $W$, which is the claim. ∎

One circle remains to be closed. Lemma 6 bounds the caught labels by the number of draws, but in a caught label Ext may start from a false value and draw all the way to its limit. The limit $B$ is chosen so that this feedback at most doubles the error.

*Proof of Theorem 1.* Steps 1 and 2 hold for every fixing of the tapes, and step 3 averages over them.

1. Take a visited fresh item outside Dev, Col and Bad. Its candidates are the prefixes of one transcript, which is accepted with the table's values and has no bad challenge. By (D), $`\Omega^{*}`$ is valid for its $\tau_1$, and its $\omega$, which is a value of the run, is true.
2. Call a label *spoiled* if an ideal read at one of its sites meets case (c) of Lemma 5. By Lemmas 2 and 5, the ideal reads of all sites and directions make at most $X$ draws on average, and at most $Z$ labels are spoiled on average. Each value belongs to a step, so $`\sum\Pr[s]\,\psi\le N`$, and case (b) has total probability at most $n_0E$.
3. In a label that is neither caught nor spoiled, every line that Ext reads is an ideal read, perhaps cut short, since a failure stops Ext. So $\bar{D}\le X+(\pi+Z)B$, and such labels reach the limit with total probability at most $X/B=\delta$. All terms are finite and $yB\le 1/2$, so Lemma 6 gives $\pi+Z\le 2(\epsilon+yX+Z)$.
4. Take a good run in which no label is caught or spoiled, reaches the limit or meets case (b). Each Read returns a valid $`\Omega^{*}`$, whose children are earlier items of the same label. At most $N$ items are visited and all comparisons pass, so Ext outputs an explanation. ∎

Probes call Ext, and Ext only draws, so replays nest two deep. The factor $N_1$ is the price of that second level, and we do not know whether it can be avoided. The bound also needs $|K|$ to exceed $n_0^3Q'N^2$, which is why a field of 128 bits is too small for our parameters.

### Using the witnesses

A ledger's security proof typically shows that the explanation of a bad chain contains a collision of some hash. The extractor followed by that argument is itself a collision finder, and its time is what counts.

**Corollary 1 (using the witnesses).** Assume the hypotheses of Theorem 1, for any $\delta\ge 2yX>0$. Take a search problem with no instance, such as finding a collision of a fixed hash. Suppose that a program solves it in time $T$ from every pair of a run and an explanation in some set, and let $`W^{*}`$ be a work factor for the extractor followed by that program. Then the extractor fails or outputs such a pair with probability at most the error of Theorem 1 plus

```math
\big(2+X+2(\epsilon+yX+Z)B\big)\frac{T}{W^{*}}.
```

*Proof.* Run the extractor and then the program, stopped after $T$ steps. Besides its replays, the extractor only stores values, votes, compares and tests witnesses, which $T$ counts. So by Theorem 1, this takes expected time at most $T$ times the bracket. ∎

Where our figures use the corollary, they take $\delta=\max(2yX,\epsilon+Z)$, so that the added term is at most $`(2+4X)T/W^{*}`$. Since $XT$ grows as $T^2$, this proof needs hash values of about $4\log_2T$ bits.

Asymptotically, if $h$ is drawn from a family, plain collision resistance suffices. If $T$, $U$, $Q'$, $n_0$, $r$, $t$, $\ell$ and $1/\delta$ are polynomial, the finder takes expected polynomial time. Its success is then negligible, so its time divided by its success is a superpolynomial work factor, and $\delta\ge 2yX$ holds for large parameters. If also $\kappa$, $\varepsilon_i$, $2^{-\mu}$ and $1/|K|$ are negligible, then with $\nu$ near $|K|^{1/4}$ the error is $\delta$ plus a negligible term.

A statement can outlive its label if the ledger remembers it, as with [ledger-registered claims](ledger-registered-claims.md).

**Corollary 2 (registered statements).** Let V register the *statement* of each top, meaning its type and ports, in a tree under $h$ of fixed depth, whose empty leaves are the hash of a tag of their own. The block shows the statements or hashes of them, and the predicate on tops ties these to the bodies. Let $\varphi$ accept such a statement with a path to the tree's root at an earlier block. Let every step pass up, unchanged, each root that was used in it or beneath it, and let the predicate on tops require that every root in a top's ports be V's root at a block before the top's. Let $`W^{*}`$ be a work factor for the extractor followed by a search, in time $T$, for collisions of $h$ on these paths and hashes. Then, except with the probability of Corollary 1, each statement so accepted at or below a top belongs to an explained or simulated top of an earlier block.

*Proof.* Simulated items have no children, so every item from a top down to the one that accepts the statement is fresh and passes the root up. The root is therefore V's at a block before the top's. A path to a leaf other than V's, or the same leaf for another statement, gives a collision. Otherwise V registered this statement for a top of that block or an earlier one, and the predicate ties it to that top's $\tau_1$. ∎

Ports have a fixed length, so they hold a bounded number of roots, and $\varphi$ must refuse children whose roots do not fit together. A step that replaces a root by a newer one, as in Section 9, needs an argument of its own.

With untruncated digests we take $`W^{*}=W`$, on the same claim for $h$ (Section 10). At the running parameters and $T=2^{114.8}$, the term that Corollary 1 adds is then below $2^{-31}$.

## 4. Further results

Propositions 1 and 2 and Theorems 2 and 3 are proved on [a companion page](blind-log-rewinding-pointers.md), whose sections are numbered S1 to S3.

### 4.1 Two better reads

The terms in $\nu$ are what hold the bound back at small errors. Here are two ways to shrink them, both proved in Section S1.

**Uniform directions.** Read fails as soon as any one of its $n_0$ lines is swamped by lies. With random directions it can skip that line and try another. Let Read draw each direction $(v,0)$, $(0,v')$ or $(v,v')$ uniformly and afresh, and skip a line that exceeds $\nu$ values. Put $k_3=k_1k_2$. Stage $x$ ends when it has $k_x$ results, and solves a linear system for $o_1$, $o_2$ or $\Omega$; each line's share of that work counts in $T$. The stage fails after $l_x$ lines, where $l_1=2k_1$, $l_2=2k_2$ and $l_3=\lceil 9k_3/8\rceil$. Put

```math
n_1=l_1+l_2+l_3,\qquad X_1=2n_1Q',\qquad Z_1=\frac{(n_1+16)Q'(\nu+11)^2}{|K|}.
```

**Proposition 1 (uniform directions).** With this Read, Theorem 1 holds with $X_1$, $Z_1$ and $13E$ in place of $X$, $Z$ and $n_0E$.

The factor 13 replaces an $n_0$ of about 25,000 at the running parameters.

**More votes.** Alternatively, Read can ask for more agreement and stop counting values. Fix $g\ge 2$. Let the Read of Section 3, with its unit directions, skip $\eta=0$ and never fail. It ends a line at the first element that gets votes from $g$ distinct spots, or the least if there are several. Put $\alpha=\frac{g+2}{2g+2}$, define $c_g$ by $c_g^{g+1}=2^{g/2-1}\binom{2g-1}{g}$, and put

```math
\hat{Z}=n_0\Big(\binom{g+1}{2}\frac{Q'}{|K|}+\sqrt{2NQ'/|K|}+c_gN^{\alpha}\Big(\frac{Q'}{|K|}\Big)^{1-\alpha}\Big).
```

**Proposition 2 (more votes).** If $W$ is a work factor for the finder with this Read, then Theorem 1 and Corollary 1 hold with $gn_0Q'$, $\hat{Z}$ and 0 in place of $X$, $Z$ and $n_0E$.

At the running parameters and $g=4$, [we compute](../../code/recursion/blind-log-rewinding-pointers/more_votes.py) 114.3 bits at error 1/2 and 99.9 at $2^{-20}$, against 114.8 and 82.0 for Theorem 1.

### 4.2 Pointers first

At error 1/2 the largest term has the factor $n_0N_1$, because the finder extracts whole witnesses in its probes. Yet on the way down to a site it needs to learn only which proofs are whose children. If each witness keeps that in known entries, a probe can *walk* the graph on 16 lines per proof, and read just one witness in full, the one that holds the proof it is looking for.

So let $\bar{c}\le 2$. For each slot, let one fixed *tied entry* of a valid witness determine $j_c$ and the pointers in the child's $\tau_1$, by a map whose time counts in $T$. Fix $L>0$: each stage of a full read is cut off at $L$ times the draws that the walk made there. Put $g_1=g_2=4$, $g_3=8$, $X_2=32Q'$ and

```math
y'=\big(1+L+(r+t)(N_1+\bar{c}L)\big)\frac{T}{W},\qquad o=\sum_{x\le 3}\frac{(2l_x+2g_x-1)!}{(2l_x-1)!\,(2g_x)!}\Big(\frac{11}{9L}\Big)^{2g_x}.
```

**Theorem 2 (pointers first).** Assume (D), and that $W$ is a work factor both for this finder and for Ext. Let Ext use the Read of Proposition 1, with one limit of $X_1/\delta$ draws for all labels together, for any $\delta>0$. Then it fails with probability at most

```math
\kappa+1.5QT2^{-\mu}+2\epsilon+4y'X_2+3Z_1+71E+2No+\delta+(1+X_1/\delta)\frac{T}{W}.
```

The proof, in Section S2, needs uniform directions. Our figures take $L=2^{18}$, so that $o=2^{-72.3}$, and at the running parameters [we compute](../../code/recursion/blind-log-rewinding/bits/uniform_directions.py) 118.7 bits in place of 114.8. For Corollary 1, the mean number of draws is at most $`X_1(1+\epsilon^{*}/\delta)`$, where $`\epsilon^{*}=2\epsilon+4y'X_2+3Z_1+71E+2No`$.

### 4.3 Late and sealed evaluations

Theorem 1 leaves two choices about where the evaluations go.

**Late evaluations.** The evaluation list need not be fixed right after the point. The value $\omega$ is part of $`\tau_{i^{\circ}+1}`$, so Dev already binds it in time, and votes need no order. So $`w_{\gamma}`$ may stand in the last tick, or in a closing class at the price of one more round trip. A prover that has dropped out by then costs no step.

**Sealed evaluations.** A tick may hold only the root $\mathsf{wr}$, if Unseal returns $`w_{\gamma}`$ from the final proof of the block that logs the tick. A good run now also requires that the list hash to $\mathsf{wr}$, and $\kappa$ covers this. Values are read from the first list that is unsealed, a different one is an immediate collision, and every place counts as a step. This costs the final proof one hash call per place (Section 5). It saves bytes only in the archive, since the lists must still be relayed until their block is final.

### 4.4 Hiding, given zero knowledge

A body shows its children's cohorts and ports, and even in a blind log, unmasked evaluations show the graph: whoever has seen the candidate children, and can guess the local data, can test each guess against the logged value. To hide more, a prover keeps its *inner* proofs to itself and hands on only a *wrap*, a zero-knowledge proof with one slot that verifies the last of them. We call such a graph with its wrap a *release*. A single childless proof also counts as a release, and is treated as a wrap.

**Theorem 3 (hiding).** Assume the following, in the exact forms of Section S3.

1. Posts and the leaves of the wrap's tree of columns are salted, under a public matrix drawn uniformly after $h$, as in Lemma 2 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md).
2. The evaluations of inner proofs are masked.
3. The wrap's IOP is perfectly zero knowledge, and completeness is perfect.
4. Provers recompute the log and the tables, and drop the whole release at any fault.
5. Provers draw fresh randomness, from a PRF whose key is in no witness, and are never forked.

Take two releases that the announced child lists admit, with the same ports $z$ and pointer in the wrap, and the same types, ticks, classes and places throughout. Then, whoever makes the ticks, they are indistinguishable in the game of Section S3, which leaves out timing. For $2^{40}$ two-step releases with $r=8$, $\ell\le 65{,}280$ and the salts given there, the advantage is at most $2^{-131}$ plus the terms for the PRF.

The zero knowledge is an assumption: a type that has both it and (D) is an open problem. Wrapping also turns one step into two. What the theorem gives is witness indistinguishability, which is less than privacy for a ledger: it hides nothing that the ports fix, and a malicious list that admits only one child still identifies it.

## 5. The merge proof

Theorem 1 needs an IOP with property (D), and recursion needs one that can prove its own Check. We adapt the merge proof in Section 4 of [merging and cutting proofs](merging-cutting-proofs.md), in the eight-round form from Part 5 of [its instance](merging-cutting-proofs-instance.md). It suits us because all that depends on a child's cohort reaches the verifier as a single field element. Validators compute that element for every cohort on the child list, which makes the table, and Check only has to look it up.

The log adds two difficulties. A child list may mix types, and the verifier must run the same checks whichever entry the prover chose. And the child's place is known only to the witness. We meet both with one layout, the *frame*, in which everything that depends on the child is a weight on a gate. Theorem 4 shows that the result has property (D) and nests, and Proposition 3 gives the final proof.

### What we start from

Checking a child is mostly hashing. So the prover writes out the hash calls as *bit rows* of $\hat{k}$ bits, each about one state of the hash. The first row of a call determines its input, and the witness matrix packs these first rows.

Let $F_0\subset F_1\subset F\subset K$ be the fields of $2^{16}$, $2^{64}$, $2^{128}$ and $2^{256}$ elements, with $K=F[\beta']$. A *symbol* is an element of $F_0$. To *pack* bits is to sum them against the basis $`\beta_0,\ldots,\beta_{127}`$ of $F$ from merging and cutting proofs, in which $`\beta_{16i+j}=\beta_{16i}\beta_j`$ for $`j<16`$ and the first 16 elements span $F_0$. So eight symbols pack to one element of $F$, and determine it uniquely.

The rows of a slot stand in a grid $\Pi_1\times\Pi_2$, with $|\Pi_1|=k_1$. A cell $\mathsf{x}$ holds a vector $`\mathbf{r}_{\mathsf{x}}\in F^{\hat{k}}`$, which is a bit row or a *wide row* that packs 128 of them. We fix a list $S$ of *gates*, polynomials on $F^{\hat{k}}$ of degree at most $\bar{d}$. A *row system* gives each slot equations of the form

```math
\sum_{\mathsf{x}}\langle\Gamma_{\mathsf{x}},S(\mathbf{r}_{\mathsf{x}})\rangle+\langle\mathsf{U}_{\mathsf{x}},\mathbf{r}_{\mathsf{x}}\rangle=\langle\mathsf{U}_0,z\rangle,
```

with the ports $z$ read over $F$. The weights $\mathsf{U}$ and $`\mathsf{U}_0`$ are fixed, and only the weights $\Gamma$ on the gates depend on the child. We write $\Gamma^c$ for those of slot $c$.

A step logs one value for all its slots. So we set the slots' matrices $\Omega_c$ side by side to form $\Omega$, and stack their vectors $`a'_c`$ to form $a'$. The entries of $`\Omega_ca'_c`$ are linear in the rows, with weights $`\mathsf{U}'_0+\beta'\mathsf{U}'_1`$ that are linear in $`a'_c`$.

The prover commits to all rows in one oracle, which encodes them as polynomials over $F_0$. A sumcheck then reduces each slot's equations to a claim at one random point $\xi=(\xi_1,\xi_2)$, where the weights fold to a vector $\Gamma^c(\xi)$. The messages are those of Section 4 of merging and cutting proofs and Part 5 of its instance, with the evaluation in two parts over $F$.

| Round | Message | Challenge |
|-|-|-|
| 1 | $z$, $\chi$ and the oracle | multipliers of degree $\bar{r}\ge 64$ |
| 2 | $\mathsf{g}$, over $F_1$ | the point $(a,a')$, and a weight $`\lambda_{\iota}`$ for each equation |
| 3 | $`P_1^c,P_0^{\prime c},P_1^{\prime c},\omega_c`$ for each slot | $`\xi_1,\xi_3,\xi'_3`$ |
| 4 | $P_2^c$ for each slot | $\xi_2$ |
| 5 | $\mathsf{J}^c$ for each slot | $\xi_4$ |
| 6 | $\mathsf{J}'$ | $\xi_5$ |
| 7 | a vector $\mathbf{v}\in F^{\hat{k}}$ | $\theta\in F\setminus F_1$ |
| 8 | $\mathsf{g}'$, over $F_0$ | one position in each of $t$ disjoint sets, the *strata* |

The weights $`\lambda_{\iota}`$ are the values of distinct monomials of degree at most 3, in variables uniform in $F$, and $\Gamma,\mathsf{U},\mathsf{U}_0$ below are the sums of the equations' weights under them. The evaluation of Definition 1 is $\omega=\sum_c\omega_c$. After round 4, each slot adds to $S$ the linear gate $`L_c(\mathbf{v})=\langle(\mathsf{U}^c+\xi_3\mathsf{U}_0^{\prime c}+\xi'_3\mathsf{U}_1^{\prime c})(\xi),\mathbf{v}\rangle`$, which $\Gamma^c(\xi)$ weighs by 1 and the other slots by 0. Let $S_1,\ldots,S_{\bar{m}}$ be the longer list, put $`\hat{S}(Z;\mathbf{v})=\sum_iZ^{i-1}S_i(\mathbf{v})`$, and fix distinct $\alpha_c\in F$. The verifier makes six checks, the first four for each slot.

- (1) $`\sum_{\Pi_1}P_1^c=\langle\mathsf{U}_0^c,z\rangle`$ and $`\sum_xa_x(P_0^{\prime c}+\beta'P_1^{\prime c})(x)=\omega_c`$.
- (2) $`\sum_{\Pi_2}P_2^c=(P_1^c+\xi_3P_0^{\prime c}+\xi'_3P_1^{\prime c})(\xi_1)`$.
- (3) The coefficient of $Z^{\bar{m}-1}$ in $\mathsf{J}^c$ is $P_2^c(\xi_2)$.
- (4) $`\mathsf{J}^c(\xi_4)=\mathsf{nv}_c\,\mathsf{J}'(\alpha_c)`$, and $\hat{S}(\xi_4;\mathbf{v})=\mathsf{J}'(\xi_5)$.
- (5) $\mathrm{Tr}(\mathsf{g}')(\theta)=\mathbf{v}(\theta)$, with the trace of $F_0$ applied to coefficients and $\mathbf{v}$ read as a polynomial.
- (6) $\mathsf{g}$ and $\mathsf{g}'$ fit the opened columns.

The child enters only the first half of (4). The *correct* table value is a random fingerprint of the folded weights:

```math
\mathsf{nv}_c=\sum_i\Gamma^c(\xi)_i\,\xi_4^{\bar{m}-i}.
```

**Fact 1 (one slot).** Fix the cells, the packing, the monomials and the weights $\mathsf{U},\mathsf{U}_0$ of every slot, and take one slot $c$, with $\Gamma^c$ fixed before $\rho_1$. Put $\Theta=\hat{k}+3\bar{r}-1$. There are bad sets, determined by the prefix and $\Gamma^c$, with these densities:

- $\varepsilon_1$ is the error of the [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) at threshold $\Theta$, as Section 4 of merging and cutting proofs states it;
- $\varepsilon_2,\ldots,\varepsilon_6$ are $3$, $(\bar{d}+1)(k_1-1)$, $(\bar{d}+1)(|\Pi_2|-1)$, $2\bar{m}-2$ and $\bar{d}(\bar{c}-1)$, each divided by $|F|$;
- $\varepsilon_7$ is $(\hat{k}+16\bar{r}-1)/(|F|-2^{64})$;
- $\varepsilon_8$ is $(\Theta/t)^t$ divided by the product of the sizes of the strata.

The first and last sets do not depend on $c$. Suppose that no challenge is bad and that the verifier accepts with the correct $`\mathsf{nv}_c`$. Then bit rows that are fixed by $(f,\rho_1,m_2)$ solve the equations of slot $c$, and $`\omega_c=a\Omega_ca'_c`$ for the matrix that they pack. If bit rows solve the equations of all slots, the honest messages pass all checks with the correct values, at all challenges.

*Proof.* This is Theorem 2 of merging and cutting proofs with two changes: the evaluation in two parts, from Section 10 of [merging with no cap on depth](uncapped-merge-ladder.md), and the eight rounds, from Theorem S5 of the instance. We check that they combine. Take the bit rows from that proof, let stars mark the honest messages for them, and let an equation of slot $c$ or $\omega_c$ be false. Off the second bad set, (1) makes one of $`P_1^c,P_0^{\prime c},P_1^{\prime c}`$ differ from its honest value. For a false $\omega_c$ this holds at every point, so a slot may have its own vector $`a'_c`$. The right side of (2) is then off by a nonzero polynomial in $`(\xi_1,\xi_3,\xi'_3)`$ of total degree at most $(\bar{d}+1)(k_1-1)$, as in that Section 10. So $`P_2^c(\xi_2)\ne P_2^{c*}(\xi_2)`$ off the third and fourth bad sets. From here on the gates $L_{c'}$ are fixed linear forms, one family of fixed weights for each slot, and the proof of Theorem S5 of the instance covers rounds 5 to 8 word for word. The identities behind the honest messages hold at all challenges. ∎

### Gates and cells

We take $h$ to be TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)) with 64 bytes of output, and a *call* is one run of its permutation, twelve rounds of Keccak. Rows and gates are those of Part 1 of the instance, with one change. A call has four rows. Entries 0 to 1,599 of a row are a state, the next four are *round bits*, the next sixteen are *spare*, and entry 1,620 is the *selector*. A type may have $\hat{k}>1{,}621$, and no gate reads the spare or the further entries. The map Bk goes back from a row to an earlier state and Fw goes forward to a later one, so that the input In of a call is Bk of its first row and its output Out is Fw of its last. The 196 gates, with $\bar{d}=4$, are:

- the constant 1;
- the 68 symbols of the rate and the 4 packs of the capacity, for Bk and for Fw;
- the products of entries $i$ and $64+i$, for $`i<46`$;
- the selector times the sum of the first and second 64 bytes of Bk, as 4 packs;
- the selector itself, which replaces the instance's constant 0.

So $\bar{m}=196+\bar{c}$. The last gate is what makes places and pointers cheap: any affine relation among selectors and symbols is now a choice of $\Gamma$.

A type has $k_1=64$ and $|\Pi_2|=4J+3w$. Each slot has $64J$ calls and $w$ wide rows. As in Part 1 of the instance, the cells hold the rows of the calls, the 128 bit rows of each wide row, and the wide rows. Row $x$ of $\Omega_c$ packs the first rows of the calls $64j+x$, in seven entries of $K$ each: six hold 256 bits of the state, and the seventh holds 64 and the selector. So $k_2=7J\bar{c}$.

All trees have inner nodes $h(L,R)$ on two strings of 64 bytes, which takes one call. The leaves under $\mathsf{tr}$ are posts, those under $\mathsf{wr}$ are $\omega$ with a tag or a blank with another, and those under $`\mathsf{nr}_c`$ are $\mathsf{nv}$, each filled up with zeros to 64 bytes. The tree under $\mathsf{wr}$ has one leaf for each place. A column is hashed to its leaf. The transcript $\tau_i$ extends the padded $`\tau_{i-1}`$, so one sponge gives all the $h(\tau_i)$. Elements of $F_1$, $F$ and $K$ are written as 4, 8 and 16 symbols, and a pointer as one symbol whose unused bits are zero. A string is filled with zeros, and the last 8 bytes of its last block hold the tag and the padding. Class sizes are powers of 2 up to $2^{64}$, trees of ticks have depth at most 128, child lists have $2$ to $2^{16}$ entries and a power of 2, and $\bar{c}\le 4$.

### One frame for all children

A *form* is a sum $`\sum_{\mathsf{x}}\langle\Gamma_{\mathsf{x}},S(\mathbf{r}_{\mathsf{x}})\rangle`$ with any weights. A *group* is a list of 16 entries $Y_0,\ldots,Y_{15}$ of a wide row, and its *value* is $\sum_jY_j^{2^j}$. Squaring is additive, so fixed weights on the bit rows of the wide row read this value. The *frame* of a slot is a list of disjoint groups and the following equations, each with its own monomial. Call 0 is the *register*, and the next $p$ calls are the *port calls*, one for every eight elements of $z$.

| | Equation | Number |
|-|-|-|
| F0 | The round bits of row $i$ of a call pack to $\beta_i$ | 4 per call |
| F1 | The packs of Fw of row $i$ and Bk of row $i+1$ agree | 39 per call |
| F2 | Element $8i+j$ of $z$ is pack $`j<8`$ of In of port call $i$ | 1 per element |
| F3 | The first 128 entries of the register's first row pack to a form | 1 |
| F4 | An entry of a wide row is a form (a *tie*) | 1 per entry |
| F5 | A form is 0 | a fixed number |

The frame also names a *host* for each group, an equation F5 or the tie of an entry outside all groups, and adds the group's value to it. The type fixes all of this. Only the forms in F3, F4 and F5 are left open, and they are weights on gates.

A *test* concerns $z$, a list of strings of whole symbols with their hashes, and one free bit, its *selector*, for each string. The selector picks the first or second 64 bytes of its string, the *selected half*. An *affine expression* is an affine combination over $F$ of the symbols of $z$, of the strings and of their hashes, of the selectors and of the packs of selected halves. A *form on bits* is a linear combination of single bits of symbols, so it reads no selected half. A test is *hash-linear* if each of its conditions says that a sum vanishes, made of:

- (a) an affine expression;
- (b) perhaps a form on bits;
- (c) perhaps a combination of gates on one *vector* in $F^{1621}$, each entry of which is an affine expression, perhaps plus a form on bits.

The strings may also be the prefixes of one running sponge, which then share one selector. This is the notion behind Theorem 3 of [merging and cutting proofs](merging-cutting-proofs.md), its closure theorem, with selectors as values and with selected halves allowed in vectors.

A test *fits* a frame if it meets four conditions. Its strings take at most $64J-p-1$ calls. Each vector can be given its own wide row, in which no gate that the test applies to it reads an entry of a group. Each form on bits can be given its own group, whose host is the tie of its entry if it stands in a vector, and otherwise an equation F5 that serves only its condition. And the equations F5 that host no group are at least as many as the other conditions plus 13 per call.

A test and an affine expression $\mathsf{reg}$ say how to *parse* a matrix $\Omega_c$. Unpack the first rows, and compute In and Out of each call. On the rate, a block of a string is In plus the Out before it, or In alone at a first call. The selector of a string is that of its first call. Parsing fails if an unused bit of a seventh entry is 1, if a capacity, tag, padding or filling is wrong in the calls of a string, if the port calls do not hold $z$, or if the register's first 128 bits do not pack to $\mathsf{reg}$.

**Lemma 8 (frame).** Let a hash-linear test fit a frame, and let $\mathsf{reg}$ be an affine expression. There is an efficient choice of the forms such that $\Omega_c$ is packed by some bit solution exactly when it parses to strings and selectors that pass the test.

*Proof.* Give the strings their calls. By F0 and F1 every call is a run of the permutation, since packs are injective on bits, and any 1,600 bits in a first row extend to one. By F2 the symbols of $z$ are gates of the port calls. A symbol of a block is a sum of at most two gates, a symbol of a hash is one gate, and so is a selector. A pack of a selected half is the pack of the first half plus a selector gate, on the first row of the string's first call. So every affine expression is a form on the rows of calls. Put $\mathsf{reg}$ in F3. At most 13 equations F5 per call, on packs of the state, chain the capacities from zero and fix tags, padding and filling.

A form on bits equals $\sum_jY_j^{2^j}$ for sixteen affine expressions $Y_j$, by the identity in the proof of that closure theorem. Tie the entries of its group to them. Tie each other entry of a vector's wide row to the affine part of its expression; the host adds the form on bits. Tie all remaining entries to 0, so that unused groups have value 0. Last, write each condition as one equation F5, with its gates weighed on the wide cell of its vector, and give the unused ones the form 0.

In a bit solution, the ties make each group's value its form on bits, and make every entry that a weighed gate reads equal to the entry of the vector. So each condition holds, and the matrix parses. Conversely, from a matrix that parses to passing strings, run the calls, fill the groups, then fill the other entries, and unpack the wide rows into their bit rows. ∎

### The slot of a merge

The ports are $z=(z_0,z_1,\ldots,z_{\bar{c}})$, where $z_0$ has the same length in all types. The predicate $\varphi$ says two things of each slot $c$. First, $z_c$ holds the type and the $z_0$ of the child, or a constant if the slot is empty. Second, $z$ and the slot's local data, a list of strings and selectors, pass a hash-linear test $\varphi_c$, which may depend on the child's type and may be different for an empty slot. So every $\varphi_c$ can read the types and ports of all children, and an empty slot can prove a statement of its own, such as a spend.

Now let slot $c$ hold a child in the cohort $\gamma'$, and let primes mark the child's values and parameters. The *slot's test* is $\varphi_c$ together with the following conditions. Its strings are the local data, the child's transcript, its columns and the steps of its paths. A path *climbs* from a leaf to a root if the leaf is the selected half of its first string, the hash of each string is the selected half of the next, and the last hash is the root. Its *index* is the pack of its selectors. A path with no steps, as in a class of one place, says that the leaf is the root.

1. *Columns.* Each opened column hashes up to the part of $\mathsf{rt}'$ that its position names. The turns are in the log row, so weights 0 and 1 pick the halves.
2. *Evaluation.* A path climbs from the tagged $`\sum_{c'}\omega'_{c'}`$ to $\mathsf{wr}'$. Its index is the place $j'$.
3. *Posts.* For each round $i$, a path climbs from $h(\tau'_i)$ to the root of round $i$. Its index is $j'$ plus the pack of the first leaf of the class.
4. *Table values.* For each $c'$, a path climbs to $`\mathsf{nr}'_{c'}`$ from a leaf whose last 48 bytes are zero. Its index is the symbol $`\chi'_{c'}`$, and $`\mathsf{nv}'_{c'}`$ is the first pack of the leaf.
5. *Checks (1), (2), (3) and (6)* are affine in the symbols of messages and columns.
6. *Check (4), first half.* One vector has $`\mathsf{nv}'_{c'}`$ in entry $c'-1$, $`\mathsf{J}'(\alpha_{c'})`$ in entry $63+c'$ and zeros elsewhere. Each $`\mathsf{J}^{c'}(\xi_4)`$ is a product gate on it.
7. *Check (4), second half.* Another vector holds the first 1,621 entries of $\mathbf{v}'$, for the 196 gates. The linear gates are affine in the symbols of $m'_7$.
8. *Check (5)* has one form on bits.
9. *Ports.* $z_c$ is the child's type and $z'_0$.

The register holds $`\mathsf{reg}=j'+\sum_{c'}\beta_{48+16c'}\chi'_{c'}`$. For an empty slot, the test is $\varphi_c$ and the constant value of $z_c$, with $\mathsf{reg}=0$.

Conditions 6 to 8 take two wide rows, whatever the child's type: row 0 for $\mathbf{v}'$, with a group in its spare entries that an equation F5 hosts, and row 1 for the products. The calls are shared among the types as well. A witness $\Omega$ parses slot by slot, by the test for the log row that $\chi_c$ names.

**Theorem 4 (the merge proof).** Take finitely many types of this form, whose posts are the $h(\tau_i)$. Suppose that, for every slot, every log row of a type that it allows, and the empty entry, the slot's test fits its frame. Let $`\mathsf{Nat}_c`$ compute the correct table value from the forms of Lemma 8. Then the following hold.

(i) Each type has property (D), with $r=8$ and $i^{\circ}=2$. Its errors are $\varepsilon_1$ in the first round, $\varepsilon_8$ in the last and $\bar{c}\varepsilon_i$ between.

(ii) A prover with a valid witness, whose posts and $\omega$ are logged at its place, makes a body that passes Check, at all challenges.

(iii) For each nonempty slot, the first entry of the register determines the child's place and pointers. So for $\bar{c}\le 2$ it is the tied entry that Theorem 2 asks for.

So a type that its own slots allow nests to any depth.

*Proof.* We first show that conditions 1 to 8 are hash-linear, have coefficients that are computed from $\mathsf{Row}(\gamma')$ alone, and are equivalent to $\mathrm{Check}(\mathsf{Row}(\gamma'),j',\cdot)$. Roots, depths, ranges and challenges are in the log row. The child's checks read its cells, packing, monomials and fixed weights, in (1), in the gates $L_{c'}$ and in the combinations of (6). All of these belong to the frames of the child's type, so they do not depend on the entries that its pointers name. Those enter only through $`\mathsf{nv}'_{c'}`$, which the body holds.

Packs are injective on bits, the path to $\mathsf{wr}'$ has one step for each bit of a place, and a class's range is aligned. So conditions 2 and 3 say that the low selectors of all $r+1$ paths spell one place $j'$, and that the high ones spell the class. Condition 4 says that the selectors spell $`\chi'_{c'}`$, and forces its unused bits to zero, as the format of a transcript does. The lengths of the messages enforce the degrees. Hence, by Lemma 8, $\Omega$ is valid for $(A,z,\chi)$ exactly when every $\Omega_c$ is packed by a bit solution of slot $c$, with the $\Gamma^c$ of the log row that $\chi_c$ names.

(i) The first prefix holds $\chi$ and these log rows, so each $\Gamma^c$ is fixed before $\rho_1$, and the table's values are the correct ones. Let $`\Omega(\mathsf{pre}_2)`$ pack the bit rows of Fact 1, which depend only on $(f,\rho_1,m_2)$, and take the union of the slots' bad sets. Off it, Fact 1 holds for every slot. So $\Omega$ is valid, and $`\omega=\sum_ca\Omega_ca'_c=a\Omega a'`$.

(ii) A valid witness extends to bit solutions, and the last sentence of Fact 1 applies. (iii) A valid witness parses, so the first 128 bits of that entry pack to $\mathsf{reg}$, in which $j'$ and the $`\chi'_{c'}`$ occupy different bits. ∎

[A full-size slot](../../code/recursion/blind-log-rewinding/frame) tests the layout. One frame, with $J=27$, takes a two-slot child, a one-slot child with other parameters and salted posts, and the empty entry. The child's body is solved for under random coefficients, since Check calls no oracle. All three honest slots meet the equations, and none of 232 edits gives a solution with an invalid matrix. Leaving out the equation on the index of a post's path or of a table path, or the tie of a table value, lets a false child through.

**Salts and a mask.** Two ingredients of the hiding theorem (Theorem 3) come within Theorem 4. A salted post $h(h(\tau_i)+\mathsf{A}\varsigma+\mathsf{b},\varsigma)$, as in [assumption (E)](blind-log-rewinding-pointers.md#s3-hiding-theorem-3), hashes one more string, of two calls, whose first 32 symbols are affine in $h(\tau_i)$ and the salt if $\mathsf{A}$ and $\mathsf{b}$ are over $F_0$ and are part of the types. Condition 3 then starts from its hash and stays hash-linear, so the theorem holds for types with such posts. And no condition reads the second entry of a register. A prover that draws it uniformly makes $\omega$ uniform given the rest of the witness, whenever the two coordinates of the point that weigh this entry are nonzero. That is assumption (S), with this condition in the test for valid challenges.

### The final proof

Part 9 of the instance builds a final proof for any list of equations that are affine in the bits of the inputs and outputs of Keccak calls, apart from *carried terms*: combinations of the gates on vectors whose entries are affine in those bits (Lemma S9 there). A top's Check has this form. Its place is public, and the product gates keep its pointers out of the statement.

**Proposition 3 (the final proof).** Let the tops have types of Theorem 4, and let the predicate on them be affine in the bits of their ports, with coefficients computed from public values. Run the protocol of Part 9 on the equations below, with id, the public values and the tops' names and places as its statement. Then Theorem S11 of the instance holds in the experiment of Definition 4, for any number of final proofs. Each of its parameter sets serves tops that fit its number of calls, and V refuses a final proof whose tops fit none. The sets serve for any number of vectors, which changes only the bytes, and they give $\kappa\le T2^{-120}+T^2(2^{-249}+2^{-257})$.

*Proof.* V knows $\mathsf{Row}(\gamma)$, $`w_{\gamma}`$ and $j$ for each top. So the paths of columns and posts have known turns and give affine equations, as do checks (1), (2), (3), (5) and (6). V refuses a $j$ that is not a place or is blank, and the equation $`\sum_c\omega_c=w_{\gamma}[j]`$ replaces the path to $\mathsf{wr}$, which Unseal reads from V's list. The second half of (4) is a carried term on $\mathbf{v}$ plus an affine form, since the selector gate and the $L_c$ are linear.

On a path to $`\mathsf{nr}_c`$, the turn at step $x$ is bit $x$ of $\chi_c$, which is affine in the bits of the transcript's calls. A pack of the half that it selects is the pack of $L$ plus the product of that bit with the pack of $L+R$. So a step takes four equations with one product each, and an affine one sets the unused bits of $\chi_c$ to zero. Give each top one more call, with a free input, and set its first packs equal to the $`\mathsf{nv}_c`$ by the equations of the first steps. The first half of (4) is then one more product for each slot. Further vectors, with 46 products each and zeros in their other entries, carry all these products. The solutions are exactly the runs of $h$ on bodies that pass Check and the predicate, with any values in the other bits of the added calls, which is the claim of Lemma S9. No error in the table of Theorem S11 depends on the number of vectors, which only adds sum rounds to step 3, so the list of parameter sets extends to any number.

The proof of Theorem S11 uses its statement in one other place, to see that a query to $G'$ fixes the equations before it is answered. Call a well-formed first chain query rooted if every name in it leads back, through earlier answers of $G$, to a set of classes closed under predecessors and child lists, and if it has the parameter set of the types found there. Without a clash, Lemma 1 shows that it then fixes the log rows and evaluation lists, since a cohort's name is that of the last class of its chain. It also shows that V's queries are rooted, since a clash covers links that are parsed in queries to $G'$. The bound counts queries to $G'$, so it covers all final proofs of the run. ∎

With sealed evaluations (Section 4.3), V holds only $\mathsf{wr}$, and still refuses a $j$ that is not a place. Then each top keeps its path to $\mathsf{wr}$, whose turns are known, and V requires that each sealed tick in a block be named in the statement of one of its final proofs. A list of $n$ places adds the $n-1$ calls of its tree, which the parameter set must have room for. Let the two tags differ in one bit, and let the element in a blank be ignored. Then the equations for the tree and for the form of the leaves are affine, and the proof goes through unchanged.

The predicate may also read strings that only the prover holds, in a number and of lengths that the statement fixes. Let it be affine in the bits of the ports, the strings and their hashes under $h$. The list then assigns the parameter set from the types and these lengths, and a rooted query must have that set. Each string gets sites of its own, with the equations for a sponge from the proof of Lemma S9, and Unseal returns the strings with the bodies. A good run now requires that they pass the predicate. No error in the table of Theorem S11 depends on the number of sites, so the bound on $\kappa$ holds for any list of parameter sets that have room for these calls and errors of at most $2^{-120}$ after grinding.

For one two-slot top at $J=27$, [we compute](../../code/recursion/blind-log-rewinding/bits/node_sizes.py) 28.1 kB, and for six tops under one final proof 54.5 kB. For these, Unseal takes fewer than $2^{30}$ steps, which at a few proofs per block is small beside the $2^{68}$ queries of honest grinding. The limits stated in Part 9 apply here: $G'$ must be instantiated by a primitive other than Keccak, and the final proof does not hide the bodies.

### Sizes

Classes have $n=64$ places, a tick's tree has depth 9, and child lists have 64 entries. The port $z_0$ has 64 bytes, so two slots need two port calls. With $w=2$, a slot has room for $64J-3$ calls, and $k_2=14J$.

A wider grid has more room, but makes a longer proof to check. [We compute](../../code/recursion/blind-log-rewinding/bits/node_sizes.py) that the plain type first has room for its own Check, and 16 calls of $\varphi_c$, at $J=22$. For zero knowledge we would add [pad columns and masks](../zero-knowledge/pad-column-masks.md), and we estimate that this takes $J=25$. The running parameters have $J=27$. There Check takes 1,501 calls for the plain type, out of 1,725, and a child of any type in the table leaves at least 125 calls for $\varphi_c$.

| Type, at $J=27$ | $\hat{k}$ | $\ell$ | $t$ | $\bar{r}$ | $-\log_2\varepsilon_8$ | Calls | Proof, kB |
|-|-|-|-|-|-|-|-|
| Two slots | 1,621 | 20,480 | 32 | 135 | 106.8 | 1,501 | 173 |
| Two slots, salted posts | 1,621 | 20,480 | 32 | 135 | 106.8 | 1,517 | 174 |
| Two slots, zero knowledge (estimate) | 1,700 | 20,480 | 32 | 139 | 104.7 | 1,600 | 185 |
| One slot, zero knowledge (estimate) | 1,700 | 65,280 | 21 | 199 | 101.4 | 1,047 | 116 |

The last round is the weakest, since the first has error below $2^{-159}$ and each middle one below $2^{-115}$. Theorem 4 and Proposition 3 cover the first two lines. For the zero-knowledge types, (D) and a final proof are assumptions. Our figures in bits take the worst values in the table, so they hold for the first two lines alone, and would not move if the others were added.

### A prototype

[Our prototype](../../code/recursion/blind-log-rewinding/node) has a clock, a validator and a plain merge proof that checks two proofs of its own type. At $J=22$ a slot makes 1,403 hash calls, and a proof takes 159 kB and 47 ms on one core of a Xeon Platinum 8488C. At $J=27$ it takes 172 kB and 55 ms. A few honest provers build a chain of depth 37 at $b=24$. Each tick takes 76 bytes and 0.12 s of grinding, and costs the validator about 4 ms with 54 table entries. At $b=30$ the nonce needs a fifth byte.

It measures the cost of the mechanism for honest provers and a placeholder relation, with no hiding, final proof or rules that cap the log. Its layout is not the frame of Theorem 4: it switches families of fixed weights by linear gates, and keeps the predicate and local data inside Check. It has one chain of ticks, and expands challenges from seeds. Its provers take the log rows and tables from the clock, without recomputing them.

### How long a proof can be merged

With one tick per second, a child list of 64 entries reaches back 63 seconds if there is one type, and 13 if five types share it. To last longer, a proof must be proved again in a step with one child, or be registered by Corollary 2. A prover can also ask for a list that includes an older cohort, but that shows the edge in the log.

Larger, rarer cohorts should stretch the window. Suppose that one cohort of 512 places started at every eighth tick, with three more grinding bits at round $i^{\circ}$. Lists would then reach about eight times as far back, and validators would compute an eighth as many tables.

## 6. Proving in one message

A wallet may not want eight round trips with a stranger. It can be its own clock, in a type whose classes have a single place. Such a *cohort of one* is much like a Fiat–Shamir proof whose oracle queries are published. Theorems 1, 4 and 5 cover it.

The prover now pays for all eight ticks. They take 68 bytes each, as they need no map of blank places, so with the evaluation a step logs 576 bytes. That compares with 32 bytes and a share of the ticks on a common clock, and with 421 per merge in [merging and cutting proofs](merging-cutting-proofs.md).

These byte counts, like the 76 or 77 of a common tick, take headers, links and child lists to follow from a rule and the order of the log. Where these do not fix which cohorts of one a list admits, the list has to name them, by a link of 32 bytes or a short index into the log. Each such cohort also takes one of the list's 64 entries. If 12 arrive per second and all entries are listed for equally long, a list [reaches back](../../code/recursion/blind-log-rewinding/bits/side_terms.py) less than 5 seconds. Our byte counts and the traffic model of Section 7 leave out both costs.

Each tick needs less grinding, because one place at 24 bits gives an attacker no more tries than 64 places at 30, and most rounds need far less. Take 24 bits at round $i^{\circ}$, 20 at the last round and 10 elsewhere. By the form of Theorem 1 with $`Q'_i`$, [we compute](../../code/recursion/blind-log-rewinding/bits/ledger_settings.py) the same 114.8 bits as in Section 1. At error $2^{-20}$, Proposition 1 gives 98.5 in place of 99.2.

To avoid the leak of Section 7, such a prover is made deterministic, so that its clones repeat the same bytes. It takes the least nonces that work, and derives its randomness by a PRF, under a seed that is in no witness. The PRF reads the prover's inputs, id, the log rows, and the headers of all its ticks with any links to ticks outside its cohort. This lies outside Theorem 3, which needs fresh randomness.

A cohort of one has no crowd. A child list that admits it names that very proof, and forces its ticks into the log, with nobody paying for them if the proof is then dropped.

## 7. The clock

A clock holds no key, and Definition 4 puts it inside M, where its forks and junk only use up queries or steps. So it cannot hurt soundness. For privacy and liveness it matters a good deal.

### Reading a cloned prover

We built the log so that whoever can rewind a prover can read its witness, and a malicious clock can turn this against our own provers. Suppose that several sessions share a witness and their randomness, as happens when a running machine is cloned. The clock gives each a different point, by changing another leaf of its tree. Each evaluation is then a linear equation in the same $\Omega$.

A mask of one random entry absorbs one equation, so the second already tests a guess at the witness. A longer mask only delays this. With $k_1k_2$ equations the clock can expect to solve for the whole witness, and any key in it. [A toy model](../../code/recursion/blind-log-rewinding/models/log_rules.py) shows both thresholds, and Proposition 4 of [shared digests](shared-challenge-digests.md) finds a similar leak through opened columns.

So a prover on a shared clock needs fresh randomness in every session. That protects a copy restored from disk, though not a live clone. Deriving the randomness from the seed makes matters worse here, since even a plain retry then leaks. Cosigners who never vouch for two versions of one tick can close the leak, if one of them is trusted (Lemma 5 of shared digests). Without them, a device that holds a signing key is unsafe on a shared clock if it may be cloned or draws its randomness from its seed alone. We keep signing devices off shared clocks.

Even without clones, Theorem 3 hides nothing that the ports fix. Hiding the keys in a spend would take a second kind of witness, such as the simulation trapdoor of Section 9, and we have no proof for that.

### Watching and stalling

The clock learns each prover's network address, timing and class, and whether it aborts. By watching the pool of pending transactions it also learns the payment. It can isolate a prover. And unless provers check the log and the tables, it can test a guess at a pointer by handing out a false table.

If the clock refuses service or withholds a tick, a prover can start again alone, provided that someone's list admits it. Or it can take over the class, in public view and at the full cost of grinding. In our model of the rules, one withheld tick voids about a block's worth of cohorts, unless all linked ticks are fetched before use. Accidents add up as well: a prover that misses 5% of ticks restarts 34% of its steps. A lost tick is expected to cost only proofs, never notes, but no liveness theorem is given here.

### One clock or many

[A traffic model](../../code/recursion/blind-log-rewinding/models/traffic.py) shows the choice. At 12 payments per second, about 910 per block, one common clock costs each payment 6 bytes of ticks. Each level of merges takes nine seconds, so the median payment is mined after 147 s if a block takes a single top, against about 50 s with no proofs to merge.

Mergers that make their own ticks can go faster. The model has them build a tree every 15 seconds, and assumes that they prove and grind all of it in one second. That brings the median down to 63–69 s, but it takes many cores: such a tree has about 180 merges, and 64 to 72 ticks in sequence. From the prototype's times we estimate 10 core-seconds of proving, with nearly as much grinding at $b=24$ and 64 times as much at $b=30$. The mergers' ticks also add about 35 bytes per payment, while the common clock still runs for wallets. At one payment per second, the common clock costs each payment 76 bytes, and the mergers' own ticks about 215 more.

But a merger's own ticks show its graph, and several shared clocks multiply the bytes and divide their users into smaller crowds. Cheap, blind merging among strangers thus calls for one clock, which then acts as a sequencer. Its 64 places per second are also the capacity of the whole system. At 12 payments per second, three rival mergers fill 60–80% of them, and the model stalls if each payment also registers a fact (Section 9).

### Floods and pay

We do not know how to protect the clock or pay for it. Junk of 4 kB per second fills its places. A clock with $n=2^{16}$ would take 4 MB per second to fill, but it would need a ninth round trip, a grid wider by two, and a registrar to choose which places are logged, who could censor. At $b=30$, the bound on supply integrity (Theorem 5) would fall from 113.0 to 108.4 bits. Meanwhile grinding takes 0.12 core-seconds per tick at $b=24$, and so about 7.5 at $b=30$, and earns nothing.

Miners already grind, and are paid for it. Could blocks be the ticks, with the block header as the outer query? We do not know whether Theorem 1 carries over to mining. If it does, and blocks are the only ticks, a consensus minimum of $2^{40}$ work per block would give 114.2 bits, with labels, $n=2^{15}$, 9,600 steps per block and 56-byte hash values. But a step would take at least nine blocks, and an orphaned block would void proofs that had already been handed on.

## 8. Why the barriers leave room

Several results say that recursion from a random oracle is impossible or expensive. For each, we either pay the stated price or fall outside the hypotheses. Two features do this: every step leaves a value in the log, and the verifier reads the whole log. The round trips only let provers share the cost.

**Succinctness.** [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) consider zero-knowledge incrementally verifiable computation from a random oracle. Given perfectly binding rerandomizable commitments, they show that for some computations its verifier must be linear in the number of steps. Ours is linear: whatever the depth, V asks the oracle on all ticks of a label, 614,400 of them for one clock. Our own barrier to black-box extraction, in Part III of [incremental proofs from a random oracle](random-oracle-incremental-proofs.md), likewise concerns only succinct proofs. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) rule out succinct arguments for relations that call the oracle, and here V repeats every query instead.

**Proofs made apart.** Part II of our page on incremental proofs shows, asymptotically, that short proofs made separately cannot always be merged into one whose verifier asks far fewer queries than there were proofs. It concerns soundness against provers limited only in their queries, and assumes that the complexity class E needs exponential nondeterministic circuits, much as [Barak, Ong and Vadhan](https://eprint.iacr.org/2005/365) do. Its argument needs the verifier to miss some proof's queries. The provers of one tick share theirs, and V misses none.

**Queries cost bytes or round trips.** If the queries that a verifier repeats are jointly unpredictable, each takes about its entropy to name, less the logarithm of the verifier's number of queries (Theorem 2 of [the history law for merges](forgetting-merge-history-law.md)). Section 1 of [five barriers for merged and hidden proofs](merge-barriers.md) considers three ways to pay for a hidden child's challenge: posted bits, a round trip or an earlier registration. A cohort of one pays in bits, and a clock's provers pay in round trips.

**Hidden chains.** In a model where a child's body is revealed only by forking its parent, a chain of $d$ children, each hidden among $x$ candidates, can take about $(x/(d\ln x))^d$ runs to extract (Section 2 of the five barriers). Our extractor reads logged evaluations instead, and loses the factor $N_1$. [One proof over all wallet proofs](flat-block-seal.md) and [encrypted witnesses](keeled-escrow-nodes.md) are other ways out of that model.

**Seeing that a proof was used.** If proofs have a simulator that programs the oracle, then whoever holds a proof can tell from a block whether it was merged (Section 5 of the five barriers). We escape this only where nothing is programmed, as in Theorem 3, and ticks reach the log whether or not a proof is used.

**Rewinding a ledger.** [Choudhuri, Goyal and Jain](https://eprint.iacr.org/2019/253) show that rewinding simulators fail against attackers who can use a global ledger, and [Bernhard, Warinschi and Nguyen](https://eprint.iacr.org/2015/712) that rewinding does not help against provers who demand each witness as they go. This is why M contains the chain, and why extraction comes after the run.

## 9. Use in a ledger

To see what the log would do for a ledger, we take the statements of [the recursive design](../systems/recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge. Every hash in them becomes $h$, truncated to 56 bytes. This section is a sketch. It assumes that each statement can be written as a predicate that fits the frame of Section 5, and its costs are estimates.

A proof stands for a list of statements, and an empty slot reads as the empty list. A step can merge two lists, drop statements, lift a list to a newer anchor (a root of the ledger's state), or wrap a proof. All steps use ticks, and a wallet may choose between a shared clock and a cohort of one. The final proof uses none.

To allow simulation, a step accepts any list from a prover who knows a 32-byte preimage of the 64-byte string $G(\mathrm{id})$ under untruncated $h$. This is a *simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates a secret, since the target is a public constant. No relation calls $G$, so every step holds the target as a port and requires the same target of each child, and V tests it at the tops. Whoever found a preimage could forge proofs, but one exists with probability at most $2^{-256}$ unless a simulator programs the target.

### Old notes

A note has a different nullifier in each epoch, and a spend must show that none of its past ones has appeared. For one closed epoch it can show a *gap*: two neighbors, in the sorted tree of that epoch's published values, between which the nullifier would fall. An old note needs many gaps, and we would like the wallet, or a service that keeps it in sync, to prove them ahead of time. But proofs expire with their label.

So the ledger registers the results, as in Corollary 2. A *fact* is a tagged hash, kept in a tree of its own. Call a root *true* if it occurs on this chain. There are two kinds of fact.

- The first hashes a range of closed epochs $e'$, with a value $`\mathsf{y}_{e'}`$ for each. Its proof shows that each value is absent from the closed epoch's tree at a true root, or opens it from an earlier fact for the same $e'$. The fact *covers* $e'$ for a note if $`\mathsf{y}_{e'}`$ is the note's nullifier in that epoch.
- The second hashes a note and an epoch, and covers all epochs from the note's birth up to that one. Its proof shows the birth by a path to the note (condition 8 of the recursive design), and covers each epoch by an earlier fact or a gap, all at a true root.

A spend at a root of epoch $e$ opens facts under that root. Together with gaps, they must cover every epoch from its note's birth to $e-1$, which replaces past exclusion (condition 9). The steps of wallets and services thus need no children, and other designs could use facts in the same way. [We estimate](../../code/recursion/blind-log-rewinding/bits/ledger_bytes.py) that a wallet's fact costs 120 bytes on chain on a clock, and 664 in a cohort of one. It also needs a sponsor for its fee, and shows the note's age.

### The rules

1. A tick holds no block hash. Its id names the circuits and a last height, at which spending ends.
2. A block may log a class, or take a top from it, only after the class's predecessors and listed cohorts are logged on this branch, and within its label's two epochs.
3. Child lists are capped. So is a block's weight of ticks, steps and table entries, at twice the mean or more.
4. A class may have any number of successors.
5. Evaluation lists are relayed in the clear. Sealed ones are kept until finality, and others for good.
6. The state root covers log rows and facts.
7. V hashes each payment or fact that a top covers to one value, tagged with its kind. The top's ports must hold a hash chain of these values, a true root and $G(\mathrm{id})$. A fee covers each fact.
8. The five consensus rules of the recursive design hold, with tops in place of its stamps (its proofs with the values that they cover). There are no upgrades.

Rule 1 lets ticks survive an orphaned block. Without rule 4, anyone could void an honest cohort by logging rival successors first.

### Supply integrity

The recursive design's proofs hold unless someone exhibits a collision of hash values, or an input that hashes to zero, the value that marks an empty position. They search for one among the witnesses and any further openings, such as the contents of notes, that the parties in the run supply.

**Theorem 5 (supply integrity; sketch).** Assume the hypotheses of Theorem 1, with (D) for every type of step, correct circuits for these statements, and Theorems 1 and 2 of [the recursive design's specification](../systems/recursive-design-specification.md). Let $`W^{*}`$ be a work factor for the finder that the proof builds, which outputs a collision of hash values, those in the tree of facts included, or a preimage of zero. Let $T$ also bound its search of an explanation. Let M program nothing, run all parties, clones included, and validate one chain from genesis. Then Ext's output, with all the openings that M supplies, shows no inflation, double spend or repeated note nonce in the shielded pool, except with the probability of Corollary 1 plus $`2^{-256}+T/W^{*}`$.

*Proof sketch.* One explanation covers all tops. Except with probability $2^{-256}$, the string $G(\mathrm{id})$ has no preimage, so no step uses the trapdoor. Merging, dropping and lifting keep lists true. A registered fact is true on this chain, by induction on height, since a path or commitment either opens as before or gives a collision. This induction runs together with the specification's, which gives each note one birth.

So each spend's nullifiers are absent from the epochs that it covers. That is the only use of past exclusion in the specification's written proofs. They therefore carry over, and give either supply integrity and single spending, or a collision or a preimage of zero. ∎

A full proof would have to redo Lemma 5(b) of [the ledger from hashes and signatures](../systems/hash-signature-ledger.md), inside the induction of its Theorem 1, and the results on lists in [the recursive pruned ledger](../systems/recursive-pruned-ledger.md), such as its Lemma 9.

Take $n=128$, a cap of 19,200 steps per block and $`W^{*}=2^{223}`$. Then [we compute](../../code/recursion/blind-log-rewinding/bits/ledger_settings.py) 113.0 bits at $b=30$, and 110.0 at $b=24$. At error $2^{-20}$ these become 76 and 70, or 97.2 and 91.8 with Proposition 1. If cohorts of one are allowed beside the clock, with the grinding of Section 6, the 97.2 becomes 96.7 and the others stay.

The figures assume that the statements fit types of these sizes, and that the final proof has the $\kappa$ of Section 2. The room is less than in Section 5, since rule 7 and the trapdoor make $z_0$ at least 176 bytes in place of 64, and $n=128$ deepens up to nine paths by one step. At $J=27$ a child [then leaves](../../code/recursion/blind-log-rewinding/bits/side_terms.py) at least 110 calls for $\varphi_c$ in place of 125, or 193 without the zero-knowledge types.

### Spend authority

Theft is harder to rule out. The extractor replays the signer too, so an extracted signature may be one that the signer made in a replay, and standard unforgeability says nothing about it. We sketch two ways around this, each of which rests on a theorem for another design.

The first lets the reduction read signatures without rewinding. The payment is signed before it is proved, and the signature is encrypted under secrets of the spent note, which the reduction knows for an honest owner. The ciphertext travels with the payment as far as the block prover, whose final proof hashes it. Theft then reduces to forgery, even for a signer that keeps only its seed. Theorem 9 of [the ledger with an end-to-end theorem](../systems/end-to-end-theorem.md) shows this for its own design, given its Assumptions (consensus) and (signature cell), the second of which includes a correct circuit. It also assumes that no merge is cut, that corruption is static, and that devices have independent seeds, suffer no faults, derive their keys and signing randomness by a PRF, and sign alike in every build of their program. A signature takes from 4.6 kB for ML-DSA-87 to 29 kB for our hash-based signer, so those of a full block come to 4–26 MB. The final proof can take them as strings (the last remark on Proposition 3). On parameter sets with the same $\kappa$, [we compute](../../code/recursion/blind-log-rewinding/bits/ledger_bytes.py) that this lengthens it to 97–267 kB. Unseal then takes up to $2^{35}$ steps per block, or $2^{67}$ over the life of the chain, which $T$ must cover.

The second is to let the signing device make a proof. Theft is then bounded by Theorem 1(1) of [seed-only device proofs](../signing/seed-device-proofs.md), given hiding, a PRF and security in that page's game INT.

Replays can also be met directly. Proposition 42(b) of [release, then absorb](release-then-absorb.md) sketches one route for its own design. The device draws a salt, which stays on chain, and signs only the oracle's value at the salt and the public fields, with any hidden fields XORed into its tail. So the reduction can sign random strings in advance, program the oracle to them and share them among all replays, for any stateless scheme that does not call the oracle.

A further idea, for which we give no proof, suits a stateless signer in the style of SPHINCS+. Each of its one-time keys always signs the same root, so replays put only the few-time secrets at risk, and a digest names a few of these. If the run opened all that the thief's digest names, the thief was lucky, and that luck can be bounded within one run. Otherwise protect the first one left unopened. Use only replays that end in a theft with the same digest and the same first unopened secret, and halt any replay that is about to open it. The replays grow by a factor of the number of secrets per digest, and yield a valid signature that calls for a secret which was never opened. The reduction roughly squares the running time, so the signer's hashes need about twice as many bits as the security level. We have in mind a spending proof with no children, in a cohort of one whose first tick fixes the digest for all replays. The log must then record that proof's statement, and the block must name its cohort, neither of which Theorem 1 provides.

Fields that the signature does not cover, quorums of signers and the ledger's privacy are all open.

### What the log buys

The table sets [our estimates](../../code/recursion/blind-log-rewinding/bits/ledger_bytes.py), with encrypted signatures, beside the recursive design, [merging and cutting proofs](merging-cutting-proofs.md), and the flat design, which has no recursion (set A of [its parameters](../systems/flat-parameter-set.md), with 60-byte commitments and [a shorter block proof](../short-proofs/shorter-proofs-priced.md)). It leaves out memos, and lets wallets keep state.

| Design | On-chain kB per payment, at 910 (75) per block | Proof handed on, MB | Seconds per merge | Bits |
|-|-|-|-|-|
| Recursive | 0.47–0.57 at its cap of 500 (1.15–1.79) | 0.08–0.13 | 0.6–1.6 | extraction is assumed |
| Flat | 0.77 (1.57) | 0.29 per payment | no merges | 120 |
| Merging and cutting | 1.72 (2.1) | 0.18, plus its log | 0.05 | 114 |
| Blind log, wallets on a clock | 0.71–1.02 (1.26–1.75) | 0.17, plus 4–26 for a full block's signatures | 0.06, plus 8 on the clock | 110–113 |
| Blind log, wallets in cohorts of one | 1.29–1.56 (1.81–2.29), before facts | the same | the same | 110–113 |

Each bound is for ideal oracles, under the hypotheses of its own page, and ours is that of Theorem 5. The low ends of our byte counts have one merger, ML-DSA-87 and, where that saves bytes, sealed evaluations. The high ends have three rival mergers and the hash-based signer. With a wrap to hide its children, a merge takes about twice as long.

Our estimates show no clear saving in bytes over a design without merges. With wallets on a clock the log is at best about level with the flat design, though our payment makes three new notes and the flat one makes two. Such wallets also leak when cloned, so a *stateless* wallet, which relies only on its seed and must survive cloning, would need a cohort of one. Even that is not shown to suffice, and with ML-KEM-1024 memos it costs 3.2–3.5 kB per payment, against [2.4 kB for the flat design](../systems/design-premises-and-costs.md).

What the log does buy is a way for online servers to build on each other's proofs faster than blocks, without handing all their bodies to one prover or naming the graph. Compared with the recursive design, it trades the assumption of extraction for losses in liveness and metadata. Compared with Tachyon, where proving takes one message and [anyone can merge](../../goals.md#r26), it asks provers to keep to a timetable. And the log is always there: it takes nearly 6 kB per block when idle, and 27–67 GB per year at 1,800 to 4,800 steps per block.

## 10. Numbers, checks and related work

### The bounds in bits

The table gives the largest $\log_2T$, with $Q=T$, at which each bound stays below the stated error, rounded down. It uses the running parameters, with $\mu=256$, the best $\nu$, and the worst type of Section 5, which has $\ell=65{,}280$ and $\varepsilon_8=2^{-101.4}$. Ten years of full blocks make $N=2^{34.2}$, and those lines apply if consensus ends the chain there. [The scripts](../../code/recursion/blind-log-rewinding/bits) have further settings.

| Bound | Labels | Chain | Error 1/2, $b=30$ (24) | Error $2^{-20}$, $b=30$ (24) |
|-|-|-|-|-|
| Theorem 1 | one | ten years | 110.4 (107.4) | 98.8 (95.2) |
| Theorem 1 | one | $2^{32}$ blocks | 105.4 (102.4) | 82.0 (76.0) |
| Theorem 1 | two epochs each | $2^{32}$ blocks | 114.8 (111.9) | 82.0 (76.0) |
| Proposition 1 | one | $2^{32}$ blocks | 105.3 (102.3) | 95.6 (92.5) |
| Proposition 1 | two epochs each | $2^{32}$ blocks | 114.7 (111.8) | 99.2 (96.1) |
| Theorem 2 | one | ten years | 115.6 (112.6) | 99.9 (97.9) |
| Theorem 2 | one | $2^{32}$ blocks | 110.7 (107.7) | 97.3 (92.0) |
| Theorem 2 | two epochs each | $2^{32}$ blocks | 118.7 (116.4) | 97.3 (92.0) |

Labels help at error 1/2, by shrinking the factor $N_1$ in the collision term. They do nothing for Theorems 1 and 2 at $2^{-20}$, where the terms for lies depend on all of $N$. Doubling both $n$ and the cap costs up to one bit at 1/2, and up to three at $2^{-20}$.

For $h$ we take TurboSHAKE256 with 512 bits of output, and a unit of time is one hash call, query or parsed field. The work factor $W=2^{255}$ comes from the security claim that [Bertoni et al.](https://eprint.iacr.org/2023/342) make for it (their Claim 1). The claim is for a strict number of calls, while our finders are bounded in expected time, by about $2^{253}$ with one label at error 1/2. Lemma 4(ii) of [the ledger theorem with no oracle in any circuit](../systems/ledger-theorem-no-oracle.md) joins the two by a program that repeats the finder for $2^{255.5}$ steps, with memory free. For that many calls the claim [bounds](../../code/recursion/blind-log-rewinding/bits/side_terms.py) the chance of a collision by the random oracle's $1/4$ plus $1-e^{-1/4}$. This is below $1/2$, which gives $W=2^{255.5}/\sqrt{2}$. Section 7 there states the claim and what it leaves out, and calls this its level reading. Putting concrete hashes in place of $G$ and $G'$ is the usual heuristic.

Using the witnesses (Corollary 1) adds a term for the hash values in statements. For values of $x$ bits we take $`W^{*}=2^{x/2-1}`$. At the running parameters, 58-byte values keep Theorem 1's 114.8 bits, and 56-byte values leave 113.9. Values of 62 bytes keep Theorem 2's 118.7. With ordinary 32-byte values the bound is vacuous: it reaches 1/2 at $2^{66}$ queries, fewer than honest grinding makes over the life of the chain.

### Lean and toy extractors

[The Lean files](../../lean/recursion/blind-log-rewinding) prove the counting behind the error bound of Theorem 1, for one label and no simulated proofs, on a finite probability space. The rest of this page is argued on paper. Their theorem `blind` joins the cases of Lemma 3 that it needs, Lemma 5 (with $1.5\nu^2$ in case (c)), the finder's mean time and the closing argument. It gives our error without the terms for the final proof and clashes, plus $2(r+\ell)Q'/L'$ because tapes end after $L'$ probes. Its finder uses a fresh tape for each column, and the work factor is that finder's. At the running parameters with one label, this bound is at most 1/2 for $T=2^{105}$ and above 1/2 for $T=2^{106}$ (`running_half`).

Oracles, logs and trees lie outside this model, so what they supply is taken as hypotheses. These include the independence of the run, tapes and candidates, the caps, the order of children, the finder's time on each run, and that Dev and Col give collisions. Property (D) and the walk of Ext are hypotheses too, and the conclusion leaves out that each item has a single $\tau_1$. Read itself is a program on logged values, which returns the witness whenever the base value is true and every line ends at a meeting of true votes (`read_true`). The theorem `layered` meets all the hypotheses on a graph of any depth, with one line for each item. There half of all draws log false values, some false runs are accepted, and the extractor still explains the tops except with the error of `blind`.

[Three toy programs](../../code/recursion/blind-log-rewinding) run the idea on idealized proofs, following Section 3 closely though not clause by clause. One extracts to depth 128, one reads a single site against false votes, and one extracts through real Merkle trees. None contradicts the bounds. The last also attacks our format with random combinations of a fixed set of cheats, such as false ports and late pointers, and finds no forgery. That search is not exhaustive. Deleting any one of four rules allows a forgery, and it finds two of these, one of them only rarely. The other two need a lucky challenge, and direct attacks over a small field find them.

### Related work

If the verifier may read a log, there are simpler routes to any depth. One can log and check every proof, as our [ledger-registered claims](ledger-registered-claims.md) do, in the manner of Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)) and Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962)). That takes one message and no rewinding, loses no factor for the number of steps, and has a quantum form. But it logs about a whole proof per step, and each step waits for a block. One final proof per level would log as little as we do, but its prover must receive and prove every body. A parent could also export the oracle queries of its child's verifier, in the spirit of Section 2.5.1 of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383), and cite them by hash paths. We have no proof of that for our logs.

The skeleton of our construction is in Section 2.3.1 of [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808): one challenge per level, state that the verifier computes, and a circuit that can check the level below. There a single prover builds a public tree and an LWE trapdoor extracts one path, which gives a succinct verifier with no oracle. Our [proof-carrying data with fault extraction](fault-extracting-pcd.md) likewise uses a trapdoor to find one faulty step. Shielded CSV, by [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068), puts just 64 bytes per transaction on chain beside recursive proofs.

That extraction costs multiply with depth is the old obstacle. [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1) meets it with a tree of logarithmic depth and a linear-time extractor, and [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) with wide trees of constant depth. [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) study when security at greater depth can be proved.

Another line of work enriches the oracle. [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html) (2010) use one that signs, Chen, Chiesa and Spooner a low-degree one, and [Chen et al.](https://eprint.iacr.org/2023/587) an arithmetized one. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses almost nothing when circuits may call the oracle and extraction needs no rewinding. Challenges can also come from outside: [Ghosal et al.](https://eprint.iacr.org/2026/2114) take them from a keyed service, and [Scafuro, Siniscalchi and Visconti](https://eprint.iacr.org/2019/066) from a blockchain. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) and [Binyi Chen](https://eprint.iacr.org/2025/1905) hand challenges to a circuit as public inputs, and [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/1553) derive a shared challenge from a Merkle root.

The extractor's parts have precedents too. [Dodis, Vadhan and Wichs](https://eprint.iacr.org/2009/041) and [Ganesh et al.](https://eprint.iacr.org/2022/1618) recover a long string from short answers about it, and [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127) open one evaluation per step to extract from lattice folds without rewinding. [Goyal, Richelson, Rosen and Vald](https://eprint.iacr.org/2014/586) recognize true answers in unverified reruns because they are collinear, and [Bernhard, Pereira and Warinschi](https://eprint.iacr.org/2016/771) extract at the end of the game. [Chiesa, Guan, Wang and Wu](https://eprint.iacr.org/2026/2209) bound the cost of rewinding by the exchange argument of our Lemma 3, and define the committed string by first openings, as our column tables do. Earlier analyses rewind Merkle-committed proofs in strict time: [Barak and Goldreich](https://eprint.iacr.org/2001/105) for PCPs, and [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737), who rebuild the committed string from reruns, for IOPs as well. [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) bound collisions in a random oracle linearly in the expected time, which is the form of our work factor.

What this page adds is extraction at any depth when nobody sees the tree. A child goes only to the next prover, and a step logs one field element. With honest lists, neither the parent's proof nor the log names the child's place. This rests on a count. Nobody has to open a lie, since a capped log holds so few that two are unlikely to agree. The loss is then one factor for the log, and none for each level.
