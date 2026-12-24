# When honest provers fail, and how a fresh salt keeps it rare

A hash-based prover can fail on a true statement. A challenge may land where someone has to divide by zero, or the search for a proof-of-work nonce may come up empty. This is rare, but in a shielded ledger it matters. A prover that always fails on some input freezes a payment, and a failure that depends on the witness leaks something about it. Worse, part of the input comes from other people, who may be searching for just such a case.

This page asks how often honest provers fail in three of our hash-based designs modeled on [Tachyon](../../01-tachyon.md) (Zcash's proposed next protocol), and whether an attacker can make them. The answer has two halves. On a valid witness, whether a prover fails depends only on what the hash returns. And if 120 fresh random bits, a *salt*, feed into every challenge, then for almost every random function there is no bad input to search for.

The analysis reduces to six rules governing the provers of these designs. When the provers obey them, a sum that we only sketch keeps the probability that any prover exhausts its tries across $2^{40}$ small payments below $2^{-130}$, excluding terms for PRFs, collisions and preimages. That sum treats hashes as random functions and assumes the programs follow the protocols exactly. We also determine which guarantees are lost when a rule is dropped.

## 1. The idea and the results

### A toy prover

Take a prover that hashes its input into four one-byte challenges, and gives up if any of them is zero. We say that such an attempt *stops*. On random challenges it stops with probability $\alpha\approx 1/64$.

If the prover is deterministic, one input in 64 stops it every time, and an attacker who can vary the input finds one in about 64 trials. Retrying with a counter only raises the price. An input on which two tries both stop takes about $64^2$ trials to find.

Now let the prover hash a fresh salt along with its input. On each input about one salt in 64 stops it, and the attacker does not know which salt will be drawn. The best it can do is look for an input on which that fraction is unusually large. In [a run with 2,048 salts](../../code/systems/honest-prover-completeness/salted_retries.py), the worst of 400 inputs had 2.6%, against a mean of 1.6%. With $2^{120}$ salts the fraction is so concentrated that a union bound covers all inputs at once, even inputs of gigabytes. No search helps then, classical or quantum, because there is nothing to find.

Real provers have a far smaller $\alpha$, but the attacker's hold on their inputs is real. A wallet proves facts about a chain that miners write, and whoever proves a block works on proofs that anyone can send.

### What we show

There are three designs: the *recursive design*, in which anybody can merge proofs; a variant of it with bounded depth; and the *tower*, a stack of four fixed levels of proof.

**Failures depend on the hash's answers alone (Section 3).** For any hashes and any valid witness, the verifier accepts the honest messages unless a challenge falls in a listed set, which has probability at most $2^{-63.9}$ on uniform challenges (Theorem 1). This is proved for the recursive design, and is a sketch for the other two. Provers stop more often than that list demands, because they also limit their work and make tests of their own on the challenges. Still, each has one bound $\alpha$ that holds for all valid witnesses.

That does not make stopping safe for privacy. The hash sees messages that depend on the witness, so one of a wallet's inner provers can leak by stopping. We sketch a bound on how often this happens; it is Statement 1 of Section 7.

**Salting keeps stops out of the attacker's control (Section 4).** If the prover uses no fresh randomness, someone who knows the input and is free to vary it can run the same search as in the toy (Proposition 1). A salted attempt of bounded size stops with probability at most $\bar{\alpha}=2(\alpha+2^{-80})$ on every input, for almost every random function (Theorem 2). Masked proofs in the recursive design, for instance, have $\alpha=2^{-63.9}$ and are allowed eight tries each. Even one failure among $2^{48}$ such proofs has probability at most $`2^{48}\bar{\alpha}^8<2^{-455}`$, plus a term for the PRF that stretches their randomness. Two of the provers need only PRF-type assumptions on the real hash, in place of the random function (Theorem 3).

**Anything admitted can be proved into a block (Section 5).** We specify tests for incoming proofs, whether they are the wallets' own or mergeable proofs derived from them. Every set that passes them ends in a block proof, no matter who built it or how deeply it was merged, except when a prover stops (Theorem 4). The argument uses Theorem 1 and our assumption about programs, but not soundness.

**Six rules follow (Sections 6 and 7).** Wallets run, ahead of time, the tests that the circuits will later run; provers check each proof before sending it; every try is salted; the number of tries is adequate; proofs are admitted before one is chosen; and circuits are rebuilt from source. Leaving one out can be expensive. If the tower's proof of a batch of payments is unsalted, an attacker who knows the entire batch can stall it using an estimated $2^{82}$ hash calls. The tower's sum picks up a term of $2^{-16.6}$ if wallets skip one of the tests the network applies. In the bounded-depth variant, an optional proof of work limited to one try is missing from about one proof in 8,000.

We found 34 failures, and Appendix A lists every one of them. Some of them do not arise by chance: a wallet holding very old notes can outgrow its proof, and its refusal then reveals that they are old (Section 5). We do not model censorship, servers, timing, memory, hardware faults or a stuck random source. Bounds that grow with the number of hash queries measure it in classical queries; the bound for salted attempts, Theorem 2(c), also extends to quantum attackers.

## 2. The provers and the assumptions

### The ledger

All three designs prove [a pruned shielded ledger built from hashes](hash-signature-ledger.md), whose rules are listed in Section 2 of [the tower's end-to-end analysis](tower-design-end-to-end.md).

Time is divided into *epochs* of $E=4096$ blocks. A transaction as mined is a *version*, since one approved payment can be proved more than once. It has an epoch $e$, an identifier $tx$, and up to 1,024 *groups* of four *actions*. Each action spends or creates a note, and publishes two 256-bit words.

Validators record one word per action. When an epoch closes, its words are sorted into a Merkle tree, the *epoch tree*, and the digest $hist$ commits to all closed epochs' trees. An *anchor* commits to the chain below some height. Validators *hold* the anchors of the last two epochs.

Each group comes with two statements, and each statement is hashed to a digest called an *item*. The value statement V (rules V1 to V8) concerns the notes and their amounts. The signature statement S (rules S1 to S3) says that the group's keys signed $tx$. A note has a different nullifier in each epoch, and rule V8 shows that none of its earlier ones was recorded. This takes one *read*, a Merkle path that shows absence from an epoch tree, for each spent note and each epoch since its birth.

Four of the validators' own tests matter here. Sizes are within limits (N1), the anchor is held and fits $e$ (N2), a version's words differ (N3), and no action's first word is already recorded for epoch $e$, nor its second for $e+1$ (N4).

### Three ways to prove it

A *device* stores the seed and does the signing. Its hash-based *signer* searches for suitable counters only up to a limit, so signing can fail too (Lemma 2). The wallet makes a *history proof* of the reads, one per group. After that it proves V, which verifies the history proof, and S, which verifies the signatures. A *block prover* tests incoming proofs and proves a block from the ones it *admits*. The designs stack these proofs in different ways.

- The [recursive design](recursive-design-end-to-end.md) uses proofs that anyone can merge. Every proof above the history proof is a *recursive step*, for one of [16 circuits](../recursion/self-verifying-proof-format.md). A step verifies lower proofs, its *children*, and *folds* their claims about circuit matrices into one claim. Wallets and *strangers*, who share no secret with them, run masked *hiding steps*. Strangers also run *wide steps* (three circuits, with up to 64 children), and the *wrap* (the circuit named `seal`) makes the block proof. Wide steps and the wrap are unmasked.
- In its *bounded-depth variant* (Section 8 of [the same analysis](recursive-design-end-to-end.md)), V and S are proved in a separate, masked proof system. Here *wallet proof* always means one of these two proofs. One masked block proof, the [*seal*](../recursion/masked-wallet-aggregation.md), verifies them against a table of anchors.
- The [tower design](tower-design-end-to-end.md) stacks four fixed levels. Above the history proofs and wallet proofs come *batch proofs*, each over 1,024 groups, and over those its block proof, the *top proof*.

The sizes we use for the recursive design are those of its 81 kB variant. We do not treat the proofs of a sync service, which carries out the reads for a wallet, or the [graded tower](../short-proofs/graded-tower-seal.md), a variant with different parameters. Nor do we treat [encoded proofs](../short-proofs/proof-codecs-split-merge.md), of which about one in 100 overruns its fixed length and is made again.

### Ways to fail

A witness is *valid* if it lies in its relation. An honest party can fail in three ways. It can *refuse* an input before proving. An *attempt* or *try*, which is one run of a prover on an input and on its randomness, can *stop* without output. Or one honest party can send or admit a proof that the next cannot use.

A failure is *blind* if it says nothing about the witness. Precisely, its distribution, jointly with all that is shown, is the same for all valid inputs of one statement, up to the hiding errors of [the wallet and top proofs](../zero-knowledge/masked-proof-hiding.md), [the hiding steps](../zero-knowledge/proof-cycle-node-hiding.md) and [the seal](../recursion/masked-wallet-aggregation.md).

### Why an attempt stops

Put $p=2^{-256}$, $q=2^{128}$ and $q'=2^{192}$. Challenges lie in a field with $q$ or $q'$ elements, and $\mathbb{K}$ is its subfield with $2^{64}$.

All the proofs use Fiat–Shamir with *grinding*, a small proof of work that makes each challenge costlier to resample. A round ends in a *round hash* of a 32-byte state, the prover's message and a nonce. This gives the next state, the challenges and $\mathsf{g}\le 24$ *grinding bits*, and the nonce is *winning* if those bits are all zero. Further hash calls, the *squeezes*, give more challenges where needed. State, challenges and grinding bits are disjoint bytes, except in recursive steps, where the last two are parts of the state.

An attempt can stop for three reasons.

- **A barred challenge.** A prover *bars* some challenges, by tests that read the challenges alone: a divisor is zero, a matrix lacks the rank that hiding needs, or a basis cannot be found. The wallet prover then takes the next winning nonce, and the other provers stop.
- **A dry line.** A *line* is the set of round hashes with one state, one message and a nonce below a *cap* $M$. It is *dry* if none of its nonces wins, which has probability $(1-2^{-\mathsf{g}})^M$ on uniform answers.
- **A spent budget.** Some provers have a *budget* for the nonces of all lines together. It keeps an attempt within three or four times its mean number of hash calls, Merkle trees included. We count any run past $2^{36}$ hash calls, or $2^{31}$ on one line, as stopped.

We write $\alpha$ for a bound on the probability of these stops when lines and squeezes are answered uniformly. It holds for all witnesses and messages. By Theorem 1 and Assumption (Rows) below, valid witnesses meet no other stops.

### The random-function model

Each hash is built on a block cipher or a permutation, and a proof system uses only a fraction $\nu\le 2^{-208}$ of that primitive's inputs (Section 9 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md); Section 6 of [the recursive proof's format](../recursion/self-verifying-proof-format.md)). We take one prover at a time. A random function $\varphi$ answers on those inputs, both for that prover's attempts and for whoever chooses what it must prove. Inverse queries are answered by looking up the table of $\varphi$. We write $c$ for the number of queries, honest ones included.

All other hashing is real code. For most provers, a tag in the input tells the two kinds apart. But a recursive step verifies proofs made with its own hash, so there they are told apart by use: the hashing of children, folds and headers is real code, as in Theorem 3(a) of [that format](../recursion/self-verifying-proof-format.md).

The attacker names inputs, each before it is given the prover's randomness for that input. It wins if the attempts on one of them stop, or fail a relay's test (Section 3). To carry the ledger forward it runs all provers on real code, so one $\varphi$ serves for the recursive steps at every depth.

**Heuristic (HS).** For each row of the following table, an attacker who wins with the real hash can be carried to the random-function model at equal cost.

| Failure | Function modeled as random | Told apart by |
| --- | --- | --- |
| history prover | BLAKE3's compression, including the calls that draw trial bases | tag |
| wallet prover, relay rule | Keccak-f, including the calls that make masks | tag |
| batch prover | BLAKE3's compression | tag |
| top prover | BLAKE2b's compression | tag |
| seal, tickets | BLAKE2b's compression | tag |
| signer | two keyed functions (one in the tower), on whole inputs | use |
| hiding step, or another step salted as in Section 6 | keyed BLAKE3, on whole messages | use |
| wide step, wrap | BLAKE3's compression | use |

This is the random-oracle heuristic applied to honest runs, with no extraction. It is close to what we use it for, since it says that the real hash is no easier to steer than a random one. What our theorems add is how hard a random one is to steer, and that depends a great deal on the prover. For the history proof, the steps and the signer, the model also carries our assumption about [the modes in which the hash is called](hash-modes.md).

### From protocols to programs

A circuit checks a child in its *long form*, with every hint written out. We write $C_H$ for this *long check* of a history proof inside V, and $C_V,C_S$ for those of wallet proofs inside a seal or batch proof. Likewise $C_B$ checks a batch proof inside a top proof, and $V^{\circ}$ checks one step inside another.

Soundness depends on every witness of such a circuit decoding to children that pass. Completeness calls for the converse, which no soundness test can confirm. A spare constraint only tightens a circuit: the circuit still passes every such test, and yet it can reject true proofs. We assume, then, that the programs demand no more than the protocols do.

**Assumption (Rows).**

- (R1) *Checks test no more than protocols.* An accepted transcript, encoded as bytes, passes the check of its level, whether that is the check outside the circuit or the long check. Admission runs the long check, on hints that it recomputes.
- (R2a) *Circuits test no more than checks.* A circuit's constraints are those of its children's checks and of its stated relation. In a recursive step they read no mask.
- (R2b) *Witnesses get filled.* The programs that plan proofs and fill witnesses output valid witnesses wherever Lemma 3, the assembly after it and Theorem 4 provide them, a block prover's fresh last step included. They also do so on any other plan that they pick for such inputs, and that plan ends in the same circuit id and root. For these other plans, which use wide steps, the existence of the witnesses is part of the assumption.
- (R3) *Provers stop only as listed.* They send the messages of Section 3, bar every challenge that the verifier bars, and have no other stops than those listed. A stop is *final* if no retry follows it.

(R3) amounts to assuming that our list of failures is complete. It also calls for each of [our history provers](../../code/sets/pruned-epoch-nonspend) to have a process to itself. They keep their tables in static memory, so two that share a process can return incorrect proofs (row 12 of Appendix A).

The evidence for (Rows) is in Section 8. Lean proves one part, (R2a) for the tower's V and S, with a mechanical check of the circuits as a hypothesis. The rest is tested in places and not proved.

## 3. Completeness

The protocols are specified in [the tower's inner protocols](../short-proofs/tower-inner-protocols.md), [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md), [the recursive proof's format](../recursion/self-verifying-proof-format.md) and [the seal](../recursion/masked-wallet-aggregation.md). They run to hundreds of rounds, but the rounds are much alike.

### True claims stay true

Take one round of sumcheck. The verifier holds the claim $`\mathsf{h}^{*}(0)+\mathsf{h}^{*}(1)=v`$, where the polynomial $`\mathsf{h}^{*}=\mathsf{h}_0+\mathsf{h}_1Y+\mathsf{h}_2Y^2`$ depends on the witness. Our fields have characteristic 2, so the claim says $`\mathsf{h}_1+\mathsf{h}_2=v`$. The prover sends $`\mathsf{h}_0`$ and $`\mathsf{h}_2`$. The verifier puts $`\mathsf{h}_1=v+\mathsf{h}_2`$, draws $y$, and goes on with a claim about the value at $y$. If the old claim was true then so is the new one, for every $y$. Trouble can arise only where a protocol divides by something that depends on a challenge.

In general, a *claim* $(v,\Phi)$ is a value and a function of the witness $W$. Its *defect* is $v+\Phi(W)$, which is zero just when the claim is true. A constraint is a claim with $v=0$. Each round is made of the following six moves (Section 2 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md)).

- *Merge.* The new defects are combinations of the old ones, weighted by challenges.
- *Rewrite.* Apply an identity, or an additive map of the defects.
- *Open.* Here $\Phi=\Gamma(\Phi_1,\ldots)$ for a public $\Gamma$. The prover sends values $v_i$ for the $\Phi_i$, and the equation $v=\Gamma(v_1,\ldots)$ is either checked or defines one $v_i$.
- *Factor.* Here $\Phi=\mathsf{AB}+\Lambda$. The prover sends $a$ and the verifier draws $y$. The new defect is the old one plus $(a+\mathsf{A})(\mathsf{B}+y)$.
- *Pad.* A word is read as what was sent plus an entry of the witness, its *pad*.
- *Interpolate.* Here $`\Phi=\mathcal{L}(\mathsf{h}^{*})`$, for a linear map $\mathcal{L}$ and a polynomial $`\mathsf{h}^{*}`$ of the round's degree. The message and $v$ fix a polynomial $\mathsf{h}$ with $\mathcal{L}(\mathsf{h})=v$. The verifier draws $y$, and the new claim is $`(\mathsf{h}(y),\mathsf{h}^{*}(y))`$.

Rounds that interpolate are named after their $\mathcal{L}$. In *sum* rounds, $\mathcal{L}(\mathsf{h})=\mathsf{h}(0)+\mathsf{h}(1)$, as above. In *eq* and *radix* rounds, it is a combination of values of $\mathsf{h}$ whose weights sum to 1. In *cross*, *Laurent* and *skip* rounds, and where a wallet proof adds its mask, it is one coefficient. In the remaining case it is a remainder modulo a fixed polynomial, which is claimed to be zero.

**Lemma 1 (true claims stay true).** Let all defects be zero. Each move has a message, computed from $W$ and the transcript so far, after which its checks pass and all defects are zero, for every challenge at which the verifier's update is defined.

*Proof.* Merging and rewriting map zeros to zeros. To open, send the true values. Where $v$ defines one of them, that one enters with weight 1, so the defined value is the true one. To factor, send $a=\mathsf{A}$. To pad, add the pad.

To interpolate, send all coefficients of $`\mathsf{h}^{*}`$ but one, on which $\mathcal{L}$ has weight 1. This is $`\mathsf{h}_1`$ in sum rounds, $`\mathsf{h}_0`$ in eq and radix rounds, and otherwise the coefficient that $\mathcal{L}$ picks. The message and $v$ then fix $`\mathsf{h}=\mathsf{h}^{*}`$, with no division. Where $\mathcal{L}$ is a remainder, it is zero, and the prover sends the quotient. ∎

### Where the protocols divide

What remains is to list the divisions, and to check the *openings*, in which the last claim is tested against committed Reed–Solomon codewords. Some openings draw a *sample*, a random point of the challenge field.

Masked proofs need two conditions on their masks. The masks must leave the witness valid, which for a recursive step is assumption (Z) of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md). And where the witness holds a product of two pads, it must be the true product; in a top proof, whose circuit runs in parallel copies, the pads must also be the same in every copy. Call such masks *proper*.

**Theorem 1 (completeness).** Take any proof of the following table at the sizes of its design, with any functions as hashes. Let the witness be valid, the masks proper and the matrix claims true. Then the verifier accepts the honest messages, under all winning nonces that fit their fields, unless it bars a challenge. A fold outputs a true claim.

| Proof | Barred challenges | Fraction |
| --- | --- | --- |
| history proof | the first challenge $`\zeta\in\{0,1\}`$; $\xi_b=1$ for one of 24 coordinates of an evaluation point (22 in the tower) | $`26/q'<2^{-187}`$ |
| recursive step | the skip challenge is one of 64 points (256 in a wide step); a sum challenge of the openings is 0 or, for four or five of them, 1; the top 64-bit word of the last sample is 0 | $2^{-64}+2^9/q'$ |
| fold | none | 0 |
| wallet proof | $`r_b\in\{0,1\}`$ for one of 12 challenges of the first layer; the last sample is in $\mathbb{K}$ | $2^{-64}+24/q$ |
| seal | one of 61 cross challenges of the product stages is 0 | $61/q$ |
| batch proof | one of 84 cross or Laurent challenges is 0; one of 24 skip challenges is among 128 points | $3156/q$ |
| top proof | none | 0 |

*Proof sketch.* The constraints have no defect on a valid witness, and Lemma 1 carries zero to the last claim. The starting claims and the divisions are as follows, where $\mathrm{eq}$ is the multilinear equality polynomial.

- *History proof.* Some terms carry public tables that divide by $\mathrm{eq}(r,\cdot)$, with $r_b=\zeta^{2^b}$. The last scaling divides by $1+\xi_b$.
- *Recursive step.* The sum over the constraints on bits vanishes at the skip points, and the constraints on words sum to zero. Lagrange values divide by the skip challenge minus a point, and the final weights divide by a challenge $y$ and by $1+y$.
- *Fold.* It merges true claims, and runs sum rounds on the table of all matrices. It divides only for a child's Lagrange values, which the child's verifier has already tested. See also Lemma 8 of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md).
- *Wallet proof.* The pad at an idle position meets the weight 0. Step 2 of its protocol divides by $\mathrm{eq}(r,\cdot)$.
- *Seal and batch proof.* A product stage divides by its cross challenges, and in a seal nothing else divides (Theorem 4 of [the seal](../recursion/masked-wallet-aggregation.md)). In a batch proof, a Laurent round also divides by its challenge, and a skip round divides as in a recursive step.
- *Top proof.* Nothing divides (Part 1 of [the completeness of masked proofs](../zero-knowledge/masked-proof-hiding-completeness.md)).

In the openings, a value is affine in the variable being folded, and the prover sends its slope. Evaluation is linear, so the folded polynomial agrees with the folded columns at every point, repeated or not (Section 2 of [the opening tests](../short-proofs/folded-tower-openings.md)). At a level that uses the polynomial-multiplier test, both responses have the degrees sent. Off the barred set, field elements can be written in powers of the sample, and the honest prover passes by Theorem 3 of [that test](../short-proofs/reed-solomon-polynomial-multipliers.md).

Last, Merkle paths recompute for any hash functions, and a column stored behind a salt and a key reads back under every key. The history proof shortens its trees by an *index mask*, which despite its name is an ordinary message. The honest one identifies only equal columns (Lemmas 5 and 6 of [non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md)). ∎

Lemma 8 in Section III.5 of [the recursive design's privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md) is the round-by-round proof for that design's history proof, steps and fold. [Lean](#lean) proves, for the wallet proof, that on a valid witness the verifier accepts whatever the prover releases (`SP.complete`), but it does not derive which challenges are barred. It also proves the top proof complete up to the last masked fold, for challenges that are not 0 or 1 and whose grinding word is zero (`ReferenceVerifier.live`). Both theorems take conditions on the parameters, the encodings and the layout of the circuits as hypotheses. The batch proof is backed only by this sketch.

### How often the provers stop

The provers stop more often than their verifiers demand, whether for hiding or for speed. The table below lists each prover's $\alpha$, as [a script](../../code/systems/honest-prover-completeness/stop_chances.py) totals it. It also sets out a *plain schedule* of tries, in which fresh randomness enters only where hiding calls for it. The capped and salted history provers offer alternatives to it, and Section 6 revises it throughout. As in the toy, *numbered* tries share their randomness, and the only difference between them is a counter. Section 4 uses the last column to settle whether an attacker can steer the stops. The *key words* in that column are random words that the prover hashes into the transcript ahead of any challenge.

| Prover | $\alpha$ | Tries | Where fresh randomness enters |
| --- | --- | --- | --- |
| history, basic | $2^{-187}$ | numbered, without limit | nowhere |
| history, fast | $2^{-180.6}$ | as the basic one, but a failed search for a basis is final | nowhere |
| history, capped | $2^{-88.2}$ | 1 | nowhere |
| history, salted | $2^{-88.2}$ | 3 | a 16-byte salt, through a PRF |
| hiding step | $2^{-63.9}$ | 8 | key words, through a PRF |
| wide step, wrap | $2^{-183}$ before the first nonce, $2^{-63.9}$ after it | 8 ranges of nonces | nowhere |
| wallet proof, bounded-depth variant | $2^{-28.1}$ | 3 | the hash calls that make masks |
| wallet proof, tower | $2^{-165}$ | 3 | the hash calls that make masks |
| seal | $2^{-32.4}$ | 4 | the hash call that makes its key |
| batch proof | $2^{-58.4}$ | 1 | nowhere |
| top proof | $2^{-87}$ | 1 | key words |

Four of the figures are proved alongside the hiding of their proofs. The hiding step's is Proposition 7 of [its hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md). Those of the tower's wallet and top proofs are Lemma 6 and Proposition 9(b), (c) of [theirs](../zero-knowledge/masked-proof-hiding.md). The seal's is Proposition 6 of [the seal](../recursion/masked-wallet-aggregation.md).

Wide steps and the wrap stop only at the challenges of Theorem 1 and at dry lines, as they have no masks to protect. The $2^{-64}$ term there is due to the last sample, and that sample is drawn after the first nonce. As in a hiding step, their lines carry caps of $2^{\mathsf{g}+8}$, and each line is dry with probability at most $e^{-256}$.

The batch prover bars more than its verifier does. [Its kernels](../../code/shared/keccak-batch/layers.c) write field elements in powers of the Laurent challenge throughout the 24 Keccak layers, and this works only if that challenge has degree 128 over $`\mathbb{F}_2`$. The kernels also reduce modulo the skip challenge's minimal polynomial over $\mathrm{GF}(2^8)$, a polynomial that must have degree 16. As every proper subfield lies in $\mathbb{K}$, a condition fails if and only if its challenge lies in $\mathbb{K}$, and the 48 challenges account for $48\cdot 2^{-64}$. Theorem 1 adds $3156/q$ on top. With caps of at least $2^{\mathsf{g}+7}$, dry lines across the 703 rounds add $`703e^{-128}<2^{-175}`$.

### Four history provers

The *basic* history prover is the reference prover in [the history-proof code](../../code/sets/pruned-epoch-nonspend). When a challenge is barred, it retries, using a counter that begins at 0.

The *fast* prover, from the same folder, produces identical proofs but relies on an optimization that may itself fail. Unless the history table is small, it searches, in each of 12 layers, for a special basis of the challenge field. Three challenges produce eight multilinear monomials. The prover requires 24 field elements whose $8\cdot 24=192$ products with these monomials are independent over $`\mathbb{F}_2`$. A choice of 24 elements is referred to as a *trial*.

The first trial is a basis of the subfield $\mathrm{GF}(2^{24})$. It can fail only when some challenge equals a ratio of two combinations of the monomials in the earlier challenges, with coefficients in that subfield. Because such combinations lie in a space of dimension at most 4, the ratios account for about $2^{-24}$ of the field. If the first trial fails, the prover draws as many as 2,000 additional trials, hashing each trial's number under a separate tag. It abandons the search if none of them succeeds.

If the monomials are dependent over $`\mathbb{F}_2`$, no trial can succeed. Such a dependence requires some challenge to be a ratio of two sums of monomials in the earlier challenges. There are at most 2, 8 and 212 such values for the first, second and third challenge respectively. For any other challenges, a random trial succeeds with nearly the probability, 0.289, that a large random binary matrix is invertible.

**Lemma B (random trials).** Let $\mathcal{M}$ be any $`\mathbb{F}_2`$-subspace of dimension 8 in the field with $q'$ elements. For independent uniform $v_1,\ldots,v_{24}$, the spaces $`v_j\mathcal{M}`$ span the field with probability at least 0.284.

*Proof.* Let $\mathcal{N}$ be the space of all $a$ with $`\mathrm{Tr}(a\mathsf{m}v_j)=0`$ for every $\mathsf{m}\in\mathcal{M}$ and every $j$, and let $\kappa$ be its number of elements. The spaces span the field exactly when $\kappa=1$. Given elements $a_i$ all lie in $\mathcal{N}$ with probability $2^{-24\mathsf{s}}$, where $\mathsf{s}=\dim\sum a_i\mathcal{M}$. One nonzero element has $\mathsf{s}=8$, so $`\mathbb{E}[\kappa-1]<1`$.

The $\rho$ with $\rho\mathcal{M}\subseteq\mathcal{M}$ form a subfield, and $\mathcal{N}$ is a vector space over it. If the subfield has four or more elements, then $\kappa>1$ implies $\kappa-1\ge 3$, which has probability below $1/3$. So let the subfield be $`\mathbb{F}_2`$.

The number $\kappa$ is a power of 2, so $(2-\kappa)(4-\kappa)(8-\kappa)/21$ is 1 at $\kappa=1$ and at most 0 otherwise. It equals $1-\pi_1+\pi_2/3-\pi_3/21$, where $\pi_1=\kappa-1$, $\pi_2=\pi_1(\kappa-2)$ and $\pi_3=\pi_2(\kappa-4)$ count the independent elements, pairs and triples in $\mathcal{N}$. Pairs have $\mathsf{s}\le 16$, so $`\mathbb{E}[\pi_2]\ge 1-3/q'`$. It remains to bound $`\mathbb{E}[\pi_3]`$.

For an independent triple, let $\mathcal{R}$ be the space of relations $`(\mathsf{m}_1,\mathsf{m}_2,\mathsf{m}_3)\in\mathcal{M}^3`$ with $`\sum a_i\mathsf{m}_i=0`$. Its dimension is $\delta=24-\mathsf{s}$. The triples with $\delta=0$ contribute at most 1. Otherwise $\mathcal{R}$ spans a line or a plane over the field.

- *A line.* At most $2^{24}/(2^{\delta}-1)$ lines meet $\mathcal{M}^3$ in dimension $\delta$, and each is orthogonal to at most $q^{\prime 2}$ triples. If $\delta=8$, the ratios of a relation's nonzero entries map $\mathcal{M}$ onto itself. They are then 1, which makes the triple dependent. So $\delta\le 7$, and the terms $2^{24+24\delta}/((2^{\delta}-1)q')$ add up to less than $1/127+2^{-29}$.
- *A plane.* It fixes the ratios $\rho_2=a_2/a_1$ and $\rho_3=a_3/a_1$, and two relations fix the plane. So there are at most $2^{48}$ pairs of ratios, and those with $\mathsf{s}\ge 11$ contribute at most $2^{48}q'2^{-264}=2^{-24}$. For smaller $\mathsf{s}$, each ratio has $\dim(\mathcal{M}\cap\rho\mathcal{M})\ge 16-\mathsf{s}$. Counting the pairs $(\mathsf{m},\rho\mathsf{m})$ shows that at most $255\cdot 254/(2^{16-\mathsf{s}}-1)$ elements $\rho\ne 1$ do. No $\rho\ne 1$ allows $\mathsf{s}=8$, the case $\mathsf{s}=9$ contributes at most $`510^2q'2^{-216}<1/64`$, and $\mathsf{s}=10$ less than $2^{-27}$.

Hence $`\mathbb{E}[\pi_3]<1.024`$, and the probability is at least $1/3-1/q'-1.024/21>0.284$. ∎

The bound is evaluated, and the rate measured, by [a script](../../code/systems/honest-prover-completeness/basis_trials.py). Over 10,000 trials on uniform challenges, the measured rate is 0.285. Lemma B then implies that 2,000 random trials all fail with probability no more than $`0.716^{2000}<2^{-963}`$. Hence the search fails with probability at most $12(222/q'+2^{-963})$, and with the 26 values of Theorem 1 this yields $2^{-180.6}$. Since there are only $2^{576}$ challenge triples, for all but a $2^{-387}$ fraction of random functions some trial succeeds on each triple whose monomials are independent.

The remaining two history provers are variants of the fast one. The *capped* prover has a cap of $64\cdot 2^{\mathsf{g}}$ nonces on each line, and makes one try. The probability that a line is then dry is at most $e^{-64}=2^{-92.3}$, and marginally lower on the 16 lines with only 8 grinding bits. Added up exactly over all 19 grinding lines, these probabilities come to less than $2^{-88.2}$. The *salted* prover keeps these caps, allows three tries, and replaces the counter with a new salt. Any stop, a failed search for a basis included, ends only the try. Its trials are derived from the key that generates the salt. [The recursive design's history prover](../../code/shared/recursive-proof/inner/src/prove.rs) is the salted one, except that it keeps the public trials of the fast prover. For it, the bounds of Section 7 on the salted prover gain the $2^{-387}$ above, and Statement 1(b) needs (HS) for the calls that draw these trials.

### The wallet prover's budget

In the bounded-depth variant, the wallet prover's $\alpha$ comes from its budget. Let it make $c_1$ hash calls outside its nonce searches, and let search $i$ have $w_i$ grinding bits. The searches may use $3c_1+4\sum 2^{w_i}$ nonces in all. [We compute](../../code/systems/honest-prover-completeness/wallet_budget.py) the table's $2^{-28.1}$ by following the distribution of the nonces spent. That calculation grants each allowance $4\cdot 2^{w_i}$ only when search $i$ begins, and leaves out the nonces skipped for a barred challenge.

A second computation, for a budget handed over in one piece at the start, includes the skipped nonces. It draws on Assumption (coin tests), stated in Section 4 of [the supplement on graded towers](../recursion/graded-proof-towers-proofs.md). The assumption bounds the mean length of search $i$ by some $m_i$, for every $i$, unless an event of probability $2^{-30.2}$ occurs. The 76 searches are each at most one nonce longer than an exponential variable of mean $m_i$. The longest searches are the 17-bit ones, of which V has two. Their mean is $\bar{m}$, and $\bar{z}$ is determined by $\bar{z}\bar{m}+76=3c_1+4\sum 2^{w_i}$. The budget then runs out with probability at most

```math
(1+\bar{z})\,e^{-\bar{z}}\prod_i(1-m_i/\bar{m})^{-1},
```

where the product is over the shorter searches. For S, which has one 17-bit search, the first factor drops out. With the $2^{-30.2}$ added, both come to less than $2^{-29}$, which is within the table's figure.

### Two tests that relays add

A proof that verifies can still be turned away by the *relays* that carry it across the network.

A wallet proof's last five rounds run on public data, so anyone can redo them with other nonces. The *relay rule* therefore asks that these five nonces be the least winning ones. But the honest prover skips a winning nonce if one of its eight challenges lies in $\mathbb{K}$. So the rule rejects an honest proof with probability $`40\cdot 2^{-64}<2^{-58.6}`$, far more often than the tower's wallet prover stops.

A *ticket* is a proof of work on a finished proof. Relays may request one, and blocks do not need one (see Section 7 of [graded towers](../recursion/graded-proof-towers.md)). Because its search is capped, a ticket can fail as well. In [the accompanying code](../../code/recursion/graded-proof-towers/tickets.c), the optional ticket on a wallet proof is a 27-bit collision among $M=3\cdot 2^{14}$ hash calls on the proof's digest. The probability that it is missing is at most $\exp(-M(M-1)/2^{28})$, roughly $e^{-9}$. A seal's ticket includes a 37-bit collision among $3\cdot 2^{19}$ calls, and is missing about as often.

## 4. Who can steer a stop

The bound $\alpha$ describes an input that is chosen without regard to the hash. An attacker can look at the hash first.

### Searching for a bad input

**Proposition 1 (search).** Let an attempt be a function of its input alone. Let the attacker know the input, and be free to give many more than $1/a$ values to a part that is hashed before all challenges. Suppose that on a new value, whatever the earlier answers, running the attempt up to some fixed round takes $t$ queries on average, and ends in a stop with probability at least $a$. Then $t/a$ queries, on average, find an input on which the attempt stops. If a history prover is of this kind and does not retry, the attacker wins [the tower's privacy game](tower-design-end-to-end.md) at about that cost.

*Proof.* Run the attempt up to that round on new values, until one stops. This takes at most $1/a$ runs on average, and Wald's identity gives the number of queries.

In the privacy game, the attacker names two payments and must tell which one a wallet made. Notes born in the current epoch owe no reads, so they use an *empty* history proof, which depends on $hist$ alone (Section 4 of [non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md)). The attacker is also the miner. It prepares a hundred or so valid versions of its own, and lets the epoch that is about to close hold only a subset of them. Each subset gives another $hist$, for a few hundred hash calls, and the attacker mines one on which the empty proof stops. It then pairs a payment from a new note with one from an old note, and only the first fails. ∎

[Our computation](../../code/systems/honest-prover-completeness/stop_chances.py) puts the cost of attacking the capped history prover at roughly $2^{101}$ queries. An empty proof has a zero table, and its first tree therefore stays fixed. From there, roughly $2^{11.6}$ queries reach eight lines, each of which is dry with probability near $e^{-64}$. The basic prover retries on each barred challenge, which means a single stop does not end it.

An unsalted batch prover is cheaper to attack. Its stop probability is $2^{-58.4}$, and its first Merkle tree, over $2^{21}$ columns of eight blocks, needs $2^{24}$ hash calls. Finding a bad batch then costs an estimated $2^{82}$ hash calls, when the attacker knows the batch's groups and their order. On that batch, the block prover stops each time it runs. We refer to this as the *stall*.

Both costs are for classical queries. A quantum search over the part that varies needs about $1/\sqrt{a}$ runs in place of $1/a$. Up to small constant factors, that is $2^{53}$ hash calls for the stall, and at most $2^{62}$ against the capped history prover, even with each of the eight lines run to its cap.

### A salt leaves nothing to find

For a salt to help, different salts must give independent runs. So the salt has to reach every challenge, through hash outputs that are too long to repeat. Call a query *new* if $\varphi$ has not been asked it before.

An attempt is *salted* if its input and randomness have under $2^{35}$ bits, and the randomness holds a uniform 120-bit word $s$ with the following properties, for each input and each value of the other randomness.

- One query, whose tag or key names its position in the attempt, is injective in $s$. Other queries under that tag read neither $s$ nor any answer that depends on it.
- A *path* of queries, which branches at squeezes, leads from that one through every round hash and squeeze that gives challenges or grinding bits.
- Each query $i$ further along the path has a 32-byte field in which no value occurs with probability above $\mu_ip$, as long as the queries before it are new. A plain hash output has $\mu_i=1$. Queries with the same tag and the same value in this field, for instance those of one line, count as one.
- An attempt puts at most $\tau\le 2^{36}$ values in that field under that query's tag, and $\tau\sum\mu_i\le 2^{55}$.

Part (c) of the next theorem is the main result. The other parts say what is left for provers that have no salt.

**Theorem 2 (steering a random function).** In the random-function model, let inputs be chosen at any time, and count the stops that $\alpha$ bounds. Let each line be dry with probability at most $d$.

- (a) *Search.* At each point of $\varphi$, mark a fraction at most $s_0$ of the possible answers. Among $c$ classical queries, one gets a marked answer or touches a dry line with probability at most $c(s_0+d+\nu)$.
- (b) *All lines.* Of $\Lambda$ lines none is dry, for all $\varphi$ but a fraction $\Lambda d$.
- (c) *Salts.* For all $\varphi$ but a fraction $2^{-2^{38}}$, a salted attempt stops with probability at most $\bar{\alpha}=2(\alpha+2^{-80})$ on every input. So if each of $m$ requests gets $j$ tries on new randomness, one of them fails with probability at most $m\bar{\alpha}^j+2^{-2^{38}}$. This holds against any number of queries, classical or quantum.
- (d) *Numbered tries.* Let $j$ attempts be functions of a witness that is hashed into one round hash, where they part by taking disjoint ranges of nonces. Let $\alpha$ bound the probability of a stop from that round hash on, for every value of the earlier answers. Let digests enter a query as one of three 32-byte fields. With $c$ classical queries, the attacker names an input on which all $j$ stop from there on with probability at most $c(\alpha^j+\nu+p)+2c^2p$. At an extra cost of $cp+2c^2p$, the marks in (a) may likewise depend on a transcript's earlier round hashes.

*Proof.* (a) Answer inverse queries from the record of earlier queries, at a cost of $c\nu$. A new point is then uniform given the past, and so is a whole line when it is first touched. Part (b) is a union bound.

(c) Fix the input and the other randomness. Run the attempts for all $2^{120}$ salts in turn, revealing $\varphi$ as it is queried. The first query of the path is new, unless it equals one of the other queries under its tag, which are the same for all salts. That happens for at most $2^{36}$ salts, which we set aside. A later query of the path is old only if its field has one of at most $2^{120}\tau$ older values. Over the whole path this has probability at most $2^{175}p=2^{-81}$, and otherwise all the lines are uniform. So each attempt stops with probability at most $\alpha+2^{-81}$, given those before it.

The number of stops is therefore dominated by a binomial variable of mean $\beta=2^{120}(\alpha+2^{-81})\ge 2^{39}$. The claim fails only if that number exceeds $2^{120}\bar{\alpha}-2^{36}\ge 2\beta+2^{39}$, which by Chernoff's bound has probability at most $\exp(-2^{40}/3)$. Take the union over the $2^{2^{35}}$ choices of input and other randomness.

For the salted history prover, $\alpha$ holds only on average over the other randomness, which includes its trials. The tail bound does not depend on $\alpha$, so run the argument for each value of that randomness with its own bound, and average the results.

(d) Count a query and its squeezes as one. Except with probability $2c^2p+cp$, no new digest equals an older digest or a field of any query so far. At the first query on the lines where the attempts part, all the queries that lead to it are then older, and spell out one witness. All the round hashes that follow it are younger, and distinct. So each such query starts $j$ fixed runs, which share their earlier answers and go on with independent, uniform ones. Whatever the shared answers are, all $j$ stop with probability at most $\alpha^j$. The same order of queries fixes a round hash's marks by the time it is first queried. ∎

Part (a) caps how much the classical searches above can be improved. The bound it sets for a dry line of the capped history prover is $c\cdot 2^{-92.3}$, compared with a search of $2^{101}$. Each Laurent or skip challenge in a batch proof is the sole challenge of its round hash, which carries 12 or 13 grinding bits (Section 9 and Appendix A of [the inner protocols](../short-proofs/tower-inner-protocols.md)). If the marked answers are those whose grinding bits are zero and whose challenge lies in $\mathbb{K}$, then $s_0=2^{-76}$, against a search of $2^{82}$.

Part (d) needs the bound $\alpha$ to hold for every value of the earlier answers, because a late test of a shared challenge could stop all $j$ tries at once. Wide steps and the wrap meet this condition. Their tries part in the openings, where each further stop is a dry line or a test of one new challenge.

Part (c) extends Lemma 10 of [the supplement on graded towers](../recursion/graded-proof-towers-proofs.md), which needs 256 aligned random bits. There is a path wherever the table of Section 3 shows fresh randomness, and in a batch proof once a salt is added to its committed columns. It has under $2^{14}$ queries with $\mu_i=1$, so $\tau\sum\mu_i\le 2^{50}$. Three cases need care.

- In a recursive step, a query is a whole keyed message in (c), and one compression in (a) and (d). Up to three states contain grinding bits, and have $\mu_i\le 2^{21}$; but here $\tau\le 2^{20}$.
- In a batch proof, the inner blocks of a column do not name their position. We would reveal their hashes first, for all $s$. This case is only a sketch.
- The randomness may first pass through a PRF outside $\varphi$. We then replace that PRF by a random function, and write $\mathsf{prf}$ for the advantage that this costs. The distinguisher runs the attacker and answers $\varphi$, so this term, unlike the rest of (c), grows with the attacker's size. For a hiding step, whose $\varphi$ acts on whole messages and has no inverse, [a $2c$-wise independent function](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) answers $c$ quantum queries, at about $4c^2$ further multiplications in a field that holds a message.

A wallet proof's ticket needs no salt of its own, if the proof is unpredictable.

**Assumption (T).** On each input, the digest of a new wallet proof takes no value with probability above $2^{-100}$. The same holds for the digest on which a seal's ticket seeks its collision.

Because distinct digests give rise to disjoint queries, the same tail bound and union bound show that, on every input, a wallet proof has no ticket with probability at most about $`2e^{-9}<2^{-11.9}`$. Each try at a seal's ticket also uses a word derived from fresh randomness by a tagged query, and fails with at most the same probability.

### With the real hash

Some provers need no random function. If each state is the key of the next round hash, the transcript is a cascade of PRF calls. A fresh word at the start makes the first key unknown to whoever chose the input, and then all the answers look uniform. It does no harm if the keys come out later, since by then the attempt is over.

Let $\mathsf{F}(k;\cdot)$ have 32-byte keys. An attempt's chain of round hashes is *keyed* if it meets three conditions.

- (i) A uniform word $z$ is read by one round hash only. That one gives no challenge or grinding bit, and precedes all that do.
- (ii) Each of the $n$ later round hashes, with all its nonces, and each squeeze is $\mathsf{F}(st;\cdot)$ on distinct inputs. Here $st$ is the state after $z$ or a later one, and nothing else reads it before the last challenge or grinding bit.
- (iii) States are disjoint from challenges and grinding bits, and a nonce is chosen without calls under the states that its candidates would give.

**Theorem 3 (keyed chains).** Let an attacker choose an input, and then let $z$ be drawn. Count the stops that $\alpha$ bounds. An attempt with a keyed chain stops with probability at most $\alpha+\epsilon_0+(n+1)\epsilon_1$, and $j$ attempts on new words all stop with probability at most

```math
\alpha^j+\frac{\epsilon_0+(n+1)\epsilon_1}{1-\alpha}.
```

Here $\epsilon_0$ is the advantage in telling the state after $z$ from uniform, and $\epsilon_1$ is a PRF advantage against $\mathsf{F}$. Both are for distinguishers that run the attacker and the attempts.

*Proof.* In hybrid $i$, the calls under the first $i$ states are answered by random functions, and the next state $st_i$ is uniform. The real run is within $\epsilon_0$ of hybrid 0. A distinguisher runs hybrid $i$, sending the calls under $st_i$ to its oracle and using real code after that. If the oracle is random, the state that the prover takes next is uniform, because its choice of nonce reads other bytes. This is hybrid $i+1$.

In the last hybrid, all answers in the first attempt are uniform. So on each input, all $j$ attempts stop with at most $\alpha$ times the probability that the later ones do. Induct on $j$. ∎

The history proof's chain is keyed once its salt is fresh, since no constraint reads the salt and no tree reads a state. It has $n+2=845$, or 633 in the tower, and $\mathsf{F}$ is the output stream of keyed BLAKE3, which [the signer](../signing/stateless-hash-signer.md) also uses as a PRF. The secret behind $\epsilon_0$ is the 16-byte salt, which is hashed under a known state. So $\epsilon_0$ is not a PRF advantage against $\mathsf{F}$, but that of one call whose secret lies in its message. The salted prover derives the salt and its trial bases by keyed BLAKE3, from the format, the statement and the try's number. The salt and the trials share no output bytes, as (i) requires. The key is 32 fresh random bytes that are used nowhere else, and the theorem does not apply if they repeat.

The wallet proof's chain is keyed too, at the cost of a term $\mathsf{prf}$. Its $z$ is a 16-byte key word that is only hashed (Part 5 of [the completeness of masked proofs](../zero-knowledge/masked-proof-hiding-completeness.md)), and $\mathsf{F}$ is SHAKE128 after a 32-byte prefix. The seal and the batch and top proofs fail (i), and recursive steps fail (iii).

### The signer

The device searches too. It signs with [a variant of SPHINCS+C](../signing/stateless-hash-signer.md) in the tower, and with [a wider one](../signing/recursive-hash-signer.md) in the other two designs. The constraints of S are sure to accept a valid signature only if it is *windowed*, with its digests in a set that we call the *window*. So in each of 12 layers, the signer seeks a counter that gives such a digest. [We compute](../../code/systems/honest-prover-completeness/signer_window.py) that a counter succeeds with probability $2^{-10.63}$, or $2^{-10.46}$ in the tower. The wider signer also seeks a randomizer that gives 11 zero bits.

With the specified cap of $2^{24}$ trials, a search fails with probability $`d<2^{-5900}`$, the worst case being $2^{23}$ distinct trials at density $2^{-11}$.

Part (b) below needs signatures to stay hidden. So it replaces the wallet proofs by an ideal *box*, which checks a witness and shows only the statement (Section 6 of [the tower's analysis](tower-design-end-to-end.md)).

**Lemma 2 (signer).** (a) For all choices of the signer's functions but a fraction $2^{-5000}$, signing succeeds for all seeds and messages. (b) With real hashes, let $N$ keys come from independent, secret, uniform seeds, and let signatures enter only the box's check. One of $u$ signatures fails with probability at most $6N\epsilon+13ud$. Here $\epsilon$ bounds six PRF advantages, one of them for the signer's hash keyed by its public parameter $\varpi$, which the box hides.

*Proof.* (a) A search is named by under 800 bits, so take a union bound. The search for a randomizer runs through $2^{16}$ of them, with 256 counters each, and half of them are distinct except with probability far below $d$.

(b) Replace by random functions those keyed by the seed, the master key, the account's secret, the signing seed and the randomizer key, as in Lemma 7(a) of [the signer](../signing/stateless-hash-signer.md). Then $\varpi$ is uniform, and enters only the signer's hash and the signatures. Replace the hash under $\varpi$. ∎

### Which failures leak

A wallet proof's stops, including those from its budget and its last checks, are functions of the messages sent. So they are blind for any hash, and can be simulated (Lemmas 2 and 6 and Theorems 10, 11 and 14 of [its hiding analysis](../zero-knowledge/masked-proof-hiding.md)). We assume that this carries over to the bounded-depth variant's sizes. The stops of [the seal](../recursion/masked-wallet-aggregation.md) (Theorem 5 there) and of [the last hiding step](../zero-knowledge/proof-cycle-node-hiding.md) (Theorem 9) are blind too. So are those of the top prover, which tests its challenges early, by Proposition 9(a) of the first of these analyses and under its assumptions (P1) to (P4).

The stops of wide steps and batch proofs are not blind, since they depend on which copies the block prover chose and how it partitioned them. But like admission, they read only bytes that wallets have already sent.

The failures that matter for privacy happen inside the wallet. They are those of its history proofs, its signatures and its inner hiding steps, whose number depends on the witness. None of these is blind. They make up a term in each privacy bound: the probability that a wallet's tests pass, and yet it cannot make what its last proof must verify. The term is called $`P_{\mathrm{ref}}`$ for [the tower](tower-design-end-to-end.md) and $`P_{\mathrm{stop}}`$ for [the recursive design](../zero-knowledge/proof-cycle-node-hiding.md), and Section 7 bounds it.

## 5. From a payment to a block proof

So far each prover has been handed a valid witness. We now show that it has one, first in the wallet and then at the block prover.

### The wallet's witnesses

An account lists its members' keys, each at a *seat*. A payment needs the signatures of a *quorum*, which is as many members as the account's *threshold*. A *plan* is a payment laid out for their approval. The history proof's witness is the *history table*, which has $\rho$ rows, each with room for one read. Here $\rho$ is 16,384, or 4,096 in the tower.

**Lemma 3 (wallet).** Let a group meet V1 to V8, S1 and S2 on a valid chain, and let its account open to the quorum's keys. Let it have fewer than $\rho$ reads, no nullifier that is 0 or all ones, numbers that fit their fields, and a threshold of at most 2 (in the recursive design, 16). Then its reads have a valid history table. Given (R2a), V has a valid witness from any history proof that passes $C_H$. And S has one from any valid signatures by enough distinct members, if all their digests are in the window.

*Proof.* An epoch tree is 4-ary, and each leaf covers three gaps between neighboring words. It has at most $`2^{28}<3\cdot 4^{14}`$ words, so its depth is at most 14. Epochs are below $2^{20}$, and a group spends at most four notes where the table has room for eight. Lemmas 3 and 4 of [non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md) then give the reads and the table for any hash, at 4,096 rows. At 16,384 rows, use Lemma 6(b) in Section III.5 of [the recursive design's liveness proofs](../zero-knowledge/recursive-privacy-liveness.md).

Lemmas 5 and 6 of [the tower's signer](../signing/stateless-hash-signer.md) fill the witness of S from windowed signatures, as do Lemmas 5′, 6′ and 6″ of [the wider one](../signing/recursive-hash-signer.md). The recursive design takes one more step for each further signer. ∎

[Lean](#lean) proves, in the tower's case, that the reads produce a valid table when every read has found its gap and there are fewer reads than rows (`child_complete`). Subject to a mechanical check of the circuits, it obtains the circuits' witnesses of V and S from a witness of the stated relation and assignments passing their children's checks (`named_h`, `named_s`), and such an assignment from a signature made by the honest signer (`named_g`).

**Assembly.** In the recursive design the wallet still has to combine these pieces. Take witnesses of V for all groups at one anchor, openings of S that put all groups under one account and one message, and enough windowed signatures on that message at distinct seats. Given (R1) and (R2a), they lead to one proof for the version, by steps that each have a valid witness once those below are proved. The wallet counts all signatures but one, merges 16 groups with that count, adds the last signature and pairs the items, and then merges these sets of 16. This is Lemma 5 of [the recursive design's analysis](recursive-design-end-to-end.md), on [the steps' relations](../recursion/self-verifying-proof-relations.md).

Three hypotheses of Lemma 3 are stricter than the ledger's rules, so a wallet has to test them itself.

- *The threshold.* Above two signers, the tower's S has no witness. The bounded-depth variant spreads the signers over the groups (Lemma 6″ of [the wider signer](../signing/recursive-hash-signer.md)). The account must then own all the groups, which rules out joint payments. And bounds on the signers' seats are signed with the plan, so one silent member can force a new plan.
- *The window.* The signature's verifier does not ask for it. A malicious member finds a valid digest outside it in under $2^{12.5}$ hash calls on average. Testing the window reads only that member's bytes, so it names the culprit and leaks nothing.
- *The number of reads.* V8 allows $\rho$ reads, but so many fit only if the table ends with a note whose reads go back to the first epoch. The limit cannot be reached before a note is $\rho/4$ epochs old, which is about 40 years, or 10 in the tower. After that, a refusal reveals that the notes' ages add up to the limit.

The recursive design can remove the last limit with a *cache*, a proof that records up to 256 facts about reads already made. One step takes a history proof of fewer than $\rho$ reads, and two more circuits combine such steps and feed V. A cache that is kept across many notes can fill (row 15 of Appendix A). A new one for a group's four notes cannot, since each further step extends the facts that it holds. It covers any age if the steps are cut short enough to fit, and then only the history prover and the hiding steps, those of the cache among them, can stop. This is a sketch, and the sums of Section 7 leave caches out.

### Admission

A block prover's witness is made of other people's proofs. Its circuit asks that they pass their checks, and cannot tell whether they are true. So admission has to run every test that the circuit will run. A false proof that passes them goes into a block just as a true one does.

The recursive design needs a few more terms. A *mergeable proof* is a step's proof with its folded claim. It speaks of an anchor and either one version's *word*, a 256-bit hash of its items, or a *list* of such words. A wrap is not mergeable, since no circuit takes it as a child. *Check* tests a mergeable proof, by running $V^{\circ}$ on true hints and deciding the claim.

Each circuit has an *id* and a *rank*, and takes as children only certain ids, of no higher rank. Steps can *lift* a proof to a later anchor, *join* two proofs, or *walk* a list. A walk drops the list's last words, picks out a word, or appends one.

A set of versions is *admitted* at height $h$ if it passes four tests.

- (A1) The block prover holds proofs for all of them. These pass their checks outside the circuit: $C_V$ and $C_S$ for wallet proofs, and Check for mergeable ones. The statements are recomputed from the versions' bodies, including those that the block will drop.
- (A2) N2 holds at each proof's own anchor, which is also within any upper bound set for it, as a seal can set for each group. The block prover names a held anchor at or above all these. It keeps that anchor's opening and two tree roots, in order to lift proofs to it.
- (A3) The versions have distinct $tx$, and lists are in rising order of $tx$. N1 to N4, the validators' other public tests and all size limits pass.
- (A4) The items, the versions' words and the named anchor are distinct, and none is 0 or all ones. This holds among the versions kept, and within each mergeable proof's whole list.

The size limits are 4,095 versions in a list (the block prover's too), 4,095 groups under a wrap, 8,190 mergeable proofs in one run, and 1,024 groups under a seal. A block may carry several block proofs.

**Theorem 4 (admitted sets can be proved).** Assume (R1) and (R2a). Take any hashes, and wallet proofs or mergeable proofs of any origin and depth. A nonempty admitted set has a sequence of proofs that ends in a block proof, each with a valid witness once those below it are made. So under (Rows), the block prover fails only by stops. For the versions kept, (A4) follows from (A3), up to a collision or a preimage of a fixed value; on whole lists it has to be tested.

*Proof sketch.* *The recursive design.* Check fixes a proof's id and rank from its list, and allows only two ids. The steps that lift, join and walk take both ids at their own rank, so ranks never run out. A step's constraints are those of $V^{\circ}$, which true hints meet; those of the fold, met by Theorem 1; and those of its lift, join or walk.

The held anchors span two epochs, so each lifts to the named one in one step. Walks and joins can then build any list of the words held. By Theorem 1, each output passes $V^{\circ}$ and has a true claim. The same steps also take a join as a child, and the wrap takes both of Check's ids, so we can induct.

*The bounded-depth variant.* The seal's witness has a slot for each group, which holds the inputs of $C_V$ and $C_S$ and an index into the table of anchors. Spare slots repeat the last group. At most $2E=8192$ anchors are held, which is the table's size, and a version has no more groups than a seal may cover. The proof's length fits its format (Theorem 4 of [the seal](../recursion/masked-wallet-aggregation.md)).

*The tower.* A top proof over $2^i$ batches lists fewer than $1024\cdot 2^i$ groups, so the groups fit if they are batched anew. Mark one slot for each item as live. Lengths fit here too.

*The items.* Equal items of V have equal epochs and equal first pairs of words, which N3 or N4 forbids. Equal items of S have the same $tx$ and the same group number. ∎

The full argument for the recursive design, for one block proof and a block prover that holds the chain, is in Lemmas 7 and 9 in Section III.5 of [its liveness proofs](../zero-knowledge/recursive-privacy-liveness.md). [Lean](#lean) works in a model of that design's relations and finds there the steps that lift a proof, cut a list and merge two sorted lists (`RecursiveRows.lift_ex`, `cut_ex`, `merge_sorted`). It also bounds the number of held anchors by $2E$ (`CompiledCircuits.ancs_len`).

## 6. Six rules

Sections 3 to 5 worked out what the provers of the three designs must have if they are to fail only by chance, and seldom. Six rules sum this up.

- **U1. Early tests.** When it makes a plan, a wallet tests the widths of numbers, the threshold, and that there are fewer than $\rho$ reads. It tests each signature's window on receipt.
- **U2. Checks before sending.** A party sends nothing that would fail one of the next party's tests, and regards a failure as a stop.
- **U3. A salt for every try.**
- **U4. Enough tries.** A prover is allowed at least three tries, and each cap is at least $64\cdot 2^{\mathsf{g}}$. The bounded-depth variant calls for more: seven tries at a wallet proof for each of 16 tickets, six at the seal, and 16 at its ticket.
- **U5. Admission before choice.** The block prover chooses among copies of a proof only after admission has run for that block. Wallet proofs and mergeable proofs are kept through reorganizations.
- **U6. Circuits rebuilt from source.** Only circuits rebuilt in this way are accepted.

Rule R4 in Section 7 of [graded towers](../recursion/graded-proof-towers.md) lets a payment be proved at most 32 times, fewer than U4's $7\cdot 16$. A wallet that ends there still meets the sums of Section 7 below, since 32 failed tries include 16 stops or 16 missing tickets.

Behind each rule is a failure from the sections above.

| Rule | Without it |
| --- | --- |
| U1 | A refusal comes only when proving fails, and names no culprit. One member can cause it with $2^{12.5}$ hash calls, by signing outside the window |
| U2 | The next party drops the version. The relay rule alone does so to one honest proof in $2^{58.6}$ |
| U3 | The search of Proposition 1 applies: $2^{82}$ hash calls against a batch, and $2^{101}$ against a capped history proof |
| U4 | One try at a ticket leaves no bound, and one at a top proof a term of $2^{-47.9}$, in the sums of Section 7 |
| U5 | A payment can be blocked at no cost. If the first copy to arrive is kept untested, a false copy sent first displaces the true one. If only a block proof is kept, nothing can be proved from it after a reorganization |
| U6 | A spare constraint passes every test of soundness, and freezes the payments that it rejects |

The plain schedule of Section 3 breaks each of U2 to U4 at some point. The salted history prover obeys U3 and U4. So does [our batch prover](../../code/shared/wallet-proof/batch/), which puts fresh words into a lane of the table that no constraint reads and makes four tries. It exits at a dry line, and running it again is the next try.

One way to salt wide steps and the wrap, given here only as a sketch, is to hash fresh words in a spare block of the witness. These words must not key anything, as the witness carries no mask. The committed table ends up holding $s$ in two of its rows, and every column's message closes with the column's index, which acts as the tag. Theorem 2(c) then applies, with entire messages as queries. [Our prover of steps](../../code/shared/recursive-proof/) salts in this way from the second of its eight tries on, so an attacker can steer only the first. Over $2^{48}$ steps, the other seven all stop with probability below $2^{-392}$.

## 7. Adding up the failures

We take a load of $u\le 2^{40}$ groups, $N$ keys, $2^{48}$ recursive steps and $2^{31}$ block proofs, and grant (Rows) and U1. We suppose that devices approve, members and co-payers answer without fault, thresholds fit Lemma 3, wallets use no cache or sync service, and each history prover has its own process. So rows 1, 3, 4, 8, 12 and 15 of Appendix A are in no sum. [A script](../../code/systems/honest-prover-completeness/stop_chances.py) computes the sums.

### Failures that depend on the witness

**Statement 1 (failures inside the wallet).** The following hold up to a preimage of 0 or of all ones.

- (a) Grant (HS) for the history prover and the signer. With the basic history prover, $`P_{\mathrm{ref}}\le c\cdot 2^{-190.9}`$. With the fast one, $`P_{\mathrm{ref}}\le c\cdot 2^{-182.6}+2c^2p`$.
- (b) With the salted history prover, and with signatures that enter only the box, $`P_{\mathrm{ref}}\le(847u+6N)\epsilon+2^{-224}`$ without (HS). Here $\epsilon$ is the largest of the PRF advantages and of the advantages $\epsilon_0$ in Theorem 3, and the tower has 635 in place of 847.
- (c) The recursive design adds $2^{-455}+\mathsf{prf}$ to (a) and to (b), under (HS) for hiding steps.

*Proof sketch.* A plan that passes the wallet's tests meets V1 to V8, which [the ledger's prover](hash-signature-ledger.md) tests, and meets S1 and S2 by construction. Witnesses exist by Lemma 3 and the assembly. By Theorem 1 and (R1), the proofs then pass unless a prover stops.

(a) Mark the answers whose challenge is 0 or 1, so that $s_0=2^{-191}$. There are $2^{746}$ lines, and $`d<2^{-2950}`$ at $\mathsf{g}\le 20$ and $M=2^{31}$. Theorem 2(a), (b) and Lemma 2(a) give $c(2^{-191}+\nu)+2^{-2200}$. This counts every barred challenge, even though a numbered try would follow. By Lemma B, outside a fraction $2^{-387}$ of functions $\varphi$, the fast prover's search fails only on dependent monomials. Over all sizes of table, a challenge lies in at most three triples. Each marks at most 212 values, 0 and 1 among them, and Theorem 2(d) allows these 636 marks.

(b) Theorem 3 costs $`845/(1-\alpha)<846`$ advantages per group, and $u\alpha^3$ in all. Add one advantage per group for deriving the salt and the trials, and then Lemma 2(b). Part (c) is Theorem 2(c) with $j=8$. ∎

Part (b) asks less of the hash than part (a), but gives a weaker figure. One advantage for each group has the 16-byte salt as its secret, so a search of size $c$ makes $\epsilon$ at least about $c/2^{128}$, or $c^2/2^{128}$ with quantum queries. At $u=2^{40}$ these advantages alone come to $c\cdot 2^{-88}$ classically, and the term $847u\epsilon$ is at least $c\cdot 2^{-78.3}$.

Of the six rules, part (a) needs only U1 and U6. It supplies a term that the privacy bounds leave open.

For the tower, the sketched Statement 3 of [its analysis](tower-design-end-to-end.md) bounds the advantage in telling two wallet histories apart, with $`2P_{\mathrm{ref}}`$ as one term. We apply (HS) to the last attacker in that reduction, whose box hides the signatures. Part (a) is then too small to move the number of queries at which the bound reaches 1 (rows 8 and 9 in Section 7 there). Retries on fresh randomness count as further attempts in that game, while numbered tries add a collision term. The bounded-depth variant has no such privacy statement.

In the recursive design, part (c) bounds $`P_{\mathrm{stop}}`$, which appears in Theorem 13 of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md). The game there has no box, so (b) serves only with Lemma 2(a), under (HS) for the signer, in place of Lemma 2(b). The steps counted must then also cover those that produce the simulator's fixed inputs, and, because Lemma 3 assumes a valid chain, the chain's versions need witnesses. In Corollary 10 there, $P_b$, the probability of an inner step failing, is bounded by $\mathsf{prf}$ plus the first two rows of the following table, since an inner step may be masked or not.

### All failures

Call a plan *ready* at height $h$ if it is the wallet's own, enough faultless devices at distinct seats approve it, and its version passes (A3). The wallet's tests must also pass: the inputs are on the chain and unspent, each taken at its first occurrence. And Lemma 3 must apply to the plan's groups at a held anchor, no higher than the block prover's.

**Statement 2 (liveness of proving).** Grant U5, (HS) and (T). Grant also Assumption (coin tests) for the bounded-depth variant's wallet proofs. Let an attacker name a chain, a ready plan and any further proofs. Then the honest wallet makes proofs that pass the check outside the circuit. And the block prover proves any set that contains the plan's version and, with those proofs, is admitted for one block proof.

This holds up to a collision or a fixed preimage of the ledger's hash, and except with a probability that is at most the sum of

- the $\mathsf{prf}$ terms;
- the bound of Statement 1(a) or, under the rules and with the salted history prover, $`2^{40}\cdot 2^{-3\cdot 78.9}<2^{-196}`$ in its place; and
- the design's rows in the following table.

| Design | Proofs, and their number | Plain schedule | Under U2 to U4 |
| --- | --- | --- | --- |
| recursive | hiding steps, $2^{48}$ | $`2^{48-8\cdot 62.9}<2^{-455}`$ | $`2^{48-3\cdot 62.9}<2^{-140}`$ |
| recursive | wide steps and wraps | $c\cdot 2^{-183.9}+2c^2p$ | among the $2^{48}$ steps above |
| bounded-depth | wallet proofs, $2^{41}$, under U4 for each of 16 tickets | $2^{41-3\cdot 27.1}=2^{-40.3}$ | $`2^{45-7\cdot 27.1}<2^{-144}`$ |
| bounded-depth | their tickets, if on | no bound, at $2^{-11.9}$ for each proof | $`2^{41-16\cdot 11.9}<2^{-149}`$ |
| bounded-depth | seals, $2^{31}$ | $2^{31-4\cdot 31.4}=2^{-94.6}$ | $`2^{31-6\cdot 31.4}<2^{-157}`$ |
| bounded-depth | their tickets, if relayed | no bound, at $2^{-11.9}$ for each seal | $`2^{31-16\cdot 11.9}<2^{-159}`$ |
| tower | wallet proofs, $2^{41}$, with the relay rule | $`2^{41-57.67}<2^{-16.6}`$ | $`2^{41-3\cdot 57.67}<2^{-132}`$ |
| tower | batch proofs, $2^{37}$ | $c\cdot 2^{-75.9}$ | $`2^{37-3\cdot 57.4}<2^{-135}`$ |
| tower | top proofs, $2^{31}$ | $2^{31-78.9}=2^{-47.9}$ | $2^{-205}$ |

*Proof sketch.* By Lemma 3, the assembly and Theorems 1 and 4, a failure is either a stop of one prover on a valid witness, or a relay's test. Take the union over provers while the hashes are still real. Each event then names one hash, to which (HS) applies. Salted tries give $m\bar{\alpha}^j$, by Theorem 2(c). For unsalted ones use Theorem 2(d) and (a), with $s_0=256/q'$ for steps and $2^{-76}$ for batches. ∎

The last column counts the fewest tries that U4 allows, so a prover with more, like the hiding step with its eight, does better. Under the rules, each design's total is below $2^{-130}$, apart from PRFs, collisions and preimages. This uses the sketched salts of wide steps and batches. The depth of the recursion enters only through the number of steps. The PRF terms would lead the sum: at an illustrative advantage of $c/2^{128}$ per key, those of $2^{48}$ steps come to at least $c\cdot 2^{-80}$.

The plain-schedule row for the bounded-depth variant's wallet proofs is for the relay rule switched off. With the rule on, that variant's row matches the tower's $2^{-16.6}$. The count $c$ includes honest queries, and at full load the batches make more than $2^{61}$ of these, which raises the tower's total to about $2^{-14}$.

The two kinds of failure differ in their aftermath. A salted prover that runs out of tries can simply be run again, while an unsalted one fails until its input changes (a wrap gets a new child). And Statement 2 supposes that the version is admitted. To know that a waiting version keeps passing N4 does take soundness (for the tower, the bounds on preemption and theft in Section 7 of [its analysis](tower-design-end-to-end.md), under its heuristics, and if no transparent input is used twice).

## 8. Evidence and related work

### Evidence for (Rows)

Most stops are too rare to turn up by chance, but over small fields they are common, and that is where we test the protocols. [Small copies of the tower's four protocols](../../code/short-proofs/tower-inner-protocols/degenerate_coins.py) work over $\mathrm{GF}(256)$ and push their challenges onto special values. Every honest proof across 1,800 runs ended either in acceptance or at a barred challenge. [Models built the same way](../../code/zero-knowledge/recursive-privacy-liveness) handle the recursive design's steps, fold and history proof, and put its block proofs together out of ideal proofs. Run at full size, [the two history provers](../../code/sets/pruned-epoch-nonspend/child/child.out) return matching proofs on tables anywhere from empty to full, and the verifier's circuit accepts them. For (R2b), the recursive design's planner, with proofs taken as given, [finds a route](../../code/shared/recursive-proof/routes.out) for each of 7,700 random merges and cuts of lists, and each step of a route meets its relation.

These tests reach the protocols, one pair of provers and one planner. (Rows) is an assumption for the other programs.

### Lean

The Lean theorems named in Sections 3 and 5, each with its limits, are in [the ledger's Lean development](../../lean/shared/recursive-ledger). Those about V and S assume [a mechanical check of the circuits](proof-tower-machine-checks.md). In addition, `RecursiveRows.complete` shows that, in Lean's model of the recursive design, a whole derivation exists when every statement has a witness at one anchor. The statement leaves the sizes of the steps open. Lemmas 1, 2 and B, Theorems 2 and 3, the two Statements and the rest of Theorems 1 and 4 are argued on paper.

### Related work

Theorem 4 is a form of a known requirement on recursive proofs: an honest party must be able to go on from any proof that verifies, however it was made. [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) and [Bünz et al.](https://eprint.iacr.org/2020/1618) ask this of proof-carrying data, and [Paneth and Pass](https://eprint.iacr.org/2023/1394) of incrementally verifiable computation. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove completeness against adaptive attackers for hash-based proofs made by the BCS transform.

Theorem 2(a) is the kind of search bound that [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604) use for decryption failures, a subject that [Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2022/365) take further. The first paper also has the quantum bound $8(c+1)^2\delta$ for a marked fraction $\delta$. We expect our terms linear in $c$ to change in the same way, but have not proved it for these games.

Closest to Theorem 2(b) and (c) are [Devevey et al.](https://eprint.iacr.org/2023/245), who analyze signing loops that end for almost all oracles but not for all. [Bitansky and Vaikuntanathan](https://eprint.iacr.org/2015/1130) remove errors on all inputs by derandomization. They build on *reverse randomization*, which they credit to Lautemann (1983), Naor (1991), Dwork and Naor (2007), and Dwork, Naor and Reingold (2004): one random shift moves every point of a sparse set off a small bad set, by a union bound like ours. [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) show that salting defeats preprocessing. [Herold et al.](https://eprint.iacr.org/2026/016) model grinding by oracles that abort, and [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) bound the retries of a hash-based signer. Theorem 3 is a cascade argument, of the kind studied by [Bellare, Bernstein and Tessaro](https://eprint.iacr.org/2016/142).

[Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) found a flaw in Zcash, since fixed, by which a refusal could identify a payee. [Kolozyan et al.](https://eprint.iacr.org/2025/2120) detect disagreements between a circuit and the program that fills its witness, the kind of fault that (Rows) assumes away.

## Appendix A. List of failures

Three designs appear: the recursive design (R), its bounded-depth variant (B) and the tower (T). An asterisk flags each failure that is not blind. An entry of *free* says that the attacker has no need to search. The outcome column reports what the plain schedule does, or else names the rule that applies. Within a row, cases separated by semicolons line up in order from one cell to the next.

| Row | Failure | Designs | Probability, or cost of causing it | Outcome |
| --- | --- | --- | --- | --- |
| 1\* | a device refuses its wallet's plan | all | none, by Theorem 5 of [the ledger](hash-signature-ledger.md), which omits a device's further checks | open for those checks |
| 2\* | the signer finds no counter | all | Lemma 2 | final |
| 3 | a member signs outside the window; a member or co-payer lies or is silent | all | $2^{12.5}$ hash calls; free | U1 names the culprit |
| 4\* | a threshold above 2, with signers outside the signed bounds or a joint payment; any threshold above 2 | B; T | free for a member; certain | a new plan; final |
| 5\* | $\rho$ or more reads, and no cache | all | certain with age | refusal |
| 6\* | a nullifier is 0 or all ones | all | a preimage | final |
| 7\* | an epoch tree is too deep, or a note has no path or no room in the history proof | all | none, by the sizes | cannot occur |
| 8\* | false reads, or an unfit proof from a sync service | all | free (see Claim 13 of [non-spend](../sets/pruned-epoch-nonspend.md)) | not modeled |
| 9\* | history prover: a barred challenge | all | $c\cdot 2^{-191}$ | a numbered try |
| 10\* | a dry line in the basic history prover; in the capped one | all | $2^{-2200}$; $c\cdot 2^{-92.3}$ | final |
| 11\* | the fast history prover finds no basis | all | $2^{-180.6}$, or $c\cdot 2^{-182.6}+2c^2p$ | final |
| 12\* | two of our history provers in one process | all | excluded by (R3) | incorrect proofs |
| 13\* | a fault in filling a witness, or a spare constraint | all | excluded by (Rows) | final |
| 14\* | an inner hiding step stops | R | $2^{-63.9}$ | 8 tries |
| 15\* | the cache is full; its step is too long | R | gifts of tiny notes fill it; depends on sizes | more steps |
| 16 | wallet prover: a spent budget; no nonce | B; T | $2^{-28.1}$; $2^{-165}$ | 3 tries |
| 17 | a wallet proof fails the relay rule | B, T | $2^{-58.6}$ | dropped; U2 |
| 18 | no ticket for a wallet proof; for a seal | B | $e^{-9}$ each | not relayed; U4 |
| 19 | the check outside the circuit differs from the constraints, in ignored bytes, lengths or encodings | all | none known | excluded by (Rows) |
| 20 | a false proof, a false copy that arrives first, or a false batch | all | free | U5 |
| 21 | an anchor is not held, too new or out of its bound | all | free | (A2) |
| 22 | repeated, zero or all-ones words, two versions with one $tx$, or a wrong order | all | free, or a collision or preimage | (A3) and (A4); Check omits the order |
| 23 | too many groups, versions, anchors or bytes; too many copies | all | none after (A3); free | (A3); U5 |
| 24 | a rank or id is not allowed | R | none for mergeable proofs | for wraps, see row 25 |
| 25 | only a block proof is held, as after a reorganization | all | free | U5, or wallets prove again |
| 26 | a fold refuses a child that passes | R | none | cannot occur |
| 27\* | a wide step or wrap stops before the first nonce; after it | R | $c\cdot 2^{-184}$; Theorem 2(d) | final in a wide step, and a wrap gets a new child; 8 ranges |
| 28 | seal: zero challenges, or tests for hiding | B | $2^{-62.3}$ | 4 tries |
| 29 | seal: a spent budget; no basis | B | $2^{-32.4}$; $2^{-67.3}$ | 4 tries |
| 30\* | batch prover: a challenge in $\mathbb{K}$; a barred challenge; a dry line | T | $c\cdot 2^{-76}$, or about $2^{82}$ hash calls; $2^{-116}$; $2^{-175}$ | the stall; U3 |
| 31 | groups are spread over too many batches | T | free | batch anew |
| 32 | top prover: tests of rank, or a dry line | T | $2^{-87}$ | final; U4 |
| 33 | the random source is stuck or short | all | not modeled | tries are as if unsalted |
| 34 | memory, time, CPU or quotas run out | all | free | not modeled |
