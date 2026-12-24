# Proving ledger privacy with a simulator that searches for collisions

A privacy proof for a shielded ledger usually begins by replacing every zero-knowledge proof with a simulated one. After that no proof reads a secret, and what remains is to argue that commitments and nullifiers look random. For a hash-based proof, the simulator does its work by programming the random oracle. But a recursive proof computes that hash inside its own circuit, so there is no oracle left to program. Can a privacy argument made for ideal proofs still be carried over to real ones?

We start from a property that needs no simulator, that the last step of each proof statistically hides which witness it used. A simulator then needs only *some* valid witness, and a hash collision provides one. Suppose that it must prove a payment with digest $w$, whose secrets it does not know. Anyone can make and prove a payment of no value, so it prepares a great many. By a birthday search it finds three of them, with digests $x,y,z$, and two more words $u_1,u_2$, such that

```math
h(x,y,z)=h(w,u_1,u_2),
```

where $h$ is the hash that names a list of payments. It proves the three and merges the proofs. The result is equally a proof of a list that contains $w$. The ledger lets anyone cut a merged proof down to one of its payments, so the simulator cuts it down to $w$. Nobody ever runs this search, which exists only in the security proof. Simulating by brute force in this way follows [Barak and Pass](https://doi.org/10.1007/978-3-540-24638-1_7), and [Bitansky and Lin](https://eprint.iacr.org/2018/613).

There seems to be a catch. The rest of the privacy argument relies on collision resistance, signatures and sound proofs, and this simulator finds collisions and forges proofs. The way out is to take the steps in the right order. We use those three assumptions first, in the real game, before the simulator appears. The only computational assumption that has to withstand the simulator's work is that keyed hashes are pseudorandom functions (PRFs). A generic search for a 256-bit key takes $2^{256}$ hash calls, where a collision takes $2^{128}$, and the simulator fits between the two.

Theorem 1 makes this argument for any *sampler*, our name for a simulator that works by finding valid witnesses. Theorem 2 applies it to a simplified wallet on [the builder variant](../systems/prime-consensus-rules.md) of [the prime design](../systems/prime-design.md). That design, one of our experimental ledgers, keeps the layout of [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, on hash-based recursive proofs. In the variant, outside builders index the chain's history by proofs. The proofs cover classical attackers. They assume extraction, hiding and completeness of the proof system, and that honest wallets can find their witnesses. There are then two ways to get a sampler.

- **Search for collisions** (Theorem 3). The circuits need no trapdoor, and the price is a strong assumption. Simulating $\rho$ proofs takes about $2^{136}\sqrt\rho$ calls if digests are well spread, as they would be with an ideal hash and prover. At $\rho=2^{30}$ that is $2^{151}$. We can drop the condition if we allow $2^{186}$ calls, treat the hashes of lists as PRFs too (or just that of a payment's word, on a ledger that keys the word by its change), and assume that honest proving fails with probability below about $2^{-100}$. The keyed hashes must stay pseudorandom against that much work. If they do so as well as ideal ones, then with $2^{40}$ keys the search adds about $2^{-64}$ or $2^{-28}$ to our bound on the attacker's advantage, beside the terms for extraction and forgery, which can be larger (Section 5). [A script](../../code/zero-knowledge/ideal-real-privacy-lifting/counts.py) computes these figures and the others on this page.
- **Add a simulation trapdoor** (Theorems 4 and 5), the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). One extra rule accepts any statement from whoever knows a secret, such as a preimage of a public constant. With an honestly chosen constant nobody generates that secret, but whoever found it could forge proofs. The security proof plants the secret or takes it as advice, and the PRFs then need to resist only about as much work as the attacker does.

## 1. The proof system

A *word* has $n$ bits, and $\delta=2^{-n}$. Our figures take $n=256$. The hashes $H_t$ are arbitrary functions, one for each tag $t$. We keep a list of all calls to them, and of the digests computed outside the circuit, and call these *listed*. A *break* is a pair of distinct listed calls with the same value, or a listed call with the value 0.

A proof is made for a public *header*, and the verifier, Check, reads only the proof and its header. Proofs are built in steps. Each step follows a *rule*, which takes some data and up to two checked proofs, its *children*, and gives a new proof. A *derivation* of a header is a sequence of uses of the rules that ends in it.

A payment publishes a *body*. Validators hash it to one word, together with the epoch, a fixed run of blocks. A *stamp* is a proof whose header holds an *anchor*, which is a digest of the chain up to some point, and the *name*, or hash, of a list of such words. A wallet *uploads* a stamp on one word, and a keyless algorithm, Build, merges stamps. The *releases* are Build's merges and the uploads, whether or not the attacker sees them.

We assume two things of the prover.

- **(W) Hiding.** Each stamp header $x$, true or false, has a distribution $D(x)$. A release's last step is *masked*, or randomized to hide its input. On valid input and fresh randomness, its output has Kullback–Leibler divergence at most $\delta_W$ from $D(x)$, given the past and counting failure as an outcome. The step uses its randomness for that release alone, and keeps nothing but its output. If $R$ bounds the number of releases in a run, failed ones included, we write $\eta=\sqrt{R\delta_W/2}$.
- **(C) Completeness.** An input that meets the text of a rule, on checked children, is valid. Honest signers and steps fail with total probability at most $P$.

Theorem 9(a) of [the analysis of what one recursive step hides](proof-cycle-node-hiding.md) gives (W) for our 81 kB proof, with any hash, if the prover draws true randomness and meets three conditions on its circuits and code, and if all releases of one header end in the same masked circuit, since a proof shows which circuit made it. Rule N4 of [the builder variant](../systems/prime-consensus-rules.md) requires one fixed circuit. Proposition B of [the page on the proof's coding](../short-proofs/self-verifying-proof-coding.md) carries this to the 128 kB proof, which the builder variant uses. With $n_0$ columns in the first commitment and at most $a$ attempts in a step, $\delta_W=a(n_0+1)2^{-256}$. For the 128 kB proof $n_0=63\cdot2^{14}$, and $\delta_W$ is $2^{-233}$ at $a=8$. The three conditions concern the circuits as built, so our theorems take (W) itself as their assumption.

Hiding is close to the strong derivation privacy of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012). But it offers no way to draw from $D(x)$ without a valid input, and that is the sampler's job.

## 2. The game

We use [the privacy game for pruned ledgers](privacy-game.md), whose Appendix A has the exact definition. Theorem 2 is at its level UDN, where the attacker has every move, and with its switch M off, so that notes are delivered out of band.

There is one chain of final blocks, and a hidden bit $b$. The attacker $\mathcal A$ gives instructions to honest wallets in pairs, and only side $b$ of each pair is run. The game keeps a *record*, or book, of each side's notes and spends. The moves are these.

- **Addr** returns an address, and **Wake** returns whatever a wallet sends unasked.
- **Pay** takes a *plan*: a payer, public data (balance, fee, height, transparent data and memo) and a list of slots. Each slot is an input, a *sealed* output to an honest address, or an *open* output. The attacker gets the upload and the open notes.
- **Redo** proves a plan again at another height and fee. A *version* (the game's *form*) is a plan with an epoch and a fee.
- **Ask** returns a wallet's request to a sync service, which helps it to prove a note unspent. **Hear** feeds the wallet any answer.
- **Build** merges uploads with strings of the attacker's choice, or returns just their open notes. **Give** hands an address any string as a note.
- **Block** takes any string. If that is a valid block it becomes final, and the shown versions in it *land*.

The moves in the first four lines may also run unseen, on one side alone. A version is *shown* once the attacker has seen its upload or has had it merged by Build.

A plan's inputs, if it has any, must be unspent and must exist by its height. The two sides must also match in what the ledger is meant to reveal, under a bijection of slots that $\mathcal A$ names. The matched data are the public data (fee and height only once shown), the numbers of slots, the open slots, the repeats of a note in overlapping windows of epochs, and the input slots of a plan that is shown in two epochs. Payer, payees, values and the ages of notes are free. The attacker outputs a guess $b'$, and $\mathrm{Adv}=\lvert 2\Pr[b'=b]-1\rvert$. The game also demands *service*: admitted moves are answered and funded payments can land, and any exception must be declared.

We call a program *feasible* if it makes far fewer than $2^{n/2}$ hash calls. The attacker is feasible, and no program has advice unless we say so. Since the hashes are fixed functions, some short program prints a collision. We follow [Rogaway](https://eprint.iacr.org/2006/281) in bounding only the explicit programs that the proofs build from the attacker, the extractor and the sampler. Three terms measure the hashes.

- $\varepsilon$ bounds the PRF advantage of feasible programs, on the calls that are still keyed by one secret word. The wallets' generator of randomness counts as such a function, keyed by its seed.
- $\varepsilon_S\ge\varepsilon$ bounds the same advantage for programs that also run the sampler $S$.
- $\varepsilon_c$ bounds the probability of a *tie*, two equal draws of fresh randomness, or of a break found by a feasible program, extractors included.

### What an argument for ideal proofs provides

Each *action* of a payment, a spend or an output, publishes a *descriptor*, which is the word that gets signed. It also publishes two *tachygrams*, values such as nullifiers and note commitments. We call honest descriptors and tachygrams *closed* if $\mathcal A$ cannot compute them. The words that $\mathcal A$ sends are *written*.

Suppose that the attacker could copy a nullifier from an honest upload into a transaction of its own, and mine it. The note behind that nullifier would become unspendable, and a later attempt to spend it would show which note it was. This is why privacy needs sound proofs. A *splice* is a body that has a shown closed word as a descriptor or tachygram, and yet is not a shown version at its stamp's epoch. It counts if it appears in a valid block, or in a string that passes Build's check.

An *ideal-proof argument* **(B)** names two kinds of efficiently testable bad event. We pay for *halts* first, in the real run, and for *flags* last, after all the PRF hops. It has three parts.

- **(B1)** Barring honest failures, no answer changes if each upload is signed and proved at the move that first shows it. Until a halt, a flag or a splice, the answers follow the records and the inputs of honest steps are valid.
- **(B2)** Halts have probability at most $\varepsilon_c$.
- **(B3)** Let any sampler make the uploads of shown versions from the body, the anchor and the chain. Then $Z$ straight-line PRF hops reach a *last game*, which is the same for both sides once releases follow $D$ and halts are dropped. There the shown closed words are uniform, and flags have probability at most $\varphi$. The first hops replace the generator of randomness and the keys that no rule reads, and give the *middle run*. Halts that need no key are kept through the hops.

A *splice test* watches for splices. It uses keys only through calls, which the hops of (B3) cover. At the first splice it either halts or raises a flag, and after that it does nothing. We write $\zeta_0$ for the probability that it halts in the real run, and $\zeta_1$ for the probability that it flags in the last game.

## 3. From ideal proofs to real ones

**Theorem 1 (any sampler).** Assume (W), (C), (B) and a splice test, and let $S$ be a sampler as in (B3). Suppose that, run unseen in the middle run, $S$ ends each upload in a last step for the same header, on valid input and fresh randomness, except with total probability $P_S$, and that it keeps nothing of that step. Then

```math
\mathrm{Adv}\le 2(\varepsilon_c+P+P_S+3\eta+Z\varepsilon_S+\varphi+\zeta_0+\zeta_1).
```

The proof, in Appendix A, pays for the halts while the game is still feasible. It then swaps the real prover for $S$, which (W) allows since both are close to $D$, and makes the remaining PRF hops. Only the term $Z\varepsilon_S$ sees the sampler's running time.

A halted game gives no output, so dropping a halt can only make each output more likely. We bound those probabilities from above only. That is why we never have to argue that collisions or forgeries are still rare once $S$ is running.

### The builder variant

To use Theorem 1 we need (B) and a splice test for a real ledger. Appendix B gives them for the builder variant, so called because builders index its history by proofs. It also extends the result to two of the prime design's own rules: keeping each past epoch as a sorted Merkle tree, its *epoch tree* (Lemma 5), and making notes unique by their txid.

The aim is to make every splice contain either a forged signature or a lucky guess, and two details of the ledger see to that. An output's second tachygram is a *pad*. By the *pad rule* it hashes the output's note, so it cannot be copied without a signature. And signatures cover neither epoch nor fee, so an honest payment moved to a new epoch contains no forgery. By the *epoch rule*, the change commitment and the digest of the fee both hash the epoch, so the moved payment needs a word that the attacker has never seen. The epoch rule costs one hash call.

Three more assumptions are needed.

- **(E) Extraction.** Take a feasible classical machine that does all the proving. From its randomness, a feasible extractor finds derivations of its checked outputs, or lists a break, except with probability $\varepsilon_E$.
- **(E+)** The same holds when the machine has oracles for the ledger's named signature schemes, under independent keys. The schemes are named because [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) construct signers beside which extraction cannot hold.
- **(L) Liveness.** While the records are true, wallets, services and Build find a derivation for each admitted move, except for failures counted in $P$.

A circuit that computes its own challenge hash leaves the random-oracle model, so [recursive designs assume extraction](../../07-recursion.md). The derivations are those of the rule tables, so $\varepsilon_E$ includes the *slips* of the circuits' randomized tests of multisets, which [the rules](../systems/prime-consensus-rules.md) bound only for random hash functions (Lemma (slips) there). The assumption is close to what we draw from it, that splices are rare. Theorem 2 adds the passage from there to privacy, and it needs extraction only in runs that contain no simulated proof.

**Theorem 2 (the builder variant).** Take the ledger and wallet of Appendix B, and assume (W), (C), (L) and (E+). Let $Z$ count the keys, random values and closed words, let $q\ge Z$ bound the written words, and let $`\varepsilon_{\mathrm{sig}}`$ bound forgery against an honestly set up signer. Put

```math
\Xi=\varepsilon_c+P+P_S+3\eta+Z\varepsilon_S+3qZ\delta.
```

Then, for any $S$ as in Theorem 1,

```math
\mathrm{Adv}\le 2\bigl(\Xi+\varepsilon_E+\varepsilon_c+Z(\varepsilon_{\mathrm{sig}}+\varepsilon)\bigr).
```

Only the PRFs under the keys $\theta$, $\alpha$, $\mathsf{nk}$, $\mathsf{mk}$, $\mathsf{rcm}$, $r$, $r'$ and $`H_{\mathsf{cg}}(\mathsf{rcm},e)`$ of Appendix B face programs that run $S$, and only on the queries of the wallets and the tests. The generator, the seeds, the signers, collision resistance and (E+) face feasible work, the extractor's included. Repeated digests within the work of $S$ are counted in $P_S$.

Theorem 2 uses neither supply integrity (no value is created) nor single spending (no note is spent twice). Service needs both. If they fail with probability at most $\varepsilon_I$, then the same bound plus $\varepsilon_I$ covers failures of service, apart from refused and expired plans (Appendix B). The safety theorem in Section 8 of [the variant's rules](../systems/prime-consensus-rules.md) proves both properties given derivations and barring breaks, and for the prime design's txid rule [Lean does the same](../systems/prime-lean-checks.md).

### What Theorem 2 leaves out

The theorem puts no added restriction on the attacker's moves. It achieves that with a wallet that is simpler than a user would want. Memos are public strings and notes travel out of band, so the prime design's [default device](../systems/prime-device-spec.md), which checks memos, is not covered. Our approvals carry no date and may join several owners. That device dates its approvals and refuses plans with several owners, so even when it signs memos unread we expect it to need two restrictions on the attacker. Our user also approves all of the change as a fee cap, so the cap protects nothing. Plans with unparsed, oversize or unfunded public data are refused. Co-payers, delegated provers, fetched evidence, a wallet's own transparent coins, rebuilt payments and timing are outside the model.

The theorem needs one prover that meets (W), (C) and (E+) together, and it assumes all three. Section 1 reduces (W) to conditions on circuits and code, while (E+) remains an assumption about the prover's concrete hash.

## 4. Three barriers

A sampler that forges proofs is a heavy tool. Three barriers, all for the builder variant, show why some lighter ones fail. Appendix A has the proofs.

First, the sampler sees only public data, and the body of a payment that creates money looks like that of an honest one. A sampler that can prove one can prove the other.

**Barrier I (samplers mint).** Suppose that Check tells the proofs of $S$ from real releases with advantage at most $\varepsilon_0$. Then whoever can run $S$, with its key, advice or oracle, can create value, except with probability $P+\varepsilon_0+4\varepsilon_S$.

So if $S$ needs no key, advice or oracle, and these terms are small, minting costs at most the time that $S$ takes for one upload. Whatever makes such a sampler cheap makes minting at least as cheap.

Second, one might hope to use (W) directly, with no sampler. But (W) compares witnesses for one statement, and the two sides of the game prove different statements. A proof can satisfy it while revealing anything that the statement determines.

**Barrier II (witness indistinguishability is not enough).** Let Check read bodies, unlike in Section 1, and assume injective pseudorandom generators. Then proofs can have extraction and, barring breaks, (C) and (W) for bodies, and still show which actions are spends.

Third, one might hope for a reduction that stays feasible. But if its proofs can be extracted, it must already know which notes it spent, and the attacker has nothing to teach it.

**Barrier III (no feasible black-box reduction).** Say that a nullifier key *explains* four pairs of nullifiers by four notes if it computes them from those notes. Let a feasible program choose an address and get eight notes on it, with fresh randomness. Assume that it seldom finds pairs of tachygrams with openings, as spends or outputs, that do not include spends of the first four notes, when some key explains four of the pairs by those notes. Suppose that a feasible reduction wins some game, beside which extraction holds, by running any winning attacker, of any running time, once as a black box and with no programming. Then a feasible program wins that game with no attacker at all, about as often: it loses $\varepsilon_E$, $\varepsilon_c$ and the probability of that event.

Barrier III is in the tradition of [Gentry and Wichs](https://eprint.iacr.org/2010/610), [Chung, Lui, Mahmoody and Pass](https://eprint.iacr.org/2012/711) and [Kiyoshima](https://eprint.iacr.org/2021/1214). [Fuchsbauer](https://eprint.iacr.org/2019/964) finds that witness indistinguishability is not enough for contingent payments either.

## 5. Samplers

### Searching for collisions

The search has a table of things that can be proved honestly, and for each upload a list of things that it would like to prove. It looks for a digest that occurs in both.

An *entry* of the table is a fresh witness for a true header, with the randomness of its provers and signers. Its digest does not depend on the anchor. The entry *passes* at anchor $a$ if proving it there succeeds. It fails with probability $p_a$, and $\pi_a(v)$ is the probability that it passes and has digest $v$.

A *site* is a place in the rules where a collision can be used. For an upload with word $w$ and anchor $a$ it gives *tries* $u$, all from one distribution, with digests $h(w,u)$ that may also read the body and the anchor. A passing entry with the same digest as a try must be a valid child for the upload's last step.

Our opening example is the site **(F)**. Its entries are lists of the words of three valueless payments, each word drawn from a distribution $\mathcal T$ and the list named by $h(x,y,z)$. A try is a pair of words, and the last step keeps one word of any opening of the name. Another candidate, which we only sketch, is the *header site*: the digest of a child's header with a free word in it, where the last step turns that child into a stamp.

The sampler tabulates $N$ entries without proving them, makes $N'$ independent tries for each of $\rho$ uploads, and proves the entries that match. It *misses* if an upload has no passing match. To bound its time, it *stops* once it has proved $J>0$ entries in all.

With a random hash, $NN'$ a little above $2^n$ would do. But $h$ is a fixed function, and two things can go wrong. The first is that digests might repeat so often that the tries cover few values, or that the matches are too many to prove. Here collision resistance works for us, since a much shorter run would then find a collision. Two terms measure this, and a repeat in either is a break or a tie.

- $\varepsilon'$ bounds, for each upload, the probability of a repeated digest among $\lceil 2\sqrt{N'}\rceil+1$ tries.
- $\varepsilon''$ bounds the same among $\lceil 2\sqrt{\lceil NN'/J\rceil}\rceil+1$ draws, each a try or an entry with equal probability.

The second is that the tries might land where the entries never do. Imagine a hash whose first output bit says whether its input begins with $w$. It can be collision resistant, and yet the search fails. We can assume this away, which is case (a) below. Or we can show that $w$ looks like the word of a valueless payment, so that tries and entries have the same distribution. A draw from any distribution seldom lands on a value of much less than average weight, and that gives case (b), for every $h$.

**Theorem 3 (the search).** For $w\ne0$, the search fails only by a miss or a stop. If the uploads, the tries and the table are independent, it stops with probability at most $5\rho\varepsilon''$.

(a) Call $(w,a)$ *spread* if a try has $`\pi_a(h(w,u))<\delta/2`$ with probability at most $1/8$. Suppose, besides independence, that all uploads are spread except with probability $\varepsilon_R$. Then some upload misses with probability at most

```math
\varepsilon_R+\rho\bigl(\exp(-N'/32)+5\varepsilon'+\exp(-\delta NN'/4)\bigr).
```

(b) On (F), take any $h$, a fixed $a$ and $\tau\ge0$. If $w$ and the words of the tries and of the table are independent draws from $\mathcal T$, then that upload misses with probability at most $\mu+4p_a$, where

```math
\mu=4\tau+5\varepsilon'+\exp(-\tau\delta NN'/2).
```

To use (b) in Theorem 2, the hashes that build lists must be PRFs too, and the bound gains the terms given in Appendix B. Lemma 6 there asks this of one hash only, on a ledger that keys each payment's word by its change.

### What the search costs

The search takes time $T$, the cost of $N$ entries, $\rho N'$ tries and $J$ proofs, and memory $N$. We count on the site (F). In case (a), $T$ is about $2^{n/2+8}\sqrt\rho$. Case (b) needs $NN'$ larger by about $1/\tau$, and $\tau$ must be small. For $\rho=2^{30}$ uploads, the parameters of Appendix C give $2^{151}$ and $2^{186}$ calls.

To get figures, we suppose that the PRFs are as strong as ideal ones with 256-bit keys, so that $\varepsilon_S=T/2^{256}$, and take $Z=2^{40}$. The sampler's share of the bound is then $2Z\varepsilon_S=2^{-64}$ in case (a). In case (b) that term is $2^{-29}$, and the terms of Appendix B raise the share to about $2^{-28}$, provided that the probability $P_3$ of a failing entry, summed over the epochs, is below $2^{-100}$.

There is little room to weaken the hypothesis on the PRFs. For the bound to say anything at all, they need a strength of about 192 bits in case (a), or 213 in case (b) with its parameters retuned, against the generic 256. That is near-optimal hardness, much more than the subexponential hardness of the usual complexity leveraging.

Barrier I makes the digest length a trade between privacy and supply integrity. Let the keys keep 256 bits while the digest length $n$ varies. The share in case (a) is about $2^{-(192-n/2)}$, or $2^{-70}$ if that is larger, since the $J$ proofs do not shrink with $n$. The same search for a single upload mints almost surely in $2^{n/2+8}$ calls, counted in full. So whatever $n$ is, the bits of privacy that we prove and the bits of work for one sure mint total at most about 200. With 384-bit digests the formula gives 1, and retuned parameters bring the share only to about 1/2. Digests short enough for $T\le2^{128}$ would let anyone mint on our ledger in $2^{113}$ calls.

### Adding a simulation rule

A *simulation rule* accepts any header from whoever knows a trapdoor $t$. In the real run nobody knows one, so the rule does not appear in extracted derivations. Later in the proof we plant a trapdoor, or hand one to the reduction as advice, and the sampler simply uses the rule.

**Theorem 4 (one simulation rule).** Add a childless rule, usable as a last step, that gives any header on a witness $t$. Assume (W), (C) and one extractor for all values of the rule's constant. Then Theorem 2 holds with $P_S=0$, in each of these cases.

- (a) *A drawn constant.* The witness is a seed with $\mathsf{Gen}(t)=\xi$, where $\mathsf{Gen}$ is a length-doubling generator of advantage $\mathsf{prg}$ and $\xi$ is drawn uniformly. Then $\varepsilon_S=\varepsilon$, and $\mathsf{prg}+\delta$ is added to $\Xi$.
- (b) *A hashed constant.* The same holds if $\xi$ is the value, at a fixed point, of a random oracle $G$ to $2n$ bits that no circuit or signer calls.
- (c) *A second preimage.* The witness is a second preimage of a public string, assumed to exist, under a listed call from $2n$ bits to $n$. Then $\varepsilon_S$ is the advantage of feasible programs that hold $t$.
- (d) *A collision.* The same holds if the witness is any collision of that call.
- (e) *A hashed word.* The witness is two words with $`H_{\mathsf{sim}}(t,\nu)=\xi`$, where $\xi=G(\nu)$ is one word and $\nu$ is a name that fixes $G$. With $G$ a random oracle to one word, and otherwise as in (b), $\varepsilon_S=\varepsilon$, and $2\varepsilon+\varepsilon_c+\delta$ is added to $\Xi$. At a fixed $\xi$ the conclusion of (c) holds under two more assumptions: that $t$ exists, and that a feasible program finds one with probability at most $\varepsilon_o$, which is added to $\Xi$.

If the rule keeps its children, as in [the analysis of one recursive step](proof-cycle-node-hiding.md), then $P_S$ is the probability of failing to make one valid input for it from public randomness. On the builder variant, the stamp of one valueless payment, with Keep applied to its word, is such an input.

A single trapdoor proves everything, so extraction is useless once it has been planted. Theorem 5, in Appendix A, instead hashes a separate constant for each payment. A planted trapdoor then proves only that payment, and the privacy proof does not need unforgeable signatures.

### The samplers side by side

The table takes the same ideal PRFs, with $2^{40}$ keys, $2^{30}$ uploads and an attacker of $2^{80}$ calls.

| Sampler | Hash calls added | Added risk to supply integrity | The PRFs must resist | Sampler's share of the bound |
|---|---|---|---|--:|
| Search, Theorem 3(a) | 0 | None | $2^{151}$ calls | $2^{-64}$ |
| Search, Theorem 3(b) | 0 | None | $2^{186}$ calls | $2^{-28}$ |
| Search with a keyed word (Lemma 6), keyed calls on SHAKE256 (Section 6) | About 88 blocks, each the size of one BLAKE3 compression, and 3 for each closed epoch in an input's life | More constraints, and collisions among those calls | $2^{185}$ calls | $2^{-29}$ |
| Drawn constant, 4(a) | 2 | Whoever picks $\xi$ could plant a seed | The attacker | $2^{-135}$ |
| Hashed constant, 4(b) | 2 | A seed, which exists with probability $\delta$ for a random $G$ | The attacker | $2^{-135}$ |
| Second preimage, 4(c) | 1 | A trapdoor, at $2^{256}$ calls, or $2^{128}$ for whoever picks the string | The attacker, given $t$ | $2^{-135}$ |
| Collision, 4(d) | 2 | A trapdoor, at $2^{128}$ calls | The attacker, given $t$ | $2^{-135}$ |
| Hashed word, 4(e) | 1, on three words | A trapdoor, if one exists, at $2^{256}$ calls | The attacker, given $t$ if $\xi$ is fixed | $2^{-135}$ |
| A constant per payment, Theorem 5 | 3, and 2 for validators and mergers | A seed for some payment's constant, with probability $\delta$ per query | The attacker | $2^{-133}$ |

The figures for an attacker given $t$ suppose that $t$ is no help against the PRFs. If we allow it to be any 64 bytes of advice, the bound of [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) gives $2^{-42}$ instead, ignoring constants and logarithmic factors, and the 128 bytes of a collision give about the same. In the last row we count $Z\varepsilon_c$ as second preimages, since each of those breaks involves one given call.

If the extractor does as much work as the attacker, then $\varepsilon_c\approx2^{-95}$, and collisions add $2^{-93}$, or $2^{-92}$ in the last two rows. With $Z\varepsilon_c$ at this general value, as Theorem 5 states the term, the share in the last row would be $2^{-54}$. Hiding adds little: for the 128 kB proof at eight attempts per release and $R=2^{30}$, $\eta=2^{-102}$ and $6\eta$ is about $2^{-99}$. Written words add $6qZ\delta$, which is $2^{-133}$ at $q=2^{80}$.

The terms $\varepsilon_E$, $`Z(\varepsilon_{\mathrm{sig}}+\varepsilon)`$ (not in the last row) and $P$ come on top, each doubled, and the first two can outweigh the shares. The 128 kB proof has [a round error of $2^{-132}$](../short-proofs/self-verifying-proof-coding.md). Against $2^{80}$ queries that guarantees only $2^{-52}$, even for one proof and a random oracle, so we cannot claim $2\varepsilon_E$ below about $2^{-51}$. [The prime design's default signer](../signing/recursive-hash-signer.md) has 152 bits with random functions, so against the $2^{81}$ calls of attacker and extractor $`2Z\varepsilon_{\mathrm{sig}}`$ is $2^{-30}$. Here the factor $Z$ pays only for guessing the signer (Lemma 4). Theorem B′ of that page [keeps 152 bits](../../code/signing/recursive-hash-signer/figures.out) for $2^{40}$ keys that sign $2^{40}$ messages each, which would give $2^{-70}$. But it takes the hash as random while our circuits compute it, and Theorem A′, for the fixed hash, loses the number of keys again.

With honestly chosen constants, the generic cost of breaking supply integrity is the same in every row, since one match of digests already forges a payment. That is the birthday level, $2^{128}$ when constants are ignored, as they are in the table's third column. So a simulation rule buys a much milder assumption for privacy, at the price of a constant to choose and a rule that mints if it is wired wrongly.

### Quantum work after the last query (sketch)

The privacy game also lets the attacker turn quantum after its last query, to model someone who reads the chain years later. The halts are decided by then, so we expect only the hops on PRFs and generators to face quantum work. With a drawn constant the standard quantum notions should serve. Hashed constants add the oracle model, and a trapdoor held as advice needs non-uniform security. The search needs security against $T$ classical calls followed by quantum work, which the standard notions do not cover. Theorem K of [the collapsing bound for sponges](../quantum-proofs/sponge-collapsing-bound.md) treats such programs for an ideal permutation. An attacker that is quantum before its last query is outside this approach, because the extractor reads its randomness.

Part (a) of Theorem K puts $T+4Q^2$ in place of $T$, for $Q$ quantum queries in sequence, apart from terms in the capacity and in the number of keyed outputs. On that reading, $Q=2^{64}$ raises the share of a drawn constant from $2^{-135}$ to about $2^{-85}$, and the share of the search in case (a) hardly moves until $Q$ nears $2^{74}$. With a hashed constant the reductions must also answer quantum queries to $G$, consistently with its $q_G$ classical ones. [The quantum reductions for privacy](../quantum-proofs/quantum-ledger-privacy.md) give three ways. The exact one keeps a table and uses a $2Q$-wise independent function elsewhere, in $\tilde O(Q(q_G+Q))$ further steps, and the PRFs are then taken at that time.

## 6. Choosing the hashes (sketch)

Apart from the random oracle $G$ of Theorems 4(b), 4(e) and 5, the theorems hold for arbitrary hashes, with the advantages as terms. Here we compare what they need with what the literature states for classical attackers.

**PRFs at the time of the search.** [Gunsing](https://eprint.iacr.org/2022/283) proves a bound led by $q^2/2^{256}$ for $q$ queries to plain BLAKE3 with an ideal cipher. Like any birthday bound on 256 bits it reaches 1 at $2^{128}$ queries, so it says nothing at time $T$. The claim for Keccak with capacity $c$ reaches further. As [Daemen et al.](https://eprint.iacr.org/2024/1618) state it in their Claim 1, an attack of $T$ calls succeeds at most about $T^2/2^{c+1}$ more often than against a random oracle, leaving aside multi-stage games and the fact that Keccak has a short description. Their Theorem 4 derives a multi-user PRF bound, with key and message encoded injectively. At $c=512$ the added term is still small at $T=2^{186}$.

So a ledger with no simulation rule might put its keyed calls on SHAKE256 and keep the others on BLAKE3. Theorem 3(a) would still need spread digests, and 3(b) would need the list hashes to be PRFs. To avoid both, we key the payment's word by its change commitment as well. By Lemma 6, four PRF hops on keyed calls then replace the 19 of Appendix B, and we take the ideal value $q^2/2^{256}$ for repeats among the BLAKE3 calls. It takes 33 SHAKE256 calls per payment, and we estimate the net cost at 88 circuit blocks, each the size of one BLAKE3 compression, and 3 more for each closed epoch in an input's life (Appendix C).

**The oracle.** The function $G$ of Theorems 4 and 5 must be fixed at genesis. No signer may call it, and no circuit, since succinct proofs about a random oracle's own calls do not exist ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)). Candidates are BLAKE2b if no circuit calls it, SHAKE256 if no signer or circuit calls it, and HMAC-SHA-256 with keys of one fixed length of at most 510 bits. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) analyze BLAKE2 with a weakly ideal cipher, and [Dodis, Ristenpart, Steinberger and Tessaro](https://eprint.iacr.org/2013/382) analyze that use of HMAC with a random compression function. We must also assume that $G$ is separated from the other calls made by devices and outside the circuit.

The hashed constants of Theorems 4(b) and 5 help only in the oracle model. Once $G$ is a fixed function, and barring breaks, the rule gives a statement a new witness only if its constant happens to have a seed, and supply integrity assumes that nobody finds one. In Theorem 5 a second preimage of a payment's word can also be a witness, but it is a break and serves that word alone. So privacy for a fixed $G$ is proved as if the rule were absent, by Theorem 3(a). The splice test also halts if extraction gives a seed, and $\zeta_0$ gains the probability that a feasible program finds one. The rules of Theorem 4(c) to (e) do add a witness that serves every statement, provided that a trapdoor exists.

**What is fixed at genesis.** The theorems assume the epoch rule and the pad rule. Unless a simulation rule serves alone, the circuits of every verification key also need a site under a masked last step. That is (F), or for Theorem 3(a) the header site. The latter is only a sketch for the builder variant, where the step that makes a stamp also adds approvals. Whether to have a simulation rule is fixed too, and with one, supply integrity needs its circuit to open only on its secret.

## 7. The recursive design (sketch)

[The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. Twelve of its circuits have a simulation rule (see the trapdoor constant under "Parameters fixed at genesis" in [its specification](../systems/recursive-design-specification.md)). Might one rule, or a site in its existing steps, replace them all?

Theorem R′ of [the proofs for the privacy game](privacy-game-proofs.md) gives privacy with ideal proofs for a simplified wallet on this design, under three added restrictions on the attacker. To use it in Theorem 1, we would need a form of (B) whose late hops assume no preimage resistance, a change note that hashes its epoch, and nonces that hash a spend key. Whether that form of (B) holds for the design is an open problem.

## 8. Related work

The search is an instance of [Pass](https://doi.org/10.1007/3-540-39200-9_10)'s simulation in superpolynomial time (2003). [Bitansky and Lin](https://eprint.iacr.org/2018/613), in their Section 1.2.1, sample a statement's trapdoor by brute force and describe the trade with soundness, and [Ciampi and Visconti](https://eprint.iacr.org/2025/352) simulate in this way with an unprogrammed oracle. [Prabhakaran and Sahai](https://eprint.iacr.org/2004/139) let a simulator draw collisions of a fixed hash. Their assumption A3, that trapdoor permutations stay secure beside this sampler, plays the part of our $\varepsilon_S$. The order of our hybrids follows [Khurana and Sahai](https://doi.org/10.1109/focs.2017.58), and Bitansky and Lin.

Another way out is to keep an oracle for the simulator to program. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) give a barrier to zero-knowledge incremental proofs from a plain random oracle alone. Given a collision-resistant hash, recursion can use instead the low-degree oracle of [Chen, Chiesa and Spooner](https://eprint.iacr.org/2022/383), or the arithmetized one of [Chen et al.](https://eprint.iacr.org/2023/587), who show that zero knowledge carries over to it from the random-oracle model. [Our page on the low-degree oracle](../recursion/low-degree-oracle-pcd.md) simulates proofs at any depth in that model.

Theorem 1 takes the route of [Badrinarayanan et al.](https://eprint.iacr.org/2017/433) and [Iovino](https://eprint.iacr.org/2019/745). It extends to any sampler an argument that appears elsewhere in these notes. Theorem 12 of [the page on unlinkable re-proofs](unlinkable-reproofs.md) uses the rule of Theorem 4(c). Theorems 12 and 13 of [the analysis of one recursive step](proof-cycle-node-hiding.md) use rule (a) with children, and (b) as a heuristic. [The end-to-end argument for the recursive design](../systems/recursive-design-end-to-end.md) has the same order of hybrids, and a counterpart of splices.

Rule (d) is Barak and Pass's. Rule (e) is related to the work of [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204) and [Ananth et al.](https://eprint.iacr.org/2024/207), and a constant for each statement to that of [Klooß, Reichle and Wagner](https://eprint.iacr.org/2024/1378) and [Badertscher et al.](https://eprint.iacr.org/2024/1549). Splices are a question of malleability, which [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study for proof-carrying data. Masking each release follows Tachyon, and the epoch rule resembles [Zerocash](https://eprint.iacr.org/2014/349)'s $`h_{\mathsf{Sig}}`$ and the epoch base in the Zether of [Bünz, Agrawal, Zamani and Boneh](https://eprint.iacr.org/2019/191).

## Appendix A. Generic proofs

### The order of the hops

*Proof of Theorem 1.* A halt ends the game with no output. Fix a side $d$ and a bit $\beta$, and follow the probability of the event "$`\mathcal A`$ outputs $\beta$, or a flag rises".

1. Add the halts of (B) and of the splice test, and halt at honest failures. This costs $\varepsilon_c+P+\zeta_0$, once, in the real run. Halt also at a Build that has no valid last input although its check passed. By (B1) that comes only after a halt or a flag, so it costs nothing. We can now answer from the records, and make each upload when it is first shown.
2. Hop the generator, and then the keys that no rule reads. These reductions run real provers and are feasible. Last steps now draw fresh randomness. Inner steps and the sync service's answers are only inputs to them, and may stay seeded.
3. Run $S$ unseen, and halt if it fails. This costs $P_S$.
4. A flag decides the event, so we may end the run there too. Before a halt or a flag, the real last step and that of $S$ have valid inputs for one header, and only the released output is kept. By (W), the chain rule and Pinsker's inequality, we can swap the uploads for draws from $D$, and then for those of $S$, at a cost of $2\eta$. No witness is read any more, and Build runs as it is.
5. Drop the halts that need keys, which only adds outputs, and make the other hops. The reductions know the instructions of side $d$, and so the anchors of unseen uploads. All the hops together cost $Z\varepsilon_S$, and the flags now cost $\varphi+\zeta_1$.
6. Failures of $S$ and of Build still halt, so we can swap all releases for draws from $D$, at a cost of $\eta$. Drop the last halts, letting a failed draw show a fixed string.

This last game has an output distribution $p$ that is common to both sides. So $\Pr[\beta\mid d]\le p(\beta)+\Delta$, where $\Delta$ is the sum of the costs. Adding the inequalities for $(d,\beta)=(0,0)$ and $(1,1)$, and likewise for $(0,1)$ and $(1,0)$, gives $\mathrm{Adv}\le2\Delta$. ∎

### The search

**Lemma 1 (two lists meet).** (a) Let $\pi$ be a distribution on a finite set $V$, with $`0<\tau k\le2\lvert V\rvert`$ and $\gamma\ge0$. Let $a_1,\dots,a_k$ have any joint distribution with $`\Pr[\pi(a_i)<\tau/\lvert V\rvert]\le\lambda`$ and $\Pr[a_i=a_j]\le\gamma$ for $i\ne j$. Let $b_1,\dots,b_l$ be draws from $\pi$, independent of each other and of the $a_i$. Then

```math
\Pr[\text{no }a_i\text{ equals a }b_j]\le4\lambda+2k\gamma+\Bigl(1-\frac{\tau k}{2\lvert V\rvert}\Bigr)^l.
```

If each $a_i$ has distribution $\pi$, we may take $\lambda=\tau$.

(b) If two independent draws from a distribution agree with probability $\gamma$, then $j\ge2\sqrt k+1$ independent draws contain a repeat with probability at least $\min(1,2k\gamma)/5$.

*Proof.* (a) Call $v$ *light* if $`\pi(v)<\tau/\lvert V\rvert`$. By Markov's inequality, except with probability $4\lambda+2k\gamma$, fewer than $k/4$ of the $a_i$ are light and fewer than $k/4$ pairs of them agree. Then they include $k/2$ distinct values of weight at least $\tau/\lvert V\rvert$, and every $b_j$ must avoid these. For the last claim, the light values weigh at most $\tau$ in all.

(b) The number $X$ of equal pairs has mean $\kappa\ge2k\gamma$. Three draws agree with probability at most $\gamma^{1.5}$, so $\mathbb EX^2\le\kappa+\kappa^2+(2\kappa)^{1.5}$. Hence $\Pr[X>0]\ge\kappa^2/\mathbb EX^2\ge\min(1,\kappa)/5$. ∎

*Proof of Theorem 3.* A passing match makes the last step valid. On (F) this is because $(w,u)$ opens the entry's name. The case $w=0$ is a break, at which we can halt without a key. Real proofs never read the search. So in the middle run, continued past failures of $S$, the uploads are independent of it, and $\varepsilon_R$ is measured there.

For the stop, let a try for $w$ match an entry with probability $\gamma_w$. The number $M_w$ of matches for that upload has mean $NN'\gamma_w$, and two mixed draws agree with probability at least $\gamma_w/2$. A stop implies $\sum_w\min(1,M_w/J)\ge1$. The bound follows from the inequalities of Markov and Jensen, and Lemma 1(b).

For a miss, the proof of Lemma 1(a) holds for $\pi_a$, if failing entries match nothing. The tries are the $a_i$ and the entries are the $b_j$. (Outside the range of $\tau N'$ that the lemma allows, the bounds are at least 1.) Given $w$, Lemma 1(b) bounds the term for equal tries. In (a) we take $\tau=1/2$ and bound the number of light tries, given $w$, by Hoeffding's inequality. In (b), a try with fresh randomness is itself an entry, so it fails, or passes on a light value, with probability at most $p_a+\tau$. ∎

*Remark.* On (F), one random layer in the hash can stand in for spread digests. Suppose that entries always pass, that $h=g\circ f$, and that the tries and table are independent of the words and $g$ jointly. Measure $\varepsilon'$ on $f$, and let $\varepsilon'''$ bound repeats of $f$ among $\lceil2\sqrt N\rceil+1$ entries. Let $g$ be a random function to words, and let 4 divide $N$ and $N'$. Suppose that the run that names the words learns of $g$ only by at most $\min(N,N')/4$ classical queries. Then for every fixed $f$, a miss has probability at most

```math
5\varepsilon'''+\rho\bigl(5\varepsilon'+N\delta/2+\exp(-\delta NN'/32)\bigr),
```

by Lemma 1 on the images of the unqueried values. For a fixed $g$ this is a further assumption. The last exponent is eight times smaller than in Theorem 3(a), so the search must be larger. At $\rho=2^{30}$ the bound is above 1 for the $NN'=2^{265}$ of Appendix C. It is $2^{-80}$ for $NN'=2^{268}$, which raises $T$ from $2^{151}$ to $2^{152.4}$ and the share from $2^{-64}$ to $2^{-62.6}$.

On the builder variant, each word of the table is itself computed through $`H_{\mathsf{ch}}`$, on a chunk of at most two words, so the table is not independent of all of $g$. The Remark applies if $f$ sends those chunks to points that no entry or try reaches. We then fix $g$ at those points first, and take the rest of $g$ as the random layer. An injective $f$ does this when entries and tries end in a nonzero word, which is the case of a random $h$. An $f$ that behaves as a random function to words does not, since the two kinds of chunk then share points.

### Simulation rules

*Proof of Theorem 4.* The sampler uses the rule.

(a), (b) A uniform $\xi$ of $2n$ bits has a seed with probability at most $\delta$, so extraction in the real run avoids the rule. Among the first hops, replace $\xi$, and the oracle's value, by $\mathsf{Gen}(t)$ for a fresh $t$. The provers, halts and tests are efficient, so this costs $\mathsf{prg}$. The attacker may hold the randomness of the draw, which is just $\xi$.

(c), (d) We list the call on the public string, so a derivation that uses the rule lists a break. A shrinking function has a collision, and a uniform $2n$-bit string has a second preimage except with probability $\delta$. Only the hops after the swap hold $t$, and the sampler's call is not listed.

(e) We can test whether extraction lists a preimage of $\xi$. So put $`\xi=H_{\mathsf{sim}}(t,\nu)`$ for a uniform $t$, which costs $\varepsilon$ for one query under the first word of $t$. The listed preimage either differs from $t$, which costs $\varepsilon_c$, or equals it. The second has probability at most the size of the image over $2^{2n}$, which is at most $\delta$. Planting $t$ for the sampler costs another $\varepsilon$. At a fixed $\xi$, pay $\varepsilon_o$ in the real run and continue as in (c). ∎

In case (e), that $t$ exists does not follow from counting, collision resistance or pseudorandomness, since a random map into a hidden half of the words misses half of all $\xi$.

The next theorem puts a constant $g$ inside each payment's word, so that among the words that validators compute, a seed of $g$ proves that one alone.

**Theorem 5 (a constant per payment).** Let $G$ be an unlisted random oracle to $2n$ bits that no circuit or signer calls, queried at most $q_G$ times, and let $\mathsf{Gen}$ be a generator from $n$ bits with advantage $\mathsf{prg}$. Count queries to $G$ as written words, so that $q\ge q_G$. Suppose the following of the ledger.

- Stamps list only words $`H_{\mathsf{wd}}(A,g)`$. Validators take $g=G(A,z)$, where $A$ is a name that fixes the body and the epoch, and $z$ is a closed word that is first shown with its version.
- The rule Close makes such a word, for any $g$, from a child on $A$ that is derived without stamps and computes each kind of closed word by a call.
- The rule Leaf makes one for any $A$ and anchor, given $\mathsf{td}$ with $g=\mathsf{Gen}(\mathsf{td})$.
- Other rules copy words, and *lifts*, which move a proof to a newer anchor, keep the epoch.

(a) Barring breaks, a word that validators compute and a stamp lists comes from Close on its $A$, or else $G(A,z)=\mathsf{Gen}(\mathsf{td})$. We call this a *claw*, and it has probability at most $\delta$ per classical query.

(b) Under (E), Theorem 1 holds with $\varepsilon_S=\varepsilon$, with $Z\cdot\mathsf{prg}$ added inside the parentheses, with $\zeta_0=0$, and with

```math
\zeta_1\le\varepsilon_E+2\varepsilon_c+q_G\delta+Z(2\varepsilon+\varepsilon_c+\delta).
```

On the builder variant, given (L), with $`z=\mathsf{cm}_{\mathsf{chg}}`$ and $\mathsf{prg}\le\varepsilon$, this gives $\mathrm{Adv}\le2\bigl(\Xi+\varepsilon_E+2\varepsilon_c+Z(3\varepsilon+\varepsilon_c)\bigr)$.

*Proof.* (a) Trace the word back through the derivation. The image of $\mathsf{Gen}$ has density at most $\delta$.

(b) Before the swap, set $G$ to $\mathsf{Gen}(\mathsf{td})$, for a fresh $\mathsf{td}$, at each version when it is first shown. Queries to $G$ count as written words, so the point is new unless a flag has risen. The sampler uses Leaf, and every splice raises a flag. Barring a break, the first splice has another $A$, and so an unplanted point. Before the last swap the game is feasible, with the answers of $G$ among its randomness. So by (E) and (a), barring a break or a claw, some listed call outputs a uniform closed word. For each of the $Z$ words in turn, replace it by a call under a fresh key, at cost $\varepsilon$. The extracted call either differs from that one, which is a break, or returns the key. An otherwise unused call detects the latter, so it has probability at most $\varepsilon+\delta$. ∎

### The barriers

*Proof of Barrier I.* Take a plan with no input, balance 0 and one output of any value, and run $S$ on it. The value enters only calls keyed by $\theta$ and $\mathsf{rcm}$. Hopping both to random functions and back gives the true plan of value 0, whose release passes Check except with probability $P$. ∎

*Proof of Barrier II.* Follow each $H_t$ by an injective generator, and append the tag, masked by hard-core bits of the generator's seed, so that different tags have disjoint ranges. Take the new length as the length of a word. Collision resistance and pseudorandomness carry over. Let each proof append, for each pair of tachygrams, the tag and generator seed of its first word. Check, which reads bodies, tests these, and the steps copy them. They are unique, so a proof's distribution is still fixed by its bodies. Yet the tags show which pairs are spends. ∎

*Proof of Barrier III.* An unbounded attacker hands one address eight unit notes, and has the first four paid out on one side and the other four on the other. Given a valid upload, it outputs 0 exactly if some $\mathsf{nk}$ explains four of its pairs by the first four notes. On the first side the address's own key does. On the other side the honest openings include no spend of those notes, so by the assumption a key seldom does, and the attacker wins.

But we can play its part feasibly. Barring a failure or a break, extraction opens each pair of the reduction's upload as a spend or an output. We output 0 exactly if the openings include spends of the first four notes. If they do, then barring a break these spends carry the address's $\mathsf{nk}$, which explains their pairs. If they do not, the assumption applies. So we decide as the attacker would, and the reduction wins its game with only feasible help. ∎

## Appendix B. The builder variant

### The ledger

These are [the builder variant's rules](../systems/prime-consensus-rules.md) in brief. We add $\mathsf{emax}$, the last epoch for which an approval is valid, from [the prime design](../systems/prime-design.md).

1. **Keys.** The word $\mathsf{avk}$ names an account's signers. An address has words $\beta$ and $\mathsf{nk}$, with $`\mathsf{ak}=H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ and $`\mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},\mathsf{nk})`$. No rule reads the seed of $\beta$ and $\mathsf{nk}$.
2. **Notes.** A note of value $v$, with secret randomness $\mathsf{rcm}$ and a nonce $\psi$, has the commitment $`\mathsf{cm}=H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\psi)`$, and its pad is $`H_{\mathsf{pad}}`$ of the same. If it is published in epoch $e_0$, it has $`\mathsf{nid}=H_{\mathsf{nid}}(\mathsf{cm},e_0)`$ and $`\mathsf{mk}=H_{\mathsf{mk}}(\mathsf{rcm},\mathsf{nk},\mathsf{nid})`$. Its nullifier for epoch $e$ is $`\mathsf{nf}_e=H_{\mathsf{nf}}(\mathsf{mk},e)`$.
3. **Actions.** Each action has a secret random word $\theta$. A spend has $`\alpha=H_{\mathsf{sp}}(\theta,\mathsf{nid})`$, and an output has $`\alpha=H_{\mathsf{ou}}(\theta,\mathsf{rcm},\mathsf{pk},v)`$. The descriptor is $`\mathsf{rk}=H_{\mathsf{rk}}(\alpha,\mathsf{au})`$, where $\mathsf{au}$ names who must sign. For a spend it is the note's $\mathsf{ak}$, and otherwise the wallet chooses it. An output takes $\psi=\mathsf{rk}$. The pair of tachygrams, read as a set, is $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$ or $(\mathsf{cm},\mathsf{pad})$.
4. **Fee and change.** A payment sets aside a *fee note* whose value is $\mathsf{feemax}$, the approved cap. The fee is taken from it, and the remainder is the change. The fee note has its own $\mathsf{pk}$, $\mathsf{rcm}$ and $\mathsf{au}$, with $`r=H_{\mathsf{fb}}(\mathsf{pk},\mathsf{rcm})`$ and $`r'=H_{\mathsf{fm}}(\mathsf{feemax},\mathsf{emax},r)`$. Its descriptor is the *fee-cap word* $`\mathsf{fcw}=H_{\mathsf{fcw}}(r',\mathsf{au})`$. The change is $`\mathsf{cm}_{\mathsf{chg}}=H_{\mathsf{cm}}(H_{\mathsf{cg}}(\mathsf{rcm},e),\mathsf{pk},\mathsf{feemax}-\mathsf{fee},\mathsf{fcw})`$. The *fee root* hashes $\mathsf{fcw}$, the fee, the change, the balance and $e$.
5. **Bodies.** A body holds the sorted $\mathsf{rk}$, and $\mathsf{fcw}$, the pairs, fee, change, balance and memo. The sighash $m$ covers the descriptors, balance, memo and transparent data. The name $A$ is that of a list of the fee root and the hashes of each $(\mathsf{rk},\text{pair})$, each $(\mathsf{rk},m)$ and $(\mathsf{fcw},m)$. The payment's word, or bundle word, is $`H_{\mathsf{wd}}(A)`$.
6. **Lists.** A list's name is a *head* $`H_{\mathsf{list}}(\text{kind},\text{depth},\text{root})`$ over a binary tree of depth at most 9, whose leaves are chunks of 16 words hashed by $`H_{\mathsf{ch}}`$. Its members are the nonzero words.
7. **Steps.** The anchor advances by $`H_{\mathsf{st}}(a,e,\text{list})`$ at each stamp and by $`H_{\mathsf{ep}}(a,e)`$ at each epoch. There are steps for inclusion, for absence and for lifts, and lifts cross only $`H_{\mathsf{st}}`$. The fee rule tests the balance and $e\le\mathsf{emax}$, and its valueless form needs no child. The approval rules verify signatures on $`H_{\mathsf{msg}}(m,c,\mathsf{avk})`$, where $c$ is a hash chain of descriptors. They then unwind $c$, opening each descriptor on $`\mathsf{au}=H_{\mathsf{ak}}(\mathsf{avk},\cdot)`$.
8. **Stamps.** Close stamps the payment's word, which no rule opens. Gather merges lists, may drop any words, and does not test their order.
9. **Validation.** Validators recompute the words, with $e$ the anchor's epoch, and refuse tachygrams that repeat within two epochs. A release ends in a masked step, which may close, lift, or keep one word of a stamp (the rule Keep, a case of Gather). A block proof is a function of such a step.

The closed words are the descriptors, the nullifiers of notes that wallets have taken, the pairs of sealed outputs, and the changes. The site (F) has $`h(x,y,z)=H_{\mathsf{ch}}(x,y,z,0,\dots)`$. An entry's stamp has the list of depth 0 over that chunk, which Gather allows since it tests no order. Equal chunk digests give equal names, so Keep can open the name as $(w,u_1,u_2,0,\dots)$. The distribution $\mathcal T$ comes from the valueless fee rule at one fixed epoch, which no rule ties to the anchor, followed by Close. The sampler signs under a key of its own if Close is fused with an approval.

### The wallet

Each address has its own $\beta$ and $\mathsf{nk}$. For each plan the wallet draws afresh every $\theta$ and $\mathsf{rcm}$, the randomness behind an output's $\mathsf{au}$, and any throwaway signers. It sets $\mathsf{feemax}$ to the fee plus the change, on an address that it has not issued. It proves at the anchor after the plan's height, and keeps the plan, randomness and signatures for Redo.

Given a note, it credits the earliest publication not yet credited, and later ones only if they have value. It sends a sync service true nullifiers or those of a decoy key, which hashes the decoy's name under a seed of the wallet, and checks the answers against its request and the chain. It releases only stamps, and is otherwise silent. Pay and Build fail only on matched data. Build's check tests that the anchor of each string is one of the chain's, recomputes its words as a validator would, and runs Check. Build sorts, lifts to each epoch's last anchor and refuses repeats. A version lands if a block has its txid, pairs, fee and change.

We grant the wallet the following.

- It reads the whole chain unseen, proves alone at any depth, and has no guards against retries.
- Users approve any plan, with all of the change as the fee cap. This includes plans with several owners.
- Approvals are undated, with $\mathsf{emax}$ maximal; otherwise the attacker must be restricted. A public expiry is data common to both sides.
- Transparent coins belong to the attacker, under a public test that passes bare and funded bodies (S2 of [the game](privacy-game.md)).

The wallet refuses unparsed, oversize or unfunded public data, by tests that read neither fee nor height. In-band keys, released partial proofs and relay are not covered.

### Proof of Theorem 2

**Lemma 2 (derivations).** A derivation of a stamp that is valid or passes Build's check, together with the calls that recompute its words, lists a break or a trapdoor (a seed, preimage or claw), or else gives for each body

- (a) a derivation on its $A$, lifted to the anchor, in which each member is added by its own rule;
- (b) spends at that anchor's epoch;
- (c) for each descriptor, an opening on some $\mathsf{avk}$ and a signature under it.

So if supply integrity, single spending and spend authority hold given (a), they can be lost in no other way.

*Proof.* (a) Each member comes from a child or is added by the step. Names fix members, and tags fix rules. (b) Spendability at $e$ starts at a call $`H_{\mathsf{st}}(\cdot,e,\cdot)`$ or $`H_{\mathsf{ep}}(\cdot,e)`$, from which calls to $`H_{\mathsf{st}}`$ lead to an anchor of the chain. Barring breaks, these openings are the chain's own. (c) Follow the member $(\cdot,m)$ back along $c$. ∎

**Lemma 3 (the ideal-proof argument).** Given (L), (B) holds with $\varphi=2qZ\delta$.

*Proof.* We may sign and prove a version only when it is shown, on randomness set aside at its Pay or Redo. Blocks are final, so barring failures no answer changes. A plan's descriptors count as shown once it is named in a Build, even one that returns only its open notes, since an open note contains $\psi=\mathsf{rk}$. We halt at ties, and at breaks among the calls of wallets and validators, which gives (B2).

We flag a written word that equals an unshown closed word, whichever came first. The closed words meant here are those made by a Pay or Redo, and the nullifiers up to the next epoch or about to be shown. We also flag a handed $\mathsf{rcm}$ that reproduces both a closed $\mathsf{cm}$ and an otherwise unused call under that note's $\mathsf{rcm}$.

*(B1).* Without splices and flags, closed words reach the chain only in a shown version, one per txid and block, and that version lands. So a note is unspent in the record exactly if no such nullifier of it is mined, the recorded heights of notes are true, and (L) applies. Refusals read only matched data. Valid strings hold whole versions or the attacker's words. Handing over a closed $\mathsf{cm}$ flags or halts. A sync service's answer is fixed by the request and the chain, and once checked it is a valid child.

*(B3).* Keep the halt "two taken notes share an address and $\mathsf{nid}$". It needs no key, and it is a break, since a wallet credits each publication once. Hop the generator, the seeds and the decoy keys, and then $\theta$, $\alpha$, $\mathsf{nk}$, $\mathsf{mk}$, each $\mathsf{rcm}$ of a sealed output or a fee note, $r$, $r'$ and $`H_{\mathsf{cg}}(\mathsf{rcm},e)`$. Each key is uniform at its turn, and is read only as a key. For $\mathsf{rcm}$ this is because $`H_{\mathsf{ou}}`$ is called once per $\theta$, and $`H_{\mathsf{mk}}`$ once per note on distinct inputs, so neither needs to read it after its own hop.

Now addresses, decoy words and closed words are uniform when first shown. Each repeats exactly with what it belongs to: an address, a plan, a note or decoy at an epoch, or a version. Sorting the $\mathsf{rk}$ orders the slots uniformly, and all this fixes the headers that $D$ reads. So the view is a function of the attacker's strings, common randomness and a *leak*. The leak consists of the matched data, the positions of open slots, which showings repeat in overlapping windows, and the positions of inputs once two epochs are shown.

The other randomness and the value of the leak fix all the queries. The attacker's last bijection meets every matching condition of the game. Composing with it therefore pairs the slot orders that give this leak on one side with those that give it on the other, and this step need not be efficient. Finally, a flag is a guess at one of $Z$ uniform words or calls. ∎

**Lemma 4 (the splice test).** Treat the signers as oracles. Flag a splice that has a signed $m$ and the true change at an unshown pair $(e,\mathsf{fee})$, and halt at any other. Under (E+),

```math
\zeta_1\le q\delta,\qquad\zeta_0\le\varepsilon_E+\varepsilon_c+Z(\varepsilon_{\mathrm{sig}}+\varepsilon).
```

*Proof.* By the epoch rule that change is fresh, so a flag is a guess. The test computes one change, at the first splice, and so adds at most one key to the hops. For the halt, first replace the seeded signing keys by uniform ones, which costs $\varepsilon$ each. Then extract, and suppose that there is no break. With no simulation rule there is no trapdoor either, and the tags fix each word's role.

First let $m$ be unsigned. A nullifier fixes $\mathsf{nid}$, $\mathsf{cm}$, $\mathsf{pk}$ and $\mathsf{ak}$, and so the spend's $\mathsf{au}$. A commitment, pad or change fixes $\psi$, so the body holds an honest descriptor, and a descriptor fixes $\mathsf{au}$. Lemma 2(c) then gives a forgery. The reduction runs the extractor and guesses the signer, which costs the factor $Z$. In a game with all the honest keys it need not guess, and the probability of a forgery under any of them can replace $`Z\varepsilon_{\mathrm{sig}}`$.

Now let $m$ be signed. It fixes the descriptors, and hence the kinds of action, the notes, the keys and the fee note. Lemma 2(b) and the fee root fix $e$. So the body is the plan's version at $(e,\mathsf{fee})$, which is either shown or flagged. ∎

*Proof of Theorem 2.* Substitute Lemmas 3 and 4 in Theorem 1, using $\varphi+\zeta_1\le3qZ\delta$. ∎

*Service.* Count as a splice also a body that copies a tachygram of an open output. Lemma 4 covers it, since a commitment or pad fixes $\psi$. Until a halt or a flag, (B1) and (L) answer the admitted moves, wallets credit landed notes as recorded, and they accept true answers from a sync service. A funded Pay within the game's bounds, made at the chain's tip on notes that are in no other upload, which is the case that S2 of the game names, then has a valid stamp, and none of its tachygrams is on the chain. So unless its public expiry has passed, its block can fail only the test that the pool's counter stays nonnegative. By supply integrity and single spending, the counter is at least the value of the unspent notes, which include its inputs. Halts and flags cost no more than in Theorem 1.

### Theorem 2 with the search of Theorem 3(b)

Theorem 3(b) needs $w$ to be a draw from $\mathcal T$, which a real payment's word is not. But in the last game both are pseudorandom, so we flag misses and pay for them there.

Let $\sigma$ bound the total number of members in the lists $A$ of all versions. Let $P_3$ bound the mean, in the middle run, of the sum of $p_a$ over the first anchors $a$ of the epochs. Then $P_S$ may omit misses, and for any $j\ge1$ the bound of Theorem 2 gains

```math
2\sigma(\mu+19\varepsilon_S+3\eta+2/j)+2jP_3.
```

Here $\varepsilon_S$ allows time $T$ plus $j$ proofs per epoch, and $\varepsilon'$ is measured at $w$ drawn from $\mathcal T$.

*Proof.* Search once per version, at the first anchor $a$ of its epoch; the circuits must be able to prove there. Each word of an entry ends in a last step under (W), and $\mathcal T$ has its fee root at a fixed position. Each upload ends in a lift or a rerandomization. Its public children are built alongside, feasibly, with failures counted in $P_S$. Halt unless $j$ fresh entries pass at $a$, which costs $jP_3$. Flag a miss or a failed reopening.

We bound each version's flag as the first flag of the last game, in the run that continues past earlier stops and failures of $S$ and ends once this flag is decided. That is before the version's body is shown, so its change is uniform and only the fee root reads it. The fee root's place in the list depends on its value. So for each position, take the game that puts the fee root there whatever its value, and add up the probabilities of the flag. In that game, hop the fee root, the chunk, nine nodes, the head and the word, each keyed by the one before. These 13 hops make $w$ uniform. Six hops back (word, head, chunk, fee root, $`H_{\mathsf{cm}}`$ and the calls under $\mathsf{rcm}$) make it a fresh draw from $\mathcal T$.

Earlier releases that did not halt had valid inputs. Drawing them from $D$, at cost $\eta$, makes $a$ independent of the table and the tries. The reopening is a masked step for the stamp at $a$ on a word drawn from $\mathcal T$, and so is the last step of each word of an entry. Such a step fails only in a failing entry, so by (W) a draw from $D$ at this header fails with probability at most $p_a+\eta$, and the reopening with probability at most $p_a+2\eta$. With the $4p_a$ of Theorem 3(b), and the $j$ entries that passed, the terms in $p_a$ come to $`5p_a(1-p_a)^j<2/j`$. ∎

Each hop on a list hash makes one query, and that is all we assume of it. Two might be too many to ask, since time $T$ is enough for a birthday search.

A small change to the ledger removes the hops on lists.

**Lemma 6 (a keyed word).** Let the fee root omit the change. Let the fee rule put the change in its header instead, let approvals and lifts copy it, and let the payment's word be $`H_{\mathsf{wd}}(\mathsf{cm}_{\mathsf{chg}},A)`$. Then Lemmas 2 to 4 and Theorem 2 hold. With the search of Theorem 3(b) and $\rho$ versions, the bound gains

```math
2\rho(\mu+4\varepsilon_S+3\eta+2/j)+2jP_3.
```

*Proof.* Barring breaks, the call of Close under a validator's word has the body's change and $A$. An unfinished payment descends from one use of the fee rule, which computes that change and adds the only fee root in $A$. This is all that Lemmas 2 and 4 use of the fee root and the change. The word is still a public function of the body and $e$, so Lemma 3 is unchanged.

In the proof above, only the word now reads a new version's change, as its key, and $A$ does not depend on it. One hop makes $w$ uniform, at no particular position. Three hops back (word, $`H_{\mathsf{cm}}`$ and the calls under $\mathsf{rcm}$) make it a fresh draw from $\mathcal T$. ∎

### Two rules of the prime design

**Lemma 5 (epoch trees).** Change the history rules as follows. A block's anchor is $`H_{\mathsf{zb}}`$ of a tree of the epoch's earlier anchors, and a lift is a path in that tree. Absence is a gap in the epoch tree, which is hashed into the next $`H_{\mathsf{ep}}`$ through a call $`H_{\mathsf{ez}}`$ whose value is not an accepted anchor. An epoch's anchors are accepted from ten blocks into it. A call counts as a break if its value is the largest word, or is the empty leaf and the call is not that leaf's own. Wallets build epoch trees at once, and never turn to older anchors. Then Theorem 2 holds, and at nine heights in each epoch a payment must wait.

*Proof.* A spend's epoch $e$ is still set by a call $`H_{\mathsf{st}}(\cdot,e,\cdot)`$ or $`H_{\mathsf{ep}}(\cdot,e)`$, from whose value lifts lead to an accepted anchor. Follow them back. From an anchor of the chain each path leads, barring breaks, to an earlier anchor of its epoch. None of these has the tag $\mathsf{ez}$, so no lift on the way closes an epoch. This gives Lemma 2(b). The two new kinds of break are the values at which an honest gap or lift would not exist. Words read no anchor, and only $`H_{\mathsf{nf}}`$ reads $\mathsf{mk}$. The ten-block hold is tested only by validators and Build. It reads the height of the new block, which is public, and the epochs of shown versions, which are matched. ∎

**The txid rule.** [The prime design](../systems/prime-design.md) makes notes unique by their txid $\mathsf{tx}$. This is a listed digest that fixes the descriptors and reads no anchor, fee, pair or change. Its rules replace the corresponding ones above.

- Commitments and the change take $\psi=\mathsf{tx}$, while pads keep $\psi=\mathsf{rk}$. The fee root and the hashes of pairs also read $\mathsf{tx}$.
- A note has $\mathsf{nid}=\mathsf{cm}$, and is credited once.
- The fee-cap word also hides a value $\omega\ge\mathsf{feemax}$ (called $w$ there), which the balance and the change read. Wallets keep $\omega=\mathsf{feemax}$.
- Validators refuse a transaction with actions or transparent outputs if it has no transparent input and its balance plus fee is at most 0. This is an exception to service.

Lemmas 2 to 5 and Theorems 2 to 4 still hold. In Lemma 4, a commitment or change fixes $\mathsf{tx}$ and hence the descriptors, and we flag unshown triples $(e,\mathsf{fee},\mathsf{tx})$. The halt of Lemma 3 reads $\mathsf{cm}$, the distribution $\mathcal T$ fixes $\mathsf{tx}$, and the plan in Barrier I gains a transparent input. Single spending, which service uses, now needs transparent inputs to have single-use ids, which $\mathsf{tx}$ must fix.

Three natural changes to our wallet lose the game under these rules. The first is to copy the validators' new test into Pay. Fees are matched only once shown, so a refusal that reads the fee can fall on one side alone. The second is to leave change uncredited. The game records change as spendable, so a later Pay then fails on one side. The third is the prime design's default, which caps the fee and sends the change to a separate output; Appendix C of [the privacy game](privacy-game.md) counts the restriction on the attacker that this needs.

## Appendix C. Counts and Lean

[The script](../../code/zero-knowledge/ideal-real-privacy-lifting/) computes the figures of this appendix, of Section 5 and of the Remark on one random layer.

**The search.** A call here is one evaluation of some $H_t$. The word of a valueless payment takes nine: $r$, $r'$, $\mathsf{fcw}$, the change and its key, the fee root, the chunk, the head and the word. So on (F) an entry costs $3\cdot9+1=28$ calls, and a try 1, or $2\cdot9+1=19$ in case (b). Proving an entry takes up to twelve steps of $2^{23.9}$ BLAKE3 compressions each, and we allow $2^{30}$ calls to cover the arithmetic. In case (a), the work $28N+\rho N'$ for a given $NN'$ has the minimum $2\sqrt{28\rho NN'}$, and case (b) is similar. With $\rho=2^{30}$ we choose these parameters.

| | $\tau$ | $NN'$ | $J$ | $T$ |
|---|--:|--:|--:|--:|
| Theorem 3(a) | | $2^{265}$ | $2^{117}$ | $2^{151}$ |
| Theorem 3(b) | $2^{-67}$ | $2^{331}$ | $2^{152}$ | $2^{186}$ |
| A keyed word, Lemma 6 | $2^{-65}$ | $2^{328}$ | $2^{154}$ | $2^{185}$ |

The runs that define $\varepsilon'$ and $\varepsilon''$ then make $2^{61}$ to $2^{91}$ draws, well below the birthday bound. We count a repeat among $m$ draws at its ideal probability, $m^2/2^{257}$. The margin is modest, since a stop adds $10\rho\varepsilon''$ to the bound. That stays below the share only if $\varepsilon''$ is below about $2^{-97}$ for $2^{75}$ draws in case (a), where the ideal value is $2^{-107}$, and about $2^{-61}$ for $2^{90.5}$ draws in case (b), where it is $2^{-76}$. The second run is longer than the attacker's $2^{80}$ calls in Section 5.

If Close is fused with an approval, a word takes one more call, and $T$ grows by less than 0.2 bits. Counted in BLAKE3 compressions, of which a chunk takes eight, $T$ is $2^{153}$ in case (a) and $2^{187}$ in case (b).

In case (b) we take $\sigma=2^{34}$ and $j=2^{67}$. The term $2Z\varepsilon_S$ is $2^{-29}$, and the added terms without $j$ raise it to $2^{-28}$. The terms in $j$, $4\sigma/j+2jP_3$, add less than $2^{-30}$ if $`P_3<2^{-100}`$. At $P_3=2^{-95}$ they would double the share, even with the best $j$, which is then $2^{65}$. The strength of 213 bits in Section 5 comes from $\tau=2^{-39}$, $NN'=2^{301}$ and $J=2^{110}$, for which $T$ is $2^{171}$.

With a keyed word, $\rho$ replaces $\sigma$, and for $`P_3<2^{-100}`$ and $j=2^{66}$ the share is about $2^{-29}$. The Keccak claim adds about $2^{-101}$.

The shares grow with the ledger, as $Z\sqrt\rho$ in case (a). With $2^{37}$ versions, $2^{47}$ keys and retuned parameters they are $2^{-53}$ in case (a) and $2^{-19}$ in case (b). The second also grows with the size of payments. If they are as large as the rules allow, then $\sigma=2^{43}$ and $Z=2^{45}$, and after retuning it is about $2^{-21}$ in place of $2^{-28}$.

**Keyed calls on SHAKE256.** Each call hashes the key, then the tag, then the rest. The eight keys enter twelve tags, fixed at genesis: $\theta$ (sp, ou), $\alpha$ (rk), $\mathsf{nk}$ (pk, mk), $\mathsf{mk}$ (nf), $\mathsf{rcm}$ (cm, pad, fb, cg), $r$ (fm), $r'$ (fcw) and $`H_{\mathsf{cg}}(\mathsf{rcm},e)`$ (cm again). The calls ou and mk read two secrets, but are gone before the hop on $\mathsf{rcm}$. Descriptors, tachygrams, their keys and the payment's word are opened only under these tags and wd, and names, roots, anchors, $\mathsf{nid}$ and $\mathsf{ak}$ only under the others. So Lemmas 2 to 4 compare calls across tags, but never a SHAKE256 call with a BLAKE3 call, and breaks and (E) need not count such pairs.

The reference payment makes 33 such calls: seven for each of two spends, four for each of two outputs, five for the fee note, five in approvals and one for its word. Each fits in one permutation. [A table block with six rounds of Keccak](../quantum-proofs/three-hash-ladder.md) has the size of one that holds a BLAKE3 compression, so we estimate four blocks for a call. The 33 calls replace 44 compressions, so they add about 88 blocks, where TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)) with its 12 rounds would add 22. The prime design's release circuit [uses 6,509 of its 6,527 blocks](../../code/systems/prime-measured-costs/rows/files.out), so 88 more do not fit unless it grows or checks fewer epochs.

The 88 are for notes from the current epoch. Each closed epoch in an input's life takes one more nullifier, and so three more blocks. That is 108 for [the release circuit's room](../systems/prime-measured-costs.md) of 18 epochs for each of two inputs, and at least 294 for a sync step of 98 epochs. The count leaves out the constraints for a second kind of block, and the calls that these add wherever the recursion folds in a child proof. The new circuits need (W) as well.

**Lean.** [The Lean development](../../lean/zero-knowledge/ideal-real-privacy-lifting/) checks the counting and the use of Pinsker's inequality, for arbitrary functions and finite distributions. It proves Lemma 1 (`meeting_lemma`, `light`, `rep`), the bounds of Theorem 3 on (F) given independent words, tries and table (`passAny`, `passFixed`, `stopBound`, `ends`), and the Remark (`joined`). It shows that a match meets the text of Keep for $w\ne0$ (`keepMet`), and that at one anchor, matches let Gather stamp any list (`reopen`, `wanted`, with the openings named in `reopen_named`). Since we expect such matches to exist for every 256-bit word, these statements show the structure of the derivation and are silent about the cost of finding it. It also proves Theorem 1 from the middle run on, with (W), the PRF hops and a last game common to both sides as hypotheses (`lift3` for one side and bit, `lift3_both`).

The bounds of Theorem 3 have instances at the sizes above, on uniform 256-bit words with the last word as the digest, where an independent coin makes an entry fail with probability $1/2$ in case (a) and $2^{-100}$ in case (b). A miss has probability at most $2^{-102}$ in case (a) and $5\cdot2^{-67}$ per upload in case (b), and a stop at most $2^{-74}$ in case (a) (`full_passAny`, `full_passFixed`, `full_stop`). The Remark has an instance at $NN'=2^{268}$, where $f$ is the identity and a miss has probability at most $2^{-79}$ (`full_joined`). For two sides that release differently biased bits, with $\delta_W=2^{-233}$ and $R=2^{30}$, the advantage is below $2^{-99}$ (`full_lift3`). The instances of the other statements are toys. The game, the hops and the other results are on paper.
