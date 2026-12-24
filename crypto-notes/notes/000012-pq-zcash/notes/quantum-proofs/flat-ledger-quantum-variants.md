# Encrypted witnesses give the flat design a quantum reduction

Can a whole shielded ledger be proved safe against a quantum attacker, without assuming that its proofs have an extractor? [The flat design](../systems/flat-design.md) is a good place to try. It has no recursion: validators derive every challenge from digests on chain, so no circuit computes a Fiat–Shamir hash, and the design has [a classical proof](../systems/flat-ledger-theorems.md) in the random-oracle model. But that proof rewinds the attacker for the witnesses of many payments, and our quantum rewinding yields only one.

So we have each payment encrypt the short part of its witness under a 32-byte key, which its prover never publishes. A reduction can find that key by Grover's search, in about $2^{128}$ hash calls, and open the payment without rewinding anyone. That is slow, but the collisions that it then looks for are in hashes of 60 or 64 bytes, and finding one in a random function would take far longer.

The result is a bound on inflation, double spends and altered payments, in a model with two quantum random oracles. An attacker either succeeds by luck, or yields explicit and much slower programs that attack the hash in our circuits. We size the ledger for this bound, in a parameter set called W. On a chain that is twenty years old, a payment uploads 366 kB and leaves 870 bytes on chain when blocks are full, not counting the memo that delivers its note.

To get a number from the bound, we give those programs the success that they could have against an ideal hash. On the worst of four such values, the bound reaches 1/2 near $2^{63}$ queries, where Grover's search for a 128-bit key takes about $2^{64}$. It never falls below about $2^{-31}$. These figures are heuristic. They take the attacker to do one step of work for each query, and they leave out the work of mining and of wallets' scans. Scans can lower them or make the bound vacuous, and so can mining, unless the proof of work is ideal too, each try draws its own random nonce, and the rule on difficulty bounds the blocks that miners can be led to find.

This page explains the argument and collects its results. The proofs are in [the quantum reductions](quantum-ledger-reductions.md) and their supplements, whose sections are numbered with an S.

## The obstacle

A payment in the flat design consists of a transaction and a *wallet proof*. The proof refers to an *anchor*, a recent state of the chain. It shows that the inputs are notes under that anchor, that the values balance, and that the owner's signing *device* approved the payment. A note has a new *nullifier*, the value that marks it as spent, in each *epoch* of about a month. Validators test the recent nullifiers, and the proof shows that the older ones were never recorded as spent.

The wallet proof uses two hashes. Its Merkle tree and the digests of its messages use a fixed function $h$, which is [Bertoni et al.](https://eprint.iacr.org/2023/342)'s TurboSHAKE256 with 64 bytes of output. Its challenges come from a random oracle $G$. Only the digests stay on chain, and validators ask $G$ for the challenges themselves. The rest of the verification calls only $h$. A *block prover* therefore shows, in a *block proof* made with a second oracle $G'$, that the remaining checks pass for every payment.

Block proofs give a quantum reduction little trouble, because they commit under an oracle. [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* keeps a database of the attacker's queries, even quantum ones, and the reduction can read the wallet proofs out of it. But wallet proofs commit under $h$, since the block's circuit has to check them. No database records the calls of $h$, so their witnesses must come from rewinding.

Now suppose that one transaction creates a note worth 1, and a later one spends it as a note worth 100. Each may have a perfectly good witness. The collision in the note commitment appears only when the two are put side by side. A classical reduction extracts one witness, restores the attacker's state and extracts the other. Ours uses up the state on the first.

## The idea

**1. Name the history.** Each statement includes an oracle digest of the history below its anchor, meaning the note commitments and the nullifiers of closed epochs. The reduction can then look that history up in the compressed oracle's database. A query barely changes the result of such a lookup, so the history can be measured before any rewinding, at a small cost and with no assumption on $h$.

**2. Define "false" without extraction.** The *short witness* is what remains of a witness without its long parts, the Merkle paths and the signature. It includes the openings of the notes and their values. Each wallet proof carries a hash of the prover's key and an encryption of the short witness under that key, and it proves that both are correct. Encrypting a witness for the reduction's sake is a known technique. [Kosba et al.](https://eprint.iacr.org/2015/1093) do it under a public key from a setup, whose secret the reduction holds, while ours has to search. Section 9 of [the reductions](quantum-ledger-reductions.md) has more related work.

Call a key *valid* if it matches the hash and decrypts to a short witness that passes the relation's tests, with direct lookups in the history in place of the Merkle paths. Call a transaction *false* if it has no valid key. For example, its only key might decrypt to the spend of a note that is nowhere in the history. Any full witness for it then has a path from that note to the true root, and this path collides somewhere with the true tree. Since the reduction knows the tree, one witness is now enough.

**3. Rewind once.** The reduction does not know which transaction is false, so it picks one in superposition. It searches for the key, keeps the part of the state in which it finds no valid one, and rewinds that part. Unless the attacker was lucky in its challenges, the outcome is an attack on $h$.

That attack may be a collision, or something weaker. Rewinding measures the prover's messages and openings, and the attacker might hold them as a superposition of preimages of one digest. [Unruh](https://eprint.iacr.org/2015/361)'s *collapsing* game captures this: a program prepares such a superposition, and must then tell whether it was measured. We call its advantage a *gap*.

This step can also be done without the search. We lay out the witness so that the proof contains the inner product of a challenge with the key, plus a mask that does not depend on that challenge. A Fourier transform on the challenge, made while rewinding, then tests for a valid key. We call this the *read*. Set W allows both methods, and we may take whichever gives the better bound.

**4. Count.** If no transaction is false, each has a valid key, and so a good short witness, whether or not anyone decrypts it. The classical counting argument then applies. It shows that inflation, a double spend or an altered payment leaves a collision that involves at most two of these witnesses. This is where the note worth both 1 and 100 is caught. The reduction guesses the two transactions, searches for both keys, and outputs the collision.

The last step is *complexity leveraging*: the reduction pays for its searches however small the attacker is. To see why it can afford to, recall that $t$ quantum queries find a collision in a random function with $j$ output bits with probability at most about $\frac{4}{3}t^3 2^{-j}$. Two searches take $t=\pi 2^{128}$, or about $2^{130}$ calls. For the note worth both 1 and 100, one guess is enough, since the spend leads to the payment that made the note. A full chain has $2^{38}$ transactions with two inputs and two outputs each, so the guess is right with probability $2^{-40}$. On W's 480-bit note commitment, [the generic bound](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py) is about $2^{-90}$. With the overheads that we charge below, the searches come to $t\approx 2^{133}$. The bound is then $2^{-81.6}$, and the guess [leaves](../../code/quantum-proofs/quantum-ledger-reductions/readings/other_terms.py) $2^{-41.6}$.

A collision in the 254-bit nullifiers or transaction ids shows in the clear, and needs no search. Any other collision is on the full 512 bits of $h$, and may need a guess of two transactions, which loses a factor of $2^{75}$. The same $t$ gives about $2^{-113}$ on 512 bits, and the guess still leaves about $2^{-38}$.

## The theorem

The ledger is safe if an attacker can bring about none of six events. The first three are *inflation* of the shielded pool, a *double spend*, and an *altered payment*, which differs from the approved payment whose transaction id it bears. Its anchor, its fee up to an approved cap and the nullifiers of its dummy inputs are allowed to vary. The other three are *theft*, a *lost output* that its owner cannot find by scanning, and *freezing*, in which an honest, approved and timely spend cannot be proved or is refused by validators.

Section S13 of [the supplement on set W](quantum-ledger-reductions-set.md) states and proves the following, with every term written out.

**Theorem E (safety of set W, in short).** Under the hypotheses below, let a quantum attacker make $q$ superposed queries to each oracle.

- (a) Even if the attacker holds every user's seed, the probability of inflation, a double spend or an altered payment is at most the sum of a term for luck, some error terms, and the weighted successes of explicit programs compiled from the attacker. Each program seeks a collision or a collapsing gap in $h$ or a truncation of it.
- (b) If honest signatures always verify, the probability of any of the six events is at most that sum, plus similar terms for a second rewinding, plus a term $\varepsilon_u$ that includes a signature forger's success and the failure rate of the KEM that encrypts memos.

A proof's *round error* bounds the probability that one oracle answer both passes the prover's proof of work (*grinding*) and gives a challenge that lets it cheat. W's wallet proofs have $\hat{\varepsilon}=2^{-130.9}$, and W requires $\epsilon=2^{-134}$ of its block proofs. At the choice of the reduction's free parameters that Section S13 works through, the term for luck is about

```math
11q^2\hat{\varepsilon}+4q^2\epsilon,
```

which has the $q^2$ that one expects from Grover's search. The first constant depends on the choice. It can be traded against the running time of the programs below, and is [7 to 8.4](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.out) at the choices that our search finds for $q=2^{63.3}$. The error terms pay for classical queries, for the compressed oracle and for slack in the rewinding.

We assume nothing about $h$. A fixed function has collisions, and an attacker whose code contains one can make the bound vacuous. So we name the programs that would have to succeed, as [Rogaway](https://eprint.iacr.org/2006/281) does for collision resistance. Here are [those of part (a)](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py), at the same choice, with the search, $q=2^{63}$ and $2^{38}$ transactions. A program's *weight* is the factor that multiplies its success in the bound. Time is in *units*, of which we charge eight for a call of the permutation inside $h$, to allow for running it reversibly.

| What the program does | What it seeks | Time | Weight |
| --- | --- | --- | --- |
| Runs the attacker once and compares the hash calls that it sees | a collision | $2^{73}$ | 1 |
| Measures a proof's messages (step 3) | a gap | $2^{126}$ | up to $2^{44.5}$ |
| Rewinds (step 3) | a gap or a collision | $2^{155}$ | up to $2^{14.5}$ |
| Opens transactions by searching for keys (step 4) | a collision | $2^{133}$ | up to $2^{75}$ |

So small successes matter. To keep every term under $2^{-8}$, one has to exclude a gap of $2^{-52.5}$ in the second row, and a collision probability of $2^{-83}$ in the last. With the read, and its own choice of parameters, rewinding takes $2^{158}$ units.

These times are estimates, made by counting steps rather than gates. They are for a machine with quantum-addressable memory, of [$2^{75}$ to $2^{81}$ qubits](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/) (Section S4 of [the supplement on options](quantum-ledger-reductions-options.md) bounds the memory). On plain circuits the times are about squared, and our figures for the bound do not apply.

### Hypotheses

**The attacker** has fixed code and no advice. It queries $G$ and $G'$ in superposition, and calls devices classically. The reduction may run every party backward.

**The ledger** meets [the flat design's assumptions](../systems/flat-ledger-premises.md), among them that the transparent pool, which holds the public coins, is sound. The circuits are correct, meaning that their constraints express the stated relation, and they lay out the key as the read requires. One of the design's format tests is essential in step 4. An input also shows the next epoch's nullifier if its transaction may be mined in either epoch, and otherwise the proof's field for that nullifier must be zero. Without this test a valid key need not give a witness (Lemma 16(b) of [the reductions](quantum-ledger-reductions.md)).

**The proofs** are W's, with the encrypted witness, in every type of proof that the chain has ever admitted. Every format of block proof that the chain admits, at any age, has error at most $\epsilon$. [The seven formats](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/formats.py) that we specify for year 20 meet this.

**Upgrades** are fixed in advance. They may change the types of proof, but they keep the other rules, including timing, tree depths and block capacity. Across upgrades we cover only validators that do not prune old data, and a spend that an upgrade has made stale does not count as frozen.

**Freezing** needs three more assumptions. Archives keep the old blocks, and honest block proving fails only by running out of nonces to grind. The next block's header can also meet any consensus rule on timestamps. We must assume this because our game lets the attacker mine every earlier block and choose its timestamp.

### Long signature keys

W's short witness holds only a digest of the account's signature key, so that key may be as long as ML-DSA's. Validity then leaves out the signature check, which part (a) does not need. For theft and freezing, the reduction names the suspect transaction and rewinds it. This is the second rewinding in part (b).

The details are in Section S15 of [the supplement on set W](quantum-ledger-reductions-set.md), which also sketches a circuit for ML-DSA. For accounts that need a quorum of signers, we have only the bounds on inflation and double spends. Theorem K4 assumes further rules for devices and hosts, which among other things bound the signer's loops and count a request as approved before the signer runs. Under them it handles safety for signature schemes that may refuse to sign, with extra terms for how often they refuse and for an attacker's success in provoking a refusal. For privacy the term for refusals is only sketched, and once a blinding value $bl$ is disclosed, the bound is expected to gain a further term for provoking a refusal, which is unproved.

### Pins in place of the key

A second variant avoids the search altogether. Its wallet proofs carry *pins*, statistically binding commitments to everything on which two transactions must agree. The value 1 of our note is then fixed by public data, and the spend of 100 is false by itself. Pins bind by a random matrix that is derived from the chain's identifier, so the identifier must be fixed before any query.

The two variants' bounds reach 1/2 at nearly the same number of queries. The key leaves notes and addresses as they are in the flat design, its list of privacy leaks is shorter by two, and its bound can go a little lower. Its price is the leveraging, and a lasting ciphertext of the short witness in every wallet proof. A faulty prover that reused its randomness under several sets of challenges would reveal the key to that ciphertext.

## What it costs

The change itself is cheap. The encryption adds about 0.7 kB to the upload and less than a byte on chain to a payment, and the history digest adds 32 bytes to a block header. The larger cost is that of sizing the proofs for a quantum attacker.

We compare three parameter sets. *Base* is the flat design's own. *Middle* lowers the round errors to about $2^{-130}$. For the wallet proof, this takes more opened columns and a larger field for the first challenge. W reaches such errors with better coding theorems, and also widens the digests and note commitments, because the programs that attack them run for so long.

| Payments with two inputs, before memos | Base | Middle | W |
| --- | --- | --- | --- |
| Wallet proof: rounds; opened columns | 6; 128 | 6; 151 | 7; 62 |
| Round errors $\hat{\varepsilon}$; $\epsilon$ | $2^{-113.9}$; $2^{-116}$ | $2^{-130.5}$; $2^{-130}$ | $2^{-130.9}$; $2^{-134}$ |
| Bytes in a digest; in a note commitment | 52; 57 | 52; 57 | 59; 60 |
| Upload in kB, at years 10, 20 and 40 | 644, 710, 841 | 737, 815, 969 | 334, 366, 430 |
| On-chain bytes per payment at year 20, with 910 per block | 908 | 962 | 870 |
| The same, with 75 per block | 3,935 | 4,505 | 2,398 |

We compute [the wallet proofs' errors and the uploads](../../code/quantum-proofs/quantum-ledger-reductions/readings/tables.py) from the formats, and the prototypes of [the base set](../../code/systems/flat-ledger-theorems/payment-proof/test-sizes.out), [of the middle set](../../code/quantum-proofs/quantum-ledger-reductions-segments/six-round/) and [of W](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/out/key-proof.out) make proofs of these sizes. The base set's uploads are given without the encryption. Uploads grow with the chain's age because the proof covers every closed epoch. [The bytes on chain](../../code/quantum-proofs/quantum-ledger-reductions/readings/varying_fill.py) include a share of [the block proof](../../code/shared/keccak-block-proof/means.out).

**The wallet proof** consists mostly of columns opened from a Reed–Solomon encoding of the witness. How many it needs depends on [the decoding radius](../../06-short-proofs.md) up to which we can prove the test sound. W spends a seventh round on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), with which its 62 columns give an error of $2^{-111}$ before grinding. The usual test, as analyzed by [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), [gives less](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/parameters.out) for the same columns: $2^{-45}$ at half the code's distance, and at best $2^{-70}$ at the Johnson radius.

**The block proof** is tested at the Johnson radius, and folds its codewords with 256-bit challenges. We count the bad challenges by Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), through Lemma S16.1 of [the supplement on set W](quantum-ledger-reductions-set.md). Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) gives a sharper count, so these terms have some slack. At 910 per block, all of W's saving on chain comes from this block proof. With such a proof, [we compute](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/list_table.py) that the base and middle sets would leave only 766 and 799 bytes there.

The two coding results buy size, and the reduction works without them. The middle set with W's wider digests and commitments needs only Theorem 4.1 of Ben-Sasson et al. Valued as in the next section, its bound reaches 1/2 at $2^{62.8}$ queries, against W's $2^{63.3}$. Its upload is the middle set's 815 kB, and its wider digests and commitments add 48 bytes on chain, which makes 1,010.

In our prototype, W makes a wallet proof as fast as the base set does, and checks one more slowly. These times, for [wallet proofs](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) and [block proofs](../../code/shared/keccak-block-proof/times.out), are medians on one core at year 20. Single wallet proofs differ from the median by up to a third, through grinding. The blocks repeat 32 payments, and every slot is proved and verified in full.

| | Base | W |
| --- | --- | --- |
| Making a wallet proof | 0.52 s | 0.53 s |
| Checking it, as every relay does | 3.1 ms | 5.6 ms |
| Block proving per payment, at 910 per block | 50 ms | 38 ms |
| The same, at 75 per block | 68 ms | 79 ms |
| Validating, per payment, at 910 per block | 0.29 ms | 0.33 ms |

At 75 per block, W uses a longer code to save bytes. A shorter one takes 48 ms and leaves 2,733 bytes. On a processor with only AVX2, W's wallet takes 1.3 s and its check 22 ms, against 8 ms for the base set's check.

## What the bound is worth

Theorem E puts no value on attacks against $h$, so it gives no security level by itself. To choose widths, we put in the values that would hold for an ideal hash. This is a heuristic, since no circuit can compute such a hash.

We try four *hash bounds*. For a program of time $t$ and a truncation to $j$ bits, all four take a collision probability of order $t^3 2^{-j}$. They differ mainly in the collapsing gap.

- **R** takes $t^{1.5}2^{-j/2}$. [Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the gap against a random function by $1251\,t^32^{-j}$. R is a cautious value, which that bound implies whenever $t^32^{-j}\le 2^{-20.6}$.
- **Y** is our own bound for a random function, of order $t^3 2^{-j}$ (Lemma Y, in Section S3 of [the supplement on the clock](quantum-ledger-reductions-segments.md)).
- **M** is Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md), for a sponge on an ideal permutation that can be called in both directions. At our sizes it has the same order as Y.
- **M₂** is M with time counted more cautiously, at two calls per unit.

The programs rerun the whole ledger, so their time includes the honest parties' work. We take a full chain of $2^{38}$ transactions, eight or more to a block proof, and allow $2^{26}$ steps for each. A step is one call of the permutation, or the 1,875 operations on 64-bit words that such a call takes. The reduction also has work of its own, and we allow $2^{70}$ steps for reading all the wallet proofs out of the block proofs. [The counts](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/) for W are $2^{24.6}$ and $2^{62.3}$ (Section S20).

For each entry below, [a script](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py) searches for the reduction's free parameters that make the bound smallest. Rows 1 and 2 are for part (b) without $\varepsilon_u$, so they also bound the events of part (a). Row 3 is for those three events alone.

| Hash bound | $\log_2 q$ at which the bound is 1/2 | at $2^{-10}$ | at $2^{-20}$ | Least value of the bound |
| --- | --- | --- | --- | --- |
| 1. R | 63.3 | 56.0 | 44.3 | $2^{-32.9}$ |
| 2. Worst of Y, M and M₂ | 63.3 | 58.5 | 52.2 | $2^{-31.3}$ |
| 3. Worst of all four, with pins | 62.9 | 55.8 | 44.3 | $2^{-29.8}$ |

Rows 1 and 2 agree at 1/2 because the term for luck makes up most of the bound there. With the parameters fixed at the choice of Section S13, both would reach 1/2 a little earlier, at $2^{63.1}$ and $2^{63.2}$. At the other end the bound stops falling, because reading the block proofs and searching for keys cost the same however few queries the attacker makes. In row 2, most of what remains is the probability that a program which runs as long as that reading finds a collision in the 254-bit nullifiers and transaction ids.

Rows 1 and 2 use the search in step 3, except for the last two entries of row 1. Those need the read, since with the search that row stops at $2^{-19.8}$.

These figures say what the proof guarantees, and are not the costs of attacks. For comparison, Grover's search for one 128-bit key takes $(\pi/4)2^{64}$ queries. It [succeeds](../../code/quantum-proofs/flat-ledger-quantum-variants/key_search.py) with probability 1/2, $2^{-10}$ and $2^{-20}$ after $2^{62.7}$, $2^{58.0}$ and $2^{53.0}$ queries. So row 2 stays within a bit of it throughout, while row 1 falls short by 2 bits at $2^{-10}$ and by 8.7 at $2^{-20}$. NIST's first call for proposals prices that search in gates, as $2^{170}$ divided by the permitted circuit depth, and [Jaques, Naehrig, Roetteler and Virdia](https://eprint.iacr.org/2019/1146) refine the estimate. Our figures count queries, so they do not place the design in a NIST category.

### How much the honest work matters

The figure at 1/2 moves slowly with the cost of a step. Let a step cost 8 or 64 times what we charge. Then row 1 reaches 1/2 at $2^{62.4}$ or $2^{60.3}$ queries. The least value is more sensitive: on the worst hash bound, with the read, it rises to $2^{-22}$ or $2^{-13}$.

The work that we left out matters more. Beside $2^{60}$ queries, row 1 has room for about $2^{70}$ further classical steps before it passes 1/2. Wallets' scans, which try to decrypt every payment, are such work. So is mining, which the game grants for free, if the run contains the miners. Neither queries the oracles, so they add only to the programs' time. To scan the full chain, a wallet takes $2^{47}$ steps for one address and $2^{53}$ for 64. On the worst hash bound, [we compute](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/bounds.py) the following.

| Further work | Steps | $\log_2 q$ at which the bound is 1/2 |
| --- | --- | --- |
| None | 0 | 63.3 |
| A million wallets, with 1 or 64 addresses each | $2^{67}$ or $2^{73}$ | 62.4 or 57.5 |
| A billion wallets, likewise | $2^{77}$ or $2^{83}$ | 53.5, or vacuous |
| Eighty years of Equihash, the full chain's life, at $10^6$ or $10^8$ solutions a second | $2^{70}$ or $2^{77}$ | 60.6 or 54.1 |

The bound becomes vacuous near $2^{80}$ further steps, which mining reaches at about $10^9$ solutions a second. But a failed try at mining leaves no trace. If the proof of work is a third random oracle, miners draw a uniform 256-bit nonce afresh for each try, and the rule on difficulty bounds the blocks that they can be led to find on all forks, the programs can skip those tries. At $2^{64}$ tries and $2^{63}$ queries to that oracle, this adds a term of about $2^{-32}$. This is Claim (mining), in Section S3 of [the supplement on the clock](quantum-ledger-reductions-segments.md).

Little of a scan's time goes into calls of $h$, none of mining's does, and against an ideal hash only the calls matter. Section S18 of [the supplement on memos](quantum-ledger-reductions-memos.md) counts them by purpose, at one unit each. [By that count](../../code/quantum-proofs/flat-ledger-quantum-variants/other_work.py), on the worst of R, Y and M, a billion wallets leave $2^{62.5}$ queries if each scans for one address, and $2^{58.2}$ if each scans for 64. This count says nothing about a fixed hash, against which we can only measure a program by its time.

The attacker's own computation is further work too, since we charge it one step for each query and nothing more. So the figures do not cover an attacker who adds about $2^{80}$ classical steps during the run to even a few quantum queries. Against a wholly classical attacker, the bound on the events of part (a) holds for far more work (Appendix B).

## Privacy

The flat design's classical privacy theorem says that an attacker's view can be simulated from a stated leak, which an informal list of seven items illustrates. [The page on privacy](quantum-ledger-privacy.md) extends it to quantum attackers in two ways. It proves the first extension for the unchanged design, and sketches the second. For W's formats both are sketches, and so is [the proof's last step](../zero-knowledge/privacy-theorem-last-step.md), which matches its final game with the simulation.

The first extension covers an observer who records the chain and the relayed proofs, and turns quantum only after everyone has acted. The second covers an attacker who is quantum throughout and calls wallets classically. It needs the key or pins, because it has to rule out forged payments. So it inherits the terms and hypotheses of the safety bound, including the signature scheme, the quantum memory and, with the key, the leveraging.

Both need wallets that validate the chain, and disclosures that are fixed in advance. The channels to devices and provers, and those that carry addresses, must not be recorded. Unlike safety, privacy makes an assumption about $h$: under a secret prefix it must be pseudorandom to quantum programs, as must the KEM and the memo's cipher. Those notions are for one key, and our reductions lose factors for the numbers of keys and memos. With the prototype's 16-byte tags, the loss for memos leaves the bound above 1 on a full chain (Section 4 of the page on privacy).

W also binds each memo to its payment (Section S17 of [the supplement on memos](quantum-ledger-reductions-memos.md)). In the flat design, whoever is told a note, or proves its payment, can replay its memo in another payment. That is one of the design's seven listed leaks, and we sketch why the binding removes most of it. Two kinds of replay remain. A memo can be reused in an altered copy of a *deposit*, a payment funded only from the transparent pool. And whoever proves a payment can fund a look-alike of its change note, which the owner's wallet accepts with probability $2^{-56}$ per posted transaction, the chance of guessing a 7-byte pad. The binding alters what devices compute, and the argument needs honest payers, unshared viewing keys, a safe channel for addresses and unpredictable KEM keys.

## Where it stops

These variants keep the flat design's limits. Uploads are large, and there is no merging of proofs, no service to bring a wallet's proofs up to date, no light wallet, and no [signing and proving in either order](../../goals.md#r6). Theorem E does not cover devices that approve with a proof in place of a signature. The figures for the bound are for two inputs, and say nothing of theft, lost outputs or freezing, since we put no value on $\varepsilon_u$.

With the signer that we price, no assumption on its security can make that term small. SLH-DSA-128f has a 128-bit secret seed, and a signature lets one call of its hash test a guess at it. The forger runs the whole ledger, which we allow $2^{64}$ steps on the full chain however small $q$ is. That is the time of $2^{63}$ calls of SHAKE, which has twice the rounds of $h$. With these, Grover's search [finds](../../code/quantum-proofs/flat-ledger-quantum-variants/key_search.py) such a seed with probability 0.71. So, valued by time, part (b) says nothing there. For small $q$ this is a weakness of the reduction, and not an attack. On a chain of $2^{34}$ transactions the same search succeeds with probability $2^{-8}$, which the bound multiplies by the number of accounts. A 192-bit seed would lower this value to about $2^{-64}$ per account on the full chain, but W's sizes are not for such a signer.

The KEM's term has a limit too. At $2^{63}$ queries it is about $2^{-36.8}$ per address with ML-KEM-768 (Section S13), and so reaches 1/2 at $2^{35.8}$ addresses.

Three questions stand out.

- What value should the collapsing gap of a fixed hash be given? A collision can be exhibited, but a gap cannot, and nobody can run these programs.
- Can wallets' scans be removed from the programs' running time?
- Can rewinding extract several witnesses from a quantum attacker here, so that neither the key nor pins are needed? [Lombardi, Ma and Spooner](https://eprint.iacr.org/2021/1543) extract while preserving the prover's state, from collapsing hashes alone. Their result is asymptotic, in expected time and for interactive arguments of four messages, and their prover too commits to its witness beside the proof.

## Appendix A. Bytes beside Tachyon

The figures for [Tachyon](../../01-tachyon.md) are [our estimates](../../code/shared/tachyon-sizes/). Both columns are for a payment with two inputs, a payee and change, before memos.

| | Tachyon | W, at year 20 |
| --- | --- | --- |
| On-chain bytes, at 910 per block | 0.77 kB, merged | 0.87 kB |
| The same, at 75 per block | 0.99 kB, merged | 2.4 kB |
| Upload | about 7.0 kB, merged or not; unmerged, all of it stays on chain | 366 kB |

So in full blocks W comes within about 0.1 kB of Tachyon on chain. A block of 910 is close to W's best case, because the payments share the block proof. If block sizes vary around that mean, [we compute](../../code/quantum-proofs/quantum-ledger-reductions/readings/varying_fill.py) 947–949 bytes per payment.

W also requires a memo for the payee. With ML-KEM-768 it takes 1,168 bytes, for a total of 2.0 kB at 910 per block. A third input or a second payee needs the circuit for four inputs and four outputs. At year 20, [we compute](../../code/quantum-proofs/flat-ledger-quantum-variants/larger_payments.py) that such a payment uploads 438 kB and leaves 1,066 bytes on chain, or 4.6 kB with its three memos.

## Appendix B. Other figures, the prototype and Lean

**Classical attackers.** The flat design's classical theorem also holds for W. With ideal oracles, and with $h$ valued by Claim 1 of [TurboSHAKE's designers](https://eprint.iacr.org/2023/342), its bound on inflation, double spends and altered payments [reaches 1/2](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py) at $2^{120}$ work, against $2^{112}$ for the base set.

**Many approvals.** The signature scheme allows $2^{64}$ signatures per key, but that many approvals would not fit in the $2^{70}$ steps that row 1 has to spare. Counting hash calls by purpose, as in Section S18, does better. Take $2^{64}$ approvals in all, over every account, with no scans. For a random function that the signature scheme and the KEM do not call, part (b) without $\varepsilon_u$ still [reaches 1/2](../../code/quantum-proofs/flat-ledger-quantum-variants/other_work.py) only at $2^{63.3}$ queries. For the sponge, where the calls of the prototype's signer count too, that falls to $2^{56.0}$, and part (a) reaches 1/2 at $2^{62.1}$.

**The prototype** runs set W for two inputs, with SLH-DSA signatures and epochs of 16 blocks. It consists of [wallets and validators](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/) and [a block prover](../../code/shared/keccak-block-proof/). Section S21 of [the supplement on set W](quantum-ledger-reductions-set.md) lists where it departs from the theorem. Two departures bear on the results here.

- Its oracles are real hashes, among them BLAKE3 under public keys, and [we assume](../systems/hash-modes.md) that such calls act as a random oracle. [A chain of one-block BLAKE2b calls](chained-blake2b-oracles.md) can replace them at no cost in bytes, and adds 56 ms to a wallet's proof. Its analysis down to the cipher is classical.
- Its circuits are tested, while Theorem E takes their correctness as a hypothesis. In the tests, the block's circuit and the relay's check differ only in a field that the circuit ignores and that no parsed transaction fills.

**Lean** proves [the bounds on the first three events](../../lean/quantum-proofs/quantum-ledger-reductions), with pins (`supply_bound_sys`, for the six-round proof at the base set's sizes) and with the key (`win_bound_sys`, for any wallet proof with round-by-round knowledge soundness). It takes as hypotheses the block proof's soundness, correct circuits, a true log of queries, the query budgets, conditions on the free parameters and bounds on the programs' success. With pins, the block proof's claim must also say that the reader of earlier ports, the public inputs that stay off chain, agrees with the reader of bodies. Its events count only runs in which the transparent pool is sound, approvals pass the device's tests and the openings that the attacker names are in range. Its parsers, readers and encryption under the key are arbitrary functions, so those bounds are plausible only when these are efficient and read the run alone. It does not model time. Our instances of these hypotheses are toys, with no real block proof and circuits that test a few bits.

Separately, Lean proves soundness and zero knowledge for [the seven-round interactive proof](../../lean/quantum-proofs/quantum-ledger-reductions-set), with its coding step and, at W's sizes, errors below $2^{-109}$ before grinding. Under the hypotheses above it proves Theorem E(a) for W's wallet proof, with either method of step 3, the search or the read (`safety`, `safety_read`), and with the key's layout as a further hypothesis for the read. The proof covers types up to the largest (16 inputs, 1,022 past epochs), with the flat ledger's notes, commitments of any width from 64 to 488 bits and short keys, and without W's memos. W's block proof and Theorem E(b) are on paper. Lean also proves the main parts of [the sponge bound](../../lean/quantum-proofs/sponge-collapsing-bound).
