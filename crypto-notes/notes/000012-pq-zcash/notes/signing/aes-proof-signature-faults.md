# The AES proof signature under faults and inside a recursive proof

This page continues [our signature from AES-256](aes-proof-signature.md), which we call the main page. The proofs there are about a signer that computes correctly and a verifier that runs outside any circuit. In a shielded ledger we can count on neither. The signer is a small device that someone may glitch, and the verifier may run inside another proof.

Section S3 is about faults. A single fault can make our signer give up its key. The usual remedy is to compute twice and refuse to answer on a mismatch, but then the refusals leak the key. A device can instead recompute silently and hide the delay, and we sketch a proof that this withstands one fault per run. The proof is in a model of the device that our firmware does not meet, and two equal faults can still give the key.

Section S4 puts the verifier in a circuit. A check there takes 235 hash calls (compressions), against 1,663 for the *hash signer*, [our 29 kB variant](recursive-hash-signer.md) of the SPHINCS+C scheme of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778). Section S5 says what changes when the AES signature replaces the hash signer in [the recursive design](../systems/recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge. The design's four main results carry over, if we assume that what the circuit accepts as a signature is unforgeable with the real hash and faultless devices, and that the design's other assumptions hold for the new circuits and devices, extraction among them in a wider form.

## The signature in brief

The secret key is an AES-256 key $z$, derived from a seed. The public key $pk=F(z)$ is the encryption of two fixed blocks, and a signature $\sigma$ is a proof of knowledge of $z$. There are two parameter sets, *short* (7.1 kB) and *fast* (7.8 kB).

The signer writes the intermediate values of the encryptions in a matrix $\mathsf{t}$, and extends each *row* with random coefficients to make a polynomial of degree at most $d$. It evaluates the rows at $N$ positions and commits to the $N$ *columns* of values with a Merkle tree. It then answers a series of challenges, drawn from a hash chain over the transcript. For some of them it must *grind*, that is, search for the least nonce that makes the hash pass a test. The last challenge is a set $J$ of $\ell$ columns to open.

All this runs on a *device*, which holds the seed and asks the user to approve each request from an untrusted *host*. The device keeps no state. Its random choices, the *tape*, are expanded from a keyed hash $tk$ of the signer's inputs. These include the message $m$, the name $bid$ of the firmware build, and a string $aux$ that holds a digest of the request and any *noise* from a random generator. The parameter set is named by $par$, and the public constant $gid$ is a digest of its parameters and the network's identifier. Every leaf of the tree is hashed with $sid$, a digest of $(gid,pk,m)$.

Unless we name another page, plain section and theorem numbers refer to the main page. Its Theorem 3 bounds the advantage of a forger who makes $Q$ queries to a random oracle and $q$ signing queries:

```math
\mathrm{Adv}\le\mathrm{Adv}^{\mathrm{ow}}+Q\varepsilon+\delta_{\mathrm{col}}+\delta_{\mathrm{sim}}.
```

The four terms pay for inverting $F$, for a lucky challenge (the event Luck), for a hash collision (the event Col), and for simulating the signer without its key (Game 2). A *point* is an input of the oracle together with an *address* that names its role, and $`n_S<2^{15}`$ bounds the expected number of points in one signing.

The oracle has two instantiations. In *suite C* a point is one BLAKE3 compression keyed by data, and in [*suite P*](aes-proof-signature-blake3.md) it is a whole call of plain BLAKE3. We [assume](../systems/hash-modes.md) that these act as random oracles. This page is about suite C unless it says otherwise, and its proofs cover classical attackers.

## S3. Faults

### Two ways to lose the key

The rows hide the key as a random line hides its slope. One point on the line says nothing about the slope, and two points give it away. In the short set a row has degree at most 22. A signature opens 15 columns, which say nothing about the key. Any 23 columns determine every row, and so $z$.

So a tape must never be opened at two different sets of columns. A correct signer never does this, since it repeats a tape only by repeating the whole signature. But suppose that the noise repeats, perhaps because the device has no generator. An attacker has our device sign one request twice, and flips a bit in the Merkle tree the second time. The tape is the same, but the root has changed and so has $J$. The two signatures almost surely show at least 23 columns. We call this a *second opening*. It is the differential fault attack on deterministic signatures, which [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) demonstrate for lattice schemes, after [Poddebniak et al.](https://eprint.iacr.org/2017/1014) and others for elliptic curves. Deterministic FAEST has the same danger: two counters for one message open one tree twice, as [note 000011](../../../000011-bitcoin-upgrade/17-faest-pitfalls.md#a-deterministic-signer-must-take-the-least-counter) shows, and [note 000006](../../../000006-faest/README.md#recommendations-for-signers) has a rule against it.

Groot Bruinderink and Pessl also weigh three defenses that we take up below: computing twice, which two equal faults or a lasting one defeat; verifying before sending, which misses faults in sampling the signer's randomness; and fresh noise.

The natural defense is to compute everything twice, in two *lanes*, and to refuse if they disagree. Now the attacker forces one bit of the key to zero in one lane. If the bit was already zero, nothing has changed and the device signs. If it was one, the device refuses. Each approved run leaks this *refusal bit*, and noise is no help. This is [Clavier](https://doi.org/10.1007/978-3-540-74735-2_13)'s ineffective fault attack, which [Dobraunig et al.](https://eprint.iacr.org/2018/071) extend to imprecise faults. Against our own firmware, with fresh noise, the refusal bits of 256 approved runs gave all of $z$. Each lane also reads the seed, so the same attack aimed there would give every key derived from it.

The way out is to leave the attacker nothing to observe. When the lanes disagree, the device runs that stage again. If there is only one fault per run, it is already spent, so the rerun is right and the device sends the very signature that it would have sent anyway. We call this *schedule S*, and write S⁻ for the schedule that refuses instead.

The signature must also leave at the same moment. Our firmware for S has no timer. Under the attack above it never refused, but it replied about 19 million cycles late whenever the bit was one, and the times of 256 valid replies gave all of $z$. So in schedule S the device always waits as long as a rerun would take.

These experiments and those below use the fast set on an emulated Cortex-M4. [Their script and output](../../code/signing/aes-proof-signature-flat-design/faults) belong with Section S11 of [the supplement on the device](aes-proof-signature-flat-design.md). From here on, M after a number means millions of cycles.

### The model

A refusal is harmless if it depends only on public values. So we split the device's program into pieces, called *cells*, and sort them by what they can see. A *secret* cell can reach the seed or the scratch memory, which includes the registers and the stack. A *public* cell cannot reach the seed, and reaches scratch memory only once it has been wiped. A run is a list of cells, started in turn by a *supervisor*. We aim to repair every fault in a secret cell, while a fault in a public cell may end in a refusal.

The *public words* of a run are the request, $aux$, $bid$, $pk$, $\sigma$, the whole columns on $J$, the final digests of all leaves, the nodes of the tree and the states of the hash chain. If a nonce search gives up, they are the words of the run up to there. Theorem 3 still holds if a signing query returns all of them, since Game 2 produces them without the key, and the intermediate digests inside unopened leaves stay unseen. A value is *true* if it is as in the run without faults.

The host sees the bytes sent, the refusals and their times, and it resets the device and replays requests at will. It may cause *one fault per run*, of one of three kinds:

- One cell is replaced by any program with the same read and write sets. Its oracle queries count in $Q$, as do those that honest cells make on false words.
- One stored word changes.
- The supervisor runs honest cells in any order.

The model trusts the following.

1. Each cell keeps to its read and write sets. Only the cell Load receives from the host, and only the cell Out sends.
2. A timer ends each cell at its time bound, even if it has crashed. It starts the second cell exactly at the bound of the first, faulted or not. After the approval no honest cell reaches its bound, whatever the challenges and even on false inputs. No cell resets, locks or hangs anything that later cells use.
3. The supervisor fails only in the way stated.
4. The screen works, and so does the cell Draw, which shows the request. An approval is a new press of the button, counted once a fixed reading time has passed since Draw. Only an approval sets the *latch*, which keeps the time of the first one, and Draw and a reset clear it. Nothing of a signing shows before its approval, or else refusals could spell out an unapproved signature.
5. The time of an honest cell depends on public words only. The comparisons ($\mathsf{K}$ and $\mathrm{sel}$ below) take fixed time.
6. Code, tables and the stored seed are intact, and none of them lies in shared RAM. A changed word raises no trap or reset.
7. There is a *flag* that a reset and Out clear. The schedule uses it to record that memory has been wiped since.

The model leaves out power, electromagnetic and cache side channels, and faults in the supervisor's own words, the fault handlers and the memory protection unit. It also leaves out the boot code and the trusted code behind the screen and the button (item 4), where one fault can sign a message that was never shown.

### Schedule S

Signing is cut into stages. Stage $P$ records the approval, and $I$ hashes the firmware to get $bid$. Stages $T_1,\ldots,T_n$ build the tree, in $n$ parts so that a rerun is short. Then $G$ grinds for the first challenge, $M$ computes the proof's messages, and $J$ grinds for the last challenge. We call $G$ and $J$ the *long searches*; the short ones lie inside $M$. Finally $O$ opens the columns.

Every stage but $O$ leaves its result in two *slots*, $a$ and $b$, written by different cells. A later cell reads the stage through $\mathrm{sel}$, which returns $a$ if $a=b$ and otherwise *blank*, the value of a wiped word. So one spoiled slot can stop a run, but cannot feed a false challenge to a secret cell.

A public stage is simply computed twice. In a secret stage, lane A writes a digest of its result to slot $a$. Lane B writes the result itself to a buffer, and a public cell $\mathsf{K}$ hashes the buffer into slot $b$. The comparison thus covers the very bytes that will be used or sent. The opening $O$ needs only one lane, since $\mathsf{K}$ can check it against the root.

Between cells the device keeps the flag, the slots, the buffers $B_1,\ldots,B_n,B_M,B_O$, the record $D$ of what Draw showed, the *rerun bits* that $\mathsf{K}$ sets, and the verdicts of self-tests. It also keeps three copies each of the request $X$ (with $par$ and $m$), the noise $A$ and the seed $S$, which cells read by bitwise majority. Copies, slots and buffers carry a tag, written last, and the majority includes the tags. These letters are local to this section.

The table and the rules after it are the whole schedule. Besides the words listed, secret cells use scratch memory, and public cells use a work area of their own.

| | Cell | Kind | Reads | Writes | Action |
| --- | --- | --- | --- | --- | --- |
| 1 | Wipe | secret | RAM | RAM | Zero everything. |
| 2 | Wipe | public | RAM | RAM, flag | Zero everything, then set the flag. |
| 3 | Load | public | input, $X$ | copies of $X$ | Receive the whole request. Copy it if $X$ is blank and time remains. |
| 4 | Draw | trusted | $X$ | screen, $D$, latch | Clear the latch, show $X$, and keep its digest and the time. |
| 5 | Approval, twice | public | $X,D$, latch | $P.a$, then $P.b$ | If approved, and the digest of $X$ is the one in $D$, write it with the time of approval. |
| 6 | Noise | public | generator, $A$ | copies of $A$ | Draw all the noise. Copy it if $A$ is blank and time remains. |
| 7 | Fetch, three times | secret | stored seed | one copy of $S$ each | Copy the seed. |
| 8 | Build name, twice | public | code | $I.a$, then $I.b$ | Compute $bid$. |
| 9 | Lanes A and B of $T_i$ | secret | $`S,A,I,T_{i-1}`$ | $T_i.a$, then $B_i$ | Lane A writes $pk$ and the state of the root's hash after part $i$. Lane B writes $pk$ and one layer of that part's nodes. |
| 10 | $\mathsf{K}$ | public | $`B_i,T_{i-1},T_i.a`$ | $T_i.b$, rerun bit | Compute lane A's value from $B_i$. |
| 11 | Search, twice | public | $T_n$ | $G.a$, then $G.b$ | Find the first challenge's point, with its nonce. |
| 12 | Lanes A and B of $M$ | secret | $S,A,I,G$ | $M.a$, then $B_M$ | Lane A writes the last challenge's point, without its nonce. Lane B writes the messages and the short nonces. |
| 13 | $\mathsf{K}$ | public | $B_M,G,M.a$ | $M.b$, rerun bit | Compute lane A's value from $B_M$. |
| 14 | Search, twice | public | $M$ | $J.a$, then $J.b$ | Find the last nonce and the positions. |
| 15 | $O$ | secret | $S,A,I,J,B_i$ | $B_O$ | Write the whole columns and their Merkle siblings, padded with zeros. |
| 16 | $\mathsf{K}$ | public | $B_O,T_n,J$ | rerun bit | Check the root, and that the padding is zero. |
| 17 | Out | public | $X,D,P,B_M,B_O,T_n,G,M,J$, verdicts | output, flag | Clear the flag, redo the checks of cells 13 and 16, and send or refuse. |

There are two wipes because a reset can leave the last run's secrets in memory. If the first wipe is faulted, the second still erases them. If the second is faulted, it sees only zeros.

1. **Guards.** Without the flag, cells 3 to 17 do nothing and the supervisor reads no rerun bit. Cells 6 to 16 also read $X$ and $P$. Unless $P$ holds the digest of $X$ and $par$ is listed in a table in the code, they blank their outputs as in rule 2 and end, and Out refuses.
2. **Blanks.** Cells 4, 5 and 8 to 16 first blank the record $D$, slot, buffer or bit that they write. On a blank input they end at once, and cells 10, 13 and 16 then set their bit. ($T_0$ is empty, which is not blank.) Only cells 1 and 2 blank a copy of $X$ or $A$. No cell reads a working word that it has not written.
3. **Lanes.** Each lane derives $pk$, $sid$ and the tape for itself. Each of cells 7, 9, 12 and 15 is followed by a secret cell that wipes scratch memory and registers.
4. **Reruns.** Cells 10 and 13 set their bit unless the slots are equal and not blank, and cell 16 unless its check holds. On the bit, the supervisor runs cells 9 and 10 (for that $i$), 12 and 13, or 15 once more. Out never reads these bits.
5. **Searches.** Every search stops after a fixed number of tries. It then writes the slot value "exhausted", which later cells read as blank. So an exhausted $M$ is rerun without any fault, in the time allowed for the last search, which goes unused (78M against the 18M needed, in the fast set).
6. **Timing.** Every exit passes through Out. Let $t_0$ be the time in $P$, and let $`t_{\mathrm{max}}`$ be the sum of the bounds of the cells after Draw, other than the long searches, plus the longest rerun. Out sends at $`t_0+t_{\mathrm{max}}`$ plus a delay computed from the nonces of the long searches. It refuses at the time given by the same formula with both nonces at their limits, or at $`t_{\mathrm{max}}`$ after Draw if there was no approval. It learns the times, and whether there was an approval, from $D$ and $P$ only.
7. **Self-tests.** Test cells may stand after cells 13 and 16. A secret cell first wipes scratch memory and the copies of $S$, and cell 7 runs again afterwards. Each test is public, and blanks and then writes a verdict, which Out requires. It reaches just one region: a slot, a buffer or a copy of $X$ or $A$, which it restores, or else the wiped scratch memory or a wiped copy of $S$, which it leaves blank.

Schedule S⁻ has no reruns. Unequal slots read as blank, so the later cells end at once, and Out refuses at the time given by rule 6. It may also run the cells in a *second order*: the tree, then $G$ and $M$, then $G$ and $M$ again, then $J$ twice, and last the tree again. There each $M$ follows its own search under the first root. The second tree writes the second root and $B_O$, and Out requires equal roots.

### One fault shows nothing new

Theorems A, C and D are the complete statements of Claim 1(a), (b) and (c) on the main page. Given a point whose digest an honest signing uses, a *near miss* is some other point with that address and digest, found among the $Q$ queries or among the points whose digests another signing uses. A signing uses one digest at each address. So, as in the count for $`\delta_{\mathrm{col}}`$, a signing paired with a query or with another signing costs at most $n_S2^{-256}$, and in the real game all such pairs cost at most

```math
\delta_{\mathrm{f}}=n_Sq(2Q+q)/2^{257}.
```

This count takes a signing's point to be new when the signing first hashes it. The point may instead be among the $Q$ queries already: the host can hash $sid$ for many messages before it asks for one, and a faulted secret cell can hash the leaves of a later run. A near miss between two of the $Q$ queries costs $Q^2/2^{257}$ more, so a near miss is queried with probability at most $`\delta_{\mathrm{f}}+Q^2/2^{257}=\delta_{\mathrm{col}}`$. The bounds on forgery below do not pay the extra term. Their $`\delta_{\mathrm{col}}`$ already counts each pair of the $Q$ queries once: between two queries that the reduction makes, a near miss is a case of Col, and the proof of Theorem 3 spends nothing on the other pairs.

**Theorem A (one fault per run, sketch).** Take the model above, and suppose that no near miss is queried. Then the host's view of a run of S can be computed from the fault and the public words, with queries to the oracle and in the time of one run. A run whose request was not approved shows only its inputs, or public words of an earlier approved run. So the bound of Theorem 3 holds with $`\delta_{\mathrm{f}}`$ added, each approval counted as a signing query, and the time of the runs added to $t'$. This needs no noise and no state, and allows any number of runs. In S⁻, in either order, the view is such a function, or one of two views that the public words fix: $\sigma$ at its time, or a refusal at its time.

*Proof sketch.* Suppose that a secret cell is faulted. All other cells are honest, and the earlier stages are true. If the fault is in lane A then the buffer is true, and if it is in lane B then slot $a$ is true. So either the slots agree, and both they and the buffer are true, or the rerun rewrites them. The same goes for $O$: walking down from the root, the first false value would give a near miss, since addresses fix places in the tree. The rerun is honest, since the fault is spent; the one rerun that needs no fault, in rule 5, is in a run that refuses anyway. The rerun fits in $`t_{\mathrm{max}}`$ and the searches run on true states, so $\sigma$ leaves on time. A faulted wipe or fetch leaves words that are rewritten or outvoted.

Suppose that a public cell or a stored word is faulted. The cell reads true words. Outside Load, Noise and the second Wipe, the fault spoils one slot, one copy or a buffer. No secret cell trusts a buffer ($O$ only copies nodes from one), and Out checks the buffers again. So $\mathrm{sel}$ is always true or blank, the lanes write only true words, and whatever happens depends on public words. Those three cells can set more words. But by rule 2 and cell 7 every word other than the copies of $X$ and $A$ is rewritten before it is read, so the run is an honest one on another $aux$, or on another request, which Draw then shows. Both slots of $P$ are always rewritten, at least one of them honestly.

Suppose that the supervisor is faulted. Thanks to the flag, every word that is used is blank or was written by an honest cell since the last Wipe, for a single $X$ and $A$. Only a slot $b$ can then be false, and $\mathrm{sel}$ never returns anything but $a$ or blank.

In all three cases the view is computed without the seed. After a fault in a secret cell it is that of the run without faults, so we need not run that cell or make its queries. Otherwise we run the public cells, faulted or not, and let the lanes write true words.

For S⁻ in the first order, only the first case changes. If the slots agree and $B_O$ passes, all is true and $\sigma$ leaves on time. If not, Out refuses, at a time that it reads from $D$ and $P$. In the second order a false word can reach a secret cell, so we argue from Out. If Out is the faulted cell, all that it reads is true and public. So let it be honest. Each of the first root, the two results of $G$ and $M$, the two of $J$ and the second tree is written by cells of its own. A fault in the second tree, or in one pass of $G$, $M$ or $J$, leaves the other copy true, and Out sends only if the two agree and the buffers hash to them. A fault in the first tree leaves a root that is true, or that differs from the second root. A changed word acts like a fault in the cell that wrote it, and honest cells in any order write only true or blank words, slots $b$ apart. So Out sends $\sigma$ or refuses. What the lanes wrote for false challenges is read only by honest cells, whose times the refusal hides, and the next run starts with two wipes. ∎

Such arguments go wrong in the details, so we also wrote S as [an executable model](../../code/signing/aes-proof-signature-faults/machine), with symbolic hashes, $n=2$ and a finite menu of behaviors for each faulted cell. It finds no leak in 148,483 single faults, nor in a sample of 647,118 cases that fault one run and then the start of the next. It covers all orders of cells by an invariant. It does find a violation in each of nine variants that drop one rule. For instance, if Out reads the rerun bit of cell 16, a fault in $O$ causes a refusal again. The executable model is for S only.

[Lean](../../lean/signing/aes-signature-residue-tail) checks what Out sends, for any $n$, in a symbolic model without time or secrecy. Starting with the flag clear, and after honest cells in any order, Out sends the true signature of an approved request or refuses (`Fault.any_order`), even if one fixed slot of each stage may be overwritten (`spoiled`). In the scheduled order, after the wipes, for an approved request and with no search exhausted, it sends that signature whatever one lane of each secret stage writes (`lanes_hidden`).

Our firmware for S and S⁻ has no timer, flag or memory protection between cells, so Theorem A does not apply to it. Section 7 of [the page on the residue tail](aes-signature-residue-tail.md) describes a guarded firmware that comes closer. It too misses the model: after one approved request, a glitch at reset makes it send its seed.

### The cost

Schedule S does more work than S⁻, mainly because it opens the columns in a stage of its own and derives the tape again for every part of the tree. It then waits for the time of a rerun. [We compute](../../code/signing/aes-proof-signature-faults/cost) the mean costs below from the emulated time of each stage. In the short set, one tree takes 26.9M, the messages 8.9M, the two long searches 6.5M and the opening 4.9M. In the fast set they take 8.6M, 9.2M, 1.4M and 5.4M. Deriving the tape adds 0.8M to each of the $2n$ tree cells, the wipes and checks take 1.1M in all, and each hash of the firmware takes 0.7M.

| Millions of cycles | Short, $n=3$ | Fast, $n=1$ |
| --- | --- | --- |
| Work in S⁻, in its second order | 88 | 42 |
| Work in S | 97 | 48 |
| Time until S replies, at least | 117 | 67 |
| The same, with the self-tests described below | 132 | 83 |
| Time until S refuses, with self-tests | 478 | 159 |

The times leave out the bounds of cell 5, which $`t_{\mathrm{max}}`$ counts. All these figures are for the signer alone, without a wallet around it. There S uses 4.4 kB more RAM than S⁻ in the short set, and 2.1 kB more in the fast set.

Waiting hides a rerun from the host's clock, but not from the supply current, which an attacker who glitches the device may well measure. Against that attacker the device would always run a third lane, made of one spare part of the tree, a third $M$ and a second $O$, and use its result only after a mismatch. The same script gives 120M for the short set ($n=4$) and 69M for the fast set ($n=2$), without the self-tests. This defense is a heuristic. It assumes that the current shows neither which part is the spare nor how a faulted cell behaved, and a crash would show.

### Why less will not do

**Proposition B (limits of cheaper defenses).** Consider our signer, with either parameter set. Call a fault *crude* if all that we ask of it is to make the lanes disagree.

- (i) If $aux$ repeats and some hash call of the tree is made only once, then one fault and a replay give $z$ with high probability.
- (ii) If $aux$ repeats, then replays reveal every bit of the computation whose zeroing is visible to the host, so these bits must be jointly simulable. In particular, splitting the key into $`n_{\mathrm{sh}}`$ shares, with masks derived from the request, only raises the cost of the refusal attack to $`256n_{\mathrm{sh}}`$ runs.
- (iii) Let the device rerun up to $`n_{\mathrm{re}}`$ times and then refuse. Then $`n_{\mathrm{re}}`$ crude faults and one zeroed bit bring back the refusal bit. If $aux$ repeats, two equal faults can give a second opening.

*Proof.* (i) Flip a bit of that call's output. The device releases the honest signature for an oracle that differs at one point, which has the same tape and a new $J$. It is often even valid, since a verifier repeats few of the tree's calls. With the unfaulted signature it shows $d+1$ columns, unless the two openings share more than $2\ell-d-1$ positions.

(ii) Every replay computes the same bits, masks included, so zeroing one bit in each replay reads them all. They need not be key bits to matter: a bit of an unopened column is an affine equation on its row.

(iii) The crude faults use up the reruns, and the zeroed bit decides the last comparison. The flip of (i), made in both lanes, passes their comparison. ∎

So every hash call of the tree is needed twice. These calls are 13M of the short set's 27M per tree (Section S11 of [the supplement on the device](aes-proof-signature-flat-design.md#where-the-cycles-and-the-memory-go)), and we double the rest too. Part (ii) is why S lets only faults on public words cause a refusal. In the other direction, we expect $`n_{\mathrm{re}}`$ reruns to withstand $`n_{\mathrm{re}}`$ faults in the lanes unless two false results agree, since one attempt is then left clean.

Schedule S does the job of majority voting, but does the extra computation only after a mismatch. An extra crude fault is also how [Dobraunig et al.](https://eprint.iacr.org/2018/071) defeat voting. [Breier, Khairallah, Hou and Liu](https://eprint.iacr.org/2019/515) and [Rezaei Shahmirzadi, Rasoolzadeh and Moradi](https://eprint.iacr.org/2019/1369) correct faults with codes instead. [Gennaro et al.](https://doi.org/10.1007/978-3-540-24638-1_15) show that a device with a fixed key cannot resist an attacker who keeps setting bits of that key, unless it can self-destruct; [Faust, Mukherjee, Nielsen and Venturi](https://eprint.iacr.org/2014/173) discuss their result. Our model excludes that attacker by trusting the stored seed and allowing one fault per run. Masking this signer against many crude faults is open.

### A few refusals

In the model, S⁻ leaks at most one bit per faulted run, and a few bits need not be fatal. A reduction can simply guess which runs will refuse.

**Theorem C (refusals in S⁻, sketch).** Take the model above and schedule S⁻. Fix a set of $\mathcal{B}$ patterns of refusals, and let the forger win only if the pattern of its faulted runs lies in the set. For at most $`f_{\mathrm{r}}`$ refusals in at most $`n_{\mathrm{r}}`$ faulted runs, $`\mathcal{B}=\sum_{i\le f_{\mathrm{r}}}\binom{n_{\mathrm{r}}}{i}`$. Then the forger's advantage is at most $\mathcal{B}$ times the bound of Theorem 3, plus $`\delta_{\mathrm{f}}`$. As in Theorem A, the time of the runs is added to $t'$.

Suppose also that faulted secret cells query only points of trees and hash chains under the true $sid$ of their own run, and points that Game 2 keeps private. Then the advantage of forging on a new message is

```math
\mathrm{Adv}\le Q\varepsilon+\delta_{\mathrm{col}}+\delta_{\mathrm{f}}+\mathcal{B}\,(\mathrm{Adv}^{\mathrm{ow}}+\delta_{\mathrm{sim}}).
```

*Proof sketch.* By Theorem A, the pattern and the public words fix all the views. For the first bound, guess the whole pattern in advance, since it may steer later queries. For the second, the forgery's challenges stay uniform whatever has leaked. So the extractor inverts $F$ unless Luck, Col or a near miss occurs in the real game, where the counts are the same, as in part (b) of the Corollary to Theorem 3. That forgery has a $sid$ of its own, so by the added hypothesis the extractor needs no query of a faulted secret cell. Guess the pattern for that inverter only, and stop it at Col. ∎

The second bound leaves the terms for Luck and Col unmultiplied. Take one key and $q=2^{64}$, and assume as in Section 5 that the advantage against AES-256 as a PRP in time $t$ is at most $t/2^{256}$. Let $\mathcal{B}=2^{64}$, which allows any pattern in 64 faulted runs. The term linear in $Q$ doubles, to about $Q/2^{127}$, and the constant term from $`\delta_{\mathrm{sim}}`$ grows from $2^{-114}$ to $2^{-50}$. The first bound, which needs no hypothesis on the queries of faulted cells, has a linear term of [about $Q/2^{64}$](../../code/signing/aes-proof-signature/bounds/classical.out). At the main page's $q=2^{94}$, three refusals in $2^{20}$ faulted runs make both bounds vacuous. The device keeps no state and cannot count refusals, so only the user, who approves each run, can hold the attacker to the set of patterns.

### What fresh noise adds

Theorem A lets the attacker choose $aux$, so it covers a generator that is stuck or set by the host. A working generator adds a different protection. If every run has a new tape, then a fault that changes $J$ only moves the one opening of that tape, and does no harm. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study which faults such hedging stops in Fiat–Shamir signatures, Picnic2 among them. [Fischlin and Günther](https://eprint.iacr.org/2019/1053) do so for memory faults in a generic hedged signature. For ours, hedging stops the following faults, however many there are.

**Theorem D (fresh noise).** Let $aux$ never repeat for the same key, $bid$, $par$ and $m$. It may be known to the attacker. Let the signer have one lane, or let the faults be the same in all lanes and reruns. Allow any number of faults of two kinds:

- A final leaf digest, a node, an output of the hash chain, a nonce or the $\ell$-set $J$ is replaced by a function of earlier public words. Each is replaced at most once, before its first use. The values $sid$, $gid$ and $tk$ and the inputs are never replaced.
- A function of earlier public words is added to a column as the tree hashes it. A later stage that hashes the column again uses either that sum or the true column.

Count in $Q$ all the hash calls that faulted runs make on public words, count a run with faults of the second kind twice in $q$, and add the time of the faulted runs to $t'$. Then forgery on a triple $(par,pk,m)$ that no signing query asked for keeps the bound of Theorem 3.

*Proof.* We follow the proof of Theorem 3, and treat runs without faults as it does. In a faulted run, Game 2 draws the digests of the leaves privately, and enters the points of the leaves on the final $J$. We treat every other public point of the run ($sid$, the nodes, the root and the chain) as a query of the adversary.

*Simulation.* Each run has a fresh tape. The faults change how the challenges are chosen, but each challenge is still chosen once, as a function of the earlier messages, the leaf digests and the answers at public points. In Game 2 these digests and answers are drawn independently of the tape. Once we fix them, each challenge is a function of the earlier messages. Theorem 2 holds for any such function and any values of the challenges, a zero $\rho_i$ included, so Game 2 still runs without the key. It also knows every value added to a column, and whether a check by $\mathsf{K}$ fails. An unopened leaf is hidden by the uniform *spare* symbols in its column, and these stay uniform when a public value is added. A column may now be hashed in two forms. So a run has up to two private points at an address and two values of a type, and counting it twice pays for them in $`\delta_{\mathrm{sim}}`$ and $`\delta_{\mathrm{col}}`$.

*Collisions and luck.* A replaced value may be anything, even a state of a transcript that the adversary is building. It enters only slots of points that we count in $Q$, so Col covers it. Let Luck count only good challenge points that are among those $Q$ queries, that read back to a triple $(par,pk,m)$ not yet asked for, and that leave the doomed set. For such a triple, the tree is read under a $sid$ that no run has used, barring Col. Runs enter leaves only under their own true $sid$, and the reading erases those. So the commitment is fixed when the root first stands in a slot, as in Theorem 3, and each query costs $\varepsilon$.

*The forgery.* Its triple was never asked for, and its root's first point has its $sid$ as head. So its root is that of no run. A run without faults makes challenge points only on its own root, so all those of the forgery are among the $Q$. The transcript stays doomed and is accepted, and Theorem 1 gives a preimage of $pk$. ∎

If $aux$ is drawn afresh with $`u_{\infty}`$ bits of min-entropy, given all that came before, repeats add $`qq_K/2^{u_{\infty}+1}`$ to the bound, for at most $q_K$ runs under each key. With 256 bits, that is $2^{-129}$ for $2^{64}$ runs under one key, and [$2^{-99}$ for $2^{30}$ such keys](../../code/signing/aes-proof-signature/bounds/classical.out). Hashing the generator's 256 bits to a 256-bit noise, as in the rules below, can double the term, since different inputs may also share a digest. But one more fault per run, in Noise or Wipe, makes $aux$ repeat. Zeroing a secret word also lies outside the theorem.

### Verifying before sending

Could the device sign once and verify the result, instead of signing twice? A verifier hashes only the opened columns, so it costs far less than a second tree. And it does check everything after the tree, because a true tree leaves no freedom but the nonces.

**Lemma E (a true root fixes the signature, sketch).** Let $Q$ count all the queries of whoever makes the signature, who may hold the tape, and those of the verifier. Under the true root of one of $q$ honest signings, an accepted signature is the honest transcript for its nonces, except with probability at most $`Q\varepsilon+\delta_{\mathrm{f}}+Q^2/2^{257}`$.

*Proof sketch.* The last two terms are the pairs of $`\delta_{\mathrm{col}}`$, so they exclude Col, and near misses with it. Then each challenge reads back to a unique transcript, and the opened columns are true. The proof sends polynomials $R$ and $V$ that are checked against those columns, and a false one agrees with the true one at no more than $d$ positions. It passes only if $J$ falls among these, which is the last error of Theorem 1. For the other messages, follow the proof of Theorem 1 on the true table. Call a prefix doomed if its running claim is false, or if it holds a false $\hat{a}$ that the challenge $\theta$ has yet to test. The first false message makes the prefix doomed once its challenge is drawn, and each later challenge keeps it so, except with the errors of Theorem 1. ∎

Checking that the nonces are least costs one more round of searches. With that check, verification withholds false bytes after any faults in $G$, $M$, $J$ and $O$, so long as they lie in code that the verifier does not share. [Ateniese, Magri and Venturi](https://eprint.iacr.org/2015/517) use unique signatures against subversion in the same spirit.

Verifying before sending still leaves one lane unsafe. The refusal bit is still there, and the tape and the tree go unchecked. If a fault stops the loop that expands the tape before it finishes, rows are left lacking their random coefficients. The signature still passes verification. A row of this kind has just 8 unknowns, and the 15 or 20 columns that are opened determine them. Of 1,175 single skips in that loop, tried on [a one-lane build of our signer](../../code/signing/aes-signature-residue-tail/device/frame_faults.out), 8 exposed the whole witness from one valid reply.

### Faults that hit both lanes

A fault that lasts, such as a changed bit of flash, acts as many equal faults. If it starts in mid-run, it hits both lanes of every later stage. Here the rerun makes things worse, since the fault then reaches both lanes of the current stage too. A changed flash bit and a replay exposed secrets in [20 of 200 runs](../../code/signing/aes-proof-signature-flat-design/faults/run.out) of our firmware for S without its self-tests. We count a run if linear algebra on the opened columns recovers some secret S-box outputs.

The defense is a self-test, run *after* the lanes that it covers. Suppose that the fault lasts until a test that detects it, and spares the test, the supervisor and Out. Then the test fails whatever the secrets are, so a refusal at the fixed time shows no bit of them. Both schedules need three tests.

- **A hash of the firmware,** compared with $bid$, detects changed flash. With it and the RAM test, none of 200 such runs exposed a secret.
- **A RAM test** detects stuck bits. It writes zeros and ones in fixed time, one region per cell, after the copies of the seed are wiped.
- **A known-answer test** looks for an instruction that is skipped every time it runs. The code should be free of branches, so that the test reaches every instruction. In our firmware for S⁻, such a skip and a replay exposed secrets for 49 of 150 random instructions without this test, and for none of 150 with it.

The last test is only a heuristic, since it catches a skip only if the skip changes its one answer. Section S13 of [the supplement on plain BLAKE3](aes-proof-signature-blake3.md) shows a skip that passes the test and gives the key on a replay. In our firmware for S⁻ in suite C, [five instructions](../../code/signing/aes-proof-signature-flat-design/faults/sweeps.out), each skipped every time it runs, pass the test and make it sign another message.

It should also help to make the lanes differ. Lane B can evaluate the columns in another order, keep the rows in other places, and move its stack and hash state. If a fault changes only bits of the columns, and the bits that it reaches in the two lanes are disjoint, then equal roots mean that both lanes are true, barring a collision. Our firmware for S and S⁻ builds both trees with the same code, in the same order and the same memory.

Two aimed faults, one in each lane, can pass all of these defenses. With a replay they exposed secrets in 27 of 100 runs of our firmware for S⁻. Fresh noise stops those that Theorem D covers. A third lane that must agree would cost one more pass and stop this second opening, but it would not stop the refusal bit.

A second opening can even happen with no fault at all, if two different builds share a seed and a name $bid$. Two builds that started the last search at different nonces gave $z$ in 4 of 10 trials. With the firmware hashed into $bid$, their tapes are independent and no trial did.

### Rules for a device

Beyond the schedule, a device should follow these rules.

- **Memory protection.** A lane writes only its scratch memory and its slot or buffer. Public cells cannot read the seed or scratch memory, and only Out can send. The timer and the fault handlers go on to the next cell. Wipes cover registers, stack and peripheral buffers, and caches are flushed between cells. The checks of $\mathsf{K}$ and Out cover every byte sent. Nothing is streamed, even encrypted, and the buffers are erased after a refusal.
- **Resets.** No parity error, memory error correction, lockup or watchdog may reset the device. Hash, AES and DMA units are reset between cells.
- **Keys.** The code never compares the copies of the seed or branches on them, and never takes $pk$ from the host.
- **Searches.** A long search stops at about 28 times its mean number of tries. A short one always makes 208 tries for three ground bits, or 40 for one. Each then fails with probability about $2^{-40}$, and [one of the 12 or 11](../../code/signing/aes-proof-signature-faults/cost/schedule.out) with probability below $2^{-36}$.
- **Tests.** All three run after $M$ and before cell 14, and the firmware hash and RAM test run again just before Out. They add about 16M, most of it for the known answer.
- **Build name.** The name $bid$ is a hash of the firmware, its tables, the ROM identifiers, the limits on tries and the text of the byte format. It is computed twice, since otherwise one skipped instruction in each of two builds could make their names equal. It goes into $tk$, and never into $sid$.
- **Noise.** The noise is a hash of 256 bits from the generator, the cycle count at the approval and a nonce from the host. We ask only that it not repeat. The last two inputs help against accidental faults only.
- **Other uses of the seed.** Exporting $pk$, or checking that an address is the user's own, also reads the seed. Each such step is a secret stage, with a rerun and a fixed time. Otherwise its refusal bit could be read without any approval.
- **Long requests.** A request too long for three copies is kept once. It is hashed, to $m$ and the request's digest, into slot $a$ before it is shown and into slot $b$ after the approval.

A firmware that claims the model must also justify the trust in its supervisor. Every skipped instruction and flipped word in the supervisor, the handlers, $\mathrm{sel}$ and Out must give $\sigma$ on time, or an outcome that depends on public words only.

### Whole hash calls

In suite C, every value that passes from one compression to the next is an output of the oracle. In suite P, a hash function has a running state that is not. It is tempting to cache that state, but one cached copy would be a single word that alters both lanes. Hence this suite needs two more rules in the schedule.

8. **States.** No word kept between cells is the state of a hash function. A cell rebuilds each state from its inputs, and a changed state counts as a fault of that cell. The state after a constant first block is a trusted table; the one that absorbs $gid$ qualifies only if the network's identifier is fixed in the code.
9. **Slots hold strings.** Stage $T_i$ holds $pk$ and the top nodes of parts $1,\ldots,i$, and $T_n$ holds $pk$ and the root. Stage $G$ holds these two and the first nonce. Stage $M$ holds the whole input of the last round, which is the chain's latest digest and the last message. The digests in $D$ and $P$ are taken on inputs of one fixed length, under a domain tag of their own (`cmp`, which Section S13 only reserves). Their points count in $n_S$, and form a separate type in the collision event Col. Of the names $bid$ we ask only that they be distinct, as the build hypothesis does.

The executable model is unchanged, since its symbolic terms are these strings. The results carry over too. Take the ideal hash and the conditions (W1) to (W6) of Section S13, which proves Theorem 3 for this suite with $Q$ counted in blocks of output. The proof of Theorem D speaks only of points, their slots and the fact that leaves and roots read $sid$, so it holds as it stands, with each block that a faulted run reads at a public point counted in $Q$. The faults that it allows act on the inputs and outputs of whole calls, and not on a hash state, a place in the tree, the tape or the string from which the tape is expanded. In the sketches for Theorems A and C, rule 8 makes every word that passes between cells an input or an output of a point. By rule 9 two slots are compared as strings, and $\mathsf{K}$ reaches the true string from a false buffer only through a near miss. So these two hold as sketches, as they do for suite C.

### Comparison with the hash signer

Schedule S would fit the hash signer too, which needs it as much. An ineffective fault asks only that each lane read the secret, so it shows a bit of [that signer's seed](recursive-hash-signer.md#other-faults) as well. The two signers are alike under one fault.

They differ after two equal faults. The hash signer then uses a one-time key twice, as in the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102), and [Genêt](https://eprint.iacr.org/2023/042) shows that randomized signing does not prevent this. For our parameters, [we estimate](hash-signer-many-keys.md) that a forgery then takes at most $2^{63}$ tries in the median case, and $2^{41}$ after a third use. The AES signer loses that key $z$ outright, unless the noise is fresh and the faults are those of Theorem D. A second opening does not reveal the seed or the other keys derived from it.

## S4. The verifier inside a recursive step

The recursive design does not publish its signatures. The host proves that it has them, so the verifier must run inside a *recursive step*, a proof of fixed size that can also verify other proofs. In the design's 81 kB variant a step has room for 3,903 hash calls, enough for two checks of the hash signer. How many AES signatures can it check?

A step that does nothing else has room for 17 of the short set, in the layout below. The hashing is cheap by design, at a little over 200 calls per signature. The difficulty is the arithmetic. The ordinary verifier makes about 35,000 products of 64-bit words, many of them to compute a *weight* for each entry of the committed matrix. The weights mix the whole wiring of AES with the signature's own challenges, so they are new for every signature.

Our circuit does not compute them. The step's prover supplies the few combinations of weights that the verifier needs, as *hints*, and proves them right in 21 more rounds, which we call the *appendix*. All the signatures of a step share the challenges of these rounds. By the end their claims have merged into one, and the circuit goes through the wiring of AES just once. The device has no part in this, since anyone who holds the signatures can add an appendix.

We show that the bound of Theorem 3 still holds for this circuit, against forgeries on new messages. The proof treats the hash as a random oracle, which is only a heuristic once a circuit computes it.

Symbols that we do not define are those of Section 2 of the main page, and of its Section 10 for hidden keys. Names in code font come from the byte format, in Section S1 of [the supplement on hidden keys](aes-proof-signature-hiding.md). Besides our *shown-key* instance, that format has two *hidden-key* instances, P5 and P4, which sign under a commitment that masks $pk$ with five or four more AES blocks. The circuit handles all three, but not the formats without nonce searches (`plain = 1`).

### A relaxed verifier

A signature is packed to save bytes, whereas a circuit wants a fixed layout. So the host first expands each signature into a *record*. There every opened column has its own Merkle path to the *tops*, the layer of nodes that the root hashes. The record also spells out the values that the ordinary verifier, Verify, would derive. It has room for exactly $d+1$ coefficients of each polynomial that the signer sends.

The *relaxed verifier* $`\mathrm{Ver}^{*}`$ is Verify run on a record, with these differences.

- It checks what Verify derives. The top coefficient $V[d]$ must meet the main page's equation $`(*)`$, which fixes it. The values of the masking polynomials $M$ and $\Lambda_e$ are read from the leaf, and checked against the polynomials $V$ and $R_e$ that the signer sent. We call these checks the *column equations*.
- It drops the rules that only save bytes. There is no cap on the number of Merkle siblings and no rule on length. In a round that has a nonce (`nb > 0`), the nonce may be any 64-bit word; in the others it is 0.

The other tests on challenges stay: the *ground bits* of each hash, for which the signer searched, are zero, no $\rho_i$ is zero, and the opened positions are distinct and below $N$. So if Verify accepts a signature, $`\mathrm{Ver}^{*}`$ accepts its record. But it accepts more, and we must show that this does not help a forger.

**Lemma S4.1 (the relaxed verifier).** In suite C, Theorems 3 and 4(b) hold for $`\mathrm{Ver}^{*}`$ with the same bounds, if the adversary wins only with a triple $(par,pk,m)$ that it never asked to have signed. The verifier's $n_V$ queries are now those of $`\mathrm{Ver}^{*}`$.

*Proof.* We follow the proof of Theorem 3. The signer has not changed, so neither have Games 1 and 2 or the signer's share of the event Col. At the points of the adversary and the verifier, a nonce is now *good* if it passes the test of $`\mathrm{Ver}^{*}`$, both in Col and in Luck. Each such query still brings one value, and the points that the signer tried and discarded still bring none, so $`\delta_{\mathrm{col}}`$ stands.

Read the tree down from the root. Nodes and leaves are addressed by their place and keyed by $sid$, so each path of the record is the one that we read, and leaf $p$ is the whole column. If the root comes from a signing query, then $sid$ gives that query's $(par,pk,m)$, and the adversary has not won. Otherwise every challenge point falls under case (B) of Luck. Each nonce tried is one query and costs $\varepsilon$, however wide nonces may be.

It remains to consider a point that the signer discarded but $`\mathrm{Ver}^{*}`$ would accept. Its set $J'$ exceeded the cap, and the cap depends only on the set, so $J'$ is not the set that the signer opened. It therefore holds an unopened position, which is erased. Such a point lies in no accepted record, so we count it neither as a value nor as a preimage, and reading back stays unique. ∎

Theorem 4(b) extracts a witness from a signature under any key, and for P5 and P4 that is all the lemma gives. Unforgeability under a hidden key is Theorem 7, which is stated for P5 only.

### The weights

The weights come from the *descent*, step 5 of the main page's interactive proof. It starts from a claim about the matrix $\mathsf{t}$ that is linear only over $`\mathbb{F}_2`$. Such a claim has 64 coefficients for each entry, one for each of the powers $`\varphi^{\hat{J}}(\mathsf{t}_{r,j})`$, where $\varphi(x)=x^2$. Six challenges $\delta_0,\ldots,\delta_5$ fold them into a single weight $`\upsilon_{r,j}`$ in $`L=\mathbb{F}_{2^{128}}`$. In the end the verifier needs just one value for each row $r$, the multilinear extension $`\tilde{\upsilon}_r(\rho)`$ of its weights at the challenge $\rho$.

The circuit computes the weights of the *pads*, the random entries that hide the proof's messages. The costly weights are in the $r_w$ *wire rows* (`kr`), which hold the bytes of the AES computation, and in the *public rows*, which hold the statement and the constant 1. Number the entries $(r,j)$ of these rows by $\hat{c}$, so that entry $\hat{c}$ packs the bytes $8\hat{c},\ldots,8\hat{c}+7$.

For $`\hat{\jmath}<8`$, let $`\hat{n}_{v,\hat{\jmath}}`$ be the coefficient that the claim gives to $\varphi^{\hat{\jmath}}$ of byte $v$. It has three sources. The outputs of the S-boxes contribute at every $\hat{\jmath}$. The terms that step 5 adds with the challenges $\theta$ are linear over bytes, so we may count them in from the start, at $\hat{\jmath}=0$. And S-box $u$ reads the square root of its input $x_u$, which is $\varphi^7(x_u)$. So each term $`\hat{b}\,\hat{v}`$ of $x_u$, with wire $\hat{v}$ and coefficient $`\hat{b}\in E=\mathbb{F}_{256}`$, adds $`\chi e_{\tau}\hat{\lambda}_u\varphi^7(\hat{b})`$ to that wire at $\hat{\jmath}=7$. Here $`\hat{\lambda}_u`$ is the weight `lam_u` of that S-box's gate, and $\tau$ is given by the top bits of $u$.

Byte $i$ of an entry $t$ is $`\sum_{\hat{k}<8}\varphi^{8\hat{k}}(\mathrm{dual}_i\,t)`$, where the $`\mathrm{dual}_i`$ are the format's dual basis `du`. So with $\hat{J}=8\hat{k}+\hat{\jmath}$, the coefficient of $`\varphi^{\hat{J}}(\mathsf{t}_{r,j})`$ is

```math
\hat{X}_{(r,j),\hat{J}}=\sum_i\varphi^{\hat{J}}(\mathrm{dual}_i)\,\hat{n}_{8\hat{c}+i,\,\hat{\jmath}}.
```

Each step $s$ of the descent halves the number of coefficients. It takes each one whose index has bit $s$ set, applies $\varphi^{-2^s}$, multiplies by $\delta_s$ and adds the result to the one whose index lacks that bit. After all six,

```math
\upsilon_{r,j}=\sum_{\hat{J}<64}\hat{\nu}_{\hat{J}}\,\varphi^{-\hat{J}}(\hat{X}_{(r,j),\hat{J}}),\qquad\hat{\nu}_0=1,\quad\hat{\nu}_{\hat{J}+2^s}=\delta_s\varphi^{-2^s}(\hat{\nu}_{\hat{J}})\ \ (\hat{J}<2^s).
```

The wires fill only the first `nw`/8 entries of the wire rows. On the remaining ones we set $`\upsilon_{r,j}=0`$, and the circuit adds the weights of any pads that lie there.

The appendix rests on one fact about these formulas. The coefficients $\hat{X}$ are a fixed $L$-linear function of a vector $\mathrm{Rw}(\text{kind},u)$, with four kinds of entry. For each of the $n_g$ gates (`ng`), kinds 0 to 2 hold $`\hat{a}_{\tau}\hat{\lambda}_u`$, $`\chi e_{\tau}\hat{\lambda}_u`$ and $`\theta_{\tau}\chi e_{\tau}\hat{\lambda}_u`$. Kind 3 holds the weights of the statement's linear claims, and all other entries are zero. The linear function contains the wiring of AES, and is the same for every signature. The vector depends on the signature, but it is nearly a tensor product, so its multilinear extension is cheap to evaluate.

### The circuit

A circuit has room for $\hat{g}$ records. For each one the prover supplies a hint $`\hat{h}_r`$ in place of $`\tilde{\upsilon}_r(\rho)`$, for every wire row and public row. The *exact part* of the circuit then does the following for each record.

- It computes $sid$, the root over the tops and every round of the hash chain, with the nonce 0 in rounds that have none, and tests the ground bits.
- It computes the final claim $`Y_{\kappa}`$ and the weights of the pads.
- It checks that $\mathrm{eq}(\rho,k-1)\ne 0$, which says that no $\rho_i$ is zero.
- It splits the positions of $J$ into bits, and checks that the positions are distinct and in range.
- It hashes each leaf and its path, up to the top that the position selects.
- It checks $`(*)`$ with the hints of the public rows: $`\sum_j\mathrm{eq}(\rho,j)V[\ell+j]=Y_{\kappa}+\sum_{\mathrm{pub}}\hat{h}_{\mathrm{pub}}\widetilde{\mathrm{pub}}(\rho)`$.

That leaves the hints and the column equations to the appendix.

To see how signatures with different challenges can share the work, suppose that the descent had a single step, so that a weight is $`\upsilon=\hat{X}_0+\delta\varphi^{-1}(\hat{X}_1)`$. The prover sends $`\hat{w}=\varphi^{-1}(\hat{X}_1)`$. The circuit now has two claims, $`\hat{X}_0=\upsilon+\delta\hat{w}`$ and $`\hat{X}_1=\hat{w}^2`$, and a new challenge $\hat{\sigma}$ merges them into a claim on $`\hat{X}_0+\hat{\sigma}\hat{X}_1`$. The signature's own $\delta$ has left this expression, and $\hat{\sigma}$ can be the same for every record.

The appendix does this six times, after moving each record's $\rho$ to a shared point $\hat{q}$. What remains of a record is then a claim on the inner product of its $\mathrm{Rw}$ with one shared vector $\hat{f}$, and a single sumcheck proves a random combination of those claims.

Here are the rounds. A row has $k=2^{\kappa}$ entries, and there is room for $2^{\mu+2}$ gates. Each record has a running claim $\hat{T}$, and every challenge is shared.

**1. The hints (round 0).** Record $i$ sends the last state $st_i$ of its hash chain, and its hints. The challenges are $`\hat{\psi}_e`$, one for each polynomial $R_e$; a point $\hat{p}$, whose $\mathrm{len}(\hat{p})=\mu-1-\kappa$ coordinates, 3 or 4, are enough to number the wire rows; and $\hat{p}'$, with one for each public row. Put $`\hat{E}_r=\mathrm{eq}(\hat{p},r)`$ on the wire rows and $`\hat{E}_r=\hat{p}'_r`$ on the public rows. The first claim is $`\hat{T}=\sum_r\hat{E}_r\hat{h}_r`$.

The $`\hat{\psi}_e`$ merge the column equations at each $p\in J$ into one *merged column check*:

```math
\sum_i\Big(V[i]+\sum_e\hat{\psi}_eR_e[i]\Big)\mathsf{X}_i(\xi_p)=\sum_r\Big(\hat{h}_r+\text{pad weights}+\sum_e\hat{\psi}_e\Gamma_{e,r}\Big)\mathsf{c}_{p,r}+\sum_e\hat{\psi}_e\bar{\mathsf{c}}_{p,e}.
```

Only the wire rows have a hint in this sum. The two rows of $M$ take the weights $(1,\hat{z})$, where $\hat{z}$ is the format's generator `Z` of $L$.

**2. The point ($\kappa$ rounds).** If the hints are true, $\hat{T}$ is the multilinear extension of $`\hat{\upsilon}(j)=\sum_r\hat{E}_r\upsilon_{r,j}`$ at $\rho$. We move this point one coordinate at a time. In round $i'$ each record sends the slope $\hat{m}$ of the extension in variable $i'$. The challenge is $`\hat{q}_{i'}`$, and the new claim is $`\hat{T}+(\hat{q}_{i'}+\rho_{i'})\hat{m}`$.

**3. The descent, backward (six rounds).** Put $`\hat{e}_{r,j}=\hat{E}_r\,\mathrm{eq}(\hat{q},j)`$ and $`\hat{Y}_{\hat{J}}=\sum_{(r,j)}\varphi^{\hat{J}}(\hat{e}_{r,j})\hat{X}_{(r,j),\hat{J}}`$. The true value of the claim is now

```math
\sum_{\hat{J}<64}\hat{\nu}_{\hat{J}}\varphi^{-\hat{J}}(\hat{Y}_{\hat{J}})=A_0+\delta_5\varphi^{-32}(A_1),
```

where $A_0$ and $A_1$ are the same sum over $`\hat{J}<32`$, taken on $`\hat{Y}_{\hat{J}}`$ and on $`\hat{Y}_{\hat{J}+32}`$. As in the small case, each record sends $`\hat{w}_5=\varphi^{-32}(A_1)`$, and a challenge $`\hat{\sigma}_5`$ turns the claim into one on $`A_0+\hat{\sigma}_5A_1`$. That is again such a sum, of half the length, taken on $`\hat{Y}_{\hat{J}}+\varphi^{\hat{J}}(\hat{\sigma}_5)\hat{Y}_{\hat{J}+32}`$. So for $s=5,\ldots,0$ the message is $`\hat{w}_s`$, the challenge is $`\hat{\sigma}_s`$, and the new claim is $`\hat{T}+\delta_s\hat{w}_s+\hat{\sigma}_s\varphi^{2^s}(\hat{w}_s)`$.

After these rounds the true value is $`\sum_{\hat{J}}\hat{S}_{\hat{J}}\hat{Y}_{\hat{J}}`$, where $`\hat{S}_{\hat{J}}`$ is the product of $`\varphi^{\hat{J}\bmod 2^s}(\hat{\sigma}_s)`$ over the bits $s$ that are set in $\hat{J}$. This is linear in $\mathrm{Rw}$, so it is $`\sum\mathrm{Rw}\,\hat{f}`$ for a vector $\hat{f}$ that depends only on shared challenges. Where $\mathrm{Rw}$ is always zero, $\hat{f}$ may be extended in any fixed way.

**4. The sumcheck ($\mu+4$ rounds).** A challenge $\hat{\gamma}$, drawn together with $`\hat{\sigma}_0`$, combines the records' vectors into $`\mathrm{Rw}=\sum_{i=1}^{\hat{g}}\hat{\gamma}^{\hat{g}-i}\mathrm{Rw}_i`$, and their claims likewise. An ordinary sumcheck for $`\sum\mathrm{Rw}\,\hat{f}`$ follows. In each round the prover sends one pair for all the records, a quadratic's value at 0 and its leading coefficient. The challenges form a point $\hat{\xi}$, and the circuit finally checks

```math
\hat{T}=\widetilde{\mathrm{Rw}}(\hat{\xi})\,\widetilde{\hat{f}}(\hat{\xi}).
```

It computes both factors. The second is $`\sum\hat{S}_{\hat{J}}\hat{Y}_{\hat{J}}`$ evaluated at $\mathrm{Rw}=\mathrm{eq}(\hat{\xi},\cdot)$, and this is the one pass through the wiring.

In all there are 21 rounds for a shown key ($\kappa=3$, $\mu=7$) and 24 for a hidden one. The prover grinds a few bits where a round's error exceeds $2^{-128}$.

| Challenge | Error | Ground bits |
| --- | --- | --- |
| $\hat{\psi},\hat{p},\hat{p}'$ | $\mathrm{len}(\hat{p})/\vert L\vert$ | 2 |
| Each $`\hat{q}_{i'}`$, and each of $`\hat{\sigma}_5,\ldots,\hat{\sigma}_1`$ | $1/\vert L\vert$ | 0 |
| $`\hat{\sigma}_0,\hat{\gamma}`$ | $\hat{g}/\vert L\vert$ | $\lceil\log_2\hat{g}\rceil$ |
| Each coordinate of $\hat{\xi}$ | $2/\vert L\vert$ | 1 |

**Hashing.** The challenges come from one hash chain, which starts with $gid$ as its key and uses the addresses

```math
15\cdot 2^{54}+\hat{g}\cdot 2^{48}+\text{round}\cdot 2^{42}+\text{expand}\cdot 2^{41}+\text{block}\cdot 2^{32}+\text{fmt}\cdot 2^{24}+\text{nonce}.
```

The fields must not overlap, so we need $`\hat{g}<64`$, fewer than 64 rounds, at most 512 blocks in a round and a format number below 256. These are fixed with the circuit, and so is the length of each message, whose last block is filled with zeros. The circuit checks that the nonce is below $2^{24}$. The ground bits are the low bits of word 3 of the round's last output $st$. A challenge is read from words 0 and 1 of $st$, and then from further calls $H(\text{expand},i;st;0)$ as needed. We count those with the call that gives $st$, since no earlier query was keyed by $st$. The signature's own addresses have the prefix 14, and no other hash call of the ledger may use the prefix 15.

**Output.** Each record has a *switch*. If it is on, the record's $(pk,m)$ is hashed into a list, whose digest is the circuit's public output. This takes two calls of the ledger's hash, whose collision resistance ties the records to the output. The switch is not hashed and affects nothing else, so all $\hat{g}$ records must be valid, and a step with one real signature pays for them all. Unused places hold a *filler*, a valid public record, one for each $gid$. A prover may switch a filler on, so its key must own nothing.

The constant $gid$ is part of the circuit. So there is one circuit for each network, parameter set and $\hat{g}$, and sets do not mix in a step. The appendix belongs to the step's witness and never leaves its prover. It is malleable in its nonces, and making it fails only if some round has no good nonce below $2^{24}$.

**Hidden keys.** For P5 and P4 the statement `hs` is $(\mathsf{w},\mathsf{h})$, and it is hashed in the clear. The exact part also checks $\mathsf{h}=\mathrm{PIN}(\mathsf{u})$ and $\mathsf{o}=\mathrm{WRD}(\mathsf{u},\mathsf{h},\mathsf{w})$. These are the hashes of part 9 of S1, and $\mathsf{o}$ is the digest that stands for the hidden key in Section S6 of [the supplement on quorums](aes-proof-signature-quorums.md). P4 adds its field `d` to the statement and to the input of PIN.

### Soundness

**Lemma S4.2 (the appendix is sound).** Let $H$ be a random oracle, and let $Q$ count all queries, including the circuit's. The probability that the circuit is satisfied while some record fails $`\mathrm{Ver}^{*}`$ is at most $Q2^{-128}+3Q^2/2^{256}$.

*Proof.* The second term lets us exclude collisions, and outputs that equal an earlier input. Consider the last hash call of round 0. From each $st_i$ we can read back, through the earlier queries, everything that the circuit will use of that record: its messages and challenges (each drawn with its first block), $J$, the root, the tops, the paths and the leaves. A state that straddles two calls belongs to the second, whose key reads back to the first. The coefficient $V[d]$ is not hashed, but the hints fix it, since $\mathrm{eq}(\rho,k-1)\ne 0$. If some record does not read back, or fails the exact part, the circuit is never satisfied on this chain. So we may assume that all true values are fixed before the first shared challenge.

Call a state *doomed* if some merged column check or some running claim is false, and let a claim's *gap* be its difference from the true value. We show that round 0 leads to a doomed state, and that each later round keeps it doomed, except with the errors in the table.

Fix a record that fails $`\mathrm{Ver}^{*}`$. If its hints are true, then $V[d]$ is the value that Verify derives, and so a column equation must fail. The merged column check at that position is then a nonzero affine function of $\hat{\psi}$, which vanishes with probability at most $1/|L|$. If a hint is false, the gap $`\hat{T}-\sum_r\hat{E}_r\tilde{\upsilon}_r(\rho)`$ is a nonzero polynomial in $(\hat{p},\hat{p}')$ of degree at most $\mathrm{len}(\hat{p})$.

In the next $\kappa$ rounds, the extension of $\hat{\upsilon}$ is affine in variable $i'$. The claimed line and the true line differ at $`\rho_{i'}`$, so they meet in at most one point.

In the round for $s=5$, whatever $\hat{w}$ is sent, the new gap is

```math
(\hat{T}+\delta_5\hat{w}+A_0)+\hat{\sigma}_5\big(\varphi^{32}(\hat{w})+A_1\big).
```

If the second bracket is zero, the first is the old gap. So the new gap vanishes for at most one $`\hat{\sigma}_5`$. The same holds down to $s=0$, where the combined gap $`\sum_i\hat{\gamma}^{\hat{g}-i}\mathrm{gap}_i(\hat{\sigma}_0)`$ is a nonzero polynomial of degree at most $\hat{g}$. The rounds of the sumcheck have degree 2, and the final check is exact, so a doomed state is rejected.

Each query therefore escapes with probability at most its round's error times $2^{-\text{bits}}$, for that round's ground bits, and this is at most $2^{-128}$. ∎

The two lemmas combine without adding their bounds, because a query spent on the appendix is not spent on a signature.

**Corollary S4.3 (with signers).** Take the game of Theorem 3 for the short and fast sets in suite C. Let the adversary win if it satisfies the circuit with a record for an honest $pk$ and a message $m$ that it never asked to have signed under that $pk$. Its advantage is at most the bound of Theorem 3, with $n_V$ the number of the circuit's hash calls, and the time to check the circuit added to $t'$. There is no factor $\hat{g}$.

*Proof.* Run the proof of Lemma S4.2 inside Game 2 of Lemma S4.1. Recall that Col compares a new digest only with the earlier digests and input fields of its own *type*. Give a digest of the appendix the type $(\text{fmt},\hat{g},\text{round},\text{block})$, with the nonce cleared. The field that holds $st_i$ has the type of the signature's last challenge point in that format. A field that straddles two calls counts as a slot of the second, once its key reads back to the first. No call holds two such fields, since a call absorbs 8 words and more than 8 words of hints lie between them. So a new digest still meets at most one string of each earlier query, and $`\delta_{\mathrm{col}}`$ stands. A query has the prefix 14 or the prefix 15, never both, so it costs the larger of $\varepsilon$ and $2^{-128}$, and for these sets they are equal. ∎

Part 4 of Section S13, in [the supplement on plain BLAKE3](aes-proof-signature-blake3.md), proves both lemmas and the corollary for suite P, under its conditions (W1) to (W6). In that suite the circuit must also check the range of each nonce: below `256^nb` in a signature, and below $2^{24}$ in the appendix.

[Lean](../../lean/signing/aes-signature-residue-tail) checks the algebra of the appendix as an interactive protocol, without hashing and for any fixed linear function. It proves the formula for the weights (`dC_mir`), the errors of the table (`shared_hints_sound`) and completeness (`shared_hints_complete`).

### What a step must assume

These proofs have an oracle where the circuit has BLAKE3, and a circuit that computes its hash leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728)). So inside a step we assume two things of the real hash. The first is that a witness can be extracted from a step. The recursive design assumes this too, but we extend it to provers who have seen honest signatures that are themselves proofs. The second is that $`\mathrm{Ver}^{*}`$ with its appendix is unforgeable. This must hold against the prover composed with the step's extractors, which see signatures but no key, the setting that [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study.

The second assumption includes the one-wayness of $F$, and the soundness of Fiat–Shamir for a sumcheck of many rounds on a real hash. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir can fail for a protocol built on sumchecks, and we have no proof that rules out an attack like theirs. Section S5 states the assumption in full.

### The cost of a check

[Our code](../../code/signing/aes-proof-signature-faults/circuit) writes the circuit as a list of operations, lays them out as constraints, and confirms that no constraint is missing. It also tests the constraints on honest and altered records. The table gives its counts for the first signature of a step, and the mean for each further one. [The bytes](../../code/shared/aes-signer/suite-c/test.out) of P5 and P4 include the host's commitment.

| Set | Bytes | Hash calls, first | Each further | Constraints, first | Each further | Most in a step |
| --- | --- | --- | --- | --- | --- | --- |
| Short | 7,146 | 235 | 215 | 2,868 | 1,280 | 17 |
| Fast | 7,775 | 264 | 244 | 3,124 | 1,535 | 15 |
| P5, short | 9,149 | 307 | 284 | 4,241 | 1,609 | 13 |
| P5, fast | 9,698 | 323 | 299 | 4,426 | 1,791 | 12 |
| P4, short | 8,573 | 287 | 263 | 3,974 | 1,541 | 14 |
| P4, fast | 9,026 | 300 | 277 | 4,149 | 1,717 | 13 |

The last column is for a step that verifies no other proof and gives all its signatures one appendix. [We compute it](../../code/signing/aes-proof-signature-faults/circuit/steps.out) from [the layout of the design's circuits](../../code/shared/recursive-proof/circuits-seeded.out), with six more calls for each check to find its key in the account's list. The numbers of the first four rows also fit in suite P.

The hash signer takes 29,436 bytes and 1,663 calls. A closer rival is the *key proof*, a proof of knowledge of a BLAKE3 preimage, which serves as the signature in [a variant of the recursive design](signer-proof-payments.md) where the device may sign last. It takes 11,568 bytes, with the 32 of its blinded key, and [about 330 calls](../../code/shared/key-proof/counts.out), and ten fit in a step.

Of the first 235 calls, 105 are in the Merkle paths, 45 in the leaves, 44 in the signature's rounds and 13 in the root. One is for $sid$ and two are for the list. The appendix takes 25, of which 20 are paid only once per step.

With the appendix, hash calls are what a step runs out of. It has room for 16,384 constraints of each of three kinds: products, dot products and linear equations. Seventeen short signatures take only 6,282, 6,135 and 10,935 of these. They take 3,676 hash calls, so an eighteenth would leave the step too few of the 3,903 for its own.

The size of the cipher shows mainly in the width of a leaf and in the shared part, which grows by just 1,044 constraints from the shown key's 473 S-boxes to the 1,532 of P5. For comparison, computing AES directly in the circuit takes 3.6 product constraints per S-box.

### Steps after approval

A wallet's proof ends in a *release step*, which makes the proof that is handed to the network. In the 81 kB variant this step covers up to 16 *groups* of four actions (spends or outputs), and has room for one hash signature. [The same room](../../code/signing/aes-proof-signature-faults/circuit/steps.out) holds seven short or six fast AES signatures, in either suite. In the 128 kB variant, whose steps have 6,527 calls, it holds 13 or 11, with some linear equations written as products.

[Laying out all sixteen of the design's circuits](../../code/signing/aes-signature-residue-tail/steps/steps.out) with these checks, in suite P, confirms the four counts: the release step takes 3,818 or 3,773 calls in the 81 kB variant and 6,452 or 6,349 in the other, and one more signature does not fit. These circuits give the step that verifies no other proof two appendices, each with as many signatures as the release step. In the 81 kB variant it then holds 14 or 12, and leaves about 700 calls unused.

This matters to an account that needs several signers. With the hash signer, the other signatures go into extra steps, two in the first and one in each after that, and one more step merges them with the proof of the actions. Suppose that the payment has one group, whose actions are already proved, and that all the devices reply together to one host. In the 81 kB variant the remaining steps are these.

| Number of signers | 1 | 2 | 3 | 4 | 5 | 16 |
| --- | --- | --- | --- | --- | --- | --- |
| Steps with the hash signer | 1 | 3 | 3 | 4 | 5 | 16 |
| Steps with the short set | 1 | 1 | 1 | 1 | 1 | 3 |

Steps have a fixed size, so we expect the proving time to follow these counts, and the wallet's proof keeps its size. The gain is in the host's work. If the approvals are spread out and the host proves each reply as it comes, a single step follows the last approval with either signer.

Could one step prove both the actions and the signatures? The step for one group's actions takes 3,119 calls, which leaves room for three short signatures, or for two with the release step's layout for 16 groups. This halves the number of steps, though all the proving now falls after the approval.

The catch is privacy. Validators require every wallet's proof to end in the release step, so that all such proofs look alike (Corollary 10 of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md)). That step must be able to verify another proof, at about 1,960 calls, and these do not fit beside the 2,797 that [check the history](../short-proofs/recursive-inner-proofs.md) of the spent notes (coins). Sent out on its own, the combined step would show that the payment was proved afresh, by its own host and with at most three signers. Followed by a release step, it puts two steps after the approval instead of one.

### Signing last

The hidden-key sets can also replace the key proof, for [signing and proving in either order](../../goals.md#r6). The signature then travels beside the wallet's proof, so it must not show $pk$. The wallet proves only a *link*, which shows that the commitment holds a key of the account. For P5 the link takes 10 hash calls, against one for a key proof. It can be proved before the approval, and then no step follows.

A merging party now checks the payments' signatures, in steps that the recursive design has no need for. Such a step holds 13 or 14 signatures of the short sets of P5 and P4, where a step of key proofs holds ten, so the cost per signature is close to a quarter lower.

## S5. The signer in the recursive design

What would it take for the recursive design to sign with the shown-key instance instead of the hash signer? The ledger hardly notices, since its rules treat a signature as a predicate on a key, a message and a witness. The real change is in what we assume. The hash signer's unforgeability reduces to games on the real BLAKE3, and that reduction still applies when a circuit computes the hash. Ours is proved for a random oracle, so here it becomes an assumption of its own.

In return, a device's reply shrinks from 29 kB to 7.1 or 7.8 kB, and several signers can share one proving step (S4). A single signer still waits for one step after approval. That step keeps its size, and so we expect it to keep [its time](../systems/build-timings.md).

We consider a chain that uses this signer alone from its first block, and whose devices sign before the last proving step.

### What changes

The section on authorization in [the recursive design](../systems/recursive-design.md) gives an account up to 16 *seats*, each with one signing key. The account's key $\mathsf{avk}$ commits to the seats, a threshold and an identifier $\mathsf{alg}$ of the signature scheme. To spend, the host proves that enough distinct seats signed $`m=H_{\mathsf{msg}}(\mathsf{txid},\mathsf{lo},\mathsf{hi})`$, which names the transaction and a range of its groups. A *tally* carries the count of seats from step to step.

All this keeps its form, as do the transaction, its identifier and the statement that proves its actions. The tally and Lemma 6′ of [the hash signer](recursive-hash-signer.md), which shows that the tally counts correctly, do not depend on the number of checks in a step. Of that section's three conditions only the third changes, in what "signed" means.

| | With the hash signer | With the AES signer |
| --- | --- | --- |
| Key of a seat, 32 bytes | The root of a hash tree | $pk=F(z)$ |
| Device | Makes no proof, and needs no state, clock or randomness | Makes a proof, and needs no state or clock; noise is optional |
| Firmware | All builds must sign alike, bit for bit | Any build that meets the build hypothesis of Theorem 3, with the same checks and display |
| Number of signatures | At most $2^{64}$ per key | No cap per key; Theorem 3 is vacuous at $2^{120.5}$ in all |

**Keys.** The secret $`r=H_{\mathsf{key}}(sk,5,\mathsf{alg})`$, from which the hash signer grows its tree, becomes the seed of key generation (Gen, in Section S1), at index 0. The network's identifier is the ledger's chain id. It depends neither on the circuits nor on the *branch*, the set of rules in force, so keys survive an upgrade. The network fixes one suite, and a branch names one parameter set. Key generation and a new value of $\mathsf{alg}$ are fixed at the first block.

**Verifier.** A *table* is $\hat{g}$ records with one appendix. The three circuits that check signatures (`null`, `sgx` and `rl` in [the sixteen relations](../recursion/self-verifying-proof-relations.md)) keep their ids, slots and outputs. Each now holds one or two tables, with at least as many checks as it had before, and ties each check to the tally as it tied a check of the hash signer. The verifier $\mathrm{Ver}^{\circ}(pk,m,\cdot)$ accepts a witness $(\hat{g},i,\text{table})$ if the table satisfies the constraints of S4 and its record $i$ is for $(pk,m)$. We take the union over all branches and all $\hat{g}$, with $gid$ fixed in each circuit. So the constraints themselves define what a signature is, and they accept more than Verify does. The signer $\mathrm{Sign}^{\circ}$ signs, expands the signature, and adds the fillers and the appendix.

**Device.** The device keeps all the checks and screens, and the one gate for approval, of Appendix A, §7, of [the specification](../systems/recursive-design-specification.md). It derives $pk$ itself, reads $m$ once, and sends nothing until the whole signature is ready. It hashes into the tape both $bid$ and a digest $\mathsf{req}$ of the request, taken under a new tag of the ledger. It also runs the three self-tests of S3. Faults can still give its key, as that section shows, so the assumption below excludes them, as the hash signer's does.

**Host.** The host runs Verify on each reply before proving, and takes the least nonces in the appendix. It fills unused checks by a fixed rule, with a repeated record or with a public filler on $m=0$, and turns off only the bit that counts the seat. It shows records and appendix to nobody but whoever proves the authorization. After a refusal it changes its nonce in the noise and asks again, up to eight times in all, or plans the payment afresh. Wallet, validator and firmware each record the parameter set, and the digest that fixes the host's circuits covers both the set and the network. A host also signs payments without spends, under a one-time key of its own. The assumption below does not cover such keys, and the results below need only that their signatures pass.

**Enrollment.** A device enrolls in a shared account only if the seats' keys are strictly increasing (Section 3 of [the recursive ledger](../systems/recursive-pruned-ledger.md)). This test is still needed, since one signature serves every seat that has its $pk$. Enrollment must also refuse the key of the public filler. The filler itself could count for a seat only through a preimage of 0, but its seed is public. With either signer, founding a shared account also rests on duties of its members that nothing enforces. If one is skipped, a malicious member can for instance replace the backup (Appendix I of [the specification](../systems/recursive-design-specification.md)).

We use no proof of possession, and no binding of a signature to its key. A seat whose key was stolen, or did not come from an honest device, is *lost* and already counts for the adversary. A second preimage of an honest $pk$ would sign for that seat, but finding one breaks the assumption below.

### The assumption

[The end-to-end analysis](../systems/recursive-design-end-to-end.md) of the recursive design derives four Statements from nine named assumptions. Statement 1 is supply integrity, that no value is created, and Statement 2 is spend authority, that only approved spends pass. Statements 3 and 4 are privacy and the liveness of proving.

Three of the assumptions concern us most. By (E), witnesses can be extracted from accepted proofs at every depth; privacy uses a second instance of it. By (Rw), the circuits are correct. And (Sg) says that signatures cannot be forged and that devices and users behave. The others are about hash collisions (Br), validators and upgrades (Up), the transparent pool (Tr), hiding proofs (Hd), a hiding ledger (Lg) and provers that finish (Lv). We replace (Sg) as follows.

**Assumption (Sg°) (unforgeability inside a step).** Derive all keys from the users' seeds as in Lemma 7′ of the hash signer, and take the real AES-256 and the real hashes, both there and in the signature.

- The adversary sees every $pk$, the view keys and their shares, and the MAC keys. It sees the subkeys of each seed, except those from which the signing keys derive. It also sees refusals and times, and it may steal keys and seeds.
- It obtains signatures on messages, requests and noise of its choice. It picks the build from a fixed list, whose builds share one Gen and have distinct names $bid$, and it may use every relation, parameter set and network that they offer.
- It wins if it satisfies $\mathrm{Ver}^{\circ}$ under one of the users' keys, having stolen neither that key nor its seed, on a message which that key never signed in the shown-key relation.

Any feasible program that someone exhibits wins with small probability. The other clauses of (Sg) stay: those on seeds, the device's checks D1 to D5, displays, honestly made lists of seats and the absence of faults.

### What carries over

The design's theorems are spread over [the base ledger](../systems/hash-signature-ledger.md), the recursive ledger, the specification, the end-to-end analysis and [the proofs of privacy and liveness](../zero-knowledge/recursive-privacy-liveness.md), whose Part III has the exact forms of Lemmas 4 to 9, Theorem 1 and Statements 3 and 4. They use a signature in one of three ways. The theorems that take witnesses as given need only a predicate. Spend authority needs the predicate to be unforgeable. Privacy and liveness also need honest signatures to pass.

**Proposition S5.1 (the design with the AES signer).** Take the recursive ledger in its mode Cy, which counts seats by the tally, and leave its token keys, which this mode does not open, as they are. Read "signature" as a witness for $\mathrm{Ver}^{\circ}$, and (Sg°) for (Sg). Read (E), (Rw), (Up), (Hd) and (Lv) for the new circuits and devices, so that (E) now admits these signatures among the replies. In particular, (Rw) says that the constraints give the applications of the three changed circuits as described above, and (Lv) says that they test a table no further than S4 states. Suppose that no other hash call uses the addresses of the signature or the appendix, or their tags in suite P. Each result below keeps all its other hypotheses.

- (a) *Given witnesses.* The following hold as stated: Theorems 1 to 4 of the base ledger; Lemmas 8 to 11, Theorems 8 to 10 and Corollary 5 of the recursive ledger; Theorems 1 to 3 of the specification; and the soundness half of the hash signer's Lemma 6′.
- (b) *Supply integrity.* Lemma 2 and Statement 1 of the end-to-end analysis hold. Here (E) need not cover devices, and neither AES nor Lemma S4.2 is used.
- (c) *Spend authority.* Lemma 3, with the game of (Sg°), and Statement 2 hold.
- (d) *Privacy and liveness.* Lemmas 4 to 9, Theorem 1(b) and Statements 3 and 4 hold in their exact forms, with "a signature that passes Verify" for "a windowed signature". Their bounds on a signer's failure are replaced by the probability that all attempts at a signature or an appendix exhaust a nonce search, which (Lv) takes to be as for a random hash.

For a random oracle, an attempt by a device that follows the rules of S3 fails with probability below $2^{-36}$. The host changes its nonce for each attempt, so each has a fresh tape and root and searches on new points, and eight attempts all fail with probability below $2^{-288}$. A round of the appendix has $2^{24}$ nonces and grinds at most six bits, as $`\hat{g}<64`$. So an appendix fails in one of its 21 rounds with probability below $2^{-370000}$.

*Proof.* (a) These proofs use the verifier only as a predicate of key, message and witness, and call it a forgery if the predicate holds on an unsigned message. A check that counts for a seat satisfies the predicate, with its table as the witness. The rules of the tally act on one check at a time, so their number in a step does not matter. Unused checks count nothing, and the hashes that tie a check to its seat fall under (Rw) and (Br).

(b) The proof of Lemma 2 reads each application as a step of the ledger. By (Rw) the three changed circuits are still mix steps, which take words that are backed by signatures, and the others are unchanged. Statement 1 follows from Lemma 2 and the results in (a). Its adversary may draw all the seeds itself, so it is a machine that sends no request.

(c) The forger of Lemma 3 answers a device's other requests from the subkeys that it sees. On each approval it computes $\mathsf{req}$, forms the noise from the host's nonce and its own draw of the device's part, asks for a signature, and passes on the signature or the refusal. The extractor asks for none. So after a theft, by Theorem 9(a) of the recursive ledger, some extracted table holds a check that counts for a seat that is not lost, on an $m$ that its key never signed. This wins the game of (Sg°), and the forger can tell that it has won. By (E), whoever exhibits the thief can exhibit the extractor, and so this forger. We need no analogue of the hash signer's Lemma 5′, that the constraints imply the verifier, since $\mathrm{Ver}^{\circ}$ is defined by the constraints. The rest of the proof of Statement 2 reads no signature.

(d) We go through the places where Part III mentions the signer. In the game of its Section III.2, devices sign in stage (r1), their replies stay with the host, and a signer that stops on all its attempts is a case of Fail. The cap on a signer's hash calls follows from the limits on its searches. Lemma 4 uses the signature in its last paragraph only, where Lemma 11 of the recursive ledger gives a check that counts for an honest seat, and (c) gives the forger. In Theorem 1, the hybrids $H_0$ to $H_3$ hold all the seeds and run the signer as they would any program, and $H_4$ drops it. What is left is the game of Theorem D there, which reads a signing secret $r$ only through its public key, and shares ties between keys across the two sides.

It remains to see that honest tables exist. If Verify accepts a signature, $`\mathrm{Ver}^{*}`$ accepts its record. With true hints the exact part of the circuit then holds, and so does each merged column check. True messages in the appendix keep every gap of Lemma S4.2 zero. So unless a search fails, $\mathrm{Sign}^{\circ}$ gives a table that meets all the tests of S4, for any mix of such records. The proof of Lemma 5 can therefore put one active check wherever it had one, and fill the other places with repeated records. This also gives the completeness half of Lemma 6′ and the simulator's base. Lemmas 6 and 8 do not involve the signer, and Lemmas 7 and 9 use only the base and Lemma 5. Statements 3 and 4 then follow as before. ∎

The ledgers also have privacy theorems with ideal proofs, in which the attacker may see a device's reply (Theorem 6 of the base ledger, and Theorem 12(a) of the recursive ledger). They take a perfectly correct signer that reads only its key and the message, so they do not apply as stated, and the four Statements do not use them.

### How strong the assumptions are

Assumption (Sg°) is close to spend authority itself. What the proposition adds is that, given extraction, the ledger's rules leave a thief no other way in. The assumption also takes in the constraints, so a mistake in them could make it false. The table compares it with what two other signers ask inside the same design.

| Signer | Assumption | Evidence |
| --- | --- | --- |
| Hash signer | Published hash games, two of them on maps of ours, and one count on the hash that cannot be tested | A reduction for the real BLAKE3 (its Theorem A′); Lean shows that the constraints as specified imply the verifier |
| [ML-DSA-87](stock-mldsa-proof.md) | The forgery game of a standard | Published random-oracle proofs; the constraints imply the standard verifier, [under further assumptions](stock-signer-row-lemmas.md) |
| AES signer | (Sg°), which rests on AES-256 as well as the hash of the recursion | Our random-oracle proofs for the signature's 19 rounds and the appendix's 21; tests of the constraints |

For a random oracle, Corollary S4.3 gives the circuit the bound of Theorem 3. With $2^{30}$ keys and $2^{64}$ signatures per key, its oracle terms [reach 1/2](../../code/signing/aes-proof-signature/bounds/classical.py) at $2^{126.7}$ queries, against about $2^{151}$ for [the hash signer](recursive-hash-signer.md) with an ideal hash. This is evidence for (Sg°), and falls short of it in three ways. First, it counts classical queries only. Against quantum ones the hash signer's figure is $2^{74.4}$, and the oracle terms of Theorem 5 give Verify $2^{62.2}$ for sequential queries, but we have no such bound for $`\mathrm{Ver}^{*}`$ or the appendix. Second, it does not treat stolen seeds or other relations. Third, the forger of (c) runs an extractor that we assume only for the real BLAKE3, so we cannot move that forger into the ideal model.

Assumption (E) also asks more than before. Its original form excludes devices whose replies hold proofs, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction can fail beside some signers. Our replies are proofs, so we assume (E) in a wider form. In its favor, they are not proofs of the recursion, and a step takes them only as plain witness bytes, which the extractor is given. The new circuits also make hash calls under keys that the prover chooses. The form of (E) that extracts a log of hash calls must either cover these or exempt them.

### Hiding

Records and appendix are only witnesses of a *masked* step, one that is proved in zero knowledge. So Theorem 9, Corollary 10 and Theorem 12 of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md) hide them, whatever the hash. Those results take three assumptions (Z), (S) and (C), and true randomness. Their seeded forms, Theorems 11 and 12(c) there, take (D) in its place, that provers draw, compute and search deterministically, and add terms for a PRF and for collisions. These assumptions and games are part of (Hd), which we assume of the new circuits and their provers. One circuit must serve every threshold that it has room for, by means of fillers, and the earlier steps must stay with the host. A failed nonce search counts as a failure of one of those steps.

The simulator of Theorem 12 proves a step on a filler, using [the simulation trapdoor](../../08-zero-knowledge.md). This is a hash preimage of a public constant: nobody generates it, and whoever found it could forge proofs. The theorem needs the three assumptions for every value of that constant, whether or not a step uses the trapdoor. Its part (c) also takes the constant to be uniform, and assumes that the hash of a random trapdoor is pseudorandom.

Whoever proves the authorization still sees $\mathsf{avk}$. A malicious device's bytes reach that prover and go no further, though the device still chooses when to reply and whether to refuse. The proving time shows the number of steps, and the theorems do not cover the time taken to fill a table, or lookups indexed by secret bytes, so a host releases after a fixed delay.

### Lean

The recursive design's Lean theorems from bytes to ledger, such as `rec_all`, take a mechanical check of circuits that hold the hash signer. They do not transfer even for supply integrity, since every payment passes through the release step. [The recursive ledger's Lean](../../lean/systems/recursive-pruned-ledger) allows any verifier, but its signer is deterministic and, where honest signatures must pass, perfectly correct (`Scheme.Correct`). So it models only part (a).

For circuits with the fast set in suite P, [Lean](../../lean/signing/aes-signature-residue-tail) has a counterpart, `rec_fast`. It assumes extraction and a mechanical check of the circuit files and the chain's table of configurations. The check [passes](../../code/signing/aes-signature-residue-tail/steps/steps.out) as compiled code, for a table with one branch on a test network, and it fixes a hash constant of that network, so the theorem is for that network only. Let the validator accept one line of blocks from the empty state, with constant issuance, the design's own transparent pool and a separate circuit key for each branch, and let every branch be recursive. The theorem then shows that the ledger's laws hold and that every spent honest note has enough seats whose key and message satisfy the signature's constraints, unless someone wins a hash game or finds the simulation trapdoor. It does not show that these constraints are our verifier, and does not cover unforgeability, completeness or hiding.

The design's bounded-depth variant and [the ideal twins of its recursion](../recursion/proof-cycle-twins.md) lie outside this section.

The code for this page is in [its own folder](../../code/signing/aes-proof-signature-faults).
