# Quantum reductions for the privacy of a shielded ledger

A chain is public and permanent, so its [privacy should hold retroactively](../../goals.md#r19), against whoever reads it decades from now. We ask whether the privacy theorem of [the flat ledger](../systems/flat-ledger-theorems.md) survives a reader with a quantum computer. That ledger is built from hashes and a KEM, and has no recursion: validators derive every challenge from digests on chain. The difficulty is that its privacy proof rewinds the attacker, and a quantum attacker's state cannot simply be saved and restored.

But the proof rewinds for one purpose only, which is to show that nobody forged a payment while the ledger was running. Take a reader who records the chain and its relays now, though not the wallets' private channels, and turns quantum later. For this reader that question lies in the classical past, and the rest of the proof runs the attacker just once. We prove that the theorem carries over to the quantum random-oracle model, with no byte added to the ledger, if the keyed hash and the memo encryption are pseudorandom against such a reader and nobody's action ever depends on quantum work (Theorem B1). The proof follows the classical one step by step, and tracks the oracles as whole functions where that proof tracks a log of queries.

An attacker who is quantum throughout is harder. Now we must rewind a quantum forger, and [our quantum rewinding](quantum-ledger-reductions.md) yields only one witness. We show that a forgery can be traced to at most two transactions, which the game can point to without extracting anything (Lemma P2). On two modified ledgers that should be enough, and Theorem B2 sketches the argument.

Section 4 puts heuristic numbers on the terms of both bounds. Our hybrids lose factors for the numbers of keys and memos, and with the prototype's 16-byte tags they leave the bound of Theorem B1 above 1 on a full chain.

## 1. Setting

### The ledger

The flat ledger uses three hashes. The random oracle $G$ derives a wallet's keys and randomness, and supplies the challenges of its proofs. The random oracle $G'$ serves the *block proofs*, which show that a block's wallet proofs are valid. The third hash, $h$, is a fixed Keccak sponge that circuits compute, and $h^{\mathsf{t}}$ is a call to it under the tag $\mathsf{t}$.

A signing *device* approves a *plan*, which is a payment laid out with its inputs and payees. A *host* computer proves it against an *anchor*, a recent state of the chain, and *releases* the transaction and its proof to the relays. The proof has *ports*, wide values that relays see but that stay off chain. A test called Tie checks that the short strings on chain are hashes of these. Payees find their notes by trying to decrypt each *entry* of each transaction's memo.

We use the notation of Section 3 of [the flat ledger's page](../systems/flat-ledger-theorems.md), and chiefly these values.

| Values | Roles |
| --- | --- |
| $dk$, $nk$, $bl$ | An address's viewing key, which decrypts entries; its nullifier key; and the key that blinds its account's verification key into $ak$ |
| $rcm$, $ow$, $cm$ | A note's randomness; a commitment to its owner; and the note commitment. Output 0 is the change |
| $y_f$ | The port whose hash is a note's nullifier in *epoch* $f$, here about a month. It depends on both $nk$ and $rcm$ |
| $\theta$, $B$, $a$ | A plan's randomness; the port that commits to the plan; and its short hash on chain |
| $m$ | The transaction id, which the device signs. The signature travels in the ports, and the keys of any spent note decrypt it |

### The classical theorem

An environment $\mathcal{Z}$ drives the honest wallets by *moves*, and plays everybody else, including the miners. It can Post blocks on any fork, and have wallets Plan, Release and Scan. It can also ask for disclosures: an address (Show), a viewing key (View), an address's $ak$ and $nk$ (Pak), the contents of a note (Tell), one of a note's nullifiers (List), or the witness for a delegated prover (Job). Plans and the secrets that could be disclosed are marked *open* or *closed* at their first use, and moves show only open ones.

In the game Real, $\mathcal{Z}$ faces the real wallets. In Ideal, a trusted party $\mathcal{F}$ keeps the books, and a simulator Sim writes every byte from a *leak* $L$. The leak holds public numbers such as fees, the open values, and *symbols*, which show only when two things, such as two plans, are the same. The flat ledger's page illustrates its consequences in seven numbered lines, which do not define it. Sim also tells $\mathcal{F}$ how to read each posted block. If that reading mines an honest plan twice, or with an input already spent, $\mathcal{F}$ *refuses* it and the run ends.

Theorem B there says that a classical $\mathcal{Z}$ tells the games apart with advantage at most $\Delta+\varepsilon$. Let $T$ be the total work of all parties, and let there be $U$ honest accounts with $J$ addresses each. The main part of $\Delta$ is $`6\,\mathsf{prf}+\mathsf{spr}`$. Here $\mathsf{prf}$ is the advantage against $h$ as a PRF under many keys, and $\mathsf{spr}$ is the advantage in telling real entries from *samples*, the dummy entries of unused outputs. The other terms cover decryption errors ($\mathsf{del}$ and $\mathsf{sp}$), collisions in $h$, and guessed or repeated secrets. A collision costs $T/W^{\ast}$, where the *work factor* $W^{\ast}$ is such that a collision finder succeeds with probability at most its time divided by $W^{\ast}$. The theorem's Corollary says that two users are within $2(\Delta+\varepsilon)$ of each other if their leaks have the same distribution, jointly with the oracles and everything else that they pass on, whatever Sim answers and whatever the viewer who compares them sends or posts, for as long as $\mathcal{F}$ refuses nothing.

The proof has two halves. The first leads from Real to a last game $\mathsf{L}$ by five *hops*, which together cost $\Delta$.

1. The values that $G$ derives from secret keys become uniform.
2. Entries encrypted to a closed $dk$ become samples.
3. The proofs of closed plans are simulated, by programming their challenges $\rho_i$ into $G$.
4. Under closed keys, $h$ becomes a random function, in four layers of keys.
5. Some of the resulting uniform values are *planted*. Each is replaced by $h^{\mathsf{pl}}(s^{\ast})$, for a fresh $s^{\ast}$ and a tag that no circuit uses, so that a witness that computes it gives a collision.

The last game equals Ideal until a bad event *halts* it, and the second half of the proof bounds the probability of a halt by $\varepsilon$. Four kinds of halt are easy. In a *meet* or a *collision*, two values that should differ agree. In a *stale* try, a point that Sim may have to program has already been queried. In a *blind* hit, $\mathcal{Z}$ pays an address that it has not been shown. The fifth kind is a *stray* chain, which roughly means one with a forged payment. Ruling it out takes the soundness of the proofs, and this is where $\mathcal{Z}$ is rewound.

That $\mathsf{L}$ equals Ideal is Theorem II of [the page on that last step](../zero-knowledge/privacy-theorem-last-step.md), with its Lemmas 9 to 14. Its *stops* are the five halts and two events, New and Repeat, in which honest random values recur. The uniform values that the hops introduce are the *cells* of a game.

### What we keep, and what we add

We keep the hypotheses of Theorem B throughout. In particular, wallets validate the chain themselves, marks are static, and no upgrade changes the length of epochs, the lag or life of anchors, the tree depths or the block capacity. Attackers are explicit programs with no advice, and cannot read the private channels listed in Section 4.

The oracles $G$ and $G'$ can now be queried in superposition, so the simulator cannot keep a log of queries. Our Sim holds two uniform functions, $G_0$ and $G'$. An answer of $G$ in a proof has three parts: the bits $g$ that must be zero, for which the prover tries nonce after nonce, the link $lk$ to the next round, and the challenge $\rho$. At a simulated release, Sim reads $g$ and $lk$ from $G_0$, and overwrites only the challenge at the accepted point of each round. It answers queries to $G$ from $G_0$ with these points laid over it. In all else it is the simulator of Theorem II, and we change $\mathsf{L}$ in the same way. Theorem B's simulator works in time $O(T\log T)$. Ours holds whole functions, and we give no bound on its running time.

Every game computes each release, and each verdict on a block, once and keeps it. In Real this changes nothing, since the oracles are fixed functions.

The *hidden keys* are the secrets from which an honest account derives values by $G$. They are its seed, its view root $vr$, the host's keys $hk$, $ck_0$ and $ck_1$, the seeds $ec$ of encryption randomness, and the keys of the provers' random tapes. Each has 32 bytes and is never shown, and we put $p_0=2^{-256}$. We require that a hidden key is read only in the key field of a point (tag, key, rest) of $G$, that points parse uniquely, and that the tag and the rest determine which kind of key an honest party uses there.

### Hidden points

Hop (1) changes $G$ at points that contain a hidden key. How likely is a quantum program to notice?

Suppose that one of $N$ points is marked at random, and a program makes one phase query on the uniform superposition. The mark moves its state by $2/\sqrt{N}$, and anyone who is then told the point can detect the change with about that advantage. But a program that is never told does not know in which direction to look. It can test whether its state is still uniform, and that has advantage just under $4/N$.

The lemma extends this to any program, and the example shows that its constant cannot be lowered. Let a program make $Q$ queries, classical ones included, in $D_q$ parallel layers of fixed widths.

**Lemma P1 (hidden points).** Let $G$ agree with $\hat{G}$ outside a random set $\mathcal{S}$. Let the input $\mathrm{in}$ hold everything else that the program reads, including $G'$, and suppose that $\Pr[z\in\mathcal{S}\mid\hat{G},\mathrm{in}]\le\delta$ for every point $z$. Then the program's probabilities of output 1 under $G$ and under $\hat{G}$ differ by at most $4D_qQ\delta$.

*Proof.* Fix $\hat{G}$ and the input, and take the program to be unitary. If layer $t$ has $k_t$ queries, put $v_t=\sqrt{k_t\delta}$ and $v=\sum v_t$, so that $v\le\sqrt{D_qQ\delta}$. Let $X$ project on the states in which some query of layer $t$ lies in $\mathcal{S}$. Any unit vector $\chi$ that does not depend on $\mathcal{S}$ has $\mathbf{E}\lVert X\chi\rVert^2\le v_t^2$. The layer's operators under $G$ and $\hat{G}$ differ by some $Y$ with $Y=XYX$ and $\lVert Y\rVert\le 2$.

Let $\psi_t$ and $\psi_t+\varrho_t$ be the states before layer $t$ under $\hat{G}$ and $G$, and let $\psi$ and $\psi+\varrho$ be the final states. Then $`\lVert\varrho_{t+1}\rVert\le\lVert\varrho_t\rVert+2\lVert X\psi_t\rVert`$, so

```math
\big(\mathbf{E}\lVert\varrho_t\rVert^2\big)^{1/2}\le 2\sum_{j<t}v_j.
```

Let the observable $\Xi$ be $+1$ on output 1 and $-1$ otherwise. The difference in probabilities is the mean of

```math
\mathrm{Re}\langle\psi|\Xi|\varrho\rangle+\tfrac{1}{2}\langle\varrho|\Xi|\varrho\rangle,
```

and the second part contributes at most $2v^2$ in absolute value. For the first, write $`\varrho=\sum_t\mathsf{U}_tY(\psi_t+\varrho_t)`$, where $`\mathsf{U}_t`$ is the rest of the run under $\hat{G}$. The vector $`\mathsf{U}_t^{\ast}\Xi\psi`$ does not depend on $\mathcal{S}$ either, so the $X$ on the left of $Y$ gains a second small factor. By Cauchy–Schwarz, the first part contributes at most

```math
\sum_t 2v_t\Big(v_t+2\sum_{j<t}v_j\Big)=2v^2.
```

The total is $4v^2\le 4D_qQ\delta$. ∎

### The last step

Theorem II compares views. We need the oracles compared too, and we need to let a quantum program choose moves. Its proof gives both, because the two worlds are matched move by move on classical bytes.

**Lemma P3 (the last step).** On the flat ledger, let $\mathcal{Z}$ make classical moves and query $G$ and $G'$ in superposition at any time. Take the stops of Theorem II without the stale halt, or with it if all queries before the last release are classical. Then for each bit $b$, the probability that $\mathcal{Z}$ outputs $b$ in $\mathsf{L}$ with no stop is at most the probability that it outputs $b$ in Ideal with no refusal.

*Proof.* Fix $G_0$ and $G'$, which are independent of the cells in both games. Draw the cells of $\mathsf{L}$. Let $\mathcal{Z}$ play against Ideal, and fill the cells of Ideal from those of $\mathsf{L}$ by the rule of Lemma 9. Beside it, run $\mathsf{L}$ on the same moves.

*This is a faithful run of Ideal.* Lemma 9 names an entry of $\mathsf{L}$'s tables by a key and an input. Three inputs may be unknown in Ideal: the account's key digest under $bl$, the address's hash $pk$ under a closed $rcm$, and the plan's digest under $\theta$. Each of these keys meets only one input under that tag, so we name the entry by the key and the tag. Then each new cell of Ideal is either fresh, or an entry at a place that Ideal's past determines and that no earlier cell has used. The state of $\mathcal{Z}$, its moves and the overwritten points depend on those tables only through earlier cells. So the new cell is uniform and independent of them.

*Up to the first stop it is also a faithful run of $\mathsf{L}$.* Lemmas 10 to 14 and the check of each move in Theorem II are statements about the bytes of moves and answers. They hold however the moves are chosen, and they read no log of queries. The stale halt enters there only to let the points of a release be set. Here both games overwrite without any test. They run the same loop over nonces on the same cells and the same function, so they overwrite the same points with the same challenges, also in a release that runs out of nonces. At a Post they run the same validator on the same functions. So before the first stop of $\mathsf{L}$, the answers and the functions that $\mathcal{Z}$ meets are those that $\mathsf{L}$ would give it, and $\mathcal{F}$ refuses nothing, since it refuses only a repeat, which is a stray. What $\mathcal{Z}$ does between two moves is determined by its state, the last answer and these functions. By induction on the moves, the runs with no stop have the same distribution here as in $\mathsf{L}$ alone. ∎

## 2. Later readers

### The model

Let $\mathcal{Z}$ be classical up to the last move that anyone makes. The time $T$ is the work of all parties until then, precomputation included, counted as in Theorem B. Then a quantum program of time $`T_{\mathsf{q}}`$, the *reader*, gets the state of $\mathcal{Z}$, makes $Q$ queries to $G$ and $G'$ in $D_q$ layers, and guesses which game it is in. Earlier quantum work that feeds into no move can be delayed until then, since Real's oracles never change. Ideal is then the game with that delayed reader.

Let $C_k$ bound each of three counts: the $UJ$ addresses; the planned inputs, the planned outputs and the posted outputs, added together; and the releases and Jobs, failed or not. The bounds $T$ and $C_k$ hold whatever answers $\mathcal{Z}$ gets.

Our reductions have the same two stages as $\mathcal{Z}$. They are classical for as long as they call their challenger, and then they run the reader once. We write $\mathsf{prf}^{\ast}$ and $\mathsf{spr}^{\ast}$ for the advantages $\mathsf{prf}$ and $\mathsf{spr}$ of such programs, at time $`T+T_{\mathsf{q}}+t_s`$. The extra time $t_s$ goes into answering the reader's oracle queries consistently with the classical phase. There are three ways to do that.

- **(a)** Keep the classical phase's answers in a table, and answer elsewhere with a $2Q$-wise independent function, which [Zhandry](https://eprint.iacr.org/2012/076) shows to be exact (Theorem 6.1). We count $t_s$ as $\tilde{O}(Q(T+Q))$ gates times the length of a query with its answer. So an assumption that holds up to time $2^j$ covers only $Q\le\min(2^j/T,2^{j/2})$.
- **(b)** Let one key of a quantum-secure PRF stand for both oracles, under different tags. This adds $`4\,\mathsf{qprf}`$ to the bound, where $\mathsf{qprf}$ is the advantage against that PRF in the same running time. Now $t_s$ is $T+Q$ calls of the PRF and $Q$ lookups among $rC_k$ overwritten points, for proofs of $r$ rounds.
- **(c)** Make the assumptions relative to random oracles, which the reduction hands on to the reader. Only the lookups remain.

A lookup costs $rC_k$ gates times that length, or one step of quantum-addressable memory.

### The theorem

**Theorem B1 (later readers).** On the flat ledger, under the hypotheses of Section 1, Theorem B's bound $\Delta+\varepsilon$ on the advantage and its Corollary hold against a later reader, with $`6\,\mathsf{prf}+\mathsf{spr}`$ in $\Delta$ replaced by

```math
6\,\mathsf{prf}^{\ast}+\mathsf{spr}^{\ast}+4D_qQC_kp_0,
```

and $`4\,\mathsf{qprf}`$ more if the oracles are simulated by (b). All the other terms, including the whole of $\varepsilon$, stay classical, at time $T$ and for the fixed function $h$.

So the signature scheme and the collision resistance of $h$ are still needed, but only against the classical phase. A reader may well recover the signing key of an open account. That tells it nothing, since after hop (1) this key is independent of every other secret, and Sim draws it in the same way. In the Corollary the users are classical, the viewer is classical and hands its state to the reader, and "the oracles" are the whole functions $G_0$ and $G'$, with the overwritten points counted among Sim's answers.

### The proof

We go through the proofs of Theorem B and Theorem II, and take from them each classical claim and its price. What is new is the treatment of the oracles.

Each game below has a classical phase, which may raise a *flag* at a stop. If it does not, the reader gets a *triple*: the state of $\mathcal{Z}$ and the two functions that it may query. For a bit $b$, let $p_b$ be the probability that the flag is raised or the reader outputs $b$. Two kinds of step recur.

- In a *shared step*, two games can be run on common randomness, each with its own distribution. Outside an event $\mathsf{E}$ of the classical phase, either both raise the flag or neither does and their triples are equal. Then their $p_b$ differ by at most $\Pr[\mathsf{E}]$.
- In a *reduction*, the two games are one program with either world of a challenger, which it calls only in the classical phase. It outputs 1 if it raises the flag or the reader outputs $b$. Then the $p_b$ differ by at most $\mathsf{prf}^{\ast}$ or $\mathsf{spr}^{\ast}$. The tests for stops never read a closed key, so the program can run them.

Game 0 is Real with the stops tested, so Real outputs $b$ with probability at most its $p_b$.

*Hop (1), first step: separate the hidden points.* An *index* is a triple (owner, tag, rest). Accounts may share a seed, so we number the seeds, and the owner of a seed is its number. The owner of any other hidden key is the index of the answer from which it is cut, with its place in that answer. Draw a uniform function $G_0$ and, independently, a uniform value for every index. An honest party that would query $G$ under a hidden key now reads the value at the index. All other classical queries go to $G_0$. Let $\mathcal{S}$ be the set of points (tag, key, rest) that belong to the indices read. The reader gets $G_0$, overwritten on $\mathcal{S}$ by the values read, the first if there are several.

Let $\mathsf{E}$ say that a query to $G_0$ lies in $\mathcal{S}$, or that two indices have one point. Sample both games lazily. Outside $\mathsf{E}$, each new point gets a fresh uniform value in both, and the points that the classical phase has not touched are still uniform at its end. So this is a shared step.

The new game does not test for $\mathsf{E}$, and its classical phase never reads a hidden key. Fix $G_0$, $G'$, the randomness of $\mathcal{Z}$ and all values other than hidden keys. This fixes the run and the indices read, and leaves the keys uniform and independent. So $\Pr[\mathsf{E}]\le 1.5\,T^2p_0$, which Theorem II charges for the same two events.

*Second step: hide them from the reader.* A point lies in $\mathcal{S}$ only if its key field equals a key that was used with its tag and rest. These keys are of one kind. There are at most $U$ seeds, $vr$ or $hk$, one $ck_0$ for each plan, at most one $ec$ for each planned output, and one $ck_1$ and one tape's key for each release or Job. So there are at most $C_k$. Apply Lemma P1 with $\hat{G}=G_0$, $\delta=C_kp_0$, and the flag, the state and $G'$ as input. At a cost of $4D_qQC_kp_0$, the reader gets $G_0$ itself.

From here on, the wallets' secrets come from cells that are independent of $G_0$ and $G'$. The classical phase has the distribution that it has in the classical proof, for the environment $\mathcal{Z}$ without its reader. So any event of that phase has the probability that it has there.

*The rest of hop (1)* names the cells by symbol, drops the tests that pass until a halt, and pays for repeats among random values. The first renames cells, and the others are statements about single runs. None reads or writes an oracle. So we can run both games on the same $G_0$ and $G'$, and these are shared steps at the classical price.

*Hop (2)* has four steps. Reading honest entries from a table changes a run only if Dec fails on one ($`UJ\,\mathsf{del}`$), and refusing an entry beside its own $cm$ under other keys only if $h$ collides ($T/W^{\ast}$). Replacing the entries under closed keys by samples is a reduction to $\mathsf{spr}^{\ast}$, since only trials in the classical phase call Dec. Refusing samples under other keys changes a run with probability $`T\,\mathsf{sp}`$. The first, second and fourth are shared steps. Naming cells by symbol in hop (1) can also fail at a collision. Only shared steps lie between there and here, so those games agree until the first of their events, and one finder pays for both.

*Hop (3), first step: draw the challenges.* For each release of a closed plan, draw cells $\rho_1,\ldots,\rho_r$. The honest prover reads $g$ and $lk$ from $G_0$, takes $\rho_i$ as its challenge at the accepted point of round $i$, and overwrites that part of the answer. Sample the three parts of every answer lazily and separately. Every point of this release contains one of its first digests, so unless a try is stale, no query before the release has touched it. Within the release, a try that repeats a point repeats a failed try, and a failed try reads only $g$. So the challenge at an accepted point is read there for the first time. It is a fresh uniform value in both games, and all later queries, the reader's included, see that value. The part of $G_0$ beneath it is never read. At a stale try both games raise the flag. So this is a shared step with no error, also for a release that runs out of nonces.

*Second and third steps.* The opened columns are now known in advance, and the salt of any other column is read once, as a key of $h$. Making those Merkle leaves uniform is a reduction to $\mathsf{prf}^{\ast}$. After it, the release is a function of the oracle, the challenges, fresh cells, and the IOP's messages and opened columns. The masks behind these are read nowhere else. So the honest-verifier zero knowledge of the IOP, which the flat ledger calls (Z1), samples them exactly, for every value of the functions.

*Hops (4) and (5)* are five more reductions to $\mathsf{prf}^{\ast}$. Every call under a closed key is made by a wallet or by a test, in the classical phase. Between the reductions, the classical proof renames as a cell the sum of a value and a pad that is read once. That is exact up to the flag, again for every value of the functions. We have reached $\mathsf{L}$.

*The last step.* By Lemma P3, $p_b$ in $\mathsf{L}$ is at most the probability that Ideal outputs $b$ with no refusal, plus the probability of a stop in $\mathsf{L}$. A stop is an event of the classical phase. Theorem II's last game differs from ours only in drawing the whole answer at each try from fresh cells. Until a stale try these points are new, so the two classical phases have one distribution up to the first stop. Theorems B and II therefore bound a halt by $\varepsilon$, and New and Repeat within $\Delta$. The replays of Theorem C, the forger and the other finders behind $\varepsilon$ run the classical phase alone, and never start the reader.

*The reader's oracles in a reduction.* In (a), the program samples $G_0$ and $G'$ lazily. Given the classical phase, each function that the reader gets is a table of at most $T$ answers laid over a uniform function, and a query to it takes one query to that function. In (c) it passes queries on, and lays the overwritten points over the answers. In (b), replace $G_0$ and $G'$ by the PRF just before the reduction to $\mathsf{spr}^{\ast}$, and restore them just after it. Replace them again after the first step of hop (3), and restore them after hop (5). Each swap is a program that runs a whole game on its challenger's function, and costs $\mathsf{qprf}$. While the PRF is in place there are only reductions and steps that are exact for every value of the functions.

*Adding up.* Let $\Gamma$ be the stated bound, let $r_b$ be the probability that Real outputs $b$, and let $i_b$ be the probability that Ideal outputs $b$ with no refusal. We have shown that $r_b\le i_b+\Gamma$ for both bits. Whatever follows a refusal, Ideal outputs 1 with a probability between $i_1\ge r_1-\Gamma$ and $1-i_0\le 1-r_0+\Gamma=r_1+\Gamma$. This gives the theorem.

*The Corollary.* Fix $G_0$, $G'$, Sim's cells and the viewer's randomness. A query changes nothing in Sim, so Sim and the viewer together are a deterministic rule for answering the user and $\mathcal{F}$. By hypothesis, the ideal runs of the two users can be coupled so that this rule gets the same inputs in both, until $\mathcal{F}$ refuses in one of them. The triple is a function of those inputs, so with no refusal the reader gets the same triple, and we let it give the same output. Mark the second user's probabilities with a prime. If the first run ends in $b$ with no refusal, the second ends in $b$ or in a refusal, so $`i_b\le 1-i'_{1-b}`$. Hence $`r_b\le\Gamma+1-i'_{1-b}\le 2\Gamma+1-r'_{1-b}=2\Gamma+r'_b`$, for both bits. ∎

### Late reads

A user may disclose a viewing key, marked open from the start, long after the fact and to someone who is already quantum. So let the reader also make the moves Show, View, Pak, Tell, List and Scan, classically, on the accounts named and the blocks posted in the classical phase. In Ideal, Sim receives the leak of each such *late read* when it is made. In the Corollary these moves remain the user's. It may make them at the reader's request, and its late work counts with the reader's.

**Proposition P4 (late reads).** Let $T$ also cover making once every Show, View, Pak, Tell and List that the marks allow, and listing the credits of each valid block to each account. Let $`T_{\mathsf{q}}`$ also cover assembling the answers to the reader's Scans from those lists. Then Theorem B1 and its Corollary hold against a reader that makes late reads.

*Proof.* Let $\mathcal{Z}^{+}$ run $\mathcal{Z}$, then make all those moves and collect the answers in a table. The credits of a block are what a Scan finds on it and not on its parent, and the tests for halts compute them anyway. Let its reader answer late reads from the table. For a Scan it collects the credits along the chain, and calls a note live if none of its $2^{10}$ listed nullifiers is filed in the proper epoch.

Wallets keep no state, so in Real this is the same experiment. The hops of Theorem B1 lead to $\mathsf{L}$ with $\mathcal{Z}^{+}$, whose stops have the stated probability at this $T$. Compare it, on the same cells, with $\mathsf{L}$ for $\mathcal{Z}$ and a reader whose reads are moves. A read overwrites no point, and its answer in $\mathsf{L}$ does not depend on earlier reads, so the answers agree. A read makes no plan, release or block and names no account, so it can set off only a meet, a collision or Repeat. These compare values that $\mathcal{Z}^{+}$ also causes to be computed or shown, so a stop here implies a stop there. Lemma P3 now applies to $\mathcal{Z}$ with the reader's own moves. For the Corollary, the functions no longer change. So by the averaging argument of [the one-run lift](../../12-quantum-proofs.md#the-one-run-lift), the reader acts on each triple as a mixture of deterministic rules for choosing its requests and its output, and the hypothesis covers each rule. ∎

### Fewer keys

Every account tests every transaction for change of its own. Each such trial derives a key $rcm_0$ from a hash $\eta$ of the transaction's first entry, which makes for very many keys. But a trial on an $\eta$ from none of the account's own plans can credit a note only at a halt, so we can drop these trials before any key of $h$ is replaced.

**Proposition P5 (fewer keys).** Theorem B1 holds with Theorem B's $\Delta+\varepsilon$ added once more, and with $\mathsf{prf}^{\ast}$ games that together use fewer than $2^{16.1}C_k$ keys, for the wallet proof of the flat ledger's Section 6.

*Proof.* Take the game after the first step of hop (3), before the swap of (b). Its remaining hops and stops, followed classically, show that it raises the flag with probability at most $\Delta+\varepsilon$. Now drop the trials, and drop their values from the tests for stops. The $cm$ of a dropped trial lies under a closed $ow$, so a fit would be a stray or a meet, as in Lemma 12. If a later plan of the account has this $\eta$, that is New or a collision. So on runs with no flag nothing changes, and the step lowers $p_b$ by at most $\Delta+\varepsilon$.

The remaining hops are reductions and exact steps. The exact steps need a witness for each release that passes its tests, and they need each pad and each derived key to be drawn at an input of its own, as in Lemma 9. Both rest on New, Repeat, collisions and terms that we keep. The hops lead to $\mathsf{L}$ without these trials. By the same argument, on runs where $\mathsf{L}$ does not stop, that game does not stop either and gives the same triple. So its $p_b$ is at most that of $\mathsf{L}$.

It remains to count keys. Test first whether two plans share an entry or an $\eta$, or two keys credit one output. After hop (2) each of these implies New, Repeat or a collision, so the game may raise the flag there. Then each posted output has at most one trial under a closed $ow$, and at most one credit.

| Game | Keys | Per unit of $C_k$ |
| --- | --- | --: |
| Salts | One for each column of a release. Columns are points of a field of $2^{16}$ elements | $2^{16}$ |
| Layer 1 | $ok$ | 1 |
| Layer 2 | $bl$ and $nk$; $rcm$ for planned outputs and seeds $s$ for planned dummy inputs; $\theta$ | $2+1+1$ |
| Layer 3 | $ow$ for planned outputs, and the nullifier keys $kx$ of posted ones | 1 |
| Layer 4 | The key $k$ that encrypts a release's signature | 1 |
| Plants | $y_f$ for $`f<2^{10}`$, of posted outputs and planned dummies; $B$; $ak$; open $ow$; $cm$ of planned outputs and of trials; $cm$ of change, for each release | $2^{10}+5$ |

The sum is $`66{,}572<2^{16.1}`$. ∎

A hybrid argument over these keys, in which the reduction samples the other random functions lazily, bounds the six terms together by the number of keys times the advantage against one.

### Two readings of the theorem

**Disclosed viewing keys.** Suppose that every $dk$ is marked open. The leak then holds the address (with its account, if $bl$ is open), value, $rcm$ and text of each output to a payee, and shows which outputs are unused. Hop (2) replaces no entry, so $\mathsf{spr}^{\ast}$ drops out, and the bound holds even against a reader who breaks the KEM. Spends can still be hidden: a real input leaks only a symbol exactly when its $nk$ is closed, or it spends change whose $rcm_0$ is closed. An input that does show its note also shows its account and the approval, if its $bl$ is open.

**Locality.** We can also let $\mathcal{Z}$ run every account except those being compared, provided that the others share no seed with the compared accounts and pay them only at addresses that Show can disclose. Real is unchanged. The leak grows, since payments to and from the other accounts are open, and the Corollary then asks for equal leaks in this larger sense. The step in Proposition P5 can also drop the trials under a closed $ow$ on transactions that no honest wallet released, at no further cost, since a fit there is a stray. Then $C_k$ need count posted outputs only where they are credited to the compared accounts. That includes any dust that $\mathcal{Z}$ sends them, so a small $C_k$ remains an assumption.

## 3. Quantum throughout

Now $\mathcal{Z}$ queries $G$ and $G'$ in superposition from the start, though its moves remain classical. We draw on [the quantum reductions for the ledger's safety](quantum-ledger-reductions.md), which we call the safety page. It has Lemmas 5 and 12–16, Theorems S, Q, D, A1 and A2, and Corollary Q′. As on that page, $\mathrm{Col}(f)$ is the success probability of an explicit collision finder for $f$, the function $`h_{\omega}`$ is $h$ truncated to $\omega$ bytes, and $`\mathrm{Col}_j`$ is the probability that one run shows a collision on $j$ bits of $h$ with no witness extracted.

The assumptions are now made for quantum programs that call their challenger classically. With both oracles simulated, these programs take time $T'=\tilde{O}(T)$ on a machine with quantum-addressable memory. Plain circuits would take about $T^2$, which makes an assumption on 32-byte keys vacuous from $T=2^{64}$, honest work included.

### The hops

The main change is in hop (3). The classical simulator halts if a point that it needs has already been queried, and for queries in superposition that test has no meaning. So we drop the stale halt, and every game from hop (3) on overwrites the point regardless, as Sim does.

This works because the points are hard to find. Each contains the proof's first digest $d_1$, a hash of $\lvert d_1\rvert$ bits under a fresh secret key. The prover tries up to $2^{b_1+11}$ nonces, each giving another digest, until $b_1$ bits of the oracle's answer are zero. For the worst of the ledger's proof types, put

```math
\delta_1=2^{b_1+11-\lvert d_1\rvert}\,T+\mathsf{prf}_1.
```

The first part bounds the probability that one of that many uniform digests appears among $T$ queries. The second pays for treating them as uniform. It is the larger advantage of two programs against a single key of $h$, which the proof describes and which take time $T'+2^{b_1+11}$.

**Proposition V (views; sketch).** Let every run have at most $N_G$ hidden keys and $N_R$ simulated releases, and let it make $Q$ queries in $D_q$ layers, those of honest parties included. Up to the first halt, the views of $\mathcal{Z}$ in Real and in Ideal are within

```math
\Delta_q=\Delta+4D_qQN_Gp_0+2\sqrt{N_R\delta_1},
```

where $`\mathrm{Col}_{8\omega}`$ replaces $T/W^{\ast}$ in $\Delta$.

*Proof sketch.* The remaining halts are tests on classical bytes. In hop (1), list distinct keys in advance, and apply Lemma P1 to one level of keys at a time: the seeds, then $vr$, then $hk$, then $ck_0$ and $ck_1$, then the rest. Honest parties read their values from the lemma's input. In hop (2), $\mathsf{del}$ stays at $T$ times the KEM's failure rate, because the seeds $ec$ are hidden. Hops (2), (4) and (5) run $\mathcal{Z}$ once.

For hop (3), purify the oracle as [Zhandry](https://eprint.iacr.org/2018/276) does. Each answer becomes a register, an *oracle cell*, that starts in the uniform superposition, and those that have left this state form a database of the queries. Give separate oracle cells to the three parts $g$, $lk$ and $\rho$ of an answer. A failed try reads only $g$.

In world 0 the prover reads the $\rho$ cell of each accepted point. In world 1 it first swaps that cell for a fresh one, which amounts to programming. If the old cell was still uniform, the swap does nothing.

Let $\psi$ be the state of world 0, and let $\chi$ be that of world 1 with the swapped-out cells projected on the uniform state. At a release, let $X$ project on the states in which all the $\rho$ cells under its possible first digests are uniform. The two provers differ by a contraction that fixes the image of $X$, so the release moves $\langle\psi|\chi\rangle$ by at most $`2\lVert(1-X)\psi\rVert\,\lVert(1-X)\chi\rVert`$.

To bound these norms, stop either world at a random release and measure the database. The release's digest key is fresh, so we can get its digests from a PRF challenger and look for them in the database. These are the two programs, and they show that each squared norm has mean at most $\delta_1$. At the end, then, $1-\mathrm{Re}\langle\psi|\chi\rangle\le 2N_R\delta_1$, and the worlds are within $(1-\lvert\langle\psi|\chi\rangle\rvert^2)^{1/2}\le 2\sqrt{N_R\delta_1}$. Lemma P3, without the stale halt, leads from the last game to Ideal. ∎

To get privacy from this we still have to bound the probability of a halt, and above all of a stray chain.

### Naming the culprit

The game keeps a list of *terms*, the values that only an honest wallet should be able to use. They are the $y_f$ of credited notes, the $B$ and the dummy inputs' $y_f$ of closed plans, and each $cm$ under a closed $ow$, including those that scanning merely tries. Call a transaction *released* if its statement is that of an earlier release, which is kind (a) in the classical proof. Any other transaction has a *fault* in two cases.

- It shows a term, or a term's hash, as a nullifier, as its $a$ or as an output's $cm$. An input is excused only if the transaction has the $m$ of an open plan that lists this note in this position.
- It has the $m$ of an open plan, but *departs* from that plan. That is, it has other signed data or other change, a fee above the plan's cap or an anchor past the plan's last; or an input that the plan lists is not a leaf of the note tree at the transaction's anchor, does not have the nullifiers shown for it, or is still unspent afterward.

A chain is stray if one of its transactions has a fault, or if it repeats a $cm$, a plan or the spend of a credited note.

The classical proof extracts a witness for every unreleased transaction of a stray chain. We instead fix a rule that reads only statements and the game's state. It takes the least stray chain, and on it the first stray transaction, the *culprit*. Unspent notes are judged on the chain truncated after the transaction's block, while terms and credits come from the whole game. A repeat is blamed on the later transaction.

A culprit exists. The only fault that truncation could hide is that a plan's input remains an unspent leaf. If that holds on the whole chain but not on the truncated one, the input has a later leaf. So either its $cm$ repeats, or it was no leaf when it was taken.

The rule takes the culprit's first fault, looking at the shown values first. If the culprit only repeats something, it also takes the earlier transaction. It *lists* those of the two that were not released.

### With pins

The first modified ledger, in Section 5 of the safety page, puts statistically binding commitments in the ports. For a 32-byte secret $y$, one output of $h$ is split into three parts, hd, ky and sp. The *pin* of $y$ is the 72-byte string $`[\![y]\!]=\mathrm{hd}\oplus\mathsf{M}(\mathrm{ky}\Vert\mathrm{sp})`$, for a public random matrix $\mathsf{M}$ drawn from $G$. Except with probability $2^{-63}$, the matrix *binds*: each pin determines its ky and sp (Lemma 12).

These two parts supply one-time pads. The port $ow$ is now the pin of $rcm$ followed by the padded address $`ad=ak\Vert[\![nk]\!]`$, and $B$ is the pin of $\theta$ followed by the padded plan. A note's value travels padded as $vx$, beside the pin $tv$ of $rv=\mathrm{sp}(rcm)$. Anyone can compute $cm$ and $a$ from these ports. Statements also gain $zid$, an oracle digest of the blocks below the anchor.

The privacy game changes to match. Here $ad$ replaces the flat ledger's address hash $pk$, and "$`ow`$ is open" becomes "$`rv`$ is open". A Job shows the $ow_j$ and $rv_j$, and a release shows the new ports. The digest $zid$ joins the *reading* of each block that Sim gives $\mathcal{F}$, the numbers in the leak and the symbol of a release. The terms are the $y_f$ as before, the $a$ of closed plans, and each $cm$ under a closed $rv$, trials included. Only the $y_f$ are hashed before they are shown. The halt at a collision, and the work factor $W'$ for collisions on the 254 compared bits of a short hash, also cover the call that computes $a$.

No pad hides two different messages. For change this rests on $\eta$, which is new for each plan as long as the host makes the first entry from $ck_0$. The one exception is the change's $vx_0$, which moves by the public fee between transactions of one plan.

In hop (2), binding makes $ow$ determine $ak$. Hop (4) now has five layers of closed keys: first the key $ok$ for change; then $\theta$, $bl$, $nk$, $rcm$ and the dummies' seeds $s$; then $rv$ and the ky of $\theta$, $nk$ and $rcm$; then each note's nullifier key $kx$; then the key $k$ that encrypts the signature. Since (pin, ky, sp) is a bijective image of one output of $h$, this hop makes $B$, $ow$, $tv$, $vx$ and $`[\![nk]\!]`$ uniform where their keys are closed. Sim draws them by symbol, and computes $a$ and $cm$ from them. It draws $vx_0+\mathrm{fee}$ once for each plan, and also draws an open $rv$ if its $rcm$ is closed.

Hop (5) plants only the uniform $y_f$, and $ak$ under a closed $bl$. The other terms need no planting, because a uniform string is almost never a pin: there are at most $2^{256}$ pins of a kind among $2^{576}$ strings. Let **Seed** be the event that one of the uniform strings is, or starts with, a pin of the kind that its field holds. It has probability at most $T2^{-320}$. Outside Seed, collisions and repeated randomness, binding gives each $cm$ a single note, as the step from the last game to Ideal requires.

### Convicting the culprit

The safety page has two ways to convict a transaction from its *label* $\lambda$, which holds its statement, its ports and its history. A label is *sound* if it is well formed and its history matches the statement's roots, and *plain* if also no $cm$ repeats in that history.

- The transaction is **False** if its label is plain and no secrets validly open its plan (v1), its inputs as unspent leaves with the nullifiers shown (v2), and its output values, in balance (v3).
- A *charge* is a string of clear data, such as the opening of an honest note. It refutes (**Ref**) a transaction with a sound label that shows the note's $y_f$ and yet has the wrong epoch (r1), spends a note that is absent or already spent (r2), has a plan that lists another input (r3), or carries an invalid signature (r4).

If $\mathsf{M}$ binds, then in either case a single witness gives a collision in $`h_{\omega}`$ (Lemmas 13 and 14).

We add two kinds of charge for planted values. A charge may now hold an $s^{\ast}$ and a partial opening $o'=(ak,nk,rcm,v,a,j)$. A transaction has ports $y_i^d$ for its inputs $i\le n$ and its one or two epochs $d\le p$. Say that $\mathrm{Ref}^{+}$ holds if Ref does, or if $\lambda$ is sound, $i\le n$, $d\le p$ and

- **(r5)** $y_i^d=h^{\mathsf{pl}}(s^{\ast})$; or
- **(r6)** $y_i^d=y_f(o')$ with $`f<2^{10}`$, and $ak=h^{\mathsf{pl}}(s^{\ast})$.

Lemma 14 extends to $\mathrm{Ref}^{+}$. A witness computes $y_i^d$ under the tag $\mathsf{nf}$ or $\mathsf{dm}$, never under $\mathsf{pl}$. In (r6), since $ow$ determines its pad, the witness also computes this $ak$ under the tag $\mathsf{ak}$, unless it has given a collision already.

Two events remain. **Clear** is a collision of $h$, on $\omega$ bytes or on the 254 compared bits of a short hash, among calls that need no witness: those of the last game, and those of Tie on the wallet proofs that the block proofs yield. **Forge** says that the signature $\sigma^{\ast}$, decrypted from the culprit's ports with the keys of the note that it names, verifies on an $m$ that belongs to no plan of that note's account.

**Lemma P2 (strays).** Suppose that $\mathsf{M}$ binds, that no two of the seeds and keys that the last game draws uniformly agree, the $s^{\ast}$ included, and that no two of the uniform strings that stand for pins agree. Let the first halt of the last game be a stray chain. Let the chain's ports pass Tie, and let its labels hold its own history, as Lemma 5 provides. Then Clear, Seed or Forge holds, or a listed transaction is False, or one charge at the culprit has $\mathrm{Ref}^{+}$.

*Proof.* Suppose that none of these holds. No $cm$ repeats before the culprit, so the labels up to it are plain. Each listed transaction therefore has secrets that meet (v1)–(v3). Since Clear fails, any $a$, $cm$ or nullifier of the game that such a transaction shows stands in a field of its own kind, and comes from the same ports as in the game. We go through the ways of being stray.

(i) The culprit shows the $a$ of a closed plan, or a $cm$ under a closed $rv$. Then (v1) or (v3) opens a uniform string as a pin, which is Seed.

(ii) It shows a nullifier whose $y_f$ was planted. This is (r5).

(iii) It shows the nullifier of a note with $nk$ and $rcm$ open. If $bl$ is closed, then $ak$ was planted, and this is (r6). Otherwise the game holds the whole opening. Since (r4) fails, $\sigma^{\ast}$ verifies, and since Forge fails, $m$ belongs to a plan. If that plan is closed, we are in case (i). If it is open, then since (r1) and (r3) fail, it lists this note in this position, and the input is excused.

(iv) It has the $m$ of an open plan. Then its $B$, $ow_0$ and $tv_0$ are the plan's, so by binding its secrets open the plan's numbers, change and inputs $c_i$. By (v2) each $c_i\ne 0$ is a leaf. That leaf holds a single note, whose nullifiers its pins fix. So the culprit does not depart from the plan.

(v) It repeats something. For a released transaction, the wallet's own tests take the place of (v2), since it saw the same roots. Two spends of one note are then excluded as in step (2) of Lemma 15: the first records a nullifier, which (v2) or the validator finds at the second.

In any other repeat, the two transactions share $a$, $B$ and $id$, which names their first input from the transparent pool of public coins. If this $a$ is a closed plan's, both are releases of that plan. In any case they have the same $c_i$. If one of these is nonzero, both spend one leaf with one sequence of nullifiers, which is excluded in the same way. If all are zero, the fee must come from the transparent pool, and the input $id$ is spent twice, which that pool forbids. ∎

### The theorem

The second modified ledger, in Section 6 of the safety page, keeps notes as they are. Its $zid$ digests only the leaves and past epochs' nullifiers, rather than whole blocks. Each wallet proof carries the short part of its witness encrypted under a 32-byte key $ke$, which the sender's host derives and never shows, beside a hash of $ke$.

A *key* of a transaction is any preimage of that hash, so two keys are a collision in $h$. A key is *valid* if what it decrypts is a valid payment on the label's history. The reduction finds this *searched key* by Grover's algorithm. The time $t_K=(\pi/2)\,2^{128}+5T'$ covers the run and one search.

**Theorem B2 (quantum throughout; sketch).** Take the hypotheses of Section 1. Put $\delta_2=2^{-63}+T2^{-320}$. For any $t_0$, put $`\mathsf{bld}=4T/t_0+\mathrm{Col}(h_{\omega})+Tp_0`$, with a finder of time $T'+t_0$.

**(a)** On the ledger with pins, Theorem B, its Corollary, the results of Section 2 and Proposition V hold with $`7\,\mathsf{prf}`$ for $`6\,\mathsf{prf}`$, with $2^{-63}+\delta_2$ added to $\Delta$, and with $\delta_2$ added to $\varepsilon$.

**(b)** On that ledger, take also the model, the caps on the chain's size and the hypotheses of Theorem A1. With the $\Delta_q$ of (a), a $\mathcal{Z}$ that is quantum throughout has

```math
\lvert\mathrm{Real}-\mathrm{Ideal}\rvert\le\Delta_q+\varepsilon_a+\varepsilon_1+U\,\mathsf{euf}+\mathsf{bld}+T2^{-320}+T^22^{-255},
```

and the Corollary holds with this bound. Here $\mathsf{euf}$ is the probability of forging a signature under one key. As in Theorem A1, $`\varepsilon_a=2^{-63}+\kappa+\varepsilon_{\exists}+\mathrm{Col}_{254}+\mathrm{Col}_{8\omega}`$, where $\kappa$ is the error of the block proofs. The terms $`\varepsilon_{\exists}`$, for False, and $\varepsilon_1$, for $\mathrm{Ref}^{+}$, are each a whole bound of Theorem Q, rather than parts of the joint bound of Corollary Q′. The first has $N_0=2$ candidate transactions. The second has $N_0=1$, the test Val always false and $\delta_W=2^{-63}$.

**(c)** On the ledger with a searched key, Theorem B, its Corollary, the results of Section 2 and Proposition V hold unchanged. Under the hypotheses of Theorem A2, so does (b), with the $\Delta_q$ of Proposition V and with $\varepsilon_a+\varepsilon_1+T2^{-320}$ replaced by

```math
\kappa+p_{\Theta}+\mathrm{Col}_{254}+\mathrm{Col}(h_{\omega})+32\,\mathrm{Col}(h).
```

The last two finders take time $2t_K>2^{129}$. The probability $`p_{\Theta}`$ that a listed transaction has no valid key is bounded by Theorem D, with this $t_K$, $N_0=4$ and $\mathsf{m}=1$.

If no $bl$ is open, the term $`U\,\mathsf{euf}`$ drops out. In the safety page's bounds, $q$ counts the quantum queries of $\mathcal{Z}$. The $Q$ of those bounds, at most $T$, counts all the query steps of the run, and adds idle ones and those of the replay to the $Q$ of Proposition V. Any $j$ queries fit into $2j$ steps, at twice the time.

Through Theorems S, Q and D, the bound contains the proofs' soundness errors per round, times a factor that grows as $q^2$. It also contains the success of explicit programs, far slower than $\mathcal{Z}$, at finding collisions in $h$ and in [Unruh's](https://eprint.iacr.org/2015/361) *collapsing* game, which is to tell whether a superposition of preimages has been measured.

*Proof sketch.* Lemma P3 is about the unchanged ledger. On the modified ones its argument needs Lemmas 9 to 14 with the new fields. For pins these are the changes listed above, which the symbolic model of Section 5 tests. For the searched key, $zid$ joins the numbers, and the encrypted witness and the hash of $ke$ are cells of a closed plan's release. It remains to bound the probability that the last game halts.

(a) Apply the classical extraction theorem, Theorem C of [the flat ledger](../systems/flat-ledger-theorems.md), to the listed transactions. Its main line runs the reader of the block proofs, whose error $\kappa$ is part of $\varepsilon_0$. So on a clean run the ports pass Tie, the calls of Tie are calls of the run, and we fill the labels from the chain's own history. In the proof of Theorem B the excepted event Short is the union of Forge and a collision on the 254 compared bits, and we add Seed and a nonbinding $\mathsf{M}$, at the price of $\delta_2$, and repeated randomness, which we charge at the end of (b). Forge is decided within the run, so a forger that guesses the account and runs the game once bounds it by the term $`U\,\mathsf{euf}`$ that $\varepsilon$ already has. The proof of Lemma P2 uses it only under an open $bl$. Outside Short, that lemma leaves three cases. Clear is then a collision on $\omega$ bytes between two calls of the run, and needs no witness. If a listed transaction is False, or a charge has $\mathrm{Ref}^{+}$, any witnesses give a collision, by Lemmas 13 and 14. A meet is a case of Clear, Seed or repeated randomness. For a blind hit, redraw the randomness behind the address's $ak$ until the hit recurs, at four calls per draw. New randomness gives either the old $ak$, or a new input that is hashed to the posted $cm$, and so a collision.

(b) Let the run be $\mathcal{Z}$ with the last game, purified, and idle after the halt. With each verdict the game keeps *records*, each holding a proof's type, statement, digests and challenges. The run ends by replaying the stray chain's queries to $G'$, and the digests of the kept records, of their types and of the simulated statements. Overwritten challenges lie in the run's workspace $\mathsf{A}$, so a query stays diagonal in its address and in the oracle cells, as the safety page's model requires.

Theorem S reads the wallet proofs out of the block proofs, on states that pass a test $\Pi_0$. Here let $\Pi_0$ ask for three things: the validator's tests on the kept records, with the block proofs' challenges and $\mathsf{M}$ taken from the oracle cells; the predicate Cons, that the database agrees with the replay; and that the listed records agree with the oracle cells. These are the cells of $G_0$, which overwriting leaves alone, so a kept record disagrees only if its point had been overwritten when it was made. Under Cons its statement is then that of an earlier release, perhaps one that ran out of nonces, so it is not listed. The proofs of Theorem S and Lemma 5 read no oracle cell of a wallet proof, so they stand.

Now apply Theorem Q twice, selecting by its local test on the list, and for $\varepsilon_1$ also by $\mathrm{Ref}^{+}$. For Forge, guess the account, whose key is generated from uniform randomness, and run once, reading one block proof. Meets are as in (a). So are blind hits, since the posted bytes are classical and $\mathcal{Z}$ stays at rest while we redraw. Giving up after $t_0$ calls costs $\mathsf{bld}$. Here and in (a), we charge repeated randomness to the term $T^22^{-255}$ of the classical bound. A hash call of the run reads each drawn seed, key and $s^{\ast}$, and no call reads more than two that no earlier call has read. So there are at most $2T$ of these 32-byte values, and two agree with probability at most $T(2T-1)2^{-256}$. That leaves $T2^{-256}$. Each uniform string of 72 bytes replaces the one call that would compute its pin, so there are at most $T$, and two agree with probability at most $T^22^{-577}$, which fits as long as $`T<2^{320}`$. Keys computed from open seeds, pads, padded values such as $vx$, challenges and salts may repeat.

(c) The key $ke$ is derived from $ck_1$, which depends on its plaintext. In a closed plan it is read once, as a prefix of $h$, so it joins the first layer of hop (4). On this ledger, equal roots give equal $zid$. The run, the list and $\Pi_0$ are as in (b).

Except with probability $`p_{\Theta}`$, each listed transaction has a valid key. If one of the two has several keys, we guess which transaction it is and search twice, the second time for a key other than the first. Each search succeeds with probability at least 1/4 (Lemma 16(c)), so this case has weight $2\cdot 4\cdot 4=32$. Otherwise the search is exact, and Lemma 16(b), whose condition on ports is one of Tie's tests, gives the listed witnesses.

These suffice. A planted value collides with its call under $\mathsf{pl}$. Open nullifiers and plans follow steps (i), (ii) and (iv) in Section 4 of [the flat ledger](../systems/flat-ledger-theorems.md). Two transactions that make one $cm$ agree in $a$, in $B$, in the plan's digest $D$ and in the opening of any real input, so step (iii) applies. ∎

### Extensions

These arguments use little about the proof systems. Of the wallet proof they use (Z1), completeness, its sizes, the layout of its tape and the safety page's theorems. Of block proofs they use $\kappa$ and one deterministic extractor, and for Theorem B2 also Theorem S and Lemma 5. So they extend, as sketches, to the shorter proofs of [our main parameter set, W](quantum-ledger-reductions-set.md) (S14 and S16), given the two coding results on which those rest. There Theorem K1 or K2 may bound $`p_{\Theta}`$.

Two options for the signer (S15) add terms. With long signer keys and some $bl$ open, B2(c) gains the whole bound of Theorem S4.6 of [the options supplement](quantum-ledger-reductions-options.md), for one charge. If signers may refuse, with probability $`\mathsf{cor}_S`$, and no $bl$ is open, the bound on the halt gains $`(U+C_k)\mathsf{cor}_S`$, where $C_k$ also bounds the plans (the sketch after Theorem K4). For an open $bl$, S15 expects the bound on the halt to gain a further $`U\,\mathsf{tuf}`$, where $\mathsf{tuf}$ is the success in making the signer refuse, but gives no proof; that $\mathsf{tuf}$ is small is a further assumption on the signer.

[The supplement on memos](quantum-ledger-reductions-memos.md) *binds* each entry to its payment, by a seed that joins the first layer of hop (4). Its Theorem B3, also a sketch, removes most of line 7 of the leak, in which a copied entry is credited with its closed text. It needs a closed $dk$ and honest payers on a safe address channel, so it gains nothing with disclosed viewing keys or under *Locality*.

## 4. Assumptions and numbers

We assume published notions for one key, which our hybrid arguments extend to many.

| Term | Notion | Loss |
| --- | --- | --- |
| $\mathsf{prf}^{\ast}$, $\mathsf{prf}$ | Keyed $h$ is a PRF against quantum programs with classical calls: [Zhandry](https://eprint.iacr.org/2012/182), Definition 2.2, and for two stages [Bindel et al.](https://eprint.iacr.org/2018/903), Figure 15 | The number of keys |
| $\mathsf{qprf}$ | Some function, not necessarily $h$, is a PRF under superposed calls: Zhandry's Definition 2.3 | 4 |
| $\mathsf{spr}^{\ast}$, $\mathsf{spr}$ | Strong pseudorandomness under chosen ciphertexts: [Xagawa](https://eprint.iacr.org/2021/1323), Definitions 2.9, 2.10 and 2.13. Samples come from the simulator of [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086), Theorem 2.13. Theorem S8.1 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md) composes the KEM and the cipher | Keys times entries |
| $\mathsf{euf}$ | Unforgeability of a perfectly correct signer, in quantum time for Section 3: [Hülsing and Kudinov](https://eprint.iacr.org/2022/346), Definition 15 | $U$ |

Bound memos add $\mathsf{pm}$, the largest probability of any one encryption key ([Duman et al.](https://eprint.iacr.org/2021/1351), Section 3), with a loss of $2T$. For signers that may refuse, $`\mathsf{cor}_S`$ is from [Kosuge and Xagawa](https://eprint.iacr.org/2025/904), Section 2.2, and $\mathsf{euf}$ follows [Devevey et al.](https://eprint.iacr.org/2023/245), Definitions 7 and 8.

The channels to the device, to a delegated prover and for passing addresses must be unrecorded or safe against the attacker. The oracles are ideal. That [the BLAKE calls in our prototypes](../systems/hash-modes.md) can stand for them is an assumption.

### The size of the PRF terms

For one key of a random function, Lemma P1 bounds the advantage of $`T_{\mathsf{q}}`$ calls by $`4T_{\mathsf{q}}^2p_0`$, which reaches 1/2 at $2^{126.5}$. We put this value into the hybrid over the $2^{16.1}C_k$ keys of Proposition P5. That is a heuristic, because the games run circuits that compute $h$, and so cannot treat it as an oracle. It also takes $h$ to be independent of the KEM and the signer, which use the same Keccak rounds.

Counting only calls of $h$ and ignoring $t_s$, [we compute](../../code/quantum-proofs/quantum-ledger-privacy/readings/later_readers.py) the $`\log_2T_{\mathsf{q}}`$ at which the $\mathsf{prf}^{\ast}$ terms of Theorem B1 together reach a given size. For comparison with $C_k$, forty years of blocks with 910 payments every 75 s hold about $2^{34}$ payments. A payment with two inputs counts six times if an honest account makes it and twice if $\mathcal{Z}$ does, which gives $2^{36.4}$ or $2^{34.8}$. So only the last column has room for all the accounts of such a chain. The second needs $\mathcal{Z}$ to run most of them, as in *Locality*, and the first also assumes that the compared accounts receive little dust.

| Size | $C_k=2^{20}$ | $C_k=2^{35}$ | $C_k=2^{40}$ |
| --- | --: | --: | --: |
| 1/2 | 108 | 100 | 98 |
| $2^{-20}$ | 98 | 91 | 88 |

If each query also costs the reduction a lookup by gates, counted as one call for each of $6C_k$ overwritten points, the 100 falls to 63. In the other direction, Theorem K(a) of [the bounds for sponges](sponge-collapsing-bound.md) avoids the hybrid for an ideal sponge. Under the conditions of its appendix, the same heuristic [gives](../../code/quantum-proofs/sponge-collapsing-bound/readings/sponge_readings.py) an estimated 115, 107 and 105 for the first row.

### The other terms of Theorem B1

[The script for the table](../../code/quantum-proofs/quantum-ledger-privacy/readings/later_readers.py) also evaluates the other terms, in the same three columns. The term $4D_qQC_kp_0$ is smaller than the $\mathsf{prf}^{\ast}$ terms: at $D_q=Q$ it reaches 1/2 at $\log_2Q=116$, 109 and 106.

The term $\mathsf{spr}^{\ast}$ is larger, however hard the KEM's lattice problem is. Its hybrid loses up to $C_k^2$, which is $2^{70}$ and $2^{80}$ in the last two columns. The cipher's key has 32 bytes, and a search over it has advantage about $`4T_{\mathsf{q}}^2p_0`$ on one entry, counting a try as one call. The hybrid brings that to 1/2 at $`\log_2T_{\mathsf{q}}=106`$, 91 and 86. The cipher's tag costs more. S8 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md) charges $2^{-100.7}$ for each try at a Poly1305 tag, and $\mathcal{Z}$ can post up to $C_k$ tries at one entry. The hybrid makes this $2^{-100.7}C_k^3$, which is $2^{-40.7}$ in the first column and above 1 in the other two, with no reader at all. This is a loss of the hybrid, which replaces one entry at a time, and Theorem B has it too (Section 9 of [the flat ledger](../systems/flat-ledger-theorems.md)).

The classical $\varepsilon$, which Proposition P5 pays twice, grows with $T$, and $T$ includes reading the wallet proofs out of every block proof. [The flat ledger](../systems/flat-ledger-theorems.md) allows $2^{73}$ steps for this on the fullest possible chain (Section 7 there), and counts every step as an oracle query. At that $T$ and the parameters given there, the part $\varepsilon_0$ of $\varepsilon$ is $2^{-40.6}$. The time $T$ also covers $UJ$ trial decryptions for each entry, up to $C_k^2$ in all. That is $2^{80}$ in the last column, where $\varepsilon_0$ is $2^{-33.6}$.

The part $`U\,\mathsf{euf}`$ of $\varepsilon$ can be larger still. The prototype signs with SLH-DSA-128f, whose secret seed has 16 bytes, so a search for it makes $\mathsf{euf}$ at least about $T2^{-128}$. At $T=2^{73}$, with two addresses to an account and $U=C_k/2$, the term is at least about $2^{-36}$, $2^{-21}$ and $2^{-16}$, whatever the reader does. But here $U$ need count only the accounts with an open $bl$. The proof of Theorem B uses a forgery only under an open $bl$, and an account's keys are marked when it is first named, so the forger can guess among those accounts alone. [The page on many keys](../signing/hash-signer-many-keys.md) gives signers whose bound loses less.

### The terms of Theorem B2

The figures of the safety page do not transfer to Theorem B2, because they leave out the work of scanning. Here too $T$ covers up to $C_k^2$ trial decryptions, which in the last two columns is past the $2^{64}$ at which plain circuits make the assumptions vacuous.

The proof of Proposition P5 gains nothing against a $\mathcal{Z}$ that is quantum throughout, since it would pay the very bound that is sought. So each trial for change keeps its three keys. Up to $C_k$ accounts try up to $C_k/2$ posted transactions, which makes up to about $1.5\,C_k^2$ keys. By the same heuristic, the $\mathsf{prf}$ terms reach 1/2 at $\log_2T'=106$, 91 and 86, and the term $2\sqrt{N_R\delta_1}$ at $N_R=C_k$ does so at 115, 107 and 105. With a 16-byte seed, a quantum search makes $\mathsf{euf}$ about $T^{\prime 2}2^{-128}$. So for SLH-DSA-128f, with some $bl$ open, the bounds of B2(b) and (c) are vacuous from about $T'=2^{64}$ at the latest, honest work included. [The bound on theft by a quantum attacker](../signing/hash-signer-many-keys.md) meets the same limit for signers with 16-byte values.

## 5. Limits, related work, Lean and tests

Theorem B1 relies on the soundness of the proofs while the ledger runs, and ends at the first move that uses quantum work. Neither theorem covers superposed calls to wallets or devices, adaptive marks, a seed revealed later, timing, devices that make proofs, or the variant with tags in S5 of [the options supplement](quantum-ledger-reductions-options.md).

### What the modified ledgers expose

Pins add two lines to the leak.

- **Line 8.** Through $zid$, a release names the exact blocks below its anchor, and becomes invalid if any is replaced. So two forks with equal roots can tag a wallet by the one that it cites. And if a block is replaced by a copy in which one note's entry is spoiled, the retry that this forces tests whether the wallet is spending that note.
- **Line 9.** Whoever has $dk$ and a wallet proof can read $ad$, and so test whether an output is credited.

The ports $B$, $ow$ and $vx$ are also ciphertexts, which relays see and block proofs may open. A plan's $\theta$ shows which leaves it spends, and one guess can be tested against all pins of a kind. A relay can compute the $cm$ of a copy of a closed note, or of change at another fee. So only soundness keeps it from having a copied entry credited, as in line 7, or from changing the fee. With bound memos, it can compute only the $cm$ of change, at another fee or another $a$.

With the searched key, whoever finds one $ke$ can open a whole witness, except for the verification key if signer keys are long. If $ke$ is laid out so that the reduction can read it from the proof, faulty code that reuses a prover's tape under several sets of challenges can reveal it (S13 of [set W](quantum-ledger-reductions-set.md)).

### Related work

Attackers who turn quantum later are modeled by [Bindel, Herath, McKague and Stebila](https://eprint.iacr.org/2017/460) for signatures, and by [Bindel et al.](https://eprint.iacr.org/2018/903) for key exchange. [Choudhuri et al.](https://eprint.iacr.org/2026/015) design a private ledger to resist them.

The two kinds of step in the proof of Theorem B1 are those of [the one-run lift](../../12-quantum-proofs.md#the-one-run-lift), with oracles that the games program. Lemma P1 is a one-way-to-hiding bound, and Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) gives its square root. Bounds of order $Q^2\delta$ appear in [Huang and Liao](https://eprint.iacr.org/2026/2140) for hidden keys (Lemma 5 and the proof of Theorem 3), and in [Hövelmanns, Kiltz, Schäge and Unruh](https://eprint.iacr.org/2018/928) for independently marked points (Lemma 2.9). The latter take their bound from [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256), and trace the problem to [Ambainis, Rosmanis and Unruh](https://eprint.iacr.org/2014/296). [Kuchta et al.](https://eprint.iacr.org/2021/454) use the step that gains a second factor (Lemma 3.2). Hop (3) of Proposition V is the adaptive reprogramming of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361), for which [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998) also get a single square root (Theorem 7).

### Lean and tests

[Lean](../../lean/quantum-proofs/quantum-ledger-privacy) proves Lemma P1 for a fixed $\hat{G}$ and input (`reprogram_bound_run`), and that its constant is sharp (`reprogram_tight`). For hop (3) of Proposition V it compares the two worlds on a purified oracle, for classical provers of any number of rounds and any attacker, in terms of the norms $\lVert(1-X)\psi\rVert$ (`swap_cells`). The bound on those norms is on paper, apart from an example with a uniform salt (`swap_salted`). It also proves the cases of Lemma P2 (`stray_form_outcomes`), and that two witnesses suffice in B2(c) (`twoSuffice`). These two take the last game's state and its planted values as data. They assume that the state is formed as described, and that a release's tests take the place of (v2). Their instances are chains of two or three transactions with symbolic hash values, among them one for each outcome of Lemma P2 except Clear, which the hypotheses exclude. Lemma P3, Theorem B1 and Propositions P4 and P5 are argued on paper.

[A symbolic model](../../code/quantum-proofs/quantum-ledger-privacy) tests the step from the last game to Ideal on the ledger with pins. It treats hashes as formal expressions, and has no hops, no event Seed and no quantum queries. Real and Ideal agree on 1,100 random malicious scripts, 200 of them without $zid$, and the model catches each of 21 deliberate faults in the scheme or the leak. It also notices the deletion of each of six clauses of the rule for stray chains, four on random scripts and two on scripts aimed at them.
