# The flat ledger's random oracles, built from one-block BLAKE2b calls

[The flat design](../systems/flat-design.md) is a shielded ledger with no recursion: validators derive every challenge from digests on chain. [Its theorems](../systems/flat-ledger-theorems.md) use random oracles that take megabytes of input and give long answers. A real hash function has to build these from a small primitive. How much of the ledger's bound survives if we idealize only that primitive?

The usual tool is *indifferentiability*. A *simulator*, given the ideal oracle, imitates the primitive so well that nobody can tell this pair from the real construction and its primitive. An attacker on the real system, joined to the simulator, is then an attacker on the ideal one. The catch here is time. The ledger's reduction reruns the attacker to find a collision in a separate hash, and every rerun now includes the simulator. A slow simulator makes a slow collision finder, and so a weak bound.

We therefore call BLAKE2b on one block at a time, for which [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) give a very cheap simulator, and we chain the calls in a way that is just as cheap to simulate. Together the two simulators at most quadruple the time. The ledger's bound on *supply integrity*, that no value is created, then reaches 1/2 at $2^{111.1}$ work, against $2^{112.1}$ with ideal oracles. Six more bytes per payment bring it to $2^{112.4}$. The proofs cover classical attackers, and model BLAKE2b's block cipher as *weakly ideal*, meaning random apart from one known symmetry.

## 1. The calls

Each call in a chain is BLAKE2b-512 on exactly 128 bytes, with no key, salt or personalization string. It holds an 8-byte header, a 40-byte *slot* and 80 bytes of data. The first call's slot holds a label, which names the use. Each later slot holds a *chaining value*, the first 40 bytes of the previous output. Here is a 200-byte input:

| Call | Header | Slot | Data |
|-|-|-|-|
| 0 | first, 40 bytes of data, number 0 | the label | input bytes 1–40, then zeros |
| 1 | number 1 | from call 0 | input bytes 41–120 |
| 2 | last, number $j$ | from call 1 | input bytes 121–200 |

The last call's 64-byte output is block $j$ of the answer. For a longer answer we repeat only that call, with $j=0,1,2,\ldots$ Because last calls are flagged, no answer doubles as a chaining value, and so there is no length extension.

**The BLAKE2b chain.** Write the input's length as $n=r+80k$ with $1\le r\le 80$, or $r=k=0$ for the empty input, and require $`n<80\cdot 2^{32}`$. Call 0 takes the first $r$ bytes, filled with zeros, and calls $1,\ldots,k$ take 80 bytes each. Call $k$ is *last* and the others are *inner*. The header of call $i$ holds, in order:

- a byte $a$ that names the oracle;
- a byte of flags, with 1 for the first call plus 2 for the last;
- a byte equal to $r$ in call 0 and to 0 in the others;
- a zero byte;
- a 32-bit little-endian number, which is $i$ in an inner call and $j$ in the last.

Only calls of this shape are *well formed*. [The code](../../code/shared/flat-oracles/) has the chain in Python and in C. The ledger's oracles are built as follows.

| Oracle | Used for | Built as |
|-|-|-|
| $G$ | the challenges of each payment's *wallet proof*, the proof that the paying wallet makes; identifiers; the prover's seeded randomness; wallets and headers (inputs up to 2.3 MB, long answers) | the chain, $a=1$ |
| $G'$, short inputs | the *block proof*, which covers a block's wallet proofs; steps that compute identifiers | BLAKE2b-512 on exactly 128 bytes, with a constant personalization string; 32 to 64 bytes are read |
| $G'$, long inputs | the items of the block proof's list (27–53 kB); roots and other long inputs | the chain, $a=2$ |
| $G''$ | keys for Merkle trees, in [variants that key them](../systems/flat-parameter-set.md) (inputs up to 5 blocks) | the chain, $a=3$ |

Each use of $G'$ is always short or always long. The parts of an answer are read at fixed offsets.

## 2. From the cipher to one call

BLAKE2b's compression function is built on a block cipher $E$, whose state is a four-by-four array of 64-bit words. Under a key of sixteen equal words, a state with four equal columns maps to another such state. A weakly ideal cipher is drawn uniformly from the ciphers with this symmetry, which Appendix A of [the one-proof design](../systems/one-proof-design.md) describes. Treating the real cipher in this way is a heuristic.

In this model, Theorem 1 of Luykx, Mennink and Neves says that the compression function is indifferentiable from a random function $R$. A distinguisher that makes $q$ queries has advantage at most

```math
\delta_1(q)=\binom{q}{2}2^{-1024}+\binom{q}{2}2^{-512}+q\,2^{-256}.
```

Their simulator, which we call $S_1$, keeps one table of cipher calls and asks $R$ at most once for each (their Figure 2). By their equation (11), hashing one block is one compression, started from a state that holds the personalization string. So each of our calls becomes one call of $R$.

They also treat BLAKE2 on inputs of any length (Corollary 1), through a general result of [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210) on tree hashing (Lemma 2 there). That general simulator is stated to make $O(q^3)$ queries, which is too many for a bound that charges for time. [Gunsing](https://eprint.iacr.org/2022/283) analyzes tree hashing directly over an ideal cipher, including truncated outputs and BLAKE3 (Theorems 1 and 5, and Section 5.2). For BLAKE3's long outputs, which $G$ would need, the simulator of Theorem 5 is stated to make up to $Pq^2$ queries, where $P$ grows with the number of output blocks allowed.

The shape of our chain is known. Luykx, Mennink and Neves (Section 5.1) name the analyses of prefix-free chains, which start with [Coron, Dodis, Malinaud and Puniya](https://doi.org/10.1007/11535218_26), and that of Bagheri, Gauravaram, Knudsen and Zenner for chains with a free start value whose first and last calls are set apart. A counter in the last call is how BLAKE3 gives long outputs (Gunsing, Section 5.2.2). We prove Lemma B below directly, in order to count the simulator's steps. The same proof covers BLAKE2b's sequential mode (Section 3).

## 3. The bound

### From one call to an oracle

To simulate $R$, we must notice when the attacker's calls complete a chain, and answer that last call from the oracle. The simulator does this by remembering which prefix of an input each chaining value stands for. It never searches, since one lookup tells it what a new call extends. Prefixes are passed by pointer, as the ledger's model of time allows.

**Lemma B.** Let $R$ be a random function from 128 bytes to 64 bytes. The chain is indifferentiable from a random function $O(a,\mathrm{label},d,j)$ of the oracle's byte, the label, the input $d$ and the block number. The advantage is at most

```math
\delta_2(q)=3(q+1)^2\,2^{-320},
```

where $q$ counts distinct calls of $R$, including those that queries to the construction induce. The simulator $S_2$ records each call with its answer. Beyond that, it asks $O$ at most once for each new call, and takes at most two table steps.

*Proof.* $S_2$ keeps a map from pairs ($a$, chaining value) to prefixes, and gives a repeated call its earlier answer. A new well-formed call is *rooted* if it is flagged first, or if its slot is mapped and, for an inner call, its number is the count of calls in that prefix. A rooted last call completes an input, and gets $O$'s answer. Every other new call gets a uniform answer $z$. If that call is rooted, $S_2$ maps the first 40 bytes of $z$ to the longer prefix, unless they are mapped already.

In game $H_1$, queries to the construction run their chains through $S_2$. An input splits into calls in only one way, and at most one chaining value maps to each prefix. So distinct rooted last calls ask $O$ at distinct points, and nobody else asks $O$. Every new call thus gets a fresh uniform answer, and $H_1$ is the real game.

Let Bad be the event that a new chaining value equals one already mapped, or the slot of a call asked so far. It has probability at most $(q+1)^22^{-320}$. Unless Bad occurs, every call of a chain was rooted when first asked, and the chain returns $O$'s answer on its input. So $H_1$ agrees until Bad with the game $H_2$ that answers the construction's queries from $O$, and still runs their chains silently.

The ideal game drops the silent runs. Couple it with $H_2$ by fixing one $z$ for each prefix in advance. The games then differ only if Bad occurs in one of them, or if the distinguisher puts in a slot a chaining value that a silent run made and that it has not been shown. Its view is independent of such values, so this has probability at most $q^22^{-320}$. Add Bad once for $H_2$ and once for the ideal game. ∎

### Carrying the ledger's theorems across

The two steps combine for any event that is *decided in the run*: one can tell whether it happened from a single execution, without an extractor or a log of anyone's queries. Inflation is an example, because the attacker wins by opening unspent notes (shielded coins) that are worth more than the pool holds.

We borrow a few names from [the ledger's theorems](../systems/flat-ledger-theorems.md). The hash that circuits compute is $h$, which is TurboSHAKE256. *Check* and *Tie* verify a wallet proof once its challenges are given, and the *reader* recovers the wallet proofs behind a block proof from the log of $G'$. A [unit of time](../systems/ledger-theorem-no-oracle.md) is one permutation call, one query with its table entry, or equal work.

**Theorem (Transfer).** Let $T$ bound the total work of all parties, including precomputation and the reader. Let it count every call of $E$, those in honest parties' chains among them, and one unit for every 80 bytes of a long input that the reader reads. Assume the following.

1. $E$ is weakly ideal and independent of $h$, and the attacker may call both $E$ and $E^{-1}$.
2. $E$ is not called by any circuit, by Check or Tie, by the signature scheme, or by the KEM and symmetric cipher that encrypt memos.
3. No other scheme uses our labels or personalization string.
4. Honest parties never show a chaining value, pass one across a trust boundary, or accept one from outside.
5. Seeds reach $E$ only through $G$.

Then an event decided in the run has probability at most $\delta$ plus its bound for ideal oracles at $Q\le T$ queries and time $4T$, where

```math
\delta=\delta_1(T)+\delta_2(T)+2T^22^{-320}+T\,2^{-1022}+T^42^{-768}.
```

For $T\le 2^{124}$ we have $`\delta<2^{-69}`$. The time is $3T$ if an entry of $S_1$'s table, which is indexed in both directions, counts as a single unit.

*Proof.* The whole run, with its test for the event, is one distinguisher, so we can apply the theorem of Section 2 and then Lemma B. Calls with different $a$, personalization strings, counters or flags are different inputs of $R$. Hence $G$, $G'$ and $G''$ are independent. The attacker composed with $S_1$ and $S_2$ is now an explicit program over these oracles, and it remains to bound its time.

The program names each prefix by its answer $z$, and $S_1$'s table serves as $S_2$'s record of which call leads to which $z$. Honest parties' calls make such entries too, which hold only $z$ until the attacker is shown them. The program stops in three rare cases, which give the last three terms of $\delta$:

- A chaining value repeats, or the attacker guesses one, before or after its entry is made.
- An inverse query is answered with one of the two cipher inputs that our calls use, one with the personalization string and one without, since all calls have 128 bytes.
- $S_1$, sampling without replacement from the $2^{256}$ symmetric states, draws a used one three times in a row.

Otherwise a call costs at most four units. Two go to $S_1$'s entry, which is stored under two keys. Then $S_2$ looks up the slot, and either stores a new chaining value, for an inner call, or asks $O$, for a last one. ∎

Lemma S5.1 and Theorem S5.2 of [the logged design's soundness proof](../systems/logged-ledger-theorems-soundness.md) give both results for that extension of the flat design.

**Whole inputs.** The proofs of Lemma B and the Transfer theorem also serve for BLAKE2b's own sequential mode, which thus needs no general simulator. Take the 64-byte state as the slot, and as the label the start state, whose personalization string names the oracle and the use. The block number goes in a field of fixed width at the end of the input. The byte counter marks the first call and must fit the depth of each later one, and a last block must be filled with zeros. A call still costs four units, and $2^{-512}$ replaces $2^{-320}$. The second stop now comes at any answer with the 256 fixed bits of a compression, and has probability at most $T\,2^{-256}$. That mode absorbs 128 bytes a call against our 80. But to repeat only its last call, for a further block or a grinding try, one must save the state before it, whereas the chain needs only a function that hashes 128 bytes. And since it cuts blocks from the start of the input, a query must be padded so that all the bytes that change fall in the last block.

**Rewinding.** [Chiesa and Orrù](https://eprint.iacr.org/2025/536) explain that indifferentiability carries over soundness, but by itself gives neither knowledge soundness nor zero knowledge (Section 2.3). The ledger's proof extracts witnesses, so this might seem fatal. But we cross to ideal oracles first, paying $\delta$ once, and only then extract. The collision finders rerun the composed program, tables included.

In those reruns, all the blocks of one answer count as a single query. Its *grinding bits*, which the prover must make zero by trying nonces, are drawn when any block is first touched. Reruns that fork later share its blocks, and a rerun that forks at this query fills them anew, as in Section 2 of the ledger's theorems.

**Safety.** All six events of the ledger's Theorem A are decided in the run: inflation, a double spend, an altered payment, a payment that its payee misses, theft, and a note that its owner can no longer spend. So its bounds carry over. Every term $T/W$, a finder's time over the work that its collision needs, becomes $4T/W$, and the signature forger also takes time $4T$. The reader's error, the decryption error and the birthday terms count queries to the oracles, the fields of those queries and the values drawn from them. The composed program makes at most one query for each call of $E$, so these terms stay at $T$.

**Privacy (a sketch).** The ledger's Theorem B says that wallets can be simulated from a stated leak, to within $\Delta+\varepsilon$. To carry it over, run $S_1$ and $S_2$ on top of its simulator, which then answers every query to the cipher, and that is more power than programming a list of points. The bound gains $\delta$ once, and the probability of a stop again at each change of program. Its collision, PRF, encryption and signature terms are taken at time $4T$. The argument does not reach Theorem B's clause on the views before a halt.

**What does not carry over.** We get no reader or extractor that works from a log of cipher queries. So statements about logs stay with ideal oracles, such as the claim about a block proof's payee in Section S4 of [the ledger's supplement](../systems/flat-ledger-theorems-details.md). The game must also have a single stage, with one stateful attacker whose precomputation counts in $T$. [Ristenpart, Shacham and Shrimpton](https://eprint.iacr.org/2011/339) show that indifferentiability can fail to compose across stages, and [Carolan, Poremba and Zhandry](https://eprint.iacr.org/2024/1727) that it does not capture precomputation with a budget of its own.

Any other use of BLAKE2b goes through the simulators, and the theorem promises nothing about it. In particular, the ledger's hypothesis (Tr), that the transparent pool of unshielded funds follows its rules, remains a condition, tested in the run. And the cautions about Fiat–Shamir in Section 2 of the ledger's theorems, after [Bartusek et al.](https://eprint.iacr.org/2019/997) and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), apply as before.

### A cheaper finder for names

Values such as nullifiers, which mark notes as spent, appear on chain as *names*, or truncated outputs of $h$. Theorem A has a term $T/W'$ for the event (Sc), a collision among names and transaction identifiers, which is found without rewinding. So we can look for it between the two steps, when only $S_1$ is running.

**Lemma N (names first).** Under the hypotheses of the Transfer theorem, a safety event $X$ has probability at most $\delta+T^22^{-320}$ plus its bound for ideal oracles, taken with $uT/W'$ for names, time $sT$ for the other finders and the forger, and $T$ queries. Here $(s,u)=(4,3)$ if each key of a table entry costs a unit, and $(3,2)$ if each entry does.

*Proof.* Since $X$ is decided in the run, we pay $\delta_1(T)$ to replace the cipher by $R$ and $S_1$. From here on the run makes the third stop of the Transfer theorem's proof, and we pay for it now. The run samples $R$ itself, and so has its log. The reader looks up calls by their answers, and recovers a long input by walking back along chaining values. Each step of a walk is one lookup for 80 bytes, which $T$ counts. A call costs one entry for $S_1$ and one for $R$, so a collision in (Sc) is found in time $uT$.

The run makes every call itself, so it can decide the event "$`X`$ and not (Sc)", and Lemma B carries that event to ideal oracles. There the walks recover the oracle's inputs unless a new chaining value meets an earlier one or an earlier slot, which has probability at most $T^22^{-320}$. Now apply the ledger's Theorem C (extraction), with (Sc) left out of Short, the failures seen without rewinding. ∎

### The figures

We evaluate Theorem A's bound on inflation, double spends and altered payments for three parameter sets: the design's *base set*, with a wallet proof of 710 kB; [set W](quantum-ledger-reductions-set.md), with 366 kB; and [set A](../short-proofs/shorter-proofs-priced.md), with 287 kB. We take W and A with 60-byte note commitments. The figures are for payments with two inputs, and each keeps the hypotheses of its bound for ideal oracles. Collisions of $h$ are priced by its designers' claim (Claim 1 of [Bertoni et al.](https://eprint.iacr.org/2023/342)).

Each cell gives $\log_2T$ where the bound reaches 1/2, and then where it reaches $2^{-20}$, rounded down ([script](../../code/quantum-proofs/chained-blake2b-oracles/bits.py)).

| | Base set | Set W | Set A |
|-|-|-|-|
| Ideal oracles | 112.1; 93.5 | 120.2; 106.4 | 120.2; 106.9 |
| **The chain, time $4T$** | **111.1; 93.5** | **119.2; 104.4** | **119.2; 104.9** |
| $4T$, with Lemma N | 111.1; 93.5 | 119.2; 104.8 | 119.2; 105.3 |
| $4T$, hashes one byte wider | 112.4; 93.5 | 121.1; 104.4 | 121.1; 104.9 |
| $4T$, more grinding | 111.9; 94.3 | | |
| The chain, time counted as $3T$ | 111.3; 93.5 | 119.4; 104.8 | 119.4; 105.3 |

Why does four times the work cost only one bit? Near 1/2 the largest term comes from rewinding, and it multiplies the number of queries by the time of a rerun. Only the time grows, so $T^2$ becomes $4T^2$, which halving $T$ undoes. The exact charge matters little: the base set keeps 111 bits up to $5.3T$.

Near $2^{-20}$ other terms lead. In the base set they count only queries, and nothing changes. In W and A the term for names leads. It is linear in time, so it loses nearly two bits, of which Lemma N recovers 0.4.

The bit at 1/2 is cheap to buy back. In the base set, each of a payment's six digests can grow from 52 to 53 bytes, taking its on-chain bytes in a full block from 908 to 914, without a memo. Their birthday level rises from $2^{208}$ to $2^{212}$, and the designers' claim covers both. In W and A the commitments grow to 61 bytes, as in [set A's format](../systems/flat-parameter-set.md). Or the base set can grind 20 bits in five rounds and 21 in the last, in place of 18 to 20. That takes no bytes, but 4.7 million more tries, or 0.27 s at the rate of Section 4.

### Quantum queries

[The quantum variants of the ledger](flat-ledger-quantum-variants.md) treat $G$ as ideal on whole inputs. One of our two steps toward that has a quantum form. Take $R$ to be a random function that can be queried in superposition. Then the chain is a case of Theorem 25 of [our page on quantum indifferentiability](sponge-quantum-indifferentiability.md), with the blocks of an answer as inputs that differ only in their last call ([`blake2b_chain`](../../lean/quantum-proofs/sponge-quantum-indifferentiability/) in Lean). A call of $R$ costs 1, and reading $b$ blocks of an answer costs $2k+b$, against the $k+b$ calls that the chain makes. At a total cost of $s$, the advantage is at most $`22\,s^{3/2}\,2^{-160}`$, which reaches 1/2 at $s=2^{103}$. The simulator asks $O$ once for each call, but it searches its whole table each time, so it is not cheap in the sense of Lemma B.

The flag on last calls matters here. [Hosoyamada](https://eprint.iacr.org/2026/128) shows that the Merkle–Damgård variant in SHA-2, which classically has the weaker *public* indifferentiability, loses it against quantum queries.

The step from the cipher to one call is open for quantum queries, and so the Transfer theorem is classical. A sponge over an ideal permutation needs no such step. With capacity $c$, its advantage is $O(t^2/2^c)$ against $t$ classical queries (see Chiesa and Orrù). [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) prove quantum indifferentiability, and Theorem 1 of [our page](sponge-quantum-indifferentiability.md) gives a bound of about $`22\,t^{3/2}2^{-c/2}`$ at query cost $t$. But these bounds count queries and not time, and the simulator of Theorem 1 searches its tables at each query. The obvious sponges also fail hypothesis 2. TurboSHAKE shares its permutation with $h$, and SHAKE256 is computed by the KEM and by the circuit that checks SLH-DSA-128f signatures.

## 4. What it costs to run

Our prototypes build [both ways](../../code/shared/flat-oracles/): with [keyed BLAKE3](../systems/hash-modes.md) for $G$ and BLAKE2b on whole inputs for $G'$, or with the chain. The chain changes no format, so wallet proofs have the same size either way, and block proofs, whose length moves with their query points, have the same mean size. The cost is in time.

For a wallet nearly all of it is in grinding, where a try is one permutation call of $h$ and the last call of $G$. One call of $G$ is enough because the prototypes put the new digest last in the query. The ledger's theorems write the 32-byte *link* from the previous round's answer after it. In that order the two would pass 80 bytes, and a try would take two calls of $G$.

We time [the wallet provers](../../code/quantum-proofs/chained-blake2b-oracles/) and the validators ([keyed](../../code/shared/keccak-block-proof/times.out), [chained](../../code/shared/keccak-block-proof/times-chain.out)) on one core of a Xeon Platinum 8488C, sized for twenty years of history ($K=256$ of this design's 28-day epochs). A wallet's time covers its proof, its own run of Check and the expected number of tries.

| | Keyed BLAKE3 | The chain |
|-|-:|-:|
| One grinding try | 36 ns | 57 ns |
| One grinding try, with AVX2 only | 85 ns | 116 ns |
| Check, base set | 3.1 ms | 3.1 ms |
| Wallet, base set | 523 ms | 569 ms |
| Wallet, set W | 527 ms | 583 ms |
| Wallet, set A | 540 ms | 602 ms |
| Validator, per payment in a block of 910, base set | 0.287 ms | 0.324 ms |
| The same, set W | 0.332 ms | 0.415 ms |
| The same, set A | 0.457 ms | 0.529 ms |

So the chain adds about 55 ms of grinding to a wallet's proof, or a tenth. A validator, who derives each payment's challenges and hashes its item of the list, takes 13–25% longer in a full block. Check calls only $h$, so it does not change. On set A a relay, which verifies wallet proofs directly, also rehashes under $G$ [the table of the epoch trees' top nodes](../short-proofs/shorter-proofs-priced.md). That takes 1.3 ms either way. If spam fills the trees it takes 11 ms against 4, and the relay's whole check 17.5 ms against 10.5.

Once the items are hashed, the block prover's calls to $G'$ are all short. In a full block it takes 37 to 38 ms a payment for set W and 36 ms for set A either way, but for the base set it takes 54 ms with the chain against 50 ms with keyed BLAKE3.

The bounds of Section 3 are for the ledger's specification, from which the prototypes depart in other respects (for the base set, see Section 7 of the ledger's theorems).
