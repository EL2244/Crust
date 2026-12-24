# Quantum extraction from a tower of proofs, and what it costs

The [registry design](../systems/registry-specification.md) is our hash-based shielded ledger with a fixed table of circuits. Wallets prove their payments, merge proofs verify those proofs, and further proofs verify these, in a *tower* of up to 15 levels. Can a quantum attacker get a validator to accept a chain that creates money, or steals it?

[The classical tower theorem](../recursion/tower-theorem.md) argues one level at a time. It treats the top level's hash as a random oracle, reads the lower proofs out of the attacker's queries, and so obtains an attacker on a shorter tower. After the last level it holds the payments' witnesses, and can reason about the ledger directly. Quantum queries cannot simply be written down, but [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle* records them in superposition, and one measurement at the end gives a list to read. The trouble is the bill. Each reduction becomes the next level's attacker, which is charged for all that the reduction spends, and two costs get out of hand.

**Classical work swamps the bound.** Suppose that one hash output in $2^{132}$ lets a false proof through. Grover search finds one in about $2^{66}$ sequential queries, so without a limit on depth no bound can allow more. But the reductions must run the honest parties, and extract every payment in the chain at every level. For $2^{40}$ wallet proofs and 15 levels, [we count](../../code/quantum-proofs/tower-quantum-theorem/work.py) up to $2^{75}$ hash calls' worth of work. If later attackers may spend such work on quantum queries, the bound is vacuous even when the first one did nothing. Spent classically, it should cost a level only about $2^{75}\cdot2^{-132}=2^{-57}$. So we keep two budgets, and prove a bound that charges each at its own rate. With no quantum queries, it gives about $2^{-53}$ for each of the 15 levels.

**Recording is expensive.** A compressed oracle is a table that is updated at an address in superposition. With ordinary gates, the natural way to do that is to sweep the whole table, so $T$ queries cost on the order of $T^2$ gates. The next attacker may spend those gates on queries, and the cost is squared again. So what we can prove depends on the machine's memory, and we treat four classes of machine.

## 0. Results

The attacker does work $T$, measured in hash calls, within depth $D$. A second budget $T_c$ pays for classical work at any depth. Proof digests have $n$ bits, and $p=2^{-n}$. The *round error* $\varepsilon$ bounds the fraction of challenges, in any one round of a proof, that are lucky for a cheating prover.

1. **One level is a theorem, and joining levels is a heuristic.** Given correct circuits, Theorem 4 removes a level whose hash is a random oracle. To repeat it, Theorem 5 assumes the random-oracle heuristic at each level. The descent ends in the *bottom game*, where the attacker must hand over its witnesses, and Section 6 bounds that game with ideal hashes. Once the bottom game is hard, the heuristics together are equivalent to the conclusion, up to the error terms (N3 of the classical tower theorem). So Theorem 5 is evidence rather than a reduction to weaker assumptions. What it adds is an explicit reduction at each level, and the accounting.

2. **Classical queries cost about what they cost classically.** They add terms of order $T_c\varepsilon$ and $T_c(T+T_c)p$, and cross terms with $T$ (Lemmas 3 and 3C). With one budget, just extracting $2^{27}$ wallet proofs through 15 levels takes the quantum bound past 1/2 (Section 8 of the classical tower theorem). If the heuristic keeps both budgets, then under the conditions of Section 6 that cap goes, in the classes X and AM of the next item.

3. **The price of recording depends on the memory.** Machines of class X have recording oracles built in, at the price of a hash call, which we put at $2^{15}$ gates for 256-bit digests. With an associative quantum memory (class AM), recording adds 5,186 gates per call (Theorem 5). With quantum RAM (QRAM) it takes $2^{22.2}$ to $2^{22.7}$ gates per query (Lemma 6). With plain gates, $T$ queries cost on the order of $nT^2$, and this is necessary for a simulator that fixes its memory accesses before each query (Lemma 7). Whether other simulators can do better is open.

4. **In class X, the bound through 15 levels is within about four bits of that through one.** The table gives $\log_2T$ where our bound on *supply integrity*, that no value is created, reaches 1. It is for $2^{40}$ wallet proofs, correct circuits, ideal hashes in the bottom game and heuristics that lose nothing. Like all our end-to-end figures, it also needs the conditions of Section 6, among them that validators build the trees of old nullifiers themselves. Here and below, bits are rounded down ([script](../../code/quantum-proofs/tower-quantum-theorem/bounds.py)).

| Profile | Round error | Digest bits | Depth | One level | 15 levels |
|-|-|-|-|-|-|
| P1 as specified | $2^{-132}$ | 256 | any | 64.7 | 62.7 |
| P1 as specified | $2^{-132}$ | 256 | $2^{62}$ | 67.4 | 63.4 |
| P1 as specified | $2^{-132}$ | 256 | $2^{40}$ | 89.2 | 85.2 |
| P2 as specified | $2^{-264}$ | 392 in proofs, 384 elsewhere | any | 127.5 | 127.0 |
| Wide PD | $2^{-197}$ | 360 | $2^{62}$ | 132.0 | 128.0 |

A limit on depth helps because Grover search parallelizes poorly. The rows are the design's sets for [our profiles](../../conventions.md#profiles-p1-and-p2), and on this page P1 and P2 are short for them. P2 and wide PD are sized for about 128 bits against generic quantum search and collision finding at these depths. Section 8 of [the bounds for one layer](one-layer-fold-quantum.md) has proof shapes with these round errors. With sharper constants, [the ledger bounds](quantum-layer-ledger-bounds.md) raise 62.7 to 63.5. With the constants of this page, paying for the recording in class AM lowers 62.7 to 60.7. With QRAM or plain gates, at P1 and this load, only one bound survives: 64.7 bits for supply integrity through one level, with QRAM. That bound stays above $2^{-10}$ for every $T$. Section 4 also gives the bound for smaller $T$. In class X at P1, through 15 levels, it is $2^{-48.9}$ at $T=0$ and $2^{-31.9}$ at $T=2^{32}$, which a sharper step lowers to $2^{-48.4}$.

Against stealing or destroying other people's notes, class X gets 62.3 bits through 15 levels at P1. This needs more of Section 6's conditions. No public, or *transparent*, coin may be spent twice, and the signing device must follow the rules of [the device bound](../signing/device-authority-quantum.md), including its Assumption R, that a session acts as one atomic call. The design's rules D0 to D6 give that assumption for a device with the additions in Section 7 of that page, in a model without faults or timing (Section 6).

## 1. The games

The objects and games are those of Sections 1 and 2 of the classical tower theorem. *The specification* is that of the registry design.

### The tower

A transaction is divided into *parts*, each with one wallet proof at level 0. A merge proof at level $l\le14$ verifies proofs of lower levels. It defers their claims about the circuit matrices, and *folds* these into one claim that is finally checked outside the circuit. A *stamp* is a proof with the root of a Merkle tree over the parts that it covers.

Proofs hash with a compression function $h$, which maps $a$ bits to $n$. At P1 it is BLAKE3's, and takes three 256-bit values and a 58-bit *tweak*, so $a=826$. At the wider profiles it is BLAKE2b's, and takes 20 words of 64 bits and the tweak, so $a=1{,}338$. The tweak begins with a *family*. Families 0, 3 and 4 hold the ledger's hashes, trees and hash chains, among them the *agg chain* that hashes a merge proof's statement. Families 1, 2 and 10 serve signatures. Family 5 is for proofs and 6 for folds, and 7 and 8 are the same for a second kind of proof, which we do not treat. The *proof tags* $P_l$ are the calls of family 5 at level $l$. Their tweaks also name the proof's *geometry*, which fixes its sizes, and the call's place in the Fiat–Shamir transcript (kind tr) or in a Merkle tree. Outside circuits the design uses $\mathrm{B2}$, which is BLAKE2b, and $\mathrm{H2}$ and $\mathrm{G}$, which are cSHAKE256. For digests outside proofs, $p_a$ takes the place of $p$.

Assumption FC, *correct circuits*, says in essence that a satisfying assignment decodes to a witness for the circuit's relation, with the real $h$, and that every round error is at most $\varepsilon$. The round errors come from Theorem 1 of [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md), whose Section 3.5 covers the formats of the wider profiles.

### Events and evidence

The *core* $\mathcal{C}$ of a game runs the honest signing devices, and all other parties are inside the attacker $\mathcal{A}$. At the end $\mathcal{A}$ outputs a *skeleton*, which is a chain without its proofs, along with evidence and auxiliary data $\mathsf{aux}$. The condition $\mathrm{NV}$ says that the skeleton passes the validator's remaining checks, including proof of work. The core fixes a set $\mathrm{Req}$ of at most $N_P$ parts for which it wants evidence, and an event $W$ that does not read the evidence. To cover several chains, let the output be a list of skeletons, and $\mathrm{Req}$ any $N_P$ parts in them. There is one game for each event.

- V1 and V2 break supply integrity: unspent notes are worth more than the pool, or a note is spent twice.
- V3(a), V3(d), V6 and V7 break *spend authority*: a part uses an honest account without approval, or the account loses more than its device showed, or pays others than those shown.
- V4 is *burning*: a key of an honest note is listed as spent, though no approved payment spent the note.
- In V3(b), V3(c) and V5, a fee exceeds the approved cap, a transaction appears twice, or an approved part does not spend what the device saw.

To win $G_l$, the attacker needs $\mathrm{NV}$, $W$ and the evidence $`\mathrm{Ev}_l`$. That is one *item* for each part of $\mathrm{Req}$: an accepted stamp of level at most $l$, with a Merkle path to the part. In the bottom game $`G_{-1}`$, the evidence is a witness for each such part.

The game $G_l^{+}$ can also be won by a *break* $\mathsf{brk}$. This is a hash collision (CR1), a fold that turns a false claim into a true one (FOLD), or the simulation trapdoor (TD). The trapdoor, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), is a hash preimage of a public constant, which a wallet proof accepts in place of a witness. Nobody generates it, and whoever found it could forge proofs. FOLD is left out when the tower has only level 0. Finally, in $G_l^{+}[O]$ stamps of level $l$ are verified with a random oracle $O$ on $P_l$, while relations, lower stamps and breaks keep $h$.

Two details differ from the classical games. First, notes have an extra field $\mathsf{sp}$, which those games require to be zero in an opened note. Here it may have any value; the commitment binds it, so Lemma W there still bounds the bottom game. Second, $\mathsf{aux}$ holds every existential choice in $W$. These are the openings, the set $\mathrm{AA}$ of accounts in V7, and one logged approval for each approved range of parts that is *executed*, meaning that its transaction is in the chain. A range is named by its transaction's signing digest $\mathsf{sighash}$ and its first index $\mathsf{lo}$. The events V3(d) and V7 compare a loss with what was shown, and both sides of the comparison read the chosen approvals.

### Conditions on the core

**(c1)** $\mathcal{C}$ is a classical machine, and copies the attacker's messages in the computational basis.

**(c2)** $\mathcal{C}$ is one program, with call instructions for $h$ and no other dependence on the code of $h$. It makes no call in families 5 to 8 or in an agg chain. At P2 and wide PD, if $\mathrm{B2}$ or the mining puzzle shares the compression function, its counters stay below $2^{54}$, and so in family 0.

**(c3)** $\mathcal{C}$ takes no evidence.

**(c4)** $\mathcal{C}$ refuses requests beyond the caps in the table below, so that no attacker in the descent can exceed them. They are parameters of the game, and devices need not keep count.

**(c5)** $\mathcal{C}$ offers two services that are not charged to $\mathcal{A}$. Mine runs the honest miner on a block template. Scan tests the chain's outputs against a key, and has $2^{71}$ calls within $l_C$.

| What is counted | Cap |
|-|-|
| Devices and generated signing keys, including keys generated to build an id, to show a delegate key or to export | $U=2^{30}$ |
| Key names (device, network, branch, index) touched | $U_d=2^{40}$ |
| Messages per key | $2^{64}$ |
| Requests | $V=2^{64}$ |
| Runs of the signer, for schemes whose bound counts them | $2^{66}$ |
| Calls in families 1, 2 and 10 outside the devices' key generation and signing (verification by devices, keys held outside a device) | $l_V=2^{77}$ |
| Mining calls | $l_M=2^{83}$ |
| Other calls, with room reserved for the final check that $\mathcal{A}$ has won | $l_C=2^{77}$ |

The caps are generous. They allow nearly $2^{13}$ calls and a dozen checks of a signature for each request, and $2^{51}$ mining calls a second for a century. A scan takes one call for each output and account (Section 10 of the specification), so $2^{71}$ calls test every key against two outputs of each of $2^{40}$ parts.

Theorems 4 and 5 use only (c1) to (c3), which the core $`\mathcal{C}_{\mathrm{int}}`$ of the classical games meets: its devices hash notes, transactions, keys and signatures, and never a proof, a fold or the statement of a merge (Section 8 of the specification). Such a core never touches $O$, so a reduction just relays its messages, and nothing is programmed, rewound or extracted in mid-run. N4 of the classical tower theorem shows why (c2) is needed.

### From a real run to a game

How many levels matter depends on the validator. One of *type* $L=14$ skips block proofs that a later stamp covers, one of type $L=10$ checks them all, and one of type $L=0$ has seen the wallet proof of every part in $\mathrm{Req}$. So there are 15, 11 or 1 levels to remove.

In a *real run*, a quantum attacker $`\mathcal{A}_0`$ interacts with honest devices, wallets, provers, aggregators, miners and validators. The attacker stops by naming $\mathsf{aux}$ and chains that validators of type $L$ have accepted, in which $\mathrm{Req}$ has at most $N_P$ parts and the final check fits the room reserved for it (condition (b3) of Section 6). The run ends early, and $W$ counts as false, if it exceeds a cap. One more cap, $\mathsf{hon}$, bounds the work of the honest parties, including any that $`\mathcal{A}_0`$ provokes, apart from devices, mining and scans.

We allow $2^{31}$ units of that work for each part at P1, and $2^{35}$ at P2 and wide PD, in the units of Section 2 at their smallest, $2^{13}$ gates. [Our count](../../code/quantum-proofs/tower-quantum-theorem/work.py) follows the prover step by step. At P1 the largest wallet proof takes $2^{30.0}$ units, mostly to encode and salt the first codeword and to run the first sumchecks. Only $2^{24.2}$ of them are [calls to the proof's hash](../../code/quantum-proofs/one-layer-fold-quantum/shapes.out). A part's share of the merges above it adds $2^{28.2}$. A century of blocks, each with four more proofs and 256 merges of two, adds $2^{24.1}$ for each of $2^{40}$ parts. That makes $2^{30.4}$ in all. The same count gives $2^{34.1}$ at P2 and $2^{33.0}$ at wide PD. Each prover verifies its own proof, and validators that repeat a check add nothing, since one run serves them all. A run in which $`\mathcal{A}_0`$ provokes more, say by flooding validators with false proofs, needs a larger cap, which adds to $T_c$. Section 3 shows what that costs: little with no limit on depth, but about 6 bits of $T$ for 8 bits of $T_c$ at P1 and depth $2^{40}$.

**Lemma 0 (deferral).** Let the core run the programs of the honest devices, and offer Mine and Scan. Let $`\mathcal{A}_0`$ have budget $(T,D,T_c')$, in the sense of Section 2. Then there is one machine $\mathcal{A}$ of the same class, with the same memories and banks and with budget $(T,D,T_c)$ where $T_c=T_c'+\mathsf{hon}$, whose advantage in $G_L$ is at least the probability of $W$ in the real run.

*Proof.* $\mathcal{A}$ runs $`\mathcal{A}_0`$. Between its time steps it runs every honest party except the devices, by free steps, and calls Mine and Scan for their mining and scans. Validators and wallets verify stamps by classical calls, and never need a witness. The headers that $`\mathcal{A}_0`$ mines pass $\mathrm{NV}$ as they pass the validators. At the stop, $\mathcal{A}$ outputs the skeletons and one item for each part, as in Lemma R of the classical tower theorem, which for $L=14$ uses rule 4 of Section 10 there. The core's final state is its state at the stop. ∎

Stopping matters. Suppose that $W$ were evaluated when a chain is shown, and the evidence came at the end. The attacker could show an unapproved part, then ask for the approval, and then prove the part honestly. That wins every $G_l$, even $`G_{-1}`$. So $W$ reads the core's *final* state.

An event that holds only for a while is still covered, provided that someone can exhibit it. Suppose that the core's log is public, apart from its secrets (seeds, the derived keys $\mathsf{dev}$, blob keys, and signing keys with the keys below them). Then a classical monitor can stop the run at the first success, without disturbing the state of $`\mathcal{A}_0`$. It tests V1 to V6 over all openings offered so far, at under $2^{13}$ calls per note within $\mathsf{hon}$, and V7 for the sets $\mathrm{AA}$ that are exhibited. A core with a secret log flags the event itself.

## 2. Machines and hypotheses

Counting queries is not enough here. The real $h$ stays in every game, and an attacker with unlimited time would simply search for a collision in it. So attackers must be machines with a running time, from a class that the reduction does not leave.

### Gates, calls and budgets

A *machine* is a classical program with RAM that drives qubits. Which instruction comes next, and every width, is classical. Its gates are one- and two-qubit gates, Toffoli and Fredkin gates, measurements, and classical gates of fan-in 2. A RAM access costs one gate for each bit of the address and of the word. Idle qubits and memory are free.

We count work in units of $g\ge2^{13}$ gates and depth in units of $d_h$, which stand for one hash call. So a circuit of $G$ gates has $T=G/g$. All classes share one pair $(g,d_h)$, and the theorems hold for any pair that meets the conditions stated in them. The heuristics below are meant for values no larger than the least amortized size and depth of a block of *any* function that the machine can call, since inlined code would otherwise be cheaper than a call.

We do not know these least values. Textbook circuits, with ripple-carry adders, only bound $g$ from above: [we count](../../code/quantum-proofs/tower-quantum-theorem/bounds.py) 59,168 gates per block for BLAKE3 with 256 bits of output, 206,464 for BLAKE2b, and 153,600 for Keccak-f without its round constants. Figures for class X are in calls and do not depend on $g$. Those for the other classes are at P1, where our default is $g=2^{15}$.

A *call* maps $(j,x,r)$ to $(j,x,r\oplus f(x))$, on inputs in superposition. The function $f=\rho(j,\text{family},\text{level})$ is chosen by the 4-bit index $j$ and the tweak of $x$, through a classical *routing table* $\rho$ of $2^{12}$ entries that the machine writes like any RAM. An entry names $h$, the full compression function $F$ with its whole output, another of the design's hashes, or the null function. The other hashes are $\mathrm{B2}$, $\mathrm{H2}$, $\mathrm{G}$, the header hash, the mining puzzle and the oracles for transparent keys (XK, in Section 1 of the device bound). An entry may also name $O$, on $P_l$ and in the games that have it, or a private bank or memory in the format of $h$, as defined below.

A call's price is its number of blocks, which is classical and at least 1: a call that can reach several functions is padded to the longest, and for a hash with no tweak the table reads $j$ alone. The blocks take one time step each, unless the call is free (below). The table lets a machine send its $P_l$ calls to $O$ at no cost, even when the tweaks are in superposition.

A *budget* $(T,D,T_c)$ holds in the worst case over runs. There are $D$ *time steps*. In one time step, each wire takes part in one call, or in one memory access at a quantum address, or in gates of depth at most $d_h$. These gates may be quantum or classical, with RAM accesses in parallel. All of this is charged to $T$, at 1 for a call on one block and $1/g$ for a gate, and a call in a time step counts as a quantum query even if its wires are classical. We put $D=\infty$ if depth is not limited. At most $\min(D,T)$ time steps hold a call, and every bound below may be read with that number for $D$.

Between time steps the machine takes only *free* steps, which are free of depth and are charged to $T_c$. They are classical gates, coin flips and *free calls*, whose input is classical and whose output is copied. Messages are written by gates, and $\mathcal{C}$ answers between time steps. A real attacker, working against a clock, has $T_c'=0$, so $T$ is *all* of its work. The second budget is there for honest work and extraction, though later attackers in the descent may spend it as they like.

### Four classes

**X** has recording built in. A machine has private *banks* $`f_1,\dots,f_{n_b}`$, which are independent random functions on the domain of $h$, and $n_b$ is part of its budget. The instruction $\mathrm{Close}(j)$ takes one time step, at price 0. It ends bank $j$ and yields a table of what was asked: the pairs of the free calls, and the compressed-oracle measurement (Section 3) of all other cells, a cell being one $n$-bit output. Looking up an entry by tweak and digest costs 1. The machine's quantum memory is a parameter: none, *quantum-read* (classical contents, read at a quantum address), or QRAM.

**AM** has associative memories $M_1,M_2,\dots$, whose cells have $a$-bit addresses and start at zero. They can be reached only as follows.

- The table $\rho$ may route calls to $M_j$. Such a call applies Hadamard gates to $r$, xors $r$ into $M_j[x]$, and applies Hadamard gates again. While $\rho$ routes to a memory, every call in a time step costs $(a+3n+32)/g$ more.
- $\mathrm{List}(j)$ takes one time step and measures the set of nonzero addresses, at $a$ gates for each.
- Read measures a cell in the Hadamard basis, and Reset discards a cell that has been read and puts 0 there. Each takes a classical address and $a+3n$ gates, in a time step or as a free step.

**QRAM** has a gate that swaps a register with an array's word at a quantum address, priced like a RAM access. The class **plain** has no special memory. Both have budgets $(T,T_c)$, with $D=\infty$.

### The heuristics

A merge circuit computes the challenge hash of the proofs below it, which takes us out of the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). So we assume the step from the real hash to the oracle, one level at a time.

**Hypothesis $`\mathrm{IH}_l(Z;\mathcal{C},W;T,D,T_c;\delta_l)`$.** Every machine of class $Z$ with this budget that plays $G_l^{+}$ has a *counterpart*: a machine of class $Z$, with the *same* budget (in class X, also the same $n_b$), that plays $G_l^{+}[O]$ with an advantage lower by at most $\delta_l$.

**Hypothesis IM.** The same holds for the step from $`G_{-1}^{+}`$ to that game in *model M* of [the oracle lemmas](quantum-oracle-kit.md), where $F$ and the other hashes are random oracles.

We need IM only to count bits. Without it, the terms of the bottom game are assumptions about the real hashes against class $Z$. At P1 both hypotheses treat BLAKE3's keyed and tweaked calls as a random oracle, an assumption discussed in [the page on hash modes](../systems/hash-modes.md).

"Every machine" needs care. For an unkeyed $h$, some program just prints a collision, so the supremum of the advantage is 1. As in Section 6 of the classical tower theorem, we mean programs that someone can exhibit, with counterparts that can then be exhibited too, or else a salted $h$.

Under $`\mathrm{IH}_l`$, each counterpart may spend its whole budget on its own level. One clause of Theorem 5, and nothing else, uses a stronger form that makes the levels share it.

**Hypothesis IH-split.** Take class X with a second counter $m$, and charge bank calls to $m$ instead of $T$. The counterpart keeps the budget $(T,D,T_c,m)$, and has a number $T_l$ such that only $T_l$ of its calls reach $O$, these reach nothing else, and the rest of its work costs at most $T-T_l$.

## 3. Quantum and classical queries together

### The compressed oracle

Give each input $x$ of the oracle a quantum register, its *cell*, which holds the answer and starts in the uniform superposition $\phi$. To *compress* a cell is to apply the unitary $S$ that swaps $\phi$ with an extra symbol $\perp$, meaning "not asked". A basis state of the compressed cells is a *database* $\mathsf{Db}$, a partial table with at most one entry for each query so far. We write an event on databases and its projector alike, and call a squared norm a *weight*.

The basic fact is that a single query moves amplitude at most $\sqrt{6d}$ into or out of a set of answers of density $d$. We take it, and its forms for parallel queries, from part K4 of [the oracle lemmas](quantum-oracle-kit.md). Labels such as K4c, (U) and (W) refer to that page.

The first lemma is [Zhandry](https://eprint.iacr.org/2018/276)'s Fourier oracle: in the Fourier basis, recording is just an xor into memory. That is what class AM provides.

**Lemma 1 (Fourier memory).** Store each $n$-bit output block of the uncompressed oracle after the Hadamard transform $H^{\otimes n}$, as $M[x]$. Then cells start at 0. A query applies $H^{\otimes n}$ to the response register $r$, xors $r$ into $M[x]$, and applies $H^{\otimes n}$ to $r$ again. After $t$ queries, every basis state has at most $t$ nonzero cells. To measure a one-block cell as the compressed oracle does, test whether $M[x]=0$. If so the outcome is $\perp$, and otherwise apply $H^{\otimes n}$ and read the cell.

*Proof.* The transform maps $\phi$ to $\vert0\rangle$, and conjugating a CNOT by Hadamard gates on both wires swaps its control and target. An uncompressed cell is in a state $\phi\otimes v_0+v$, with $v$ orthogonal to $\phi$ and $\perp$, and $S$ maps this to ${\perp}\otimes v_0+v$. ∎

### The bad event

The hash calls of a proof form a tree, since their inputs hold the digests of earlier calls. Rule T of [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md) makes the tweaks spell out this tree. Each digest's position in an input names one child tweak, and each tweak has at most one parent, which has a higher *rank*.

Let $\mathrm{Col}$ be the event that two entries have the same tweak and digest. Outside $\mathrm{Col}$, we can start at an input $z$ and follow these *links* down through the database. This *walk* finds $\mathrm{rd}(z)$, all that the prover has committed to when it asks for the challenge at $z$. That fixes a set $\mathrm{Bad}(z,\mathrm{rd}(z))$ of lucky answers, of density at most $\varepsilon$. Let $g_z$ be the event that the entry at $z$ is lucky. The bad event $\mathsf{B}$, outside which extraction succeeds, is that $\mathrm{Col}$ or some $g_z$ holds. For a set $Z$ of inputs, $`\mathsf{B}_Z`$ is that $\mathrm{Col}$ holds or $g_z$ holds for some $z\in Z$.

Now add an entry $(x,y)$ to a database $\mathsf{Db}'$ that has none at $x$. The answer can matter in two ways. It may be lucky, that is, lie in $L_0=\mathrm{Bad}(x,\mathrm{rd}(x))$. Or its digest may collide with an old entry's, or fill a link that an old entry had left dangling. These answers form a set $L_1$ of density at most $\vert\mathsf{Db}'\vert p$. For $y$ outside $L_1$, the new entry changes neither $\mathrm{Col}$ nor any old $g_z$, and $g_x$ holds exactly if $y\in L_0$. This is shown in Lemma D of the classical tower theorem, under the weaker Rule T′, which lets a tweak have many parents.

The next lemma bounds one *batch* of parallel queries. The difficulty is that a batch may ask for a challenge and for the entries below it at once. We pull it apart by rank, in such a way that the $\varepsilon$ term does not grow with the number of ranks.

**Lemma 2 (one batch).** Assume Rule T and $p\le2^{-11}$, and let $T_b$ bound the size of the database, counting the inputs of the batch. Let each geometry have $N$ tweaks that its verifier can use, divided into $`n_{\mathrm{cl}}`$ classes within which the rank is constant, and put $`c_N=13N+12n_{\mathrm{cl}}`$. Leave out the cells of all other tweaks, which no extraction reads, and treat them as constants (K4). For a batch $U$ on $k$ distinct inputs, and any contents of the other cells,

```math
\Vert\mathsf{B}U(1-\mathsf{B})\Vert\le\sqrt{k}\left(\sqrt{6\varepsilon}+\sqrt{c_NT_bp}\right).
```

If the batch queries no input in $Z$, then $`\Vert\mathsf{B}_ZU(1-\mathsf{B}_Z)\Vert\le\sqrt{kc_NT_bp}`$. For $k=1$, the two norms are at most $\sqrt{6(\varepsilon+\vert\mathsf{Db}'\vert p)}$ and $\sqrt{6\vert\mathsf{Db}'\vert p}$, where $\mathsf{Db}'$ is the database in the other cells.

*Proof.* The case $k=1$ is K4c, since the answers that flip $\mathsf{B}$, in either direction, lie in $L_0\cup L_1$, and those that flip $`\mathsf{B}_Z`$ lie in $L_1$.

For larger $k$, first take one geometry. Apply the batch class by class, lowest rank first, with $U_j$ making the $k_j$ queries in class $j$. Let $`\mathsf{G}_j`$ be the event that there is no collision below class $j$ and $g_z$ holds for a queried $z$ of class $j$. It implies $\mathsf{B}$, and it reads only classes up to $j$, since walks go down. Start from a unit vector $\psi_0$ outside $\mathsf{B}$, and split

```math
U_j\psi_{j-1}=\psi_j+E_j+R_j
```

by the projectors $1-\mathsf{B}$, $`\mathsf{G}_j`$ and $`\mathsf{B}(1-\mathsf{G}_j)`$. Then $`\mathsf{B}U\psi_0=\mathsf{B}\sum_jU_{>j}(E_j+R_j)`$, where $`U_{>j}`$ is the rest of the batch.

The lower classes fix $L_0$, so $\Vert E_j\Vert^2\le6k_j\varepsilon$ by (U). For $`i<j`$, the vector $E_j$ lies outside $`\mathsf{G}_i`$, because $`\psi_{j-1}`$ does and $U_j$ commutes with $`\mathsf{G}_i`$. Also $`U_{>j}`$ commutes with $`\mathsf{G}_i`$ for all $i\le j$. So the vectors $`U_{>j}E_j`$ are orthogonal, and their sum has weight at most $6k\varepsilon$.

In $R_j$ there are two cases. There may be a collision, which lies within class $j$ since its two tweaks are equal. By (C) this has weight at most $12k_jT_bp$. Otherwise $g_z$ holds for some $z$ of a higher class, since it stays false in lower classes and at the unqueried inputs of class $j$. The walk from such a $z$ is fixed above class $j$ while $U_j$ acts, and by Rule T it names at most one digest for each of the $N_j$ tweaks of class $j$. So there are at most $N_j$ links, which disjoint sets of cells are eligible to fill, and all this is determined by cells outside the class, as condition S7(i) of K7 requires. The event $g_z$ depends only on how the links are filled, and on lower cells. So (W) gives weight at most $13N_jk_jp$ for each of at most $T_b$ entries $z$.

Hence $\Vert R_j\Vert^2\le k_j(13N_j+12)T_bp$, and by Cauchy–Schwarz these norms sum to at most $\sqrt{kc_NT_bp}$. For $`\mathsf{B}_Z`$ there are no terms $E_j$. Finally, different geometries, generations of the circuit table and families have disjoint tweaks. They are *components* in the sense of K4d, so the bound for one serves for all together. ∎

### Two budgets

A classical query is *recorded*: its input and its whole cell are copied to a history $\mathsf{Hs}$. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) join such a history to the compressed oracle, and prove tight bounds for search and collision finding with both kinds of query. They credit the bound for search to [Rosmanis](https://arxiv.org/abs/2202.11443). We carry their method to the event $\mathsf{B}$, with its links, and to parallel batches. Their Theorem 3.2, a case of a theorem of [Don, Fehr and Huang](https://eprint.iacr.org/2022/773), first fixes the order of the two kinds of query, at a factor of 2 in each budget. Our proof follows the attacker's choices as it makes them, and does not pay that factor.

One would like to say that a recorded query is lucky with probability $\varepsilon$, as it is classically. But earlier quantum queries may have left some weight $\gamma$ on the lucky answers of that cell. The fresh amplitude $\sqrt{\varepsilon}$ interferes with it, and adds up to $2\sqrt{\varepsilon\gamma}$ to the bad weight. If $\gamma$ could be all the bad weight every time, we would be back at Grover's rate.

Hamoudi, Liu and Sinha saw why it cannot: a query uses up the weight that it interferes with. Once the input is recorded, its luck is in the history, and asking again gains nothing. So, following them, we track a second quantity, the weight on which the *history* is bad. Each recorded query raises it by about $\gamma$, quantum queries can lower it only slowly, and it never exceeds the whole bad weight. So the $\gamma$ of all the recorded queries have a small sum.

**Lemma 3 (two budgets).** In the setting of Lemma 2, let a run make at most $T$ quantum queries in at most $D$ batches, and at most $T_c$ recorded queries, by any party. The order of the queries and the widths of the batches are chosen classically. Let $\mathsf{Db}$ be $\mathsf{Hs}$ together with the compressed-oracle measurement of the other cells. Put

```math
T_b=T+T_c,\qquad q=T_bp,\qquad e=\sqrt{T_c\varepsilon},\qquad w=T_c\sqrt{q},\qquad\omega=T_cq+2\sqrt{qT_cT},
```

```math
u=\min\left(T\sqrt{6\varepsilon}+\tfrac{2}{3}\sqrt{6p}\,\left(T_b^{1.5}-T_c^{1.5}\right),\ \sqrt{DT}\left(\sqrt{6\varepsilon}+\sqrt{c_Nq}\right)\right).
```

Then $\sqrt{\Pr[\mathsf{Db}\in\mathsf{B}]}$ is at most each of

```math
\text{(a)}\quad u+\sqrt{(4e+2w)u}+3.45(e+w),\qquad\qquad\text{(b)}\quad u+2\sqrt{eu}+4.24e+\sqrt{\omega}.
```

We write $\kappa(T,D,T_c)$ for the square of the smaller.

Here $u$ is the amplitude that the quantum queries earn, and $e^2$ is the classical bound on a lucky recorded query. With $T_c=0$ and $D=T$, the bound has the familiar shape $\kappa=(T\sqrt{6\varepsilon}+\sqrt{8T^3p/3})^2$. The usual extra term for finding a verifier's queries in the database is not needed, since they are in $\mathsf{Hs}$.

*Proof.* Compress only the cells outside $\mathsf{Hs}$. A cell in $\mathsf{Hs}$ holds a definite value, so a query to it acts on the attacker alone. The control flow is classical, so a run is a tree whose branches do not interfere, and on each branch a batch may be split into single queries. A run stopped at any point on each branch is again a run.

For the current state $\psi$, let $\beta=\Vert\mathsf{B}\psi\Vert^2$ and $`\beta_H=\Vert\mathsf{B}_{\mathsf{Hs}}\psi\Vert^2\le\beta`$. The attacker's gates change neither. Let $b^2$ be the largest value of $\beta$ over all ways of stopping the run. We will bound $b$.

*A batch.* Align the branches on their $`r`$th batch. By Lemma 2 and K4b it raises $\sqrt{\beta}$ by at most some $e_r$, where $\sum e_r\le u$. For the first form of $u$, take the queries singly, with $\vert\mathsf{Db}'\vert\le T_c+s-1$ at the $`s`$th. For the second, use Cauchy–Schwarz over the $D$ batches. A batch is its own inverse and leaves the cells of $\mathsf{Hs}$ alone, so Lemma 2, run backward, shows that $\sqrt{\beta_H}$ falls by at most $e_r$. So $\beta_H$ falls by at most $2be_r$.

*A recorded query at a new input $x$.* Split the state into *blocks*, each of which fixes $x$, $\mathsf{Hs}$ and the database $\mathsf{Db}'$ off $x$. On a block, the query takes the cell from ${\perp}\otimes v_0+v$ to $\phi\otimes v_0+v$, with $v$ orthogonal to $\phi$ (Lemma 1), and then copies it. For a set $L$ of answers of density $d$,

```math
-2\sqrt{d}\,\Vert v_0\Vert\,\Vert Lv\Vert\ \le\ \Vert L(\phi\otimes v_0+v)\Vert^2-\Vert Lv\Vert^2\ \le\ d\Vert v_0\Vert^2+2\sqrt{d}\,\Vert v_0\Vert\,\Vert Lv\Vert.\qquad(\ast)
```

Call a block *good* if $\mathsf{Db}'$ is outside $\mathsf{B}$. There $\mathsf{B}$ holds on a set of answers $L_a\cup L_b$, with $L_a\subseteq L_0\setminus L_1$ and $L_b\subseteq L_1$. On any other block, $\mathsf{B}$ fails only on a subset of $L_1$. Let $t$ be the weight of all blocks at this step, and $\beta_t\le t$ their weight in $\mathsf{B}$. Let $\nu$ be the sum of $\Vert v\Vert^2$ over all of them, and $\gamma$ the sum of $\Vert L_av\Vert^2$ over the good ones.

By Cauchy–Schwarz, the cross terms of $(\ast)$ that come from these subsets of $L_1$ sum to at most $2\sqrt{qt\nu}$. They also sum to at most $2\sqrt{qt\beta_t}$, because each has a factor that lies in $\mathsf{B}$: this is $L_bv$ on a good block and $v_0$ on the others. Let $\chi$ be the first bound for (b) and the second for (a). Then

```math
\beta\ \text{ rises by at most }\ (\varepsilon+q)t+2\sqrt{\varepsilon t\gamma}+\chi.
```

Before the step, $`\mathsf{B}_{\mathsf{Hs}}`$ is on each block a subset of $L_1$ or the complement of one. After it, with $x$ in $\mathsf{Hs}$, it contains the same answers, and on a good block also $L_a$, where $\mathsf{B}$ holds through $g_x$. So by $(\ast)$, with the cross terms bounded as before,

```math
\beta_H\ \text{ rises by at least }\ \gamma-2\sqrt{\varepsilon t\gamma}-\chi-q\beta_t.
```

*The sums.* Over all recorded queries $\sum t\le T_c$, and we put $\Gamma=\sum\gamma$. For (b), consider the expected number of entries outside $\mathsf{Hs}$. It falls by $\nu$ at a recorded query and rises by at most $k$ in a batch of $k$. So $\sum\nu\le T$, and $\sum(\chi+qt)\le\omega$. For (a), stop each branch just before its $`j`$th recorded query. Across these steps the $t$ sum to at most 1 and the $\beta_t$ to at most $b^2$. We may assume $q\le1$, so $\sum\chi\le2wb$ and $\sum q\beta_t\le wb$, while $\sum qt\le w^2$.

At the end $\beta_H\le b^2$. So $\Gamma-2e\sqrt{\Gamma}$ is at most $b^2+2ub$, plus $3wb$ for (a) or $\omega$ for (b). Hence $\sqrt{\Gamma}$ is at most $2e+b+u$, plus $1.5w$ or $\sqrt{\omega}$. The recorded queries therefore add to $\beta$ a total $V$ of at most $e^2+2e\sqrt{\Gamma}$, plus $2wb+w^2$ or $\omega$. Since batches add to $\sqrt{\beta}$ and recorded queries to $\beta$, the induction of K3 gives $b\le u+\sqrt{V}$. If $\Delta=b-u$ is positive, then $\Delta^2\le V$ gives

```math
\text{(a)}\quad\Delta^2\le5(e+w)^2+2(e+w)\Delta+(4e+2w)u,\qquad\text{(b)}\quad(\Delta-e)^2\le5e^2+(e+\sqrt{\omega})^2+4eu.
```

Solve for $\Delta$, and use $`1+\sqrt{6}<3.45`$ and $`2+\sqrt{5}<4.24`$. ∎

The proof uses the layout of the hash calls only through $L_0$, $L_1$ and Lemma 2. The terms $w$ and $\omega$ come from the links, and they limit how much classical work is harmless. At P1 and depth $2^{40}$, the sum of $\kappa$ over 15 levels reaches 1 at $T=2^{85.2}$. Raising $T_c$ from $2^{75}$ to $2^{83}$ would lower that $T$ by about 6 bits. With no limit on depth, even $T_c=2^{85}$ would lower the corresponding $T$ by only 0.2 bit.

### Collisions and other events

The bottom game needs a bound on collisions. These involve no links, and a new entry can never undo one, so the bound has a simpler form. It is Hamoudi, Liu and Sinha's collision bound, with explicit constants, extended to other relations, to targets and to parallel batches.

**Lemma 3C (pairs and targets, two budgets).** Let $\sim$ be a symmetric relation on entries of different cells, with $\Pr_y[(x,y)\sim(x',y')]\le p_0$. Let each input $x$ have a set $\mathrm{Tg}(x)$ of targets, of density at most $e_0$. Let $\mathsf{B}$ now be the event that $\mathsf{Db}$ holds a related pair, or an entry that hits a target. For a run as in Lemma 3, put $q=e_0+T_bp_0$, $e=\sqrt{T_cq}$ and

```math
u=\min\left(T\sqrt{6e_0}+\tfrac{2}{3}\sqrt{6p_0}\,\left(T_b^{1.5}-T_c^{1.5}\right),\ \sqrt{DT(6e_0+12T_bp_0)}\right).
```

Then

```math
\Pr[\mathsf{B}]\le\mathrm{col}(T,D,T_c;p_0,e_0)=\left(u+2.06\sqrt{eu}+4.74e\right)^2.
```

If all $T_b$ queries are classical, a union bound gives the sharper $\Pr[\mathsf{B}]\le T_be_0+T_b^2p_0/2$.

*Proof.* Follow the proof of Lemma 3, reading a hit on a target as a pair with a virtual entry in $\mathsf{Hs}$. Let $`\mathsf{B}_i`$ be the event that some related pair has at least $i$ members in $\mathsf{Hs}$. No new entry can undo these events. The second quantity is now $`\beta_H=\Vert\mathsf{B}_1\psi\Vert^2+\Vert\mathsf{B}_2\psi\Vert^2\le2b^2`$.

*A batch.* Bound $\Vert\mathsf{B}U(1-\mathsf{B})\Vert$ by K4c, or by (U) for each queried cell and (L) for each queried pair. The same bound holds for $`\mathsf{B}_1`$, which needs only (U), and $`\mathsf{B}_2`$ reads only $\mathsf{Hs}$. So again $\sqrt{\beta}$ rises by at most $e_r$, and $\beta_H$ falls by at most $2be_r$.

*A recorded query.* On a block, let $L_H$ be the answers related to an entry of $\mathsf{Hs}$, and $L_Q$ the other answers related to an entry of $\mathsf{Db}'$. Their densities sum to at most $q$. Let $\gamma$ be the sum of $\Vert L_Hv\Vert^2$ over the blocks with $\mathsf{Hs}$ outside $`\mathsf{B}_2`$, plus the sum of $\Vert L_Qv\Vert^2$ over the good blocks. Only good blocks change $\beta$, and on them $\mathsf{B}$ is $L_H\cup L_Q$. So by $(\ast)$, $\beta$ rises by at most $qt+2\sqrt{qt\gamma}$.

If $\mathsf{Hs}$ is outside $`\mathsf{B}_2`$, the step takes $`\mathsf{B}_2`$ from the empty set to $L_H$. If $\mathsf{Db}'$ is also outside $`\mathsf{B}_1`$, it takes $`\mathsf{B}_1`$ from $L_H$ to $L_H\cup L_Q$. So by $(\ast)$, with the cross term of $L_H$ paid twice, $\beta_H$ rises by at least $\gamma-4\sqrt{qt\gamma}$.

*The sums.* Now $\Gamma-4e\sqrt{\Gamma}\le2b^2+2ub$, so $\sqrt{\Gamma}\le4e+\sqrt{2}(b+u/2)$. With $V\le e^2+2e\sqrt{\Gamma}$, this gives $(\Delta-\sqrt{2}e)^2\le11e^2+3\sqrt{2}eu$, and we solve for $\Delta$. ∎

The last lemma carries two budgets to the other tools that the device bound needs. They are the oracle lemmas K1 to K3: one-way to hiding, search for targets, and points that a challenger keeps hidden.

**Lemma 3′ (other events).** (i) Let $\mathsf{B}$ in Lemma 3 also depend on the history of a classical challenger $\mathcal{C}$, whose steps never make $\mathrm{Col}$ or a $g_z$ false. As in K4b, let $\eta$ bound the sum, over those steps, of the probability that $\mathsf{B}$ holds after the step and not before. Then (a) and (b) hold with $\sqrt{\eta}$ added. Targets of density $e_0$ are the special case of $g_z$ with $\varepsilon=e_0$.

(ii) In K1 to K3, write $e_0$ for the density that they call $e$, and let the attacker also make $T_c$ classical queries. For K1 and K3, the probabilities $P_L$ and $P_R$ of an event in the real and ideal runs satisfy

```math
\sqrt{P_L}\le2\sqrt{DTe_0}+\sqrt{P_R+T_ce_0},
```

where K3 adds its terms for closing points, evaluated at $T_b$. For K2, an attacker that outputs $`n_{\mathrm{out}}`$ points hits a target with a probability $P$ that satisfies $`\sqrt{P}\le2\sqrt{DTe_0}+\sqrt{(T_c+n_{\mathrm{out}})e_0}`$.

*Proof.* (i) The steps of $\mathcal{C}$ add $\eta$ to $V$, and do not lower $\beta_H$. (ii) Let $\mathcal{C}$ make the attacker's classical queries as its own open calls, and halt at the first that lands on a hidden point, that is, in the set $S$ of K1 or in $\mathrm{Cl}\setminus\mathrm{Rel}$ of K3. The halting rule, S2 of K7, charges $T_ce_0$ for this inside the square root. ∎

## 4. One level and the chain

The reduction for one level is the classical one, with a bank in place of the list of queries. It runs the attacker once, closes the bank, and reads the proofs out of the table. The extraction is all classical, so in class X the quantum work $T$ does not grow.

For a single proof this is known ground. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove hash-based succinct arguments secure in the quantum random-oracle model, from round-by-round soundness. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) extract from commit-and-open proofs through Merkle trees without rewinding, in time quadratic in the number of queries.

Let $V^{\circ}$ be the proof verifier, as a circuit evaluates it. It makes $`k_V<2^{13}`$ calls. Let $t_X$ be the work of verifying and extracting one item. The cost model in Section 2 of the classical tower theorem lists its steps: a lookup for each node and leaf of the Merkle trees, the interpolation of each code level, and the evaluation of one child's claims. For the shapes and the table of circuits in [the design's prototype](../../code/systems/registry-specification) they [come to](../../code/quantum-proofs/tower-quantum-theorem/work.py) at most $2^{30.1}$ units of $2^{13}$ gates, and for a table of the same form at the wider profiles we estimate $2^{34.7}$. We take $t_X=2^{31}$ at P1 and $2^{35}$ otherwise. Write $\kappa_l$ for the bound of Lemma 3, with the largest $c_N$ of any geometry allowed at level $l$.

**Theorem 4 (one level).** Assume FC, and let the core satisfy (c1) to (c3). For every $\mathcal{A}'\in\mathrm{X}(T,D,T_c,n_b)$ that plays $G_l^{+}[O]$, there is an explicit machine $`\mathrm{Red}_l(\mathcal{A}')\in\mathrm{X}(T,D+1,T_c+N_Pt_X,n_b+1)`$ that plays $`G_{l-1}^{+}`$, with

```math
\mathrm{Adv}(\mathcal{A}')\le\mathrm{Adv}(\mathrm{Red}_l(\mathcal{A}'))+\kappa_l(T,D,T_c+N_Pk_V).
```

*Proof.* The reduction routes $O$ to a new bank and relays the core's messages. When $\mathcal{A}'$ stops, it runs $V^{\circ}$ on the items of level $l$, by free calls. So far the joint state is that of $G_l^{+}[O]$. It then closes the bank and follows Lemma A of [the classical tower theorem](../recursion/tower-theorem.md), reading the transcripts from the calls of $V^{\circ}$ and the Merkle trees from the table. It gives up if a lookup finds two entries.

One mismatch stands between this and Lemma 3. A transcript input can have several output blocks, which are separate cells of the bank but must be one cell in the lemma. So in the analysis we bundle them, let a free call copy its whole bundle to a hidden register, and measure by bundles. The copies are diagonal, so they commute with all queries. Both changes act only on transcript cells. They leave the logged pairs of the free calls as they are, and the reduction reads no measured entry of a transcript cell. So the outputs, the core's state, the answers to $V^{\circ}$ and the table of tree calls keep their joint distribution.

This is now a run of Lemma 3, whose attacker is $\mathcal{A}'$ together with its banks, its memory, $h$ and $\mathcal{C}$. It starts independent of $O$, a call is at most one query, and a time step is a batch. Its measurements are copies to the classical control, and $\mathsf{B}$ reads nothing of the core.

Take the sets $\mathrm{Bad}$ from Lemma X of the classical tower theorem. The calls of $V^{\circ}$ are in $\mathsf{Hs}$, and so in $\mathsf{Db}$. Outside $\mathsf{B}$, that lemma gives a satisfying assignment for *every* accepted item of level $l$, and the deterministic part of Lemma A turns these into evidence for $`G_{l-1}`$, or into a break. A break is a classical string that is checked with $h$, so we need only collision resistance, and not [Unruh](https://eprint.iacr.org/2015/361)'s stronger notion of *collapsing*, which is meant for inputs held in superposition. ∎

### Down the tower

Now alternate the heuristic with Theorem 4. Outside class X the machine has to build its own bank, and the next attacker inherits the cost.

**Theorem 5 (the tower, with two budgets).** Assume FC, (c1) to (c3), and $`\mathrm{IH}_0,\dots,\mathrm{IH}_L`$ for the class $Z$ at the budgets that arise. Let $`\mathcal{A}_L`$ be the machine of Lemma 0, of class $Z$ and with budget $(T,D,T_c)$. Step $j=0,\dots,L$ removes level $L-j$. Put $T_0=T$, $`T_{c,j}=T_c+jN_Pt_X`$ and $`T_c^{*}=T_{c,L+1}`$. Then some machine $`\mathcal{A}_{-1}`$ of class $Z$ plays $`G_{-1}^{+}`$ with

```math
\mathrm{Adv}(\mathcal{A}_L)\le\mathrm{Adv}(\mathcal{A}_{-1})+\sum_l\delta_l+K,
```

where $K$ and the budget of $`\mathcal{A}_{-1}`$ are as follows.

- **X.** $`K=\sum_l\kappa_l(T,D+L,T_c^{*})`$. The budget is $`(T,D+L+1,T_c^{*})`$, with $L+1$ new banks.
- **AM.** Let $4a+8n+58\le g$, which holds for every $g$ at P1 and from $2^{14}$ on at the wider profiles, and put $c=(4a+7n+90)/g$. Then $`K=\sum_j\kappa_{L-j}((1+c)^jT,D+3j,T_c^{*})`$, and the budget is $`((1+c)^{L+1}T,D+3L+3,T_c^{*})`$.
- **QRAM.** Put $`R_j=T_j+T_{c,j}+N_Pk_V`$ and $`T_{j+1}=(1+c_Q)R_j`$, where $c_Q=(s_Q+a+n+58)/g$ is the price of a query in Lemma 6, for $R_j$ queries, and of indexing its entry by tweak and digest. Then $`K=\sum_j\big(\kappa_{L-j}(T_j,T_j,T_{c,j}+N_Pk_V)+2^{-10}\big)`$, and the budget is $`(T_{L+1},T_c^{*})`$.
- **Plain.** The same, without the terms $2^{-10}$, and with $`T_{j+1}=T_j+(11a+n+20)(R_j+1)^2/g`$.

In class X under IH-split, we may take $`\sqrt{K}=u+\sqrt{L+1}\,(\sqrt{\kappa}-u)`$, with $u$ and $\kappa$ from Lemma 3 at $`(T,D+L,T_c^{*})`$ and the largest $c_N$. So the quantum term $u$ is paid only once.

*Proof.* In class X, take a counterpart, apply Theorem 4, and repeat. The error in Theorem 4 depends only on the queries, so for the other classes we need only implement the bank.

In class AM, route $P_l$ to a new memory, which is exact by Lemma 1. A free call is a Read, whose result is logged and indexed. It leaves its cell in a product state that later calls do not change. To close the bank, first Reset the logged cells, by free steps. All this costs $4a+8n+58\le g$ gates per free call, which is within its price. Then spend three time steps to List the other addresses, Read them and index them. There are at most $T$, at $a$, $a+3n$ and $a+n+58$ gates each. With the surcharge of $a+3n+32$ on a call, this makes $cg$ gates.

With QRAM or plain gates, route $P_l$ to the null function. Beside *every* call, free calls included, run the simulator of Lemma 6, controlled on the call's route and charged to $T$. The control is counted in $s_Q$, and with plain gates it takes under $2^{10}$ gates per call, which the $+1$ covers. The index takes $a+n+58$ gates per entry, as in class AM, and with plain gates the $+1$ covers this too. Logged pairs override measured ones.

Under IH-split, each reduction moves $T_l$ calls from the counter $T$ to $m$, so $\sum T_l\le T$. Write $\sqrt{\kappa_l}=u_l+r_l$, with $u_l$ taken at $T_l$. Both forms of $u^2$ are superadditive in $T$, and so is their minimum, which gives $\sum u_l^2\le u^2$. The remainder in each of (a) and (b) grows with $T$, so $r_l\le\sqrt{\kappa}-u$. Minkowski's inequality gives the bound. ∎

In class X, then, 15 levels multiply the error by about 15. At P1 that costs two bits with no limit on depth, where $\kappa$ grows as $T^2$, and about four under a limit, where it grows as $T$.

In class AM the work also grows by a factor $1+c$ per level, where $cg$ is 5,186 gates at P1, 8,186 at P2 and 7,962 at wide PD. So the result depends on how cheap a hash call is. At P1, supply integrity through 15 levels gets 58.5, 60.7 or 61.8 bits for $g=2^{14}$, $2^{15}$ or $2^{16}$. [We compute](../../code/quantum-proofs/tower-quantum-theorem/figures.py) these figures and those below with the inputs of Section 6.

With QRAM we lose the separation of the budgets, because our simulator handles free calls with quantum gates. At P1, the honest work of $2^{71}$ has become a quantum budget of $2^{78.6}$ after one level. That is too much for a second level, or for the signatures. But the collision bound reaches 1 only at $2^{84.8}$, so supply integrity through one level keeps its 64.7 bits. That bound stays above $2^{-10}$ for every $T$, by the error of Lemma 6. A smaller error costs more gates, which the next attacker may spend on collisions, and [the best choice](../../code/quantum-proofs/tower-quantum-theorem/figures.py) of $r$ and $B$ leaves about $2^{-17}$. The machine to which IM is then applied holds a table of about $2^{88}$ qubits in QRAM. With plain gates the budget becomes $2^{140.2}$, and these reductions give nothing.

### Below the threshold

The rates $T^2$ and $T$ for class X hold near the point where the bound reaches 1. For smaller $T$ the classical load and the links decide. At P1 and any depth, [the bound on supply integrity](../../code/quantum-proofs/tower-quantum-theorem/figures.py) through 15 levels is $2^{-48.9}$ at $T=0$, rounded up. It then grows about as $\sqrt{T}$, through the second term of $\omega$, to $2^{-31.9}$ at $T=2^{32}$, where the terms $6T^2\varepsilon$ sum to only $2^{-61.5}$. It is $2^{-23.5}$ at $T=2^{48}$ and $2^{-13.2}$ at $T=2^{56}$. Through one level it is $2^{-55.8}$ at $T=0$ and $2^{-38.9}$ at $T=2^{32}$.

Most of that growth can be removed. In the proof of Lemma 3, put $\alpha=u+\sqrt{V}\ge b$. Step (iii) in the proof of Lemma H of [the one-layer block proof](../systems/seal-oracle-steps.md) also bounds the sum of the cross terms $\chi$ by $6\alpha\sqrt{qT_cT}$. The step carries over to batches, since Lemma 2 holds for any contents of the other cells: a batch of $k$ adds at most $kb^2$ to that step's potential through its new entries, and $T(2be_r+e_r^2)$ through the growth of $\mathsf{B}$. So (b) holds with $\min(2,6\alpha)$ for the factor 2 in $\omega$, at the largest $\alpha$ that equals the right side. Through 15 levels this gives $2^{-48.4}$ at $T=2^{32}$ and $2^{-29.3}$ at $T=2^{48}$. The tables do not use it, and it would not change their figures for supply integrity at P1.

### How much rests on the form of the heuristic

Our figures let a counterpart have exactly the budget of the original, and put $\delta_l=0$. If it needs $\lambda$ times the work $T$, with the same $D$ and $T_c$, we lose up to $(L+1)\log_2\lambda$ bits, and up to $\log_2\lambda$ more if the counterpart in IM needs it too. For supply integrity through 15 levels at P1, an extra 10% per level costs 1.4 bits, and a factor of 2 costs 13.3, both rounded up. Under a limit on depth, the loss is larger if the other budgets grow too. At depth $2^{40}$, with Theorem 4 applied at each level's own budgets, a factor of 2 [costs](../../code/quantum-proofs/tower-quantum-theorem/figures.py) 12.2 bits in $T$ alone. It costs 23.1 in $T$ and $T_c$, where the classical load reaches $2^{87}$, and 27.7 in $T$, $T_c$ and $D$.

In the other direction, IH-split would gain 2.0 bits at P1, and up to 3.9 under a limit on depth. Our figures do not use it, since rerouting does not supply such a counterpart: an attacker that chooses its levels adaptively, or in superposition, can have $T_l=T$ for every $l$ in the worst case. There is some evidence for it, though. If all the $P_l$ belong to one random oracle, the levels are components in Lemma 2, and a single $\kappa$ bounds the bad event at all of them. The obstacle is that circuits cannot verify calls to that oracle (Section 2).

### Comparing the classes

**Proposition (embeddings).** A plain machine with budget $(T,T_c)$ lies in $\mathrm{X}(T,\infty,T_c,0)$. Now take a machine in $\mathrm{X}(T,D,T_c,n_b)$ with no special memory. If $4a+8n+58\le g$, it can be simulated in $\mathrm{AM}((1+c)T,D+2n_b,T_c)$. If $n_b\le16$, it can be simulated, with error at most $2^{-10}$, in $\mathrm{QRAM}(f\cdot(T+T_c),T_c)$. Here $f=1+c_Q+30BW_e/g$, with the parameters of Lemma 6 for $T+T_c$ queries.

*Proof.* Implement the banks as in Theorem 5, with one memory or one table for each. With QRAM, one run of the simulator per call serves all the banks, since the tables share their address hash and the bank's number just extends the bucket's address. The tables hold at most $T+T_c$ points in all, so the error is that of one table. Only the scan in Close is paid for each, at $2BW_e$ gates per query for each of 15 more tables. ∎

So a bound for class X covers attackers with plain gates, although it takes the heuristics for class X. Conversely, hardness against AM gives hardness against such machines of class X, for a single factor $1+c$. Hardness against QRAM gives much less. At P1, with $T=2^{62.7}$ and $T_c=2^{75}$, the simulation takes work of about $2^{83}$, where the bounds for proofs and signatures are vacuous and the collision bound is about $2^{-5}$.

Banks cost nothing in our oracle bounds, since a bank is an independent random function until it is closed, and a classical table afterward. Whether one could ever help against the real $h$ is an open question.

### Sharper constants

[The bounds for one proof layer and the fold](one-layer-fold-quantum.md) use the same bad event, but measure every cell. Measuring the cells of $\mathsf{Hs}$ too changes $\mathsf{Db}$ with probability at most $2T_cp$ (K4e). So at that price, $\kappa$ may be replaced by that page's Theorem 1 at $T+T_c$ queries, by its Theorem 2, or by its Theorem 3 with no light positions, taking $D_C=T_C=T_c$. In the same way, its Theorem 5 and Lemma B may replace the bounds $\mathrm{FOLD}$ and $\mathrm{COL}$ of Section 6.

## 5. The cost of recording

An oracle that nobody needs to read is easy to simulate, by a pseudorandom function or, as [Zhandry](https://eprint.iacr.org/2012/076) showed, a $2T$-wise independent one. But extraction has to get from a digest back to the longer input that the attacker used, and for that we need a record.

### With QRAM

By Lemma 1, the record is a memory with $2^a$ cells, at most $T$ of them nonzero. A hash table will hold it, on one condition. The table's state must depend only on its contents, and not on the order of insertion, or branches that should interfere will not. So we keep each bucket sorted, and accept a small probability that one overflows.

**Lemma 6 (simulating a bank).** Let $`T\le2^{\mu}<2T`$. Choose a bucket size $B$ and a hash width $r>\mu$, and put $k=r-\mu$ and $W_e=k+a+n+1$. With QRAM, $T$ queries and Close can be simulated within total variation distance $6T\sqrt{1/B!+2.5\cdot2^{\mu-r}}$, using a table of $2^{\mu}BW_e$ qubits and

```math
s_Q=2ar+2B(r^2+4r)+B(20k+8W_e+40)+3\mu+2a+11n+k+64
```

gates per query. We take $r=3\mu+28$ and the least $B$ with $B!\ge2^{2\mu+27}$, which puts the error below $2^{-10}$. Without QRAM, one sorted list gives an exact simulation, at $(22a+2n+40)s$ gates for the $`s`$th query.

*Proof.* Hash addresses by $\pi(x)=P(Ax)$, where $A$ is a uniform $r\times a$ bit matrix and $P$ is a uniform polynomial of degree at most $B$ over $\mathrm{GF}(2^r)$. The first $\mu$ bits of $\pi(x)$ name a bucket, and the other $k$ are a key. Call the memory $M$ *good* if $\pi$ is injective on its support and no bucket gets more than $B$ points. For good $M$, let $JM$ be the table that lists in each bucket the $W_e$-bit entries $(1,\text{key},x,M[x])$, sorted by key and padded with zeros. It is a function of $M$.

To xor the response register into $M[x]$, do the following.

1. Compute $\pi(x)$, and swap the bucket into a workspace that has one spare place at its end.
2. Mark the entries whose keys are below that of $x$, and set a flag if the key of $x$ is present.
3. If the flag is set, swap each unmarked place with the next, in rising order. This carries the entry for $x$ to the spare place. Clear all of it but the value.
4. Clear the flag, which is set exactly if that value is nonzero.
5. Xor the response into the value, and run steps 1 to 4 backward.

Removing or inserting $x$ does not change the marks, so the backward pass files the new entry in its place, or files nothing if the value is now zero.

Let $\mathrm{Loc}$ be the event that the bucket of $x$ gets $B$ or more other points of the support, or one with the same hash as $x$. It reads only other cells, so the true query $U$ commutes with it. Outside $\mathrm{Loc}$, the query does not change whether $M$ is good, and on good memories the update takes $JM$ to $JUM$. Let $\psi_s$ be the true state before query $s$. Then the distance between the simulated state and the image under $J$ of the true state's good part grows by at most $`2\Vert\mathrm{Loc}\,\psi_s\Vert`$. The norm of the other part grows by at most $`\Vert\mathrm{Loc}\,\psi_s\Vert`$.

The true state does not depend on $\pi$, and on each basis state

```math
\Pr_{\pi}[\mathrm{Loc}]\le\binom{T}{B}2^{-\mu B}+2T2^{-r}+\binom{T}{2}2^{-r-\mu}\le\frac{1}{B!}+2.5\cdot2^{\mu-r}.
```

The first term is for $B$ points whose images under $A$ differ from each other and from $Ax$, by the $(B+1)$-wise independence of $P$. The second is for a point that collides with $x$ under $A$ or under $P$. The third is for two others that collide under $A$ and land in this bucket. Sum over the queries, and average over $\pi$ by Jensen's inequality.

Close measures all of the table but the values, which for good $M$ reveals just the support, and then reads the values as in Lemma 1. The first two terms of $s_Q$ compute and uncompute $\pi$, by Horner's rule with $r^2$ Toffoli gates per product. The third covers, for each place, comparisons at $10k$ gates each way, the swaps, and $2W_e$ gates toward the scan in Close. The rest covers the addresses, the spare place and the control on the route. Without QRAM, use one growing bucket, with $x$ as its own key. ∎

At P1, $s_Q$ is 4.8 million gates ($2^{22.2}$) for $2^{64}$ queries and 6.9 million ($2^{22.7}$) for $2^{76}$, against our $2^{15}$ for a hash call. At P2 it is 23.7 million for $2^{128}$ queries. Most of this is the polynomial. The proof also holds for a random function $\pi$. So if keyed $h$ is a pseudorandom function against quantum queries, it can serve as $\pi$, and the error grows by its advantage against the simulation as a whole. At P1 one output has room for $r$ up to $\mu=76$. An address of 826 bits takes two calls to hash and two to uncompute, and [the rest](../../code/quantum-proofs/tower-quantum-theorem/figures.py) of $s_Q$ is 0.5 to 0.6 million gates. Whether some data structure makes recording much cheaper than a call is open.

### With plain gates

Could a cleverer layout avoid the sweep? Asking the same query twice must undo it, record and all. A simulator that chooses its wires in advance does not know which record it will have to erase, so it must be able to reach every one. The next lemma makes this a count of information.

**Lemma 7 (oblivious recording is quadratic).** Let a simulator with memory $\mathsf{R}$ answer queries that have $a'$ free input bits and $n$ output bits. Suppose that:

- during query $t+1$ it touches at most $n_w$ wires of $\mathsf{R}$, which a classical register fixes before the query;
- no distinguisher with $t+1$ quantum queries and $O(t(a'+n))$ gates tells it from a random oracle with advantage above $\alpha$;
- after $t$ quantum queries whose input registers hold independent uniform strings $x_j$, and whose answers $y_j$ are then measured, it can recover any one $x_j$ from $\mathsf{R}$ and $y_j$ with probability at least $1-\zeta$.

Then $n_w\ge\frac{t}{2}\big((1-\zeta-2\sqrt{\alpha})a'-n-3\big)$.

*Proof.* Let $\mathsf{U}$ be the classical register together with the wires that query $t+1$ does not touch. We show that $\mathsf{U}$ knows little about the inputs, while $\mathsf{R}$ knows a great deal.

Distinguisher $j$ prepares $t$ maximally entangled pairs $(Z_i,X_i)$ and queries each $X_i$ into a register $Y_i$. It then repeats query $j$, and tests whether $Z_jX_jY_j$ is back in its starting state. A true oracle always passes, so the simulator passes with probability at least $1-\alpha$. The state is then within trace distance $\sqrt{\alpha}$ of one in which $Z_j$ is uniform and independent of $\mathsf{U}$ and the other $Z_i$.

The last query does not change the joint state of $\mathsf{U}$ and the $Z_i$, so this holds before it, for every $j$. Measure the $Z_i$, obtaining $x=(x_1,\dots,x_t)$. By the Alicki–Fannes–Winter continuity bound, $x_j$ has mutual information at most $`2\sqrt{\alpha}\,a'+2`$ with $\mathsf{U}$ and the other inputs. So $I(x:\mathsf{U})$ is at most $t$ times that.

The measurement commutes with the first $t$ queries, and turns them into those of the third hypothesis. So Fano's inequality gives $`I(x_j:\mathsf{R}\,y_j)\ge(1-\zeta)a'-1`$, and dropping $y_j$ loses at most $n$ bits. The inputs are independent, so $I(x:\mathsf{R})\ge t((1-\zeta)a'-1-n)$. Finally, $n_w$ qubits add at most $2n_w$ bits, so $I(x:\mathsf{R})\le I(x:\mathsf{U})+2n_w$. ∎

A call has at least $a'=3n$ free bits, so with small errors query $t+1$ touches about $nt$ wires or more. A gate touches at most three, so $T$ queries need about $nT^2/6$ gates.

This does not settle the class plain, whose machines may choose their wires by measurements made during a query. Then $\mathsf{U}$ depends on $j$, and the proof fails. It is also open whether the bound holds for extractors that recover only witnesses, whether $D$ batches cost on the order of $nDT$, and whether there is any such bound for QRAM.

## 6. The bottom game

At the bottom the attacker hands over its witnesses, and nothing is left to extract. The game's *final check*, which decides whether the attacker has won, recomputes classically every hash that the ledger's argument compares. So that argument runs just as it does classically, and shows that a win contains a collision, a preimage of 0, a false fold or a forged signature. Quantum bounds are needed only for finding one of those.

Burning has one more route. Old nullifiers are sorted into Merkle trees called *tiles*, and a spender proves that its note is absent from them. Epochs are grouped into *eras*, each divided into nested intervals called *nodes*. The nullifier of a note with key $k$ is made of outputs of $`\mathrm{PRF}_k`$: the note's *identifier* for the era, and a 32-bit *label* for each of a few nodes within it. In a tile for node $v$, the note would appear as the *tile key* $\mathrm{Key}(k,v)$. This is the identifier, with the label for $v$ written over 32 of its bits unless $v$ is the whole era. So someone else's nullifier with the same tile key would block the spend.

The theorem needs conditions (b1) to (b4), set out below, on the ledger's fixed data, the encodings, the final check and the devices. X1 is the assumption that each transparent input is spent at most once. Under the design's rules it can fail only through a collision or event V3(c) (Section 2 of the classical tower theorem). That event requires all parts, and a bound that does not assume X1 adds the bound for V3(c). Write $`\mathrm{Adv}_{\mathrm{DEV}}`$ for the bound on forgery in Theorem 1 of [the device bound](../signing/device-authority-quantum.md), at the parameters of Lemma (device join). Let $\ell=l_C$ at P1, and $\ell=l_C+l_M$ at P2 and wide PD, and put

```math
\mathrm{COL}=\mathrm{col}(T,D,T_c+\ell;\,p_a,2p_a),\qquad\mathrm{Hit}=\mathrm{col}(T,D,T_c+\ell;\,182p_a,364p_a).
```

Let $\mathrm{FOLD}$ be either bound of Proposition (breaks)(a), or 0 if $L=0$.

**Theorem (bottom game).** Take model M, conditions (b1) to (b3), a core that satisfies (c1) to (c5), and a machine of any class that plays $`G_{-1}^{+}`$ with budget $(T,D,T_c)$.

(i) For V1, V2, V3(b), V3(c) and V5, the advantage is at most $\mathrm{FOLD}+\mathrm{COL}$.

(ii) Assume also X1, (b4), and rules R1 to R8 of the device bound, with its format LC for long inputs and its Assumption R. For V3(a), V3(d), V6, and V7 without transparent keys, the advantage is at most $`\mathrm{FOLD}+\mathrm{COL}+\mathrm{Adv}_{\mathrm{DEV}}`$. For V4, add $\mathrm{Hit}$.

Assumption R, which rule R7 demands, says that a session acts as one atomic call, whatever the *host* does, the untrusted computer that drives the device. Under the specification's rule D0 a device reads each datum once and counts a press only under the page that it approves, and Lemma (atomic calls) in Section 8 there derives the assumption for a device that follows rules D0 to D6 and a host that does not see how long it computes. For a device that parks data with the host and reads them again, it remains a hypothesis (Section 8 of the device bound). Part (ii) is about the specification with the further additions in Section 7 of the device bound.

### The figures

In class X, under FC, IH and IM with no loss in the heuristics, the probability of $W$ in a real run is at most the $K$ of Theorem 5 plus this theorem's bound at $`(T,D+L+1,T_c^{*})`$. The table gives the resulting bits, first for each term alone through 15 levels, and then for the sums ([script](../../code/quantum-proofs/tower-quantum-theorem/figures.py)).

| Bound | Levels | P1 | P1, depth $2^{62}$ | P1, depth $2^{40}$ | P2 | Wide PD, depth $2^{62}$ |
|-|-|-|-|-|-|-|
| $K$ | 15 | 62.7 | 63.4 | 85.2 | 128.0 | 128.0 |
| $\mathrm{FOLD}$ | 15 | 84.8 | 85.9 | 96.3 | 127.5 | 137.9 |
| $\mathrm{COL}$ | 15 | 84.8 | 95.2 | 106.2 | 127.5 | 147.2 |
| $\mathrm{Hit}$ | 15 | 82.3 | 91.4 | 102.4 | 125.0 | 143.4 |
| $`\mathrm{Adv}_{\mathrm{DEV}}`$ | 15 | 62.9 | 63.9 | 85.9 | | |
| Supply integrity | 15 | 62.7 | 63.4 | 85.2 | 127.0 | 128.0 |
| | 11 | 62.9 | 63.9 | 85.6 | 127.1 | 128.4 |
| | 1 | 64.7 | 67.4 | 89.2 | 127.5 | 132.0 |
| Spend authority, or burning | 15 | 62.3 | 62.7 | 84.5 | | |
| | 11 | 62.4 | 62.9 | 84.8 | | |
| | 1 | 62.9 | 63.8 | 85.8 | | |

At P1 the tower's own error $K$ decides supply integrity. For spend authority, the signatures add about as much again as 15 levels. With no limit on depth both terms grow as $T^2$, so 62.7 and 62.9 combine to 62.3. At P2 the collisions matter too. The terms there grow as $T^2$ or $T^3$, so at $T=2^{127}$ the first three are about $1/5$, $1/3$ and $1/3$, which is how 128.0, 127.5 and 127.5 combine to 127.0.

A row such as supply integrity covers several events, and its figure holds for each. A union bound over them costs up to about 1 bit for supply integrity and 2 for spend authority. It costs nothing if IH and IM are assumed for the union itself, as one event $W$ whose $\mathsf{aux}$ names the event that holds. Then $K$ is paid once, and in the bottom game all events of a row lead to the same breaks and forgeries. But that form of the heuristics says less about each event, since an attack on the easiest may serve as the counterpart for all (Section 2 of the classical tower theorem).

The load is $N_P=2^{40}$ parts with $T_c'=0$, so through 15 levels $`T_c^{*}`$ is $2^{75}$ at P1 and $2^{79}$ otherwise. We take $`n_{\mathrm{cl}}=2^{10}`$, with $N=2^{24}$ for wallet proofs, and for merge proofs $2^{25.2}$ at P1 and $2^{29}$ otherwise, which covers the shapes in Section 8 of [the bounds for one layer](one-layer-fold-quantum.md). The field $\mathbb{F}$ of the challenges has 192 bits at P1, 320 at P2 and 256 at wide PD, and $\mathrm{FOLD}$ is taken in its form with $\kappa$. The specification fixes a signature only at P1, [the ladder hypertree](../signing/ladder-hypertree-signatures.md), a stateless hash-based signature that is verified in 640 calls. In the device bound, one guess finds a seed, a derived key or a lucky hash output with probability at most $e_1$, $e_2$ or $e_3$. For this signature they are $2^{-226}$, $2^{-216}$ and $2^{-127.99}$ (Section 2 there), and MACs have 128 bits.

### The conditions

The ledger's objects are those of Section 2 of the classical tower theorem, and the rules S1, O, A, B, C1b and D1 to D5 are those of [the specification](../systems/registry-specification.md). An account is named by its *policy* $\mathsf{pol}$, the root of a tree of signing keys. A part's *effect commitment* $E$ hashes its policy, its range $[\mathsf{lo},\mathsf{hi}]$ and its *pins*, the ledger leaves that it spends. A hash chain, the *fee ladder*, leads from $E$ to a public value $w_0$, and its length sets a *cap* on the fee. The digest $`\mathsf{eff}_i`$ of part $i$ covers its outputs and $w_0$, and the signed $\mathsf{sighash}$ covers every $`\mathsf{eff}_i`$. A device keeps its records with the host as sealed *blobs*. Derived values that spend authority does not need secret are *handed out* to the attacker.

**(b1) Ledger and fold.** Validators build the tiles outside the circuit, and a chain has at most 318,864 epochs (about 3,100 years), so that the listing facts (T1) and (T2) of the ledger bounds hold, by Lemma L of the classical tower theorem. These say, roughly, that a tile holds all the nullifiers of its epochs, and that validators do not stop checking spends against a nullifier too soon. The numeric constants and the table of eras, with at most 182 nodes in each, are the same along a chain. They, the tables of circuits and the proof shapes are fixed before the oracles. The circuit matrices, their digest $\mathsf{reg}$ and the hashes' domain keys $`K_{\mathrm{dom}}`$ are functions of cells outside families 5 and 6 and the agg chain. Chaining values, PRF keys and tile keys are as wide as a digest.

The fold has layout S of the classical tower theorem, with at most 16 children and 64 claims. Every challenge that defines a claim is a prefix of a digest, a call's first output block. A child has fewer than 600 chain calls, the fold's verifier $\mathrm{FV}$ makes fewer than $2^{14}$ calls, and the agg, transcript and fold chains have at most $2^{10}$ call numbers together.

**(b2) Encodings.** $\mathrm{B2}$, $\mathrm{H2}$ and $\mathrm{G}$ are oracles of their own. (The end of this section treats a $\mathrm{B2}$ that shares the compression function.) Their inputs are typed and injectively encoded, and all values in the hash trees under $\mathsf{txid}$ and $\mathsf{sighash}$ are whole digests (rule R8).

**(b3) Check and log.** The final check evaluates the $`K_{\mathrm{dom}}`$, $\mathrm{NV}$, the validator's trees, the witnesses, $\mathsf{aux}$, the log and $\mathsf{brk}$, all by recorded queries. These count in $l_C$, except that signature checks count in $l_V$, and the calls of $\mathrm{FV}$ in families 5 and 6 are counted apart. Both caps reserve room for the check: $2^{13}$ calls for each witness, which covers the largest shape, and $2^{71}$ for the rest. The attacker loses, at every level, if the rest of the check exceeds its share. That share is $2^{31}$ calls for each of $2^{40}$ parts. It holds the validators' own hashing and $2^{13}$ calls for each opened note many times over, and the log repeats calls that the devices have made, which are counted once. The cap $l_M$ counts only the header hash and the puzzle.

An approval's log holds the values that the call first read, the contents of its blobs, the handed-out values that it used, and its screens. Its pins, keys, $E$, ladders, $`\mathsf{eff}_i`$ and $\mathsf{sighash}$ are computed from those.

**(b4) Devices, for part (ii) only.** In the terms of the device bound:

- Signatures are the specification's own ($\mathsf{alg}=1$), checked inside the wallet proof. Devices make no faults, derive their keys as in that page's Section 1, and obey XK, R1, R3, R4, R6 and R7.
- The atomic calls are those of its Section 3. Approve obeys D1 to D5, with pins valued under S1 and Section 3 of the specification, and a confirmation logs all the ranges of its call. Signature bytes leave only in approve, certify and sign root, after the confirmation.
- Seeds, wide keys and named keys serve only to generate keys, sign, seal, unseal and derive handed-out values. A seal under $\mathsf{km}$ counts as a blob, and a request ends at its first failed Unseal. A key's public cache of labels is an output of Gen.
- $\mathcal{C}$ refuses calls on a corrupted device. In (c4), $U$ counts every signing key derived and is the sum of a separate cap for each parameter set, $U_d$ also counts contact keys, and the cap per key counts the distinct messages confirmed or run.
- An *honest key* is one of the scheme that its policy leaf names, generated on a device that is never corrupted. An *honest policy* is enrolled and honest as in that page's Section 3, so each live certificate names an honest key. Hot accounts, whose keys a host holds, are not honest.

### Bounding the breaks

Fix in advance any set of cells to *keep*, and leave out the others, treating them as constants (K4). As in Theorem 4, the attacker, the core and the final check then form one run of Lemma 3 or 3C. The machine's gates, banks and memories are independent of the oracles. Its free calls, and all calls of the core and the check, are recorded queries. In families 0, 3 and 4 and in $\mathrm{B2}$, $\mathrm{H2}$ and $\mathrm{G}$, a cell's *digest* is its first $\log_2(1/p_a)$ bits. There are three events.

- $\mathrm{Fo}$: the attacker outputs a valid FOLD break.
- $\mathrm{Co}$: two different recorded cells of those six kinds have the same digest, even across oracles, or one has the digest 0.
- $\mathrm{Hi}$: the check evaluates $\mathrm{Key}(k,v)=\mathrm{Key}(k',v)$ with $k\ne k'$, or a tile key that is all zeros or all ones, the end values of a tile.

**Proposition (breaks).** Assume (b1), (b3), (c1) and (c4). Of (c2), assume only that $\mathcal{C}$ reaches the cells that the proof keeps by calls alone and, for (a), that it makes no call in families 5 and 6 or the agg chain.

(a) $\Pr[\mathrm{Fo}]\le\kappa(T,D,T_c+2^{14})$, taken with $63/\vert\mathbb{F}\vert$ for $\varepsilon$, $\max(p,p_a)$ for $p$, and $c_N=2^{22}$. The bound of Lemma 12 of the ledger bounds also holds.

(b) $\Pr[\mathrm{Co}]\le\mathrm{COL}$, and a valid break CR1 or TD implies $\mathrm{Co}$.

(c) $\Pr[\mathrm{Hi}]\le\mathrm{Hit}$.

Each bound holds for every fixed value of the cells that its proof leaves out, among them all families above 9, and does not count calls to those cells.

*Proof.* (a) Keep the tweaks that some run of $\mathrm{FV}$ uses in family 6, in the agg chain and in the first blocks of transcript calls, cutting each cell to its digest. The matrices, $\mathsf{reg}$ and $`K_{\mathrm{agg}}`$ are then constants, the core calls no kept cell, and the check is $\mathrm{FV}$ alone. This is the setting of that Lemma 12.

For $\kappa$, take the links, ranks and sets $\mathrm{Bad}$ from Lemma F of the classical tower theorem, which excludes a break outside $\mathsf{B}$. Rule T′ gives $L_1$, and Lemma F0 there gives $L_0$, of density at most $63/\vert\mathbb{F}\vert$. It remains to redo Lemma 2 for batches, since a fold's children may share tweaks. Let a class be all the tweaks of one kind of chain and one call number, so that $`n_{\mathrm{cl}}\le2^{10}`$. The terms $E_j$ and the collision term are as before. A walk from a higher class names at most 16 digests in class $j$, one per child, with tweaks read from higher classes. Their eligible sets may overlap, so (W) gives $13\cdot16^2k_jp$ per entry (K7, side condition 8). By Cauchy–Schwarz, $`c_N\le2^{10}(13\cdot256+12)<2^{22}`$.

(b) Keep the six kinds of cell, relate entries with equal digests, and take the digest 0 as every input's target. So $p_0=e_0=p_a$, which is within what $\mathrm{COL}$ allows. The core's secrets are just registers of the run. There are at most $T_c+\ell$ recorded queries, counting the $l_M$ calls in family 0 of a puzzle that shares the compression function, and Lemma 3C applies. A break CR1 gives two recorded calls with one output, by Lemma K of the specification, and TD gives a call with digest 0.

(c) For each key $k$ and era, bundle in one cell the calls of $`\mathrm{PRF}_k`$ that give the identifier for that era and the labels for its nodes, and keep only these disjoint bundles. Each $\mathrm{Key}(k,v)$ is uniform, since its identifier and label come from different calls. Relate two bundles of an era if their tile keys agree at one of its at most 182 nodes, so that $p_0=182p_a$. The two end values give $e_0=364p_a$. As in Theorem 4, let a recorded call copy its whole bundle to a hidden register. A quantum call is one query to its bundle, with the other response registers in uniform superposition. So the counts of queries stand, both bundles of a pair in $\mathrm{Hi}$ are in $\mathsf{Db}$, and Lemma 3C applies. ∎

### From an event to a collision or a forgery

The next step is deterministic. As in the device bound, a key is *sound* while its device is uncorrupted and it is within its cap on messages. $\mathrm{Forge}$ is the event that a signature is accepted under a sound key, on a message that the key has not signed.

**Proposition (events).** Assume (b1) to (b3), and let $\mathrm{NV}$, $W$ and $`\mathrm{Ev}_{-1}`$ hold.

(a) For any core, each of V1, V2, V3(b), V3(c) and V5 implies $\mathrm{Co}$. This uses no secret of the core and no rule of the device.

(b) Let every device call be the atomic call on the values that it first read, possibly cut short. Let it obey D1 to D5 and R4, with typed keys, and with pins valued under the mode and range checks of S1 and Section 3 of the specification ($\mathsf{amt}\le v$). Let keys sign only after the confirmation, which logs all the ranges of the call. Read "honest" as in (b4), let every honest key be sound, and read $\mathrm{Forge}$ for the scheme that rule A verifies. Then V3(a), V3(d), V6, and V7 without transparent keys each imply $\mathrm{Co}$ or $\mathrm{Forge}$. V4 implies $\mathrm{Co}$, $\mathrm{Forge}$ or $\mathrm{Hi}$.

*Proof.* Outside $\mathrm{Co}$, everything opens in one way. Two recorded evaluations of the ledger's hashes, PRF, chains or trees with equal outputs are equal (Lemma 9 of the ledger bounds), and no such output is a digest of $\mathrm{B2}$, $\mathrm{H2}$ or $\mathrm{G}$. By (b2), a $\mathsf{txid}$ or $\mathsf{sighash}$ fixes the number of parts, the expiry, the branch id, the transparent items, the payers, and each $`\mathsf{eff}_i`$ with its fields and $w_0$. Where $\mathrm{Req}$ is all parts, Lemma 13 of the ledger bounds holds, so every spent note exists and is spent once.

(a) Follow Lemma W of the classical tower theorem, which concludes at each step that two inputs are equal or collide. For these events it compares no header hashes, and only evaluations that (b3) records. So outside $\mathrm{Co}$ the inputs are always equal.

(b) *V6 and V3(a).* Follow Lemma W again, on the witness of the one part. An enrolled policy has a recorded tree, so rule A opens one of its leaves, live in the block's epoch. The check verifies the witness's signatures, so outside $\mathrm{Forge}$ each honest key there was given its message to sign. By R4, a key signs a payment's digest only in approve, for the $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$ that the device computed. It signs a certificate's digest only in certify, for the delegate, policy and expiry confirmed. The call is atomic and signs after the confirmation, so the range is logged, with the values on which D1 held. The rest is unchanged.

*V4.* Follow Lemma (burn) of the classical tower theorem. Its break of assumption PP is $\mathrm{Hi}$, since the check evaluates both tile keys.

*V3(d).* Fix an asset and an executed $\mathsf{sighash}$. (Caps count only for the native coin.) All its approvals that open part $i$ have the chain's $`\mathsf{eff}_i`$ and $w_0$. So they share one preimage of $E$, which is the witness's if $i\in\mathrm{Req}$. That preimage holds the range, and D1 gives all parts of a range the same one. So logged ranges are equal or disjoint, and $\mathsf{lo}$ fixes $\mathsf{hi}$.

Assign each note in the account's loss to one input that shows its nullifier, in a transaction over which the event sums, so that the policy is honest there. By the case V3(a), that input spends the note and its part is approved. So the part lies in the range of a chosen approval, which opened it under the same policy, with the same pins at their true values. That approval's own outputs are under the $`\mathsf{eff}_i`$, so they are appended to the ledger. By V3(b) and rule O, any fee taken from one is at most its cap, which is at most its value. Values are nonnegative and the notes are distinct, so for each chosen approval and policy,

```math
\text{notes assigned}-\text{own outputs after fees}\ \le\ \text{inputs}-\text{own outputs}+\text{caps}.\qquad(\mathrm{S})
```

The right side is the loss shown, with its sign, and a repeat of the transaction adds no note. Summing the positive losses excludes V3(d).

*V7.* Adjacent parts may pass value through a hidden *carry*. For a part $i$ in a chosen range, let $\mathrm{in}(i)$ and $\mathrm{out}(i)$ be its net carries in our asset, after removing their offset of $2^{62}$, and 0 where it has none. Let $\mathsf{pub}$ be what it sends to the transparent pool, which counts only for the native coin. Adding the balance rule B over the coordinates that hold the asset gives

```math
\mathrm{in}(i)=\text{outputs}-\text{inputs}+\mathrm{out}(i)+\mathsf{pub},
```

both for the witness's values and for the device's, on which D1 checks rule B. Everything on the right is the same in both views, and opens in one way. So the device's $\mathrm{in}(i)$ is the witness's, whichever opening of the incoming carry it was given. By C1b, adjacent parts in $\mathrm{Req}$ have $\mathrm{in}(i+1)=\mathrm{out}(i)$. By D3, every output of value is an account's own or a payee's. So the losses shown for all the accounts of a range sum to

```math
\text{payees}+\text{caps}+\textstyle\sum\mathsf{pub}+\mathrm{out}(\mathsf{hi})-\mathrm{in}(\mathsf{lo}).
```

The screen's line "unknown or fee" is $\max(0,\sum\mathsf{pub}+\text{transparent inputs}-\text{transparent outputs})$, over the range's payers. So $\sum\mathsf{pub}$ is at most that line plus the transparent outputs shown.

Now sum over the chosen ranges of the $\mathsf{sighash}$. A carry with both ends in chosen ranges cancels. A screen names a neighboring part only if it lies in a range of the same call, which is logged and executed, and so is chosen too. So a carry with one end chosen has no named neighbor, and its term is either at most 0 or an outflow that the screen shows as leaving. All the amounts shown as leaving are nonnegative. Move the accounts outside $\mathrm{AA}$ to the right side, apply (S) to those inside, and sum over the transactions. Calls with no parts add only nonnegative terms on the right. This excludes V7. ∎

### Joining the device bound

It remains to bound $\mathrm{Forge}$. Theorem 1 of the device bound does so in its own game, DEV, together with $\mathrm{BlobForge}$, the event that an uncorrupted device unseals a string that was never issued. We check that our core is a program that DEV allows.

**Lemma (device join).** Assume (c1), (c4), (c5) and (b2) to (b4), and so Assumption R. Outside $\mathrm{Co}$ and $\mathrm{BlobForge}$, the hypotheses of Proposition (events)(b) hold. The probability of $\mathrm{Forge}$ or $\mathrm{BlobForge}$ without $\mathrm{Co}$ is at most $`\mathrm{Adv}_{\mathrm{DEV}}`$, the bound of that Theorem 1 with $U_s=U=2^{30}$, $U'=U_d$, $q=2^{64}$ and $V_b=V$, with $T_c+\ell+l_V$ for its $l$, and with $T_c+l_V$ for its $l_V$.

Another scheme, checked inside the wallet proof, may be used if it has typed keys and meets the conditions of the modular form in Section 3 of the device bound. That form then bounds the same probability, with the same $l$ and $V_b$, and with $`e_2'=U_d2^{-\kappa_{\mathrm{key}}}`$ for seeds and wide keys of $`\kappa_{\mathrm{key}}`$ bits. The costs of its forger are listed there. Here the cap per key counts pairs of a message and its randomness, $l_V$ counts the scheme's own families, and any digest of a public key joins $\mathrm{Co}$. Such a digest must have at least $\log_2(1/p_a)$ bits, and the calls that compute it count in $l_C$, so that $\mathrm{COL}$ stands. Both bounds stand if $\mathcal{C}$ also hands out the contact keys and $\mathrm{BlobForge}$ is read for blobs only.

*Proof.* Let $\mathrm{Rv}$ be the event of Assumption R, that a session reads its data again and accepts something different. It cannot occur under rule D0. For a device that does read again, clause (i) of the assumption makes it a test on messages and handed-out values that implies a collision in a typed chain of whole $\mathrm{H2}$ digests, and so $\mathrm{Co}$. Before it each session is a prefix of the atomic call. Let the core send $\mathcal{A}$ every handed-out value, and halt at the first $\mathrm{Rv}$, $\mathrm{Forge}$ or $\mathrm{BlobForge}$. We write this as a run of DEV.

The devices' keys come from Gen. At a confirmation that releases a signature, the core calls Sign and forwards as much as the session emits, at a cutoff computed from messages, handed-out values and the answer of Sign (Assumption R(iii)). The comparisons of D5 change no message. Until $\mathrm{BlobForge}$, the signer has its true public key, by R3. Blobs and contacts go through Seal and Unseal. A string that was never issued either is refused and ends its request, or is accepted and ends the game, so $V_b\le V$. Every signature check is a call of Ver, and the hashes of the KEM and of transparent keys lie in the oracle $\mathrm{Ox}$ that DEV ignores.

By (b4), the devices' other steps, and the rest of Mine, Scan and the final check, are ordinary calls on messages and handed-out values. Under rule D0 these steps are all that the core needs to produce a session, by part (c) of Lemma (atomic calls). For a device that reads again, the calls behind clause (iii) of Assumption R count in the caps too. At most $\ell$ of these are in the cells that DEV counts in its $l$, those of $\mathrm{H2}$, $\mathrm{B2}$, $\mathrm{G}$, the oracles XK and families 0, 3 and 4. The calls left in families 1, 2 and 10 (for hot keys, identifiers of parameter sets and the firmware's fingerprint) depend only on handed-out or public values, so a classical wrapper of $\mathcal{A}$ can make them. With those of Ver, they number at most $l_V$. They and the free calls of $\mathcal{A}$ are classical queries, which Theorem 1 adds to its $l$ and $l_V$, by Lemma 3′(ii). The caps keep an honest key sound throughout.

The modular form uses the same list of calls, and only the first two passes of that theorem's proof. Contact keys that are handed out are simply not hidden in the second pass, and no event $W$ reads a contact. ∎

*Proof of Theorem (bottom game).* A win by a break implies $\mathrm{Co}$ or, if $L>0$, $\mathrm{Fo}$. Any other win has $\mathrm{NV}$, $W$ and $`\mathrm{Ev}_{-1}`$. In case (i) this implies $\mathrm{Co}$, by Proposition (events)(a). In case (ii), outside $\mathrm{Co}$, Lemma (device join) and Proposition (events)(b) leave only $\mathrm{Forge}$, $\mathrm{BlobForge}$ and, for V4, $\mathrm{Hi}$. Take a union bound with Proposition (breaks), paying for $\mathrm{Co}$ once. ∎

### What the theorem covers

For long inputs in the format LC, the cells of that format's extra oracle join $\mathrm{Co}$, as in Lemma (long calls) of the device bound. They have 512 bits, we cut them to digests like the others, and their calls count in $l_C$. So the proof of Proposition (breaks)(b) keeps them too, and $\mathrm{COL}$ is unchanged. Outside $\mathrm{Co}$, parts (i) and (ii) of that lemma take the place of the injective encodings in (b2). If $\mathrm{B2}$ shares the compression function, as it may at P2 and wide PD, then only V1 and V2 are covered. They compare no value of $\mathrm{B2}$, whose calls then lie in family 0 and count in $\ell$. The figures for supply integrity hold in either case.

Privacy needs another argument, since its core makes proofs, against (c2). The theorem also leaves aside transparent keys, hot accounts, faults, tiles that are certified by a proof, constants that change or eras that are chosen after the oracles, and the specification's options for checking a signature outside the wallet proof. And it starts from the screen: it does not say which payee, account or contact a displayed string stands for.
