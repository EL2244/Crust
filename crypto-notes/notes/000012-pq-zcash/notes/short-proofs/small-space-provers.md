# Small-space provers from a random oracle alone, and their limits

A computation may run for a long time $T$ in a small space $S$, yet the usual way to prove it is to write down all $T$ steps first. [Bitansky and Chiesa](https://eprint.iacr.org/2012/461) call a SNARK *complexity-preserving* if its prover needs only about the time and the space of the computation itself. Recursion is one way to get there, but with hash-based proofs it puts the hash inside a circuit, and so leaves the random-oracle model ([Chapter 7](../../07-recursion.md)). [Bangalore, Bhadauria, Hazay and Venkitasubramaniam](https://eprint.iacr.org/2022/1612) ask for a succinct, complexity-preserving argument that uses symmetric primitives only as black boxes. They come part of the way, preserving time and space with proofs of length about $T/S$.

This page shortens the proof when the witness is much shorter than the run, using a random oracle that no circuit calls. Take a random-access machine (RAM) that checks a statement $\mathbf x$ and a witness $\mathbf w$, reading each once from left to right, and let $T\le k^{\log_2 k}$ for the security parameter $k$. We give a zkSNARK with

```math
\text{prover time }T,\qquad\text{prover space }S,\qquad\text{proof length }1+\frac{|\mathbf w|^2}{TS},
```

each times one fixed polynomial in $k$ (Corollary 1). So the proof is succinct whenever $|\mathbf w|\le\sqrt{TS}$. Extraction and zero knowledge hold against classical and quantum attackers, who are limited only in their queries. The idea is that once the witness is fixed, the run is fixed too, and needs no commitment. The prover never stores it. Instead it rewinds $\mathbf x$ and $\mathbf w$, which do not count towards its space, and reruns the computation for each message.

Two lower bounds show where this approach stops.

- **The witness term is forced on a natural class of provers** (Section 6). Take a public-coin interactive oracle proof that $\mathbf x$ is a collision-resistant hash of $\mathbf w$, with an efficient extractor that does not rewind. If its prover keeps to the time and space above, streams the witness with one head and never rereads its own oracle messages, then the verifier must make $|\mathbf w|^2/(TS)$ queries, up to $\mathrm{poly}(k)$. With random access to the witness the term vanishes, thanks to a commitment that needs only polylogarithmic space (Section 4).
- **Protocols of this style cannot be polylogarithmic, in a game of our own** (Section 7). Without the bound on $T$, our costs gain a factor of $2^{O(\sqrt{\log T})}$. The game models statistically sound proofs that, like the core of ours, test an ideal step function only by successive random combinations of its equations along the run. Unless the states are very short, such proofs need $2^{\Omega(\sqrt{\log T})}$ bits, counting each test as one state. Ours, idealized, meets this up to a constant in the exponent, for states of at most $2^{O(\sqrt{\log T})}$ bits.

The same tools give two more constructions. With a collision-resistant hash inside circuits, Section 8 builds incrementally verifiable computation for honest chains whose provers can reread past witnesses, with a classical, rewinding extractor. Section 9 builds a continuous verifiable delay function from an assumed sequential function that calls no oracle. All of this is asymptotic: at real sizes, our prover loses to simply proving the run in pieces.

## 1. The ideas

A hash-based proof usually starts as an *interactive oracle proof* (IOP), in which the prover sends long *oracle messages* and the verifier reads a few symbols of each. The *BCS transformation* of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) replaces each oracle message by a Merkle root and each challenge by a hash. The first oracle message typically encodes the *trace*, the list of every gate value in the run, with an error-correcting code. That is where the space goes, because the usual encoders hold their whole input.

The simple remedy is to cut the run into *windows*, and give each its own short hash-based proof, a *[Micali](https://doi.org/10.1137/s0097539795284959) proof*. This only trades space for length. Halving the window doubles the number of proofs.

### Rerun instead of remembering

Leave the witness aside, so that the run is deterministic. To show that eight steps lead from the state $c_0$ to $c_8$, the prover can send the midpoint $c_4$, which leaves two claims about four steps each. Sending $c_2$ and $c_6$ leaves four claims about two steps each. Carried to the end, this sends the whole trace. So once the list of claims is long, the prover sends only a linear checksum of their midpoints.

Many tables of midpoints share a checksum. But there is only one *true* table, and at most one table near it has the checksum that was sent. That puts a cheater in a dilemma. If it lies about a few midpoints, the checksum holds it to those lies, and they are caught when we check the list of shorter claims. If it lies about many, a random half of the list contains a lie, and that is caught when we check this half. The verifier does both, recursively. Claims about single steps are checked by a sumcheck.

This is the *streaming proof* of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md), whose recursion follows [Chen, Hong, Kalai and Xi](https://eprint.iacr.org/2026/1287). It cuts each claim into $L$ pieces rather than two, so a run of $L^l$ steps has $l$ levels. The double recursion then makes about $4^l$ calls, with messages that are $\mathrm{poly}(k,L,l)$ states long. Each message is a sum over the run, which the prover accumulates in one re-execution. We call that a *pass*. With $L\approx k$ and $l\approx\log_2 k$, both the number of passes and the length of a message in states are polynomial in $k$, and this is where the range $T\le k^{\log_2 k}$ comes from.

To make a SNARK of it, we let one step perform $S$ instructions of the RAM, so that a pass costs about $T$ rather than $TS$ (Section 3). The messages are then about as long as the memory, which is too long to send but short enough to hold. So the prover commits to each, and proves that the verifier's checks would pass (Sections 4 and 5).

### Where the witness term comes from

Nothing determines the witness, so it does need a commitment, and hence an encoding. In one reading, a prover with space $S$ can compute $S$ symbols of a Reed–Solomon codeword. It has time to read the witness about $T/|\mathbf w|$ times, so in this way it can afford a codeword of $TS/|\mathbf w|$ symbols. It therefore cuts the witness into chunks of that length, and works on every chunk in each reading. There are $|\mathbf w|^2/(TS)$ chunks, and the verifier must look at a few symbols of each.

For example, ignoring polynomial factors, let $T=2^{40}$, $S=2^{20}$ and $|\mathbf w|=2^{35}$. The prover reads the witness 32 times and encodes chunks of $2^{25}$ cells. The proof touches $2^{10}$ chunks, against $T/S=2^{20}$.

### The sizes

Those polynomial factors are large. At $k=128$ and with the parameters that we prove, the tables that are sent whole are so long that the prover holds the trace until $T/S$ is about $2^{90}$. Section 10 sketches a tuned version. There we estimate that $2^{64}$ steps of $2^{10}$ gates, a trace of $2^{74}$ bits, take $2^{24}$ passes and messages of up to $2^{42}$ bits, before commitments and zero knowledge. The prover holds about 32 messages at once, a little over $2^{47}$ bits. With Micali proofs of $2^{20}$ bits, windows keep both space and proof to $2^{47}$ bits, in far less time.

## 2. What we use from the streaming proof

This section restates what we need from [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md), which has the proofs.

### Parameters and tables

Put $`B=\{0,1\}`$, $k\ge 6$, $\varepsilon=2^{-k}$ and $L=2^\lambda$. The random oracle is $\mathcal O$, the prover and the verifier are P and V, and $q'$ counts the queries of the prover, honest or not, together with those of V. The notation $\tilde O$ hides factors $\mathrm{poly}(k,\log T)$. With at most $l$ levels and a step of $s$ gates, the parameters are these.

| Symbol | Meaning | Value |
|-|-|-|
| $e$ | How many lies count as a few | $kL+4k^2l$ |
| $\Delta$ | The length of a checksum | The least power of 2 with $\Delta\ge 2Le$ |
| $`a^*`$ | Tables of up to $`2^{a^*}`$ rows are sent whole | The least multiple of $\lambda$ with $`2^{\lfloor a^*/2\rfloor}\ge(e+1)^2`$ |
| $w$ | The most field elements in a message | $`2^{a^*}(L+1)s=\tilde O(L^6s)`$ |
| $D$ | The degree of the weights in a sum | $\tilde O(1)$ |
| $K$ | The field | $\mathrm{GF}(2^\beta)$, with $\beta\ge l\lambda$ and $2^\beta\ge 2^k(D+\Delta+2)$ |

A larger $\beta$ harms no argument, and we will enlarge it as we go.

A *table* $u$ gives a *row* $u(y)$, a vector over $K$, for each $y\in B^a$. The distance between two tables is the number of rows in which they differ. The multilinear extension of $u$ is $\hat u(\rho)=\sum_y\mathrm{eq}(\rho,y)u(y)$, where $\mathrm{eq}(\rho,y)=\prod_i(1+\rho_i+y_i)$. A *point claim* $(\rho,\zeta)$ says that $\hat u(\rho)=\zeta$.

The checksum is the *syndrome* $`\mathrm{syn}(u)=(\sum_y\langle y\rangle^iu(y))_{i<\Delta}`$, where $\langle\cdot\rangle$ embeds $B^a$ linearly in $K$. Distinct tables with the same syndrome differ in more than $\Delta$ rows. To combine its entries by powers of a challenge $\mu$, V uses a polynomial $`\mathrm{Syn}_\mu`$ of degree $\log_2\Delta$, which equals $\sum_i\mu^i\langle y\rangle^i$ on $B^a$.

### Tightness

The protocol is built from public-coin fragments. Each is about a *reference*, a table that V does not read, and ends with a rejection or with claims about that table. A fragment is *tight* for a predicate Good if there are *prescribed* messages, and for each challenge a set of Bad values, such that:

- each Bad set has density at most $\varepsilon$, and is fixed by the reference and the transcript so far;
- if the reference is Good and the messages are prescribed (the run is *ok*), it ends in true claims;
- any other run (a *doomed* one) ends in a rejection or a false claim, unless some challenge is Bad.

Suppose that a statement fixes the reference and says that it is Good, that V can decide the last claim alone, and that each challenge is $\mathcal O$ of the statement and all earlier messages and challenges. A *break* is an accepted proof that has a false statement or is not the prescribed one. By Lemma 1 of that page, a break is found with probability at most $q'\varepsilon$, or $8(2q'+1)^2\varepsilon$ with quantum queries.

There are three tight tools.

- **SC** is a sumcheck for $\sum_t\theta(t)C(Y(t))=\zeta$, where $C$ is a map of degree 2 and $`\theta(t)=\prod_i\theta_{i,t_i}`$ is a *tensor*. It binds the low bits of $t$ first and ends in a point claim $(\rho,\zeta')$ on $Y$. Its last check is $C(\zeta')=\zeta$, for the current $\zeta$.
- **LIN** is a sumcheck for $\sum_yW(y)u(y)=\zeta$, where the weight $W$ has degree at most $D$. It ends in a point claim on $u$.
- **Mix** joins several such claims on one table, by powers of a challenge $\mu$.

The *fold* of a pair $(u_0,u_1)$ at $\alpha$ is $(1+\alpha)u_0+\alpha u_1$. Lemma 2 of that page, which we call the *line lemma*, says that folding almost always preserves distance. Take two cosets of a linear code of distance above $3e'$. If no pair of words from them agrees with $(u_0,u_1)$ outside $e'$ rows, then the fold is within $e'$ of the folded coset for at most $e'+1$ values of $\alpha$. The lemma is stated there for syndromes, but its proof uses only the distance.

### The batch protocol

A *step* is one application of a circuit $F$, and a *configuration* $c\in K^s$ holds all the gate values of a step. The gate equations form a map $\eta$ of degree 2, with $\eta(1,c,c')=0$ exactly when $c'=F(c)$. The first argument makes it homogeneous, so that $\eta(0)=0$ and empty rows pass. Fix a run of $2^m$ steps from $c_0$, where $m=l\lambda$, and put $`\mathrm{row}_t=(c_t,c_{t+1})`$.

$\mathrm{Batch}(j,\iota,\Phi)$ checks a list of claims about $L^j$ steps each. Its reference is a table $x=(x',x'')$ on $B^a$, and row $y$ is *valid* if $L^j$ steps lead from $x'(y)$ to $x''(y)$. That row stands for the stretch of the run that starts at time $\iota(y)L^j$. The map $\iota$ records the shuffling and sampling so far. It is a list of $\nu\le l^2$ maps, each made from at most two hashes, which here are algebraic functions drawn as challenges.

The *midpoint table* $M_x$ has $L+1$ *blocks* in each row: the $L$ true configurations at intervals of $L^{j-1}$ steps, starting with $x'(y)$, and then the claimed end $x''(y)$. For any table $N$ of $L+1$ blocks, $\partial N=(N_0,N_L)$ gives its ends and $`N^+(d,y)=(N_d,N_{d+1})(y)`$ lists its shorter claims, whose positions are $\iota^+(d,y)=(d,\iota(y))$. Good means that every row of $x$ is valid and that the point claim $\Phi$, if there is one, is true of $M_x$. The output is a point claim on $x$. There are three cases.

**Base** ($j=0$). Let $x^0$ be the table on $B^m$ that has $(1,x(y))$ in row $\iota(y)$ and 0 elsewhere. After a challenge $\rho'$, SC checks that $`\sum_t\mathrm{eq}(\rho',t)\,\eta(x^0(t))=0`$. This is the *zero-check*, the only place where the step is tested. One LIN for each map of $\iota$ carries its claim back to $x$.

**Small** ($`a\le a^*`$). P sends $M_x$ in the clear, and they run $\mathrm{Batch}(j-1,\iota^+)$. V checks the claims against the table that it was sent.

**General.** This is the cheater's dilemma of Section 1.

1. P sends $\chi=\mathrm{syn}(M_x)$. At most one table $`M^*`$ within $e$ of $M_x$ has the syndrome that was sent.
2. They run $\mathrm{Batch}(j-1,\iota^+)$, whose reference is $`M^{*+}`$ if $`M^*`$ exists. P extends its output to a point claim on $M_x$. This claim and $\Phi$ together form $\Psi$.
3. V draws a permutation $\kappa$ of the rows, a *shuffle*. P sends the syndromes of $L$ slices of the shuffled table, and the slices are folded into one. This repeats until the table is small, and each time it may lose $4k^2$ of a cheater's distance from the truth.
4. P sends the small table in the clear. V draws a hash that picks one row in $L$, and derives a point claim $\Phi'$ on those rows of $M_x$. If no table within $e$ of $M_x$ has syndrome $\chi$ and meets $\Psi$ (the case *Far*), then $\Phi'$ is false, unless V has rejected or a challenge was Bad.
5. They run Batch at level $j$ on those rows, with the claim $\Phi'$.
6. LINs carry its output back to $x$, mixed with the claim $\mathrm{syn}(x)=\partial\chi$.

We use three results about it from that page.

- Batch is tight (Lemma 4 there). Outside Base, the proof uses only one fact about $F$, called (Split): $\partial N=x$ with all rows of $N^+$ valid holds exactly when $x$ is valid and $N=M_x$.
- For a true statement, one pass computes any prescribed message (Lemma 5 there). The message is either a round of SC or a sum $\sum_yW(y)u(y)$, with weights fixed by the challenges, in which step $t$ adds to a single row $y(t)$.
- The streaming proof (Theorem S there) is the root call, with $a=0$ and $x=(c_0,c')$. It makes fewer than $2\cdot 4^l$ calls, with $\tilde O(4^l)$ messages of at most $w$ elements, and challenges of $\tilde O(1)$ bits.

## 3. Machines, tapes and the cost of a pass

### A step of many instructions

The state of a RAM includes its whole memory, so a step has at least $S$ gates. To make that worthwhile it should perform $S$ instructions. A circuit cannot afford to look up an address for each of them. The standard answer, as in [Ben-Sasson, Chiesa, Genkin and Tromer](https://eprint.iacr.org/2012/071), is to take the values read as *advice*, put the accesses in order of address, and compare neighbors.

But the streaming proof relies on there being one true trace. Advice is harmless only if the prover has no choice in it.

**Lemma 1 (unique successors).** Let $\eta$ be any map of degree 2 with $\eta(0)=0$, such that each $c\in K^s$ has at most one $c'$ with $\eta(1,c,c')=0$. Call a row valid if such steps lead from $x'(y)$ to $x''(y)$, and put $F(c)=0$ where there is no successor. Then Batch is tight. A Boolean relation on (state, next state, advice) with at most one solution for each state gives such an $\eta$.

*Proof.* (Split) needs only uniqueness, and Base tests $\eta$ directly. For a Boolean relation, let $c'$ hold the next state, the advice and all gates of the circuit that checks the relation. To the gate equations add $X^2=X$ for each bit of the state, the next state and the advice, and an equation saying that the last gate is 1. Homogenize with the first coordinate. ∎

Here is such a relation for $S$ instructions. Words have $O(\log T)$ bits, and a cell of an input tape has one. Let $S$ be a power of 2 that bounds the number of memory addresses touched, the program included. An address is a word with a tag, which is *memory*, *tape* or $\infty$. The state holds the registers, an instruction counter that halts the machine at $T$, and the memory as $S$ pairs (address, value). The circuit does the following.

1. It checks that the list of pairs has its one allowed form: pairs with the tag *memory*, strictly sorted, and then copies of $(\infty,0)$.
2. The advice gives, for each instruction $i$, the address, the value read, the value written and the next registers. Copy $i$ of a gadget checks these against the registers of copy $i-1$. Only tape reads and the idle instructions after a halt use the tag *tape*, and they write back what they read.
3. A bitonic network sorts the memory pairs, at time 0, and the accesses, by address and then by time. Each access must read what its predecessor at that address holds, or 0 if it has none.
4. Entries with the tag *tape*, and all but the last entry of each address, become $(\infty,0)$. After a second sort, the entries past the first $S$ must have the tag $\infty$, and the first $S$ are the new memory.

The sorting keys below $\infty$ are distinct, so by induction on $i$ the advice is unique. [A script](../../code/short-proofs/small-space-provers/ram_row.py) tests this at $S=2$ and $S=4$ on random states, malformed ones included, and compares honest runs with a direct simulation.

The step has $s=\tilde O(S)$ gates. It is also very regular, which will let V check it without reading it. It consists of $O(S)$ copies of gadgets of size $\tilde O(1)$, each with its own last gate. Every wire joins a copy of index $i$ to one of index $i$, $i+1$, or $i$ with one bit flipped. The selector wires of copy $i$ (the bits of $i$, and flags for the first and last copy) are constrained to equal multilinear functions of $i$.

### Reading the input

The statement and the witness may be much longer than the state, so the steps must read them from outside. We treat a tape as a second reference. Once it is fixed, the run is deterministic again.

**Lemma 2 (one-way tapes).** Let $\mathcal T:B^m\to K^S$ be a second reference. Let the state hold bits $\mathrm{pos}$, which $\eta$ forces to be bits as in Lemma 1, and let $c'$ hold bits $\mathrm{val}$, with at most one $c'$ for each $(c,\mathrm{val})$, and let a step also need $\mathrm{val}=\mathcal T(\mathrm{pos})$. Then Batch extends to a tight protocol with a second output, one point claim on $\mathcal T$. If $\mathrm{pos}$ grows by 0 or 1 in each step, each message takes one pass over the run and the tape.

*Proof.* Successors stay unique, so only Base must change. It will compare a random combination of the values read with the same combination of the tape's entries. Let $`1_\iota`$ be the first column of $x^0$, which marks the rows in use. The weight that falls on entry $y$ of the tape is

```math
W_{\mathcal T}(y)=\sum_t\mathrm{eq}(\rho',t)\,1_\iota(t)\,\mathrm{eq}(\mathrm{pos}_t,y).
```

After the zero-check, P sends the extension of $x^0$ at $\rho'$. Its $\mathrm{val}$ part should equal $`\sum_yW_{\mathcal T}(y)\mathcal T(y)`$. They check this by SC on the table $`y\mapsto(W_{\mathcal T}(y),\mathcal T(y))`$, with the product as its map, and end in a point claim $`(\rho,(\zeta_W,\zeta_{\mathcal T}))`$. Mix and LIN merge $`(\rho,\zeta_{\mathcal T})`$ with the claim on the tape that is pending from earlier calls. The other half says that $`\zeta_W=\sum_t\mathrm{eq}(\rho',t)\,1_\iota(t)\,\mathrm{eq}(\mathrm{pos}_t,\rho)`$. The last two factors are a tree of products on the row $x^0(t)$, so one SC for each layer reduces this to a point claim on $x^0$. Mix and LIN join the three claims on $x^0$, and Base ends as before.

Suppose that $\eta$ vanishes on all rows but some step has $\mathrm{val}\ne\mathcal T(\mathrm{pos})$. Then $`\sum_t\mathrm{eq}(\rho',t)\,1_\iota(t)\,(\mathrm{val}_t+\hat{\mathcal T}(\mathrm{pos}_t))\ne 0`$ for $\rho'$ outside a Bad set, so one of the claims is false. Once the pending claim on the tape is false, only the merges matter, and they keep it false.

Finally, SC binds low bits first, so its inner sums run over ranges of consecutive $y$. The head never moves back, so each range is an interval of time, and one pass computes the round. ∎

For the RAM, an entry of $\mathcal T$ is a *piece* of $S$ cells. In $S$ instructions the head cannot get beyond the next piece. So the state keeps the piece under the head in a buffer, and the step reads the next piece as $\mathrm{val}$. Both enter the first sort with the tag *tape*, at addresses (tape name, position). If the head has crossed into the next piece, $\mathrm{val}$ becomes the buffer and $\mathrm{pos}$ grows. Step 0 only loads the buffer. The lengths of the tapes are in $c_0$, and past its length a tape reads 0, whatever $\mathrm{val}$ holds.

### The cost of a pass

A message has up to $w=\tilde O(L^6s)$ elements. Updating all of them at every step would multiply the time by $L^6$, but a step need touch only a few.

**Lemma 3 (a pass).** A pass over $2^m$ steps takes time $\tilde O(2^ms+w)$ and space $\tilde O(w)$.

*Proof.* A step adds to at most two blocks of one row $y(t)$, which is found by evaluating $2\nu$ hashes. For a round of LIN this costs $D+2$ weights and $(D+2)s$ products per step. Tables sent in the clear and rounds of SC cost $O(s)$ per step.

A syndrome is the exception, since each row affects all $\Delta$ of its entries. So P buffers $\Delta$ pairs $(\langle y_i\rangle,u_i)$ for each slice and block, in $L(L+1)\Delta s\le w$ cells. A full buffer adds to the syndrome the coefficients of $\sum_iu_i/(1+\langle y_i\rangle X)\bmod X^\Delta$, and fast polynomial multiplication finds them in time $\tilde O(\Delta)$ per column. ∎

## 4. A commitment in polylogarithmic space

We need to commit to a table $u$ and then prove claims $\sum_yW(y)u(y)=\zeta$ about it. We follow Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). Its useful feature here is that a symbol of a linear code is itself a weighted sum of the table. So a spot check of a codeword becomes one more claim for the sumcheck, and any linear code with good distance will do, if V can evaluate its weights. That leaves us free to choose a code for the space that it needs.

**Protocol Com.** For each $a$, let $E_a$ be a linear code on tables over $B^a$. Its symbols may count unequally towards distance, and its relative distance in this weighted metric is above $3e_a$. Symbol $i$ is $\sum_yW_i(y)u(y)$, for a polynomial $W_i$ of degree $\tilde O(1)$ that V can evaluate. The commitment to $u$ is the oracle message $`\mathsf Y=(E_{a-1}u(0,\cdot),E_{a-1}u(1,\cdot))`$, which encodes its two halves. A claim $\sum_yW(y)u(y)=\zeta$ is opened as follows.

1. P sends $`p(X)=\sum_yW(X,y)\,((1+X)u(0,y)+Xu(1,y))`$, and V checks that $p(0)+p(1)=\zeta$.
2. V draws $\alpha$. P folds the halves of $u$ at $\alpha$, and sends the commitment $\mathsf Y'$ to the result. In the last round it sends the result in the clear.
3. V draws $`k/e_{a-1}`$ positions $i$, distributed by the metric, and computes $\zeta_i$, the fold of $\mathsf Y$ at position $i$.
4. Mix joins the claims on the folded table, which have weights $W(\alpha,\cdot)$ and the $W_i$, and values $p(\alpha)$ and the $\zeta_i$. They repeat with the joined claim.

**Lemma 4 (soundness of Com).** Call a state of Com doomed if $\mathsf Y$ is $`e_{a-1}`$-far from all pairs of codewords, or if the claim is false for the pair $g$ that it decodes to. Let $2^{\beta-k}$ exceed the lengths of the codes (with symbols repeated by weight), the degrees and the numbers $k/e_a$. Then each challenge leads out of the doomed states with probability at most $\varepsilon$, and a run that stays doomed is rejected.

*Proof.* Outside a Bad set of $\alpha$, either $\mathsf Y$ is far and so is its fold, by the line lemma, or $p(\alpha)$ is false for the fold of $g$. If $\mathsf Y'$ is far, the next state is doomed. Otherwise $\mathsf Y'$ decodes to a table $`u^*`$, fixed before the positions are drawn. If $`u^*`$ is the fold of $g$, then $p(\alpha)$ is false for it. If it is not, or if $\mathsf Y$ was far, then $`E_{a-1}u^*`$ differs from the fold of $\mathsf Y$ on weight at least $`e_{a-1}`$, and except with probability $\varepsilon$ some $\zeta_i$ is false for $`u^*`$. Mix keeps a false claim false. ∎

Reed–Solomon codes of rate $1/4$ fit, with $e_a=1/4$: reading $y$ as an integer, the symbol $\mathrm{RS}(u)[i]=\sum_y\langle i\rangle^yu(y)$ has a tensor as its weight. But to encode in one pass they need space $2^a$.

### A code of random sums

Suppose instead that P can read $u$ at will, but has almost no memory to write in. It can still compute a symbol that is the sum of $u$ over a set of entries. Such a sum exposes a nonzero table if the set catches exactly one of its nonzero entries. A table with a single nonzero entry calls for large sets, and one that is nonzero everywhere calls for tiny ones. So we use sets of every scale, in classes, and let each class count equally towards the distance. Large sets are costly, but there are few sparse tables, so we need few of those sets. Each class then costs about the same.

**The code $E_a$.** Put $\mathsf r=1500(a+k)$. Class $i=0,\ldots,a$ has $2^{i+6}\mathsf r$ symbols, of total weight $1/(a+1)$. A symbol is the sum of $u$ over an affine set $`\{y:Ay=A'\}`$, where $(A,A')$ is a uniform system of $i+6$ equations over $\mathrm{GF}(2)$, read from a separate domain of $\mathcal O$. The indicator of this set is a product of $i+6$ affine forms, so V can evaluate it.

**Lemma 5 (the code).** Outside one event of probability at most $2\varepsilon$, the following hold for all $a$.

- (a) $E_a$ has relative distance at least $1/(300(a+1))$.
- (b) A word that is within $1/1024$ of $E_au$ in every class can be decoded in time $\mathrm{poly}(2^a,k)$.
- (c) Given random access to $u$, the symbols can be streamed in time $`2^a\,\mathrm{poly}(a,k)`$ and space $\mathrm{poly}(a,k)$.

*Proof.* In class $i$, put $i'=2^i$. Except with probability $2^{-k-a}$, every class has two properties.

1. Each $y$ lies in $(1\pm 1/16)\mathsf r$ of the sets.
2. For all $I,I'\subseteq B^a$ with $|I|\le i'$ and $|I'|=\lceil i'/4\rceil$, at least $\frac{7}{8}|I'|\mathsf r$ of the sets are *clean*: they meet $I\cup I'$ in just one point, which lies in $I'$.

Indeed, membership in a set is pairwise independent, with density $1/(64i')$, so a set is clean with probability at least $\frac{31}{32}|I'|/(64i')$. The sets are independent, and the Chernoff bound is strong enough for a union over the $2^a$ entries and the $2^{2i'a}$ pairs $(I,I')$.

Property 1 gives (c), since linear algebra lists the members of each set. For (a), let $I$ be the support of $u$, choose the class with $`i'/2<|I|\le i'`$, and take $I'\subseteq I$. Clean sets give nonzero symbols, and they are at least $\frac{7}{32}i'\mathsf r$ of the $64i'\mathsf r$ in the class.

For (b), start from the guess 0 and go through the classes $i=a,\ldots,0$. On entering class $i$, the guess is wrong on a set $I$ of at most $i'$ entries. Each set shows a *residual*, the difference between its symbol and the sum of our guesses. Add to each entry the residual shown by more than half of its sets, if there is one. Suppose that a set $I'$ of $\lceil i'/4\rceil$ entries ended wrong. At most $i'\mathsf r/16$ symbols are noisy, so at least $\frac{7}{8}|I'|\mathsf r-i'\mathsf r/16\ge\frac{5}{8}|I'|\mathsf r>\frac{17}{32}|I'|\mathsf r$ clean sets show the true error of their entry. By property 1 they are a majority for some entry of $I'$, which therefore ended right. So fewer than $i'/4$ errors remain, and none once $i'\le 4$. ∎

For quantum attackers we use [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle*, which simulates a random oracle by keeping a database of the queries in superposition.

**Theorem 1 (small-space commitment).** Let $2^{\beta-k}>2^{a+6}(a+1)\mathsf r+D$. In the random-oracle model, tables on $B^a$ have a commitment with openings of claims $\sum_yW(y)u(y)=\zeta$, for $\deg W\le D$, such that the following hold.

- Given read-only random access to $u$, P takes space $\mathrm{poly}(\beta,D)$ and, outside the event of Lemma 5, time $`2^a\,\mathrm{poly}(\beta,D)`$. The proof length and V's time are $\mathrm{poly}(\beta,D)$. These costs leave out the evaluation of $W$.
- For each root, $a$ and $\beta$, a table can be decoded in time $\mathrm{poly}(2^a,q',\beta)$ from the Merkle tree that the queries show. It meets all accepted openings of that root, except with probability $O(q'\varepsilon)$. With quantum queries, the tree is read from the final database of a compressed oracle, and the error is $O(q'^2\varepsilon)$.

Entries may be vectors, at proportional cost.

*Proof.* Use Com with $e_a=1/(1024(a+1))$, compiled by BCS as in the proof of Theorem 2. An opening begins by hashing the root, $a$, $\beta$, $W$ and $\zeta$. In the analysis, fix the part of $\mathcal O$ that defines the code first; the extractor reads all of it. P stores no folded table. An entry that has been folded $i$ times costs $2^i$ reads of $u$, and there are $2^{a-i}$ such entries, so the bound on a round's time does not grow. Merkle trees are streamed, and recomputed to open them. ∎

## 5. The SNARK

An attacker may take any time, and may have any advice that is independent of $\mathcal O$. *Extraction* with error $\varepsilon'$ means that an extractor, given the attacker's queries and its output $(\mathbf x,\pi)$, finds a witness whenever V accepts, except with probability $\varepsilon'$. It is *straight-line*: it never rewinds the attacker. For a quantum attacker it simulates $\mathcal O$ instead of seeing the queries. *Zero knowledge* with error $\varepsilon'$ means that, for a true $(\mathbf x,\mathbf w)$ chosen by the attacker, a simulator that lacks $\mathbf w$ but programs $\mathcal O$ outputs a proof that the attacker tells from P's with advantage at most $\varepsilon'$.

The general theorem has three parameters. More levels $l$ mean less space and more passes. For the witness, P uses space $\mathsf M$ and $\mathsf P$ passes per encoding, which leaves $\mathsf N$ chunks.

**Theorem 2 (the SNARK).** Let a universal RAM check $(\mathbf x,\mathbf w)$ in time $T$ and space $S\le T$. It reads $\mathbf x$, which holds the program, and $\mathbf w$ from one-way tapes of length at most $T$, which P may rewind. Fix $1\le l\le\log_2T+2$, let $S$, $\mathsf M\ge S$ and $1\le\mathsf P\le T/\mathsf M$ be powers of two, and put $\mathsf N=1+\lfloor|\mathbf w|/(\mathsf{PM})\rfloor$. For some $L=O((T/S)^{1/l})$, there is a perfectly complete SNARK in the random-oracle model with these costs.

| Resource | Cost |
|-|-|
| Prover time | $\tilde O(2^{O(l)}(T+L^6S)+\mathsf P(\vert\mathbf w\vert+\mathsf M))$ |
| Prover space | $\tilde O(L^6S+\mathsf M)$ |
| Passes | $\tilde O(2^{O(l)}+\mathsf P)$ |
| Proof, written to a write-only tape | $\tilde O(2^{O(l)}+\mathsf N)$ |
| Verifier time | $\tilde O(2^{O(l)}+\mathsf N+\vert\mathbf x\vert)$ |

Extraction takes time $\mathrm{poly}(q',T,k)$. Its error is $O(q'\varepsilon)$, or $O(q'^2\varepsilon)$ with quantum queries.

*Proof.* Use the steps of Section 3, with Lemma 2 for each tape, and put $\lambda=\lceil\log_2(T/S+2)/l\rceil$ and $m=l\lambda$. Commitments are made by Com with Reed–Solomon codes. The IOP is this.

1. P cuts $\mathbf w$ into $\mathsf N$ chunks $u_y$ of $\mathsf{PM}$ cells, and sends all the $\mathsf Y_y=\mathrm{RS}(u_y)$ as one oracle message. Beyond the last chunk, $u_y=\mathsf Y_y=0$. *Column* $i$ consists of symbol $i$ of every $\mathsf Y_y$.
2. They run the streaming proof, with the final configuration $c'$ and each message sent as a commitment. It leaves a claim $`(\rho_{\mathbf x},\zeta_{\mathbf x})`$ on the statement and a claim $`((\rho^-,\rho),\zeta_{\mathbf w})`$ on the witness, in which $\rho$ indexes the chunk and $\rho^-$ the piece within it.
3. V draws $\rho''$. P commits to two combinations of the chunks: $g'=\sum_y\mathrm{eq}(\rho,y)u_y$, which answers the claim, and $g''=\sum_y\mathrm{eq}(\rho'',y)u_y$, which tests the encoding.
4. V draws $O(k)$ columns $i$. It checks that $\mathrm{RS}(g')[i]=\sum_y\mathrm{eq}(\rho,y)\mathsf Y_y[i]$, the same for $g''$ and $\rho''$, and that $`\zeta_{\mathbf w}`$ is the extension of $g'$ at $\rho^-$.

*Checks on committed messages.* V can no longer read the messages that it must check, but nearly all its checks are linear. Lay a message out as a table over (index, block, cell), with all weights vanishing on padding. The few values that Lemma 2 multiplies by are also sent in the clear, tied to their commitments by point claims. These are $\zeta_W$, the layers of its product tree, and the cells $`1_\iota`$ and $\mathrm{pos}$ of each claim.

Every check except the last one of a zero-check is then linear in $O(1)$ committed messages, and holds cell by cell. Its weights have degree at most $D$, and V can evaluate them. They are interpolation tables, for SC and LIN; $\mathrm{eq}$ and the successor weight $\mathrm{eq}(\rho,d-1)$, a sum of products, for $N^+$, $\partial N$, $\Phi$ and folds; powers of $\mu$ and $`\mathrm{Syn}_\mu`$; and $\mathrm{eq}$ composed with a hash, for step 4 of General. At each check, a challenge fixes a random point for the block and cell coordinates. P sends one scalar for each message involved, V checks the relation among the scalars, and P proves each scalar by opening its commitment.

The remaining check, $\eta(\zeta')=\zeta$, uses the regularity of the step. A sumcheck of degree 3 over the index of the gadget copies reduces it to $\tilde O(1)$ linear claims on $\zeta'$ and $\zeta$: at the final point, at its successor and at its bit flips. As for the ends of the run, V checks $`\zeta_{\mathbf x}`$ against $\mathbf x$, evaluates $c_0$ itself, since it is periodic except for its registers, and checks that $c'$ has its accept bit set. All this needs $\beta$ to grow by $\log_2(w\mathsf{PM})$.

*Extraction from the IOP.* If the $\mathsf Y_y$ agree with a tuple of codewords outside a quarter of the columns, we take their decoding as the witness tape. The extractor outputs this tape, with zeros for the pieces that the run never reads. We give Bad sets such that V rejects if the first oracle message yields no witness and no challenge is Bad.

If there is no such tuple, only $\rho''$ and the columns matter. By the line lemma, applied once for each bit of $y$, the combination at $\rho''$ is $1/4$-far from the code, so a check on $g''$ fails. A commitment that is far from its code dooms its first opening, by Lemma 4. Otherwise every message decodes, and we use the Bad sets of Batch on the decoded transcript until a check fails on it. Then some scalar is false, and its opening is rejected. Last, a false $`\zeta_{\mathbf w}`$ forces a false $g'$, which fails on at least half of the columns.

*Compilation.* We use a variant of BCS as [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) give it in their Section 8.2, with the challenges inside the hash chain. Digests are $3k$-bit prefixes of the oracle's answers. The first link of the chain hashes the parameters, the lengths of the tapes and a Merkle root of $\mathbf x$, so that it fixes $c_0$. After that, one answer at (link, root) gives the challenge and, in $3k$ more bits, the next link.

Run a quantum attacker and V on the compressed oracle, and extract from the measured database. It holds V's queries except with probability $O(q'2^{-3k})$, by Corollary 2.7 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). So a failure of extraction gives the database one of two properties: it has a collision, or it holds a chain that yields no witness and has a Bad challenge. The empty database has neither. Without a collision, a new answer makes the second true by being a Bad challenge with probability $O(\varepsilon)$. Apart from that, it can change either property, in either direction, only by matching a digest named before, which has probability $O(q'2^{-3k})$. Lemmas 5.9 and 5.10 of Chiesa, Manohar and Spooner, applied to the union of the two properties, multiply these probabilities by $O(q'^2)$. Classically the factor is $q'$.

*Costs.* Pass $i\le\mathsf P$ over $\mathbf w$ writes the $i$-th group of $4\mathsf M$ symbols of every $\mathsf Y_y$. For this, P reduces each chunk modulo the polynomial that vanishes on those $4\mathsf M$ points, adding $\mathsf M$ cells at a time, multiplied by the running power of $X$. It then evaluates the remainder. All codewords and messages for $g'$ and $g''$ are linear in $\mathbf w$, and after $i$ folds a codeword takes $\lceil\mathsf P/2^i\rceil$ such passes. Each symbol is a leaf of its own, in the order of writing, so a column opens by $\mathsf N$ paths. Merkle trees are streamed and recomputed to open them, with the paths written out as they are found.

P holds the other tables in memory. Prescribed messages depend on the transcript only through its challenges, and each check is run as soon as it can be, so only $O(l)$ messages are pending at a time. Lemma 3 gives the cost of computing each. ∎

### Zero knowledge

V reads few symbols, and only feeds them into quadratic equations. So P can hide every symbol, and then prove that V would have accepted. This is the approach of [Nassar and Rothblum](https://eprint.iacr.org/2022/281), [Hazay, Venkitasubramaniam and Weiss](https://eprint.iacr.org/2023/1819) and [Bootle, Chiesa and Liu](https://eprint.iacr.org/2020/1527). Our version secret-shares the symbols and proves the equations on the shares. P has no room to keep the shares, so it regenerates their randomness from a seed.

**Lemma 6 (zero knowledge).** Theorem 2 holds with zero knowledge, when $T$, $S$ and $|\mathbf w|$ are public. The error is $O(q'\varepsilon)$ for both classical and quantum queries, where $q'$ includes P's queries. More finely, it is $`O(q''\varepsilon+(q'+R'\sqrt{q'})\,\varepsilon^{3/2})`$, where $q''\ge 1$ counts only the attacker's queries and $R'$ is the number of challenges. For $n$ proofs it is $O(nq'\varepsilon)$, with the queries of all $n$ runs of P counted in $q'$. The simulator's time has the same bound as V's.

*Proof.* Treat messages sent in the clear as symbols too. V reads $v'=\tilde O(2^{O(l)}+\mathsf N)$ symbols and decides by $v'$ equations $\mathsf E_i=0$ of degree 2 in them. Both the positions and the equations are fixed by $\mathbf x$ and the challenges. Let $\beta$ grow by $\log_2v'$.

P now sends each symbol as a *sharing*: the values, at $96k$ fixed nonzero points, of a uniform polynomial of degree at most $6k$ that has the symbol at 0. At the end it sends two masks. One is a sharing $p_1$ of a uniform value, and the other is the values of a uniform $p_0$ of degree at most $12k$ with $p_0(0)=0$. Let $p_2,p_3,\ldots$ be the sharings of the distinct symbols that V would have read. After challenges $\alpha$ and $\mu$, P sends

```math
p'=\sum_{i>0}\mathrm{eq}(\alpha,i)\,p_i,\qquad p''=p_0+\sum_{i>0}\mu^i\,\mathsf E_i(p).
```

V checks that their degrees are at most $6k$ and $12k$, that $p''(0)=0$, and that both sums hold at $6k$ of the points, drawn at random. These are the tests of Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608).

*Extraction.* Decode each sharing if it is within $1/4$ of the code, and read it as 0 otherwise. The Bad sets and the extractor are as before. If the $p_i$ with $i>0$ are not jointly within $1/4$ of codewords, the test of $p'$ fails, by the line lemma. Otherwise, if there is no witness and no Bad challenge, some $\mathsf E_i$ is false at 0. Suppose that $p''$ passes at $7/8$ of the points. Then $p''+\sum_i\mu^i\mathsf E_i$, taken on the decodings, is the one polynomial of degree at most $12k$ within $3/8$ of $p_0$. That polynomial was fixed before $\mu$, so $p''(0)=0$ for at most $v'$ values of $\mu$.

*Simulation.* Any $6k$ values of a sharing are uniform. So the simulator draws the challenges, $p'$, $p''$ and the opened values uniformly, subject to $p''(0)=0$, and solves for the opened values of $p_0$ and $p_1$. This is possible except with probability $(\log_2v')/|K|$.

Each value, padding included, is a Merkle leaf with a salt of $6k$ bits. A node that hashes $6k$ uniform bits is within $O(2^{-3k/2})$ of uniform, by the leftover hash lemma, and McDiarmid's inequality gives this for all leaf values at once. So unopened subtrees can be replaced by uniform digests, at a cost of $O(q'\varepsilon^{3/2})$. The queries that make challenges carry salts of $3k$ bits, and programming them loses $`O(R'\sqrt{q'}\,\varepsilon^{3/2})`$, by Proposition 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361).

*Space.* P derives the sharings, $p_0$ and the salts as $\mathcal O(\text{seed},\text{first link},\text{position})$ in a separate domain, with a fresh seed of $2k$ bits for each proof. P's other queries lie outside that domain, so this loses $O(q''\varepsilon)$, by Lemma 2.2 of [Saito, Xagawa and Yamakawa](https://eprint.iacr.org/2017/1005). The equations can be streamed along a run of P, so one more run gives $p'$ and $p''$, and another gives the openings. For $n$ proofs, a hybrid argument simulates them one at a time. ∎

### Choosing the parameters

**Corollary 1 (time and space preserved).** There is one polynomial $\mathsf p$ such that the following holds. Let a RAM, whose program is part of $\mathbf x$ and counts towards its space, check $(\mathbf x,\mathbf w)$ from one-way tapes, in time $T\le k^{\log_2k}$ and space $S$. Let $S$ be a power of 2, and let $S$, $|\mathbf x|$ and $|\mathbf w|$ be at most $T$. Then there is a zkSNARK in the random-oracle model with prover time $T\mathsf p(k)$, prover space $S\mathsf p(k)$ and proof length $`(1+|\mathbf w|^2/(TS))\,\mathsf p(k)`$. The verifier's time is that length plus $|\mathbf x|\mathsf p(k)$. The prover rewinds its tapes, $T$, $S$ and $|\mathbf w|$ are public, and the errors are those of Theorem 2 and Lemma 6.

*Proof.* Take $\mathsf M=S$, $\mathsf P\approx T/(|\mathbf w|+S)$ and the least $l$ with $L\le 2k$. Then $l\le\log_2k+2$, so $2^{O(l)}$ is polynomial in $k$. V derives all parameters from $k$, $T$, $S$ and $|\mathbf w|$. ∎

This bound on the proof is less than $|\mathbf w|$ only if $TS>|\mathbf w|\mathsf p(k)$. A machine that merely hashes its witness has $`TS=|\mathbf w|\,\mathrm{poly}(k)`$, and for it the bound is linear in $|\mathbf w|$.

For unbounded $T$ there are two natural choices. A constant number of levels gives, for any constant $\gamma>0$, time $\tilde O(T)$, space $\tilde O(ST^\gamma)$ and proof length $\tilde O(1+|\mathbf w|^2/(ST^{1+\gamma}))$. With $l\approx\sqrt{\log_2T}$, every overhead is $`2^{O(\sqrt{\log T})}\,\mathrm{poly}(k)`$.

**Corollary 2 (random access).** (a) If P has read-only random access to $\mathbf w$, while the RAM still reads it one way, then the terms in $\mathsf N$, $\mathsf P$ and $\mathsf M$ drop out of Theorem 2 and Lemma 6. The bound on P's time holds outside the event of Lemma 5.

(b) *(Sketch.)* If P can reach any $`\mathrm{row}_t`$ of a trace in time and space $\tilde O(s)$, as in a data-parallel statement, then for every $m$ a run of $2^m$ steps can be proved in time $\tilde O(2^ms)$, with space and proof length $\tilde O(s)$.

*Proof.* For (a), replace items 1, 3 and 4 of the IOP in the proof of Theorem 2 by the IOP of Theorem 1 for $\mathbf w$, in the same hash chain. ∎

*Proof sketch.* For (b), the streaming proof is not needed. Commit to the rows as vectors by Theorem 1, run SC for $\eta$, add claims that consecutive rows overlap and that the ends are right, join the claims by Mix, and open. Lemma 6 applies here too. ∎

So for such RAMs and $T\le k^{\log_2k}$, the SNARK is complexity-preserving, in the sense of Bitansky and Chiesa's Definition 5.12 and Remark 5.11 with an extractor of time $\mathrm{poly}(T)$, in two cases. One is $|\mathbf w|\le\sqrt{TS}$, which includes every witness that fits in the machine's memory. The other is random access to $\mathbf w$, outside the event of Lemma 5.

*An interactive form (sketch).* In the first case, interaction lets a black-box hash replace the random oracle, against classical attackers and in $\mathrm{poly}(k)$ rounds. By Theorem 2 of [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737), for an added error $\varepsilon'$ the hash must resist collisions for as long as it takes to rewind the attacker $`T\,\mathrm{poly}(k)/\varepsilon'`$ times. From the same hash, build statistically hiding commitments for the leaves, and a pseudorandom function that is secure at time $`T\,\mathrm{poly}(k)`$ for P's randomness. The argument is then computationally zero-knowledge for honest verifiers, with a simulator of time $`T\,\mathrm{poly}(k)`$.

## 6. The witness term

Could a cleverer encoding remove the term $|\mathbf w|^2/(TS)$? The obstacle is that a streaming prover forgets. Suppose that a segment of the witness is much longer than all the state that P carries out of it, over all its passes. Then an extractor that does not rewind can learn the segment only from the symbols that P wrote while reading it. A cheater can leave those symbols blank, so V must look at a good share of the segments. This is the counting argument of [Bangalore, Bhadauria, Hazay and Venkitasubramaniam](https://eprint.iacr.org/2022/1612), with collision resistance added to fix which witness the extractor must find.

**Theorem 3 (the witness term).** Take a public-coin IOP for $`\mathbf x=H^*(\mathbf w)`$, where $`H^*`$ is a hash, with completeness error $\gamma_0$. Suppose that:

- P makes $R$ passes over $\mathbf w$ with one head, which it rewinds to the start, and its state (memory and head positions) has $\mathsf M$ bits;
- P writes each symbol of its oracle messages once and never reads it, and V reads $v$ symbols;
- the extractor is efficient, and gets only $\mathbf x$, the challenges and the oracle messages.

Then for each $n$, a classical prover of the same cost is accepted, with no witness extracted, with probability at least

```math
1-\gamma_0-v/n-2^{R\mathsf M+|\mathbf x|-\lfloor|\mathbf w|/n\rfloor}-\mathrm{Adv}_{\mathrm{CR}},
```

where $`\mathrm{Adv}_{\mathrm{CR}}`$ bounds the probability of finding a collision in the time of P and the extractor. So if $`H^*`$ is collision-resistant, a knowledge error below $1-\gamma_0-\Omega(1)$ needs $v=\Omega(|\mathbf w|/(R\mathsf M+|\mathbf x|))$.

*Proof.* The cheater draws $\mathbf w$ uniformly, cuts it into $n$ segments and picks one at random. It runs P, but blanks the symbols written while the head is in that segment. The $n$ sets of positions are disjoint, so V meets this one with probability at most $v/n$. The extractor's input is a function of $\mathbf x$, the $R$ states in which P left the segment, and data independent of the segment. This bounds its probability of finding $\mathbf w$, and any other witness gives a collision. ∎

A prover might rewind early. But each return to the second half of $\mathbf w$ costs $|\mathbf w|/2$ moves of the head, so time $T\mathsf p(k)$ allows only $2T\mathsf p(k)/|\mathbf w|$ visits to a segment there. Picking the segment in that half shows that the term in Corollary 1 is optimal for this class, up to $\mathrm{poly}(k)$.

The theorem concerns extraction from IOPs, and says nothing about soundness alone or about other kinds of SNARK. A prover also escapes it by having random access to the witness, or by rereading what it has written, as in [Scribe, by Baweja et al.](https://eprint.iacr.org/2024/1970), and the tree PCPs of [Mour, Rosen and Rothblum](https://eprint.iacr.org/2025/1252). Section 8 takes another way out, with many heads, a hash inside circuits and an extractor that rewinds.

## 7. A lower bound for zero-check protocols

In Sections 7 to 9, $T$ counts steps. For $T=L^l$, Batch pays about $`4^l\,\mathrm{poly}(L)`$, and the best balance is $2^{O(\sqrt{\log T})}$. Could a better arrangement of checksums and zero-checks be polylogarithmic? We study this in a game of our own, with statistical soundness and classical cheaters.

The difficulty is that P never commits to the trace. If it did, one zero-check would be enough. Instead P sees which random combination will be tested, and may then answer from any table that passes this test and agrees with the little that it has said so far.

### The game

Let $K_0$ be a finite field of characteristic 2, let $\Sigma=K_0^s$ be the set of states, and let step $`t<T`$ be a function $F_t:\Sigma\to\Sigma$. A table $\tau:[0,T]\to\Sigma$ has the *defects* $\tau(t+1)+F_t(\tau(t))$, and a nonzero defect is a *jump*. The claim is that the run from $c$ ends at $c'$.

P starts by naming a table to a referee. In each of $R$ rounds, V shows at most $\mathsf z$ *tests* $\varrho:[0,T)\to K_0$. P then names a new table, whose defects must sum to 0 when weighted by any of this round's tests. V gets messages along the way, each read off the table last named, and the first is its ends $(c,c')$. V sees only these messages, and may take any time. An honest P always names the run.

We consider two classes of protocols, each with a budget of $\bar n$ bits.

- In *class Z*, the messages answer linear *forms* $\sum_tW(t)\tau(t)$. The forms and tests, $n$ in all, are fixed by V's randomness and $(c,c')$, and each is shown to P before it names the next table. V is perfectly complete for every $F$, so it accepts any answers that fit one table. Put $\bar n=n\log_2|\Sigma|$.
- In *class* $`\mathrm Z^*`$, the messages are any functions of the table, V's messages and P's randomness, but not of $F$. V is adaptive, with private randomness, and has completeness error $\gamma_0$ for a uniformly random $F$. Here $\bar n$ is $\mathsf z\log_2|\Sigma|$ plus the number of bits that V gets.

A test or form over a larger field $K$ counts $[K:K_0]$ times. A round with no message is useless, so $R\le\bar n$, and $R\le n$ in class Z.

The referee stands for the sumcheck. That is, the game models protocols in which each message that uses $F$ serves a single round and passes on any table that meets that round's tests, while the other checks pass on every table. If we treat $\eta=c'+F(c)$ as an ideal equation that Base can test, then Batch is in class Z, with a round for each call of Base. This *ideal Batch* stays sound: the named table meets the test, a doomed reference does not, and the fresh point of SC tells them apart.

### The cheater

Start from a table with one jump, at a secret step, so that it ends at a false $c'$. A test arrives, and the jump spoils its sum. The cheater overwrites some nearby entries with garbage, chosen so that the new defects cancel the old one and no earlier answer changes. A short interval has enough freedom for this, because V has asked few questions and did not know where to aim them.

The trick cannot simply be repeated, because V can now aim at the garbage. So the cheater *switches*. It clears the garbage away, which upsets the answers given in the meantime, and repairs those elsewhere in a much longer interval. For the repair it splices in stretches of correct computation from random starts. If $F$ is random, such a stretch changes the answers as freely as garbage would. Yet it jumps only at its two ends, which are new secret steps. All the jumps are hidden again, and the cheater can survive a second round.

```
start     ---|-x-|---|---|---|---|---|---     x  a hidden jump
round 1   ---|###|---|---|---|---|---|---     #  garbage
switch    ---|-x-|--x|===|=x-|x==|===|x--     =  a spliced stretch
round 2   ---|###|###|===|###|###|===|###
```

Now the longer interval is spoiled. A switch in a still longer one buys two more rounds, and the next buys four. Each doubling multiplies the length by a polynomial in $\bar n$, so the cheater wins on a run of $\bar n^{O(1+\log R)}$ steps, if the states are long enough that random values do not repeat. Since $R\le\bar n$, a sound protocol then needs $\bar n\ge 2^{\Omega(\sqrt{\log T})}$.

To make this precise, put $`T_{j+1}=\mathsf gT_j`$ and $\bar\jmath=\lceil\log_2R\rceil$, where each theorem chooses $T_0$ and $\mathsf g$. A *$`j`$-interval* has $T_j$ steps. Its children, numbered from 1, are $\mathsf g$ intervals of the level below, or its steps if $j=0$. Each interval $J$ has a secret *digit*, which *marks* one child, uniformly among those allowed. Following the digits down leads to a step $t_J$.

The strategy $`\mathrm{Play}_j(\mathcal J)`$ lasts for $2^j$ rounds. Here $\mathcal J$ is a family of $j$-intervals, fixed by the transcript and the digits of higher levels. At first $\tau$ jumps only at their steps $t_J$, and it changes only inside them. $`\mathrm{Play}_0`$ writes the garbage. $`\mathrm{Play}_{j+1}`$ runs $`\mathrm{Play}_j`$ on the marked children, switches, and runs $`\mathrm{Play}_j`$ on a new family. The cheater begins with one $\bar\jmath$-interval $J$, and a table that runs from $c$ up to $t_J$ and then from a uniform value. In all, it makes $R$ moves of $`\mathrm{Play}_0`$ and fewer switches.

A repair works if whatever a marked child contributes to V's sums, many other children could contribute too. V can give a few children directions of their own, but it has only so many dimensions, and a secret digit will probably miss those few.

**Lemma 7 (peeling).** Let each child $b$ of the intervals in $\mathcal J$ carry a subspace $U_b$ of a space of dimension $n$, independently of those intervals' digits. The $U_b$ determine a subspace $U$ and $n'$ groups of at most $n$ children, the *centers*, such that the $U_b$ of each group span $U$. The triples $(b-1,b,b+1)$ around the centers are disjoint, each lies inside one $J$, and $`U_{b\pm 1}\subseteq U`$. If each $J$ has

```math
\mathsf g(n,n')=16R(n+1)nn'(2n+5)+2n+4
```

children and the digits avoid $n+2$ of them at each end, then except with probability $1/(16R)$, every marked child has $U_b\subseteq U$ and lies in no triple.

*Proof.* Start with $U$ as the span of all the $U_b$, and with no child *spent*. Build the groups one center at a time, using disjoint triples of unspent children, and take only a center whose $U_b$ enlarges the span of its group. If this stops short, the children still allowed as centers lie in the span of the unfinished group, a proper subspace. Spend the ends of each $J$, the neighbors of spent children, and all children within 2 of a picked center. The subspace holds $U_b$ for every unspent $b$, so restart with it as $U$. Each of at most $n$ restarts adds at most $nn'$ spent stretches of length 5, and lengthens the older ones by 2. In the end, at most $(n+1)nn'(2n+5)$ of the children that a digit may mark are spent or lie in a triple. ∎

### Linear messages

**Theorem 4 (class Z).** Put $n'=\bar n+\lceil\log_2(16R)\rceil$ and $\mathsf g=T_0=\mathsf g(n,n')$. If $`T\ge T_{\bar\jmath}`$, then for a uniform $F$, a prover of time $\mathrm{poly}(T,\bar n)$ has a false claim accepted with probability at least $3/4-10R^2T/|\Sigma|$. So soundness error $1/2$ and $|\Sigma|>40R^2T$ force

```math
(\log_2R+2)\,\log_2O(n^4\bar n)\ge\log_2T.
```

The proof also works for an $F$ that acts separately on two parts of the state, uniformly on a small one in which the cheater works, and in a fixed way on a large one that it runs honestly. So if V is sound for every $F$, we may replace $\log_2|\Sigma|$ in this $\bar n$ by $\log_2(40R^2T|K_0|)$. This bounds $n$ itself, however large $s$ is.

*Proof.* The cheater keeps $\tau$ consistent with all answers so far, so V accepts. Forms and tests do not depend on the digits, so Lemma 7 applies, and each move has to cancel an error $\delta\in U\otimes\Sigma$ in V's sums. Each center offers an independent random change, whose effect $\delta_b$ is uniform on $U'\otimes\Sigma$ for some $U_b\subseteq U'\subseteq U$. Every group spans $U$, so a nonzero $\mathrm{GF}(2)$-linear functional kills all the $\delta_b$ with probability at most $2^{-n'}$, and there are at most $2^{\bar n}$ functionals. So except with probability $1/(16R)$, linear algebra finds a set of centers with $\sum\delta_b=\delta$, and the cheater installs their changes.

In $`\mathrm{Play}_0`$, let $W(t)$ and $\varrho(t)$ list the weights at $t$ of the forms so far and of the new tests. Step $b$ carries the span of $(W(b),\varrho(b-1))$ and $(0,\varrho(b))$, and $\delta$ is the sum over $J$ of $(0,\varrho(t_J))$ tensored with the defect at $t_J$. A center offers a fresh uniform $\tau(b)$. Then $F_b(\tau(b))$ is uniform too, so the answers and tested sums change uniformly on $U_b\otimes\Sigma$. Centers are not adjacent, so their effects add.

In a switch, $U_b$ is the span of the $W(t)$ for $t\in b$. Reset $\tau$ to its value at the start of $`\mathrm{Play}_{j+1}`$, which moves the answers by some $\delta$. Center $b$ offers a run from a uniform value at $`t_{b-1}+1`$ up to $`t_{b+1}`$, which is uniform as long as it calls $F$ at fresh points. The new family consists of the marked children and the neighbors of all centers.

There are fewer than $2R$ moves, each failing with probability at most $1/(8R)$. Each $F_t$ is called at most $2R+1$ times, so the term $10R^2T/|\Sigma|$ covers a fresh value that repeats an input or rejoins the true run. ∎

### Arbitrary messages

In class $`\mathrm Z^*`$ there are no linear equations to solve. But the honest run of a uniform $F$ is just a uniform table, and the messages that V gets never involve $F$. So it is enough for the cheater to keep its table close to uniform. At each move it draws many options for the parts that it rewrites, and picks at random among the combinations that fit the transcript.

**Theorem 5 (class $`\mathrm Z^*`$).** Put $T_0=\mathsf g(\mathsf z,2\bar n+2\lceil\log_2(64R)\rceil)$, $\mathsf g=48R(\bar n+\lceil\log_2(32R)\rceil)$ and $\mathsf Z=2^{12}R^2T$. If $`T\ge T_{\bar\jmath}`$, then a prover with unlimited computation and $O(R\mathsf ZT)$ calls of a uniform $F$ has a false claim accepted with probability at least $2/3-\gamma_0-O(R^2\mathsf Z^2T)/|\Sigma|$. So soundness error $1/2-\gamma_0$ and $|\Sigma|\gg R^2\mathsf Z^2T$ force

```math
(\log_2R+5)\,\log_2O(R\bar n)\ge\log_2T.
```

*Proof.* In an ideal world, $\tau$ is uniform, the answers are honest and the digits are independent of both. We keep the randomness, the transcript, the digits and the current $\tau$ jointly close to ideal. Given the transcript, V's randomness is independent of $\tau$. Both moves use one tool.

*Planting.* Fix disjoint sets of positions, the *patches*, and condition on the transcript, P's randomness, the patches and $\tau$ outside them. Except with probability $1/(64R)$, $\tau$ is then uniform on a set of density at least $2^{-\bar n}/(64R)$, by a union over the transcripts, each of which fixes its patches. We split this set as in Claim 2 of [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937). Find a maximal set $I$ of patches, perhaps empty, that takes some value with at least $2^{|I|}$ times its uniform probability. Cut off the part where it takes that value, and repeat. Outside a last fraction of $1/(64R)$, we have $|I|\le\bar n+2\log_2(64R)$. Within a part, no value of a set $I'$ of other patches has more than $2^{|I'|}$ times its uniform probability.

Keep $\tau$ on $I$, draw $\mathsf Z$ uniform options for each other patch, and count the tuples of options that lie in the same part as $\tau$. Two tuples that agree on $I'$ are correlated by a factor of at most $2^{|I'|}$, so the ratio of the count's second moment to its squared mean is at most $(1+2/\mathsf Z)^T$. Install a uniform counted tuple. If the options were weighted by the count, this tuple would be uniform on the part. So as long as the ratio is below $1+4T/\mathsf Z$, the installed tuple is within statistical distance $\sqrt{4T/\mathsf Z}=1/(32R)$ of uniform on the part.

In $`\mathrm{Play}_0`$, apply Lemma 7, with step $b$ carrying the span of $\varrho(b)$. The patches are the positions of the centers. Call $F$ on their options, and count only the tuples that meet the tests. The tested sums lie in $U\otimes\Sigma$. At least $\bar n$ groups miss $I$, so given the options the sums are uniform there, whatever the old defects. For two tuples they are independent unless $I'$ meets all these groups. This multiplies the ratio by $1+2^{\bar n}(2\mathsf z/\mathsf Z)^{\bar n}\le 1+T/\mathsf Z$. The move loses $1/(8R)$ in all.

For a switch, digits may mark only the children $b\equiv 2\bmod 3$. Each such $b$ has the patch $`(t_{b-1},t_{b+1}]`$, whose options are runs from fresh starts. The set $I$ does not depend on the digits of $\mathcal J$, so it holds the patch of a marked child with probability at most $3|I|/\mathsf g\le 1/(8R)$. Otherwise the patches that we keep have no jump. The new family consists of all the $b\pm 1$, and the move loses $3/(16R)$. The losses add to less than $1/3$, and the last term of the bound covers repeated inputs to $F$. ∎

The bound extends to oracle messages that P streams in small space, for much the same reason as in Section 6.

**Corollary 3 (streamed oracle messages).** Let the honest P also write oracle messages that do not depend on $F$, writing each symbol once and never reading it, and let V read $v$ of their symbols. P has $\mathsf M$ bits of state, a clock included. It reads $\tau$ only at $\mathsf h$ *pebbles*, which start at position 0 and which it clones, drops or advances, with $\mathsf PT$ advances in all. Then Theorem 5 holds with $\bar n+32\mathsf{PM}$ for $\bar n$, with $T/(16v\mathsf h)$ for $T$, and with a further loss of $1/8$ in the probability.

*Proof.* Play inside an interval of $T/(16v\mathsf h)$ steps with a secret uniform start. A *visit* lasts while some pebble is inside. In the ideal world, V reads a symbol written during a visit with probability at most $1/15$, and there are more than $32\mathsf P$ visits with probability at most $1/30$. Count both cases as losses. Treat P's state after each visit as a message. The symbols written outside the visits are then those of the final $\tau$. ∎

### What the bound says

Let states have at least $10\log_2T$ bits, and write $T=L^l$. A budget of $\bar n=L^{O(1)}$ then needs $2^{\Omega(l)}$ rounds, so the exponential number of calls in Batch is no accident. In general $T\le\bar n^{O(\log\bar n)}$, which is also the range that [Chen, Hong, Kalai and Xi](https://eprint.iacr.org/2026/1287) reach in their Theorem 1.

If states also have at most $2^{O(\sqrt{\log T})}$ bits, then ideal Batch is optimal in class $`\mathrm Z^*`$ up to a constant in the exponent. For states of $2^{o(\sqrt{\log T})}$ bits, that constant is about 10: at best $4^lL^6$ is about $2^{\sqrt{48\log_2T}}$, against a lower bound of about $2^{\sqrt{(\log_2T)/2}}$. By Corollary 3, ideal Batch stays optimal up to a constant in the exponent when compiled as in Theorem 2, without tapes, if we measure the largest of proof length, passes and space. For states beyond $2^{O(\sqrt{\log T})}$ bits, only Theorem 4 bounds the overhead.

The game models one technique. It is not an oracle model, and says nothing about other kinds of succinct argument. It bounds no complexity class, and whether it covers a published protocol is open. Nor does it cover the real Batch, whose configurations hold all the gates of $F$. It leaves out queries that V hides from P, messages that carry $\eta$ across rounds (such as checksums of transcripts), and oracle messages written with a state of nearly $T$ bits, so a better protocol might use any of these. It also leaves out honest provers that call $F$ off the run: when $|\Sigma|=\mathrm{poly}(T)$, the protocol of [Goldwasser, Kalai and Rothblum](https://doi.org/10.1145/1374376.1374396) is polylogarithmic.

## 8. A hash inside circuits

In *incrementally verifiable computation* (IVC), whoever holds a proof for $t$ steps can cheaply extend it to $t+1$. [The page on incremental proofs](../recursion/random-oracle-incremental-proofs.md) builds it by spreading streaming proofs over time. A *record* of level $j$ is an end state with a proof for $L^j$ steps. A *job* computes that record during the next $L^j$ steps, while shorter records cover for it. So the proof at time $t$ holds one running job for each level, and records of level $j$ that tile $`[t_{j+1},t_j)`$, where $t_0=t$ and otherwise $t_j=\max(\lfloor t/L^j\rfloor-1,0)L^j$.

In Theorem A there, V checks only the records. False states are rejected, and honest proofs can be extended. In Theorem B, V checks the jobs too, so a job advances by checkable *micro-steps*, $L^j\omega_j$ in all, where $`\omega_{j+1}\ge 2\omega_j`$. Then every accepted proof can be extended. Proofs are also unique against attackers with few oracle queries, because the first accepted record that differs from the honest one is a break. For $\lambda=\lceil\log_2k\rceil$ and $T\le k^{\sqrt{\log_2k}}$, the costs are $`s\,\mathrm{poly}(k,\log s)`$, and $\omega_j\le k^{1+o(1)}$.

Now let circuits compute a collision-resistant hash $H$, separate from the random oracle. A Merkle root of the trace can then do the work of determinism, since nobody can find two different openings at the same position. The claims that the root opens correctly at each time form one flat list, with no levels. Only the sampling half of the recursion remains, and the cost becomes polylogarithmic in $T$.

Let $H$ be a circuit of $|H|$ gates that calls no oracle, halves its input, and is collision-resistant under a public key. A step may now read any advice as its witness, which $c'$ holds. Take $L=2$ and $T=2^m$, and build a tree with $H$ over the leaves $`\mathrm{row}_t`$. Each node also holds digests of its first and last configurations, which at leaf $t$ are $c_t$ and $`c_{t+1}`$. A parent hashes its children together with their digests, and checks that its children chain and that its own two digests are its left child's first and its right child's last. The row $G(t)$ holds leaf $t$, its path, and all the gates that check them. It is *valid* at $t$ under a root $\mathrm{rt}$ if it is Boolean, $\eta$ and all the gates hold, the bits of $t$ order the path, and the path ends at $\mathrm{rt}$. Given valid rows at every $t$, either they chain or two of them show a collision.

**Protocol Open.** The reference of $\mathrm{Open}(\iota,\Phi)$ is a table $G\circ\iota$ on $B^a$ whose rows are valid or 0. Good means that all are valid and that $\Phi$ is true. If $`a\le a^*`$, P sends the table in the clear. Otherwise they run step 1 of General, then Base to check validity (its claim and $\Phi$ form $\Psi$), then steps 3 and 4, and then Open on $\Phi'$.

Validity depends on $t$, so Base uses $`x^0(t)=1_\iota(t)\,(1,t,G(t))`$, and SC ends in $(\rho,(\zeta_1,\zeta_t,\zeta_G))$. After a challenge $\mu$, two LINs share their challenges and their last message, and check

```math
\sum_t\mathrm{eq}(\rho,t)\,1_\iota(t)\,(1,G(t))=(\zeta_1,\zeta_G),\qquad\sum_t\mathrm{eq}(\rho,t)\Big(\sum_i\mu^it_i\Big)1_\iota(t)=\sum_i\mu^i\zeta_{t,i}.
```

The proof that Batch is tight carries over, with one exception. The table $`M^*`$, or the one sent in the clear, may have all its rows valid and yet differ from the reference. Decoding the syndromes then finds a row where it differs, a *second opening*. Open has $O(m^4)$ messages of $\tilde O(s|H|)$ elements. To supply the paths, a pass runs $m+1$ copies of the computation, or *heads*, with head $i$ running $2^{i+1}$ steps ahead to hash the subtrees of height $i$.

**Theorem 6 (IVC with witnesses).** Fix $T$. Let a record hold $\mathrm{rt}$, whose digests V checks against the record's ends, and a proof by Open. This gives Theorem A of the page on incremental proofs, as an argument, for steps with advice that the heads can read again, at cost $\mathrm{poly}(k,s,|H|,\log T)$. From a classical attacker of time $\mathsf t$, a rewinding extractor finds all the advice or a collision, with error $O(q'^2T\varepsilon)$, in expected time $`O(q'T\mathsf t)+T^2\,\mathrm{poly}(k,s,|H|,\log T)`$.

So we need $k>\log_2T+2\log_2q'$, and $H$ must resist collisions for that expected time divided by the error. The proofs are not zero-knowledge, since they show some rows in the clear, advice included.

*Proof.* Let the reference hold the valid rows that the extractor knows so far. An accepted proof has a Bad challenge, a Good reference, or a second opening, which is a new row or a collision. For a record of $T'$ steps, rewind to the first query that names its statement and root, and rerun until $T'+1$ more runs are accepted with them. If this is query $i$ and such a run has probability $\mathsf q_i$, then the expected number of runs is at most $\sum_i\mathrm E[\mathsf q_i(T'+1)/\mathsf q_i]\le q'(T'+1)$. The records tile at most $T$ steps, so there are at most $2q'T$ runs in all. Each has a Bad challenge with probability at most $q'\varepsilon$. The records chain through their public states. ∎

For deterministic steps, Section 7 of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md) sketches a use of $H$ that gives the guarantees of its Theorem B against attackers bounded in time. It needs no rewinding and, with uniform keys drawn as challenges, only resistance to target collisions, at a cost above polylogarithmic.

## 9. A continuous VDF

A *continuous verifiable delay function*, as defined by [Ephraim, Freitag, Komargodski and Pass](https://eprint.iacr.org/2019/619), is an iteration that parallelism cannot speed up much, and whose every state can be checked quickly, so that anyone can take over. [Guan, Riazanov and Yuan](https://eprint.iacr.org/2024/766) show that a random oracle alone gives no VDF. So we assume a sequential function that calls no oracle, and add the unique proofs of Theorem B.

The catch is that proving must not slow the honest evaluator down, yet in Theorem B a job makes $\omega_j$ micro-steps in a row for every step. We let each job make just one, and run more jobs side by side.

In Definition 3.3 of Ephraim et al., a function Eval is $(D_0,B_0,d_0,\varepsilon_0)$-*iteratively sequential* if $t\in[D_0,B_0]$ iterations have circuits of depth $td_0$ and polynomial width, while no circuit of size $\mathrm{poly}(B_0)$ finds iterate $t$ of a random start, for any $t\ge D_0$, in depth $(1-\varepsilon_0)td_0$, except with negligible probability. A $(T,B_0,d_1,\varepsilon_1)$-*continuous VDF* (their Definition 6.1 and Remark 2) is such a function with $D_0=1$ and $t\le T$. A polynomial-time verifier must accept its iterates, and no circuit of size $\mathrm{poly}(B_0)$ may find another accepted value. These circuits are classical. We let an oracle gate take an input of any polynomial length, and count it as depth $k$. Our proof has to simulate such a gate without adding depth, so it fails at unit depth.

**Theorem 7 (continuous VDF).** Let Eval be iteratively sequential, with circuits that call no oracle, with $D_0$ and $d_0$ polynomial, and with $D_0,k\le B_0\le 2^{k^{1/4}}$. For constants $\gamma>0$ and $\varepsilon_1>(\varepsilon_0+\gamma)/(1+\gamma)$, there is a polynomial multiple $D_1$ of $D_0$ and a $(k^{\sqrt{\log_2k}},B_0,(1+\gamma)D_1d_0,\varepsilon_1)$-continuous VDF in the random-oracle model, against attackers whose advice is independent of $\mathcal O$.

*Proof.* Let $F$ be $D_1$ iterations, and take Theorem B of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md) with $\lambda=\lceil\log_2k\rceil$. At one micro-step per step, the job for $[iL^j,(i+1)L^j)$ lives from $(i+1)L^j$ to $(i+1+\omega_j)L^j$, so now $t_j=\max(\lfloor t/L^j\rfloor-\omega_j,0)L^j$ for $j\ge 1$. As $`\omega_{j+1}L\ge\omega_j+1`$, the levels stay nested, and a finished record replaces $L$ records of the level below. The state and the verifier grow by a factor of $k^{1+o(1)}$.

The state shows the start, $t$ and $F^t$ of the start on fixed wires, and is a fixed string past the time bound. V also checks that its input is a start state. Only honest states need to be extended, so we drop that page's waiver rule, under which the evidence of a forgery passes as a proof of every later claim. Honest states verify for every $\mathcal O$, and in any other accepted state the first record that differs is a break.

A step runs $F$ for the computation and for all jobs in parallel, with the gates of Eval, at depth $D_1d_0$, and fills in the NAND gates of the configurations at constant depth. The wiring of the rest of a micro-step does not depend on the challenges, and it adds depth $`k^{1+o(1)}\,\mathrm{polylog}\,w\le\gamma D_1d_0`$ for large $D_1$. Finally, take an attacker of depth $(1-\varepsilon_1)(1+\gamma)D_1d_0t$, and replace $\mathcal O$ by a $\mathrm{poly}(B_0)$-wise independent function, of depth $O(\log^2B_0)\le k$. The result computes $D_1t$ iterations in depth $(1-\varepsilon_0)D_1d_0t$, against the assumption. ∎

## 10. Sizes and tuning

With the parameters that we prove, at $L=k=128$ and $l=\log_2k$, a message has up to $w\approx k^{12}s$ elements. Until a run is long enough to reach General, P holds the trace. [We compute](../../code/short-proofs/small-space-provers/general_entry.py) that this takes $2^{90}$ steps at $k=128$, with the best $L$. With $L=k$ a power of 2, the range of Corollary 1 includes such a run only from $k=2^{12}$, and that of Theorem 7 from $k=2^{121}$.

The same script treats Theorem 6. At $k=128$, Open sends all the rows of a record of up to $2^{92}$ steps. A longer record appears only once $T\ge 2^{94}$, where $k>\log_2T+2\log_2q'$ allows fewer than $2^{17}$ queries. To reach such a record while allowing $2^{128}$ queries takes $k\ge 363$, and then all the rows are sent up to $2^{104}$ steps.

Much of $w$ comes from the shuffle, which must keep a cheater's $e+1$ lies from landing on each other when the slices are folded. It needs about $e^4$ rows, and may lose $4k^2$ lies. A shuffle made of *shears*, which change one bit at a time, needs only about $e^2$ rows and loses at most $k$.

**Lemma 8 (one-bit shears).** On points $(d,y)$ with $y\in B^{a'}$, for $i=1,\ldots,a'$ in turn, let $\kappa$ add to $y_i$ a fresh $2r$-wise independent function of $d$ and all the other current bits. For a set $I$ of $N'$ points, $\kappa(I)$ has at most $N'-r$ distinct values of $y$ with probability at most $(1.36N'^2/2^{a'})^r$.

*Proof.* Pair each colliding point with the one of least $d$ that it collides with, and fix $r$ pairs. Go through the values of $d$ upwards, taking first the $r_d$ points $y$ that must reach targets $y'$ already fixed. Shear $i$ is called at $n_i$ distinct inputs $`(y'_{<i},y_{>i})`$, so they succeed with probability at most $2^{-\sum n_i}$. Since $`(y'_{<i},y_{\ge i})`$ is injective on these points, $`\log_2n_i\ge\log_2r_d-\mathrm{Ent}(y_i\mid y_{>i})`$, where Ent is the entropy for a uniform point. These entropies add to $\log_2r_d$, so $\sum n_i\ge a'r_d^{1-1/a'}\ge r_d(a'-\ln r)$. Finally, $\binom{N'^2/2}{r}2^{r\ln r}\le(1.36N'^2)^r$. ∎

*Tuning (sketch).* By Lemma 8, $e=kL+kl$ and $`2^{a^*}\ge 3(e+1)^2`$ suffice. Each shear takes one LIN, the last of which gives the fold, and $\nu$ grows by a factor of $m$. Next, after step 2 of General, challenges may fold the columns into one, and P later extends $\Phi'$ to a full row. The case Far survives this, by the line lemma if there is no $`M^*`$, and otherwise because a false claim stays false on its fold. Last, use Small only for $2^a\le\Delta$, and General with no shuffle up to $`a^*`$. The longest messages are then the syndrome of step 1, with $\Delta(L+1)s$ elements, and the folded table, with $`2^{a^*}`$. So Theorem 2 has $L^3$ in place of $L^6$, and $k^{12}s$ falls to about $k^4s$ when $s\ge k$. A claim may also be cut into $\Lambda$ pieces, for any power $\Lambda$ of $L$.

[We estimate](../../code/short-proofs/small-space-provers/tuned_costs.py) these costs for the tuned streaming proof, before commitments and zero knowledge, at $k=128$, $s=2^{10}$, $L=16$, $\beta=162$ and $`a^*=32`$. Sizes are in bits. The last column is both the space and the proof length for windows with Micali proofs of $2^{20}$ bits, which take a single pass. It counts one bit of space per gate, and grows as the square root of that cost. One 162-bit element per gate, encoded at rate $1/4$, would multiply it by $2^{4.7}$.

| Steps | $\Lambda$ | Passes | Trace | Proof | Largest message | Messages held at once | Windows |
|-|-|-|-|-|-|-|-|
| $2^{40}$ | $2^4$ | $2^{15}$ | $2^{50}$ | $2^{46}$ | $2^{39}$ | $2^{43.6}$ | $2^{35}$ |
| $2^{64}$ | $2^8$ | $2^{24}$ | $2^{74}$ | $2^{53}$ | $2^{42}$ | $2^{47.3}$ | $2^{47}$ |

So the tuned prover needs less space than the trace, but at one bit per gate windows cost less at both sizes. At $2^{64}$ steps we about match their space, but our proof, before commitments, is about $2^6$ times longer and our prover is far slower.

The commitment of Theorem 1 has large constants too. The round on $E_{a'}$ opens $1024k(a'+1)$ positions, each by a Merkle path of about $a'+25$ nodes of $3k$ bits, with the two halves of $\mathsf Y$ sharing leaves. [Summed over the rounds](../../code/short-proofs/small-space-provers/general_entry.py) at $k=128$, an opening is longer than the committed table until $a$ is about 33. There it has about $2^{26}$ paths and $2^{40}$ bits, as much as $2^{33}$ field elements of 162 bits.

[A toy](../../code/short-proofs/small-space-provers) runs the tuned protocol and the tape of Lemma 2, with shrunken parameters over $\mathrm{GF}(2^{16})$ and messages in the clear. Honest runs pass, and the tested cheaters pass only on the lucky challenges that such small parameters allow.

## 11. Related work

The closest work is by [Bangalore, Bhadauria, Hazay and Venkitasubramaniam](https://eprint.iacr.org/2022/1612), whose zero-knowledge argument also treats RAMs with one-way tapes. It needs only a collision-resistant hash, used as a black box, and its prover's overhead is $\mathrm{poly}(k,\log T)$ for all $T$, where ours is $2^{O(\sqrt{\log T})}$ at fixed $k$. Corollary 1 addresses their open question for such RAMs with $T\le k^{\log_2k}$ and $|\mathbf w|\le\sqrt{TS}$, in the random-oracle model or, as a sketch, interactively with zero knowledge for honest verifiers. If $T=\tilde O(|\mathbf w|)$, that last condition forces $S$ to be near $T$. Corollary 2(a) replaces the condition by random access to the witness, in the random-oracle model only. We do not know whether the protocol of [Reingold, Rothblum and Rothblum](https://doi.org/10.1145/2897518.2897652) (2016) could give an overhead of $`T^\gamma\,\mathrm{poly}(S)`$ here; Section 12 of [the page on incremental proofs](../recursion/random-oracle-incremental-proofs.md) asks a related question.

Without the restriction to black-box use, [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) preserve complexity for all of NP by recursion. [Freitag, Paneth and Pass](https://doi.org/10.1007/978-3-031-58737-5_5) (2024) do so interactively, and our Theorem 6 is a non-interactive counterpart. [Bitansky and Chiesa](https://eprint.iacr.org/2012/461) preserve complexity in four messages from fully homomorphic encryption, and in a designated-verifier SNARK from an extractable variant of it. The non-interactive SPARKs of [Ephraim, Freitag, Komargodski and Pass](https://eprint.iacr.org/2020/994) preserve parallel time and space, from a SNARK and a collision-resistant hash, and give a VDF from any sequential function. Block et al. build provers with polylogarithmic overhead from [discrete logarithms](https://eprint.iacr.org/2020/1425) and from [groups of unknown order](https://eprint.iacr.org/2021/358). Like us, [Ron-Zewi and Rothblum](https://eprint.iacr.org/2019/1062) encode the witness and then run a proof for bounded space, in their Theorem 2.

Several small-space provers are practical. Gemini, by [Bootle, Chiesa, Hu and Orrù](https://eprint.iacr.org/2022/420), proves streamed R1CS instances in logarithmic memory. Pappas and Papadopoulos's [Hobbit](https://eprint.iacr.org/2025/1214) trades space for proof length, and their [Sparrow](https://eprint.iacr.org/2024/1631) treats data-parallel statements, as Corollary 2(b) does. [Nair, Thaler and Zhu](https://eprint.iacr.org/2025/611) prove CPU executions in small space without recursion.

The code of random sums in Section 4, with its sets of every scale, has relatives in the work of [Boyle et al.](https://eprint.iacr.org/2020/1417), of [Fan, Li and Yang](https://eprint.iacr.org/2021/1079), and of [Cook and Moshkovitz](https://doi.org/10.4230/LIPIcs.CCC.2024.5) (2024). Open is batch verification of statements with unique witnesses, as in [Reingold, Rothblum and Rothblum](https://doi.org/10.4230/lipics.ccc.2018.22) (2018) and [Rothblum and Rothblum](https://doi.org/10.1007/978-3-030-64378-2_5) (2020), except that its uniqueness is computational. For deterministic steps, [Chen, Freitag, Jin and Wichs](https://eprint.iacr.org/2025/1913) build IVC with unique proofs from LWE, at lower cost.
