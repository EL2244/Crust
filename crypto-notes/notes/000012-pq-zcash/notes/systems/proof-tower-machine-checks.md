# A verified test of what a proof tower's circuits say

A proof convinces us that a circuit is satisfied, but not that it is the right circuit. If one constraint is missing, every honest proof still passes, and so may a proof that creates money. The risk grows when proofs verify other proofs, because the circuits then contain whole verifiers.

[The tower design](tower-specification.md) is a shielded ledger that stacks four fixed levels of hash-based proof. Its circuits and verifiers, the *circuit files*, [fill 80 MB](../../code/systems/proof-tower-machine-checks/image/main.out), and its security arguments assume that they are right. That is too much to read, so we write a mechanical check of the circuits in Lean, which we call *the test*, and prove what passing it implies: each upper circuit contains a sound verifier for the level below, and the wallets' circuits enforce two statements short enough to print (Appendix B). Compiled and run on our files, the test returns true.

## 1. The idea and the results

A payment consists of *actions*, each of which spends or creates a note (a coin). For each *group* of four actions the wallet makes two *wallet proofs*, one of a statement $V$ about notes and values, and one of a statement $S$ about signatures. A spend publishes *nullifiers*, which mark its note as spent. They change with each *epoch*, a fixed run of blocks, and validators forget the old ones. So the circuit of $V$ also verifies a *history proof*, that the spent notes' nullifiers are absent from past epochs. A *batch proof* verifies 1,024 pairs of wallet proofs, and the *block proof* verifies up to 64 batch proofs. Each of these proofs commits to a *table*, which holds the values of its circuit's variables.

### Checking a translation

A circuit that verifies a proof is the output of a compiler. We leave the compiler unverified and check its output, a method known as *translation validation*. The test runs the intended verifier on symbols in place of values, and at each step looks for a constraint that forces the step.

Suppose that the verifier has reached values $a,b,c,d$, and that the test has already located them at the variables $w_1,\ldots,w_4$. Next the verifier computes $z:=ab+c$ and checks that $z=d$. We work in characteristic 2, so somewhere in the circuit the compiler has put constraints such as

```math
w_1w_2+w_3+w_9=0,\qquad w_9+w_4=0.
```

The test does not search for them. It is given *advice*, which says that $z$ is at $w_9$ and gives the numbers of two constraints. The test writes down the constraints that it would need if that were so, and compares them with the two named. They match, so in every satisfying table $w_9$ is $z$ and the verifier's check passes.

Had the compiler forgotten the second constraint, no honest proof would have shown it. But the advice would have had nothing to point to, and the test would have failed. Wrong advice can only make the test fail, so the program that produces the advice needs no trust. Nor does most of the test need reading, since Lean proves it sound. What a person must read is the definitions behind the theorems' statements (Section 5).

### Down the tower

A security argument gets from an accepted block proof to the wallets' witnesses by alternating two steps. It goes from an accepted proof to a satisfying table, and from the table to its *children*, the lower proofs or witnesses inside it. For files that pass the test and set one flag, the theorems below supply the second step, and the first up to the tie between Merkle roots and tables (Section 2).

**From a table to its children** (Theorem 1). Explicit decoders map a satisfying table at each level to children that pass the check of the level below. At the bottom they give witnesses of $V$ and $S$, valid signatures, and Merkle proofs that nullifiers are absent.

**From a proof to a table** (Theorems 2 and 3). If the check of a block, batch or wallet proof passes, its hash calls contain an accepting run of an interactive protocol that is sound round by round. In each round, a uniform challenge is *bad* with probability at most $2^{-132}$, and an accepting run with no bad challenge yields a satisfying table, once its roots are tied to tables (Section 2). The figure includes *grinding*, the requirement that a few extra bits of the challenge be zero. So it is a figure for one try at one round. With [up to 22 such bits](../../code/systems/proof-tower-machine-checks/rounds.out), it bounds the share of bad challenges among those that pass by only $2^{-110}$.

For the history proof the error is $2^{-140}$, and the conclusion is that one of at most 33 tables close to the committed one holds the Merkle proofs, if the flags of its statement are bits, as they are when the circuit of $V$ verifies it. That protocol's soundness is proved outright, with no assumption on the files.

### Where it stops

The theorems assume that our files pass. This is checked by running the compiled test, which trusts Lean's compiler, and Lean's kernel does not evaluate it. The claim that the protocols in Lean are the ones described in the rest of these notes is based on our reading of both.

The theorems involve no attacker and no random oracle. They speak of a set of classical hash calls, and say nothing of quantum queries or running time. So they do not show that a prover who uses real hashes knows a witness. They supply the facts about circuits that such an argument needs, in forms whose limits Section 5 sets out. Hiding, the completeness of provers and the validators' own rules are separate matters.

[A companion page](recursive-machine-checks.md) applies the same method to the recursive design, whose proofs verify proofs of their own kind. That design and [its block proofs](../short-proofs/graded-tower-seal.md) have other circuits, parameters and tests.

## 2. Objects and statements

[The extraction theorem for a short tower](../recursion/short-proof-tower.md) removes one level at a time. It models that level's hash as random on its *slice*, the inputs that carry the level's tags, and leaves all other hashing as real code. Given a predicate Chk that checks children, its Section 4 asks three things of the circuit files.

- (i) Each round has a sparse set of bad challenges, and an extractor maps every accepted transcript with no bad challenge to a table in the level's relation.
- (ii) A decoder maps such a table to children that pass Chk.
- (iii) None of these objects depends on the ideal hash.

The objects that Lean should match are described on that page and in those on [the inner protocols and hash formats](../short-proofs/tower-inner-protocols.md), [the ledger](hash-signature-ledger.md), [the history proof](../sets/pruned-epoch-nonspend.md), [the signer](../signing/stateless-hash-signer.md) and [the design end to end](tower-design-end-to-end.md). We call these pages the *written analysis*. Names in code font are those of [the Lean folder](../../lean/systems/proof-tower-machine-checks) and the modules that it imports.

### Passing, safety and runs

An *oracle program* makes hash calls and returns a bit. Let $\Lambda$ be a set of (input, output) pairs with at most one output for each input, such as the log of an attacker's queries. The program *passes on* $\Lambda$ if it returns 1 with all its calls in $\Lambda$. It simply *passes* if it does so when $\Lambda$ is the real hash function.

A *protocol* is a public-coin verifier, written as a tree. At an inner node the prover sends a message or commits to a table, or the verifier draws a challenge or reads a column of a committed table. A leaf rejects, or accepts with an output. Challenges whose grinding bits are not zero lead to rejection.

Round-by-round soundness is defined by recursion on this tree. Let $\Phi$ be a predicate on the committed tables and the output. Given the tables committed so far, the following nodes are *safe at $\varepsilon$ for $\Phi$*, and a protocol is safe if its root is.

- A rejecting leaf is safe, and an accepting leaf is safe if $\Phi$ holds there.
- A message or commitment is safe if every continuation is. A read is safe if the continuation for the column in the committed table is. Reading an absent column rejects.
- A challenge is safe if all but a fraction of at most $\varepsilon$ of its values, the bad ones, lead to safe nodes.

This adapts Definition 5.3 of [Canetti et al.](https://eprint.iacr.org/2018/1004) to verifiers that read committed tables. The safe nodes play the role of their rejecting states, and the recursion is like that in the proof of their Proposition 5.5. There the statement is fixed first, and the root is rejecting when it is false. Here the statement is part of the output, and $\Phi$ may name an extractor that reads the tables and the output, so the notion covers knowledge too.

A *format* says which hash calls carry a proof's transcript, challenges, columns and Merkle paths. We say that $\Lambda$ *holds a run* of a protocol if it contains such calls along a path to an accepting leaf (`Top`, `Ex`). A challenge is a tuple of hash outputs, and the path must continue for every tuple that agrees with the outputs in $\Lambda$.

A run holds roots and opened columns, but no tables, whereas safety, and with it the bad challenges, refers to whole tables that are fixed before the challenge. To join the two, each root must fix one table, perhaps with absent columns, when it enters the transcript. This can fail if two calls output the same digest, or if a call outputs a digest that an earlier input named. The theorems of this page do not make that step. With one level's hash ideal, Sections 3 and 4 of [the short tower](../recursion/short-proof-tower.md) and Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md) make it, at a cost of about $c^2/2^{257}$ for $c$ classical calls, beside $c\varepsilon$ for the bad challenges. At $\varepsilon=2^{-132}$ the bounds reach 1 at $2^{128.4}$ classical calls, or at $2^{64.9}$ quantum queries beside $2^{80}$ calls (Section 3 of the short tower). Lean makes the step for classical calls in other theorems, whose collision term is up to 5/3 times as large (Section 8 there).

### The circuit files and the test

The circuit files form one byte string $m$. Ours are the main circuit file of Appendices D and F of [the page on the tower's block proof](../short-proofs/short-tower-block.md). They hold the block proof's program, which verifies a batch, and the batch's program $U$, with a schedule for proving it. They also hold the programs $P_V$ and $P_S$ that verify wallet proofs, the circuits of $V$ and $S$, and the parameters of the formats.

The test, `imageBase`, is a Boolean function of $m$, a *circuit digest* and advice. We take it at one fixed set of ledger parameters, the *test parameters*. It is a conjunction, in which the part `okBase` covers the digest, the programs and the formats (`tests`), and the rest covers the two circuits.

**Assumption.** The test returns true on $m$ for some advice, and each of the block proof's formats has the flag "match lists as multisets".

Theorems 1 to 3 and the Proposition are proved in Lean with this as their hypothesis, except for the parts marked below. It implies that $m$ has at least one format for the block proof (`has_top`), and that the circuit digest is the Merkle digest of $m$ that Section 3 of [the short tower](../recursion/short-proof-tower.md) defines (`pin_eq`).

### The block proof and the batch

Let $F=\mathrm{GF}(2^{128})$. An *item* is 32 bytes, or two elements of $F$, and the public values of a wallet proof are hashed to one item. The hash $H_t$ is BLAKE3 of a 64-byte prefix followed by 32-byte words. The prefix holds the tag $t$, a network number and the *chain id*, which is a hash of some of the ledger's parameters.

The item of $V$ is $`H_{27}(D,\alpha)`$. Here the *anchor* $\alpha$ is a digest of the ledger state that the wallet proved against, and $D$ hashes the other public values. A block hides which anchor each wallet used. So it lists $D$ for each $V$, at the even positions, and the item of each $S$, at the odd ones, and gives the permitted anchors separately.

**The block proof's relation.** Its program runs once for each of $2^g$ batches, and our files have a format for each $g\le 6$. The values in one run form a *copy* (`Client`), a map to $F$ from a set of *places*: the wires of hash calls, auxiliary values called *hints*, and the constant 1. A *view* is an $`\mathbb{F}_2`$-linear map of $F$, such as picking out one bit, and is given by its values on a basis. A *form* is an $F$-linear combination of 1 and views of places. *Slot* $p$ of the program has four forms $`\mathsf{A}_p,\mathsf{B}_p,\mathsf{C}_p,\mathsf{D}_p`$, and its value is $`\mathsf{A}_p\mathsf{B}_p+\mathsf{C}_p`$. A *constraint* is a sum of such values that must be zero.

The statement is a list of nonzero items $`y_0,\ldots,y_{n-1}`$, with $n\le 2^{11+g}$, and $2^{13}$ anchors $\alpha_t$, padded with $\alpha_0$. (Lean reads the sizes $2^{11}$ and $2^{13}$ from the header of $m$.) The relation $R_T$ (`RelT`, with T for the top of the tower) holds for $2^g$ copies under three conditions.

1. Each copy has true calls of BLAKE3's cipher in its call places, and satisfies all the constraints.
2. For $`i<2^{11}`$, let $s_i$ be the values of a copy's slots $4i$ and $4i+1$. Over all copies, the pairs $(i\bmod 2,s_i)$ form the same multiset as the pairs $(J\bmod 2,y_J)$ of the list padded with zeros.
3. Slots $4i+2$ and $4i+3$ hold $`(1+d_{13})(1+d_{14})d_{15}\,\tilde{\alpha}(d_0,\ldots,d_{12})`$, where $`d_t=\mathsf{D}_{16i+t}`$ and $\tilde{\alpha}$ is the multilinear extension of the anchors. When the $d_t$ are bits, this is zero or the anchor with the index that they spell.

**The batch's relation.** The programs $U$, $P_V$ and $P_S$ act on 64-bit *lanes*: 50 for the input and output of each Keccak-f call, and then hints. A *wire* is a view of lanes, a public word, or a sum of products of earlier wires. Constraints set a wire to 0 or lanes to a constant. The relation $R_B$ (`RelB`) asks, for each of $2^{10}$ pairs of items, for lanes on which $U$ holds with true Keccak-f calls.

These are the relations of Sections 6 and 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md), with true calls in place of the constraints of Lemma 4 there.

**The checks** are oracle programs read from $m$.

- $C_T$ (`Im.chk`) is Lean's version of what a validator runs on a block proof. It takes a format, a list with its anchors, 32 bytes of context and the proof, and calls BLAKE2b.
- $C_B$ (`cli`) checks a batch proof, given as 2,048 items and bytes, and calls BLAKE3's cipher. It executes the *op list*, the part of the block proof's program that computes a copy's places from these bytes.
- $c_j$ (`check`), for $`j\in\{V,S\}`$, checks a wallet proof on its bytes, and calls Keccak-f.
- $C_j$ (`long`) checks a wallet proof as the batch sees it, as an item and lanes. It evaluates the wires of $P_j$, tests its constraints and makes its calls.

A proof as the circuit above sees it is its *long form*. The decoders produce long forms, so it is their checks that have to be sound.

**Theorem 1 (decoders).** Under the Assumption, the following hold (`top_decodes`, `item_hash`, `batch_decodes`).

(a) Let the copies $`W_{\kappa}`$ be in $R_T$. Read the inputs of the op list off $`W_{\kappa}`$, as items $`L_{\kappa}`$ and bytes $`q_{\kappa}`$; each input is a place plus a constant, or a Merkle sibling picked by a bit. Then every $`C_B(L_{\kappa},q_{\kappa})`$ passes. For each $`J<n`$ there are $\kappa$ and $i\equiv J\pmod 2$ such that $`L_{\kappa}[i]=y_J`$ if $J$ is odd, and $`L_{\kappa}[i]=H_{27}(y_J,\alpha)`$ for a listed anchor $\alpha$ if $J$ is even.

(b) Let lanes be in $R_B$. Then for each $J$, a fixed renaming of the lanes of pair $\lfloor J/2\rfloor$ passes $C_V$ on item $J$ if $J$ is even, and $C_S$ if it is odd.

**Theorem 2 (the checks are sound verifiers).** Lean defines protocols $p_T$ (one for each format), $p_B$, $p_V$ and $p_S$, each with an extractor $X$, in terms of $m$ and some auxiliary data. Under the Assumption there is a choice of these data such that each protocol is safe at $2^{-132}$ for "$`X`$ maps the tables and output to a member of the relation, for the statement in the output". For $p_T$ this holds for each list on which $C_T$ can pass; such a list has an even number $n\le 2^{11+g}$ of items, all nonzero, and 1 to $2^{13}$ anchors. With the same data, the following hold for every $\Lambda$.

- If $C_T$ passes on $\Lambda$, then $\Lambda$ holds a run of $p_T$ on that list, starting from a *session id*, a hash whose input holds the circuit digest (`top_verifier`).
- If $C_B$ passes with its calls on the slice in $\Lambda$ and its other calls real, then $\Lambda$ holds a run of $p_B$ on its items (`batch_verifier`).
- If $c_j$ passes on $\Lambda$, then so does $C_j$ on some lanes (`leaf_long`). If $C_j$ passes on $\Lambda$, then $\Lambda$ holds a run of $p_j$ on its item (`leaf_verifier`).

For batch and wallet proofs, the run lies in the calls of the format's routine, which Section 3 defines.

The auxiliary data are fixed before $\Lambda$, the statement and the tables, and Lean's statements restrict each kind.

- *Decoding radii* obey the inequalities of certificates whose code sizes, query counts and grinding bits are the format's.
- *Bodies* (outlines of the verifiers), *positions of roots* and *depths of trees* pass the layout tests of Section 3, with the rounds of the reference described there.
- *Views* are the same maps under new names for the block proof. Those of the batch's routine are restricted only by the test `tagK` and the theorem's clause on routines.
- *Public tables* extend the gate tables and the program, and $p_T$ does not read them.

### The wallet circuits and the history proof

Appendix B states $S$ and $V$, as clauses S1 to S3 and V1 to V8. A *read* is a Merkle proof that one nullifier is absent from one past epoch, and a *chain* of reads goes back from the newest epoch, whose record is $\mathit{hist}$. Clause V8 hands the work of reading to the history proof, through eight *ports*, values that the two proofs share. A port has a flag *on*, a key from which a note's nullifiers are computed, and an epoch $\ell$ to go back to. The history proof's statement $x$ *shows* the ports if it contains them and $\mathit{hist}$, and $\mathit{Reads}(x)$ says that every port that is on has its chain.

**The wallet relations.** Let $`K=\mathbb{F}_2(\theta)`$ have $2^{64}$ elements. A wallet proof's table $w$ maps columns to $K$, and the columns come in *blocks*. A block holds the inputs and outputs of one BLAKE3 call and one adder, some free 64-bit words, and the *planes*, which are the call's inner wires. The relation $R_j(y,w)$ for an item $y$ (`Cel`, spelled out by `cel_iff`) has three conditions, none of which mentions the planes.

1. Six columns hold 1, $y$ and the number of the proof's type.
2. The constraints parsed from $m$ hold. They are sums of products of $K$-linear forms.
3. Each block meets its selector and adder constraints and, if it is switched on, holds a true call.

**The history relation.** In $R_H(x,W)$ the table $W$ consists of bits, in 4,096 *lines* of 416 64-bit words. A line has room for one read, and feeds 15 calls of twelve-round Keccak, the permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)). Some constraints say that a bit, times a form in the line, $x$ and the calls' outputs, equals a form in this line and the next. Others, on bits, express one BLAKE3 call and two comparisons. Finally, one sum over all the lines must equal the flags *on* of $x$.

The history protocol $p_H$ works over $F'=K[Y]/(Y^3+Y+1)$. It first receives $x$, which includes a *mask*: six bits that say which low bits of a query's index count. It accepts if its arithmetic holds for some hints, such as inverses, which are not sent.

A history proof is only ever checked inside $V$, so its long form is the table $w$ itself. We say that $C_H(y,w)$ *passes on* $\Lambda$ if $R_V(y,w)$ holds, apart from the type number, with $\Lambda$ answering the calls on the history proof's slice (`Fill`). This is a finite test, though Lean does not write it as a program.

The decoders here are simple. Each word of a witness is given by $K$-linear forms in $w$, which the advice fixes before $w$ is known. A signature is read in one pass over its part of the table, using real BLAKE3. A read consists of words of one line of $W$, picked by that line's bits.

**Theorem 1 (continued).** Parts (c) and (d) hold under the Assumption. The first sentence of (e) holds without it, and the second uses it only through (d).

(c) If $R_S(y,w)$, then the decoded words have item $y$ and meet S1 to S3, with decoded signatures that pass the ordinary signature verifier (`rowsS`).

(d) If $R_V(y,w)$, then the decoded words have item $y$ and meet V1 to V8, and $C_H(y,w)$ passes on the true calls whose inputs stand in the blocks of $w$ (`rowsV`, `fill_own`).

(e) If $R_H(x,W)$ and the flags of $x$ are bits, then $\mathit{Reads}(x)$ holds among the decoded lines (`rowsH`). If $x$ also shows the ports of (d), then each used spend of a note born before the statement's epoch $e$ has a chain that ends at some $\ell\le\mathit{born}$, the note's epoch of birth (`joined`, `fin_nf`).

When $\mathit{hist}$ is the ledger's true record, that last conclusion is the hypothesis of Lemma 3 of [the page on the history proof](../sets/pruned-epoch-nonspend.md), by which the chain (there called a run) shows absence from all the epochs that matter, unless it yields a hash collision or a preimage of 0.

**Theorem 3 (the history proof).** Under the Assumption, let $C_H(y,w)$ pass on $\Lambda$. Then the decoded words are as in (d), and $\Lambda$ holds a run of $p_H$ on an $x$ that shows their ports. The verifier `VH` also accepts the messages, challenges and columns in $w$ (`rowsB`).

Call a table $W$ *near* if its codeword agrees with the first committed table, read under the mask, on at least 215,521 of the 1,441,792 points. Without the Assumption, the protocol $p_H$ is safe at $2^{-140}$ for "some near $W$ decodes as in (e), if the flags of $x$ are bits" (`safeH`), and at most 33 tables are near (`list33` with `mca`), for each $x$ and committed table. An $x$ that shows the ports has flags that are bits (`Shows.bit`), so the condition on flags holds for the $x$ of the first part.

By our reading, `VH` is the verifier of Section 7 of [the inner protocols](../short-proofs/tower-inner-protocols.md).

A circuit that nothing satisfies would meet parts (c) and (d) too, so we also want a converse.

**Proposition (true statements have tables).** Under the Assumption, take a true statement $S$ with its signatures, or a true statement $V$ with its reads and a history proof. Here $V$ is in the form over gates of Section 4, with no lift to a newer anchor, and the signatures, reads and history proof must pass the circuit's own versions of their checks. Then some member of $R_S$ or $R_V$ agrees, off the planes, with the table that an explicit program computes (`fullS`, `fullV`). Without the Assumption, take the nullifiers of at most $2^{24}$ past epochs, fewer than $`3\cdot 4^{14}`$ in each, and up to eight notes. If the wallet's program finds their reads, at most 4,095 in all, then its table is in $R_H$, for an $x$ with a port for each note born in those epochs (`fullH`).

We do not show that the decoders invert these programs. Nor do we show that the table can be proved, since $R_j$ omits two zero words that $p_j$ checks.

### What this gives

For block, batch and wallet proofs, Theorems 2 and 1 have the shape of conditions (i) and (ii), with Chk built from $C_B$, $C_j$ and $C_H$. Safety is Lean's form of Theorems 1 to 4 of [the inner protocols](../short-proofs/tower-inner-protocols.md). For the history proof, Theorem 3 fuses the two conditions, and a list of tables stands in for the extractor; [the written analysis of that proof](../sets/pruned-epoch-nonspend.md) singles out one table, by decoding with erasures, and so does `history_extract` in [the shared Lean](../../lean/shared/tower-history/README.md). Condition (iii) follows from the order of the quantifiers: all the data are fixed before $\Lambda$, and the hashes inside them are real code.

The games of [the short tower](../recursion/short-proof-tower.md) can use these results only if they accept long forms, extractors with no time bound and constant digests (Section 5). The step from there to real hashes is the heuristic of Section 5 of that page, which yields another attacker and not a witness. That heuristic is stated for the tower's own circuit files, rather than for all files that pass the test. It rests on two properties that our theorems do not supply: that no circuit interprets a program, and that no circuit or interactive verifier evaluates a cipher on its own level's slice. Section 2 of [the end-to-end analysis](tower-design-end-to-end.md) says what these two rest on.

[The end-to-end analysis](tower-design-end-to-end.md) assumes correct circuits, under the name (Dec). Of that assumption we get condition (ii) for Lean's relations, without the sizes of the decoders. The step from the relations and tags of the written analysis to Lean's is made by reading.

## 3. Why the tests of the programs are sound

The full proofs for this section and the next are in Lean, under the names shown.

We begin with the batch. Its check $C_B$ is a list of operations that a compiler emitted, and its protocol $p_B$ is a tree with no hash calls at all. We cross the gap in four steps, each with its own test.

1. If the op list passes, it leaves values that satisfy a set of constraints (Lemma 2).
2. Those constraints force a straight-line verifier, the *routine*, to run to its end (Lemma 1).
3. The routine's hash calls hold a run of some protocol, described by a *body* (Lemma 3).
4. The body makes every check of the intended protocol, as listed in a *reference* (Lemma 4).

### From constraints to a routine

A *word* is now an element of $F$, and a copy $w$ gives each form $a$ a value $\bar{a}$. To *normalize* a constraint $\sum a_ib_i+c$, we sort and merge its terms and multiply out constants, which keeps its value.

A routine is a straight-line program. An instruction can compute a form or a sum of products, test for zero, divide, read an input or a public word, claim a value of a public table, take a step on a Merkle path, or make a hash call. A routine can be run on field values, reading a tape and asking the oracle. It can also be run on forms.

The *matcher*, `sym`, runs it on forms, as in the example of Section 1. It is given normalized constraints $\rho$, the call places with their constants, a routine and advice. For each instruction, the advice names output forms $e_i$, a call place and the numbers of some constraints. The matcher normalizes the constraints that the instruction needs, and compares each with the one named.

**Lemma 1 (the matcher, `sym_ok`).** Let the matcher accept. Let $w$ satisfy the constraints $\rho$ and make the listed claims about public tables true. Let it have pairs of $\Lambda$ in its call places, and each public word at all the places reserved for it. Then the routine runs to its end on $\Lambda$, on the tape formed by the values $\bar{e}$ at inputs and siblings, and its registers hold the values of their forms.

*Proof.* We use induction on the instructions. Computing a form needs no constraint, because views are linear and are applied only to sums of plain places. A sum of products needs the constraint $\sum a_ib_i+c+e_0$, and a zero test needs the same without $e_0$.

A division $a/a'$ needs $e_0a'+a$. That alone would leave $e_0$ free when $a$ and $a'$ both vanish. So we also ask that $a=1$, or that $a$ be a single place and that there be a constraint $e_2e_1+1$ with $e_1$ made only of views of that place. In the second case $`\bar{e}_1\ne 0`$, and views are linear. Either way $\bar{a}\ne 0$, so $\bar{a}'\ne 0$ and $`\bar{e}_0=\bar{a}/\bar{a}'`$.

A path step from the node $(u,v)$, with direction $\beta$, needs

```math
\beta(e_0+e_2)+u+e_0\qquad\text{and}\qquad\beta(e_1+e_3)+v+e_1.
```

The form $\beta$ must be a view with values in $`\{0,1\}`$, or have the constraint $\beta^2+\beta$. So the node is the left pair $(e_0,e_1)$ if $\bar{\beta}=0$, and the right pair $(e_2,e_3)$ otherwise. The other pair is the sibling on the tape.

A public word is a reserved place, and a claim is looked up like a constraint. For a hash call, six constraints equate the arguments with the input places, the constants are compared, and the outputs are forms in the call's places. ∎

### Between the op list and the constraints

The op list fills a memory of words, one operation at a time. To treat its final memory as a copy, we need to know that nothing was overwritten or used too early. The test `opOk` checks the following.

- Each word is set at most once, and the words have distinct places. The places of one public word count as one, and only word 0, preset to 1, has the place of the constant.
- Each form is evaluated after its words are set and before it is used. The exception is the form $c$ of a constraint $\sum a_ib_i+c$ that defines a new word. That form is not a factor, it names the new word once, with no view and coefficient 1, and its other words are set.
- Calls read words that are set, and a call counts only if its ten words sit at the places of one call.

Theorem 1 needs the opposite direction, from the program's constraints back to bytes. For that, `okBack` finds for each operation constraints of the program that force it, as in Lemma 1. An input shorter than a word needs a constraint that clears its high bytes. The test also matches calls by their places and constants, refuses operations on public tables, and checks the constant word and the length.

**Lemma 2 (the op list, `gk_ok` and `node_back`).** Let `opOk` hold.

(a) If the op list passes on $\Lambda$, then it leaves a copy that satisfies the constraints that the op list tests and makes its claims true. The call places that the op list fills hold pairs of $\Lambda$, and the others get the constant 0, which no call of a routine has.

(b) If `okBack` holds too, then a copy $w$ that satisfies the constraints that it finds gives bytes on which the op list passes, with the calls of $w$.

*Proof.* (a) The invariant is that unset words are 0 and evaluated forms have their final values. A defining constraint is evaluated with its new word still at 0, so setting the word to the result makes the constraint zero. (b) The invariant is that the words set so far agree with $w$. Each operation is forced, so it writes the value that $w$ has, and the constraints on high bytes make the input bytes exact. ∎

### From the routine to the protocol

A body lists a verifier's messages, roots, challenges, openings and arithmetic, without its hashing. It is part of the advice, decompiled from the program. A fixed interpreter expands it to the *format's routine*, by adding the hash calls of Section 9 of [the inner protocols](../short-proofs/tower-inner-protocols.md). Read without those calls, the body is a protocol.

Two tests check a body's layout. The first, `okH`, checks lengths, the positions of roots, the keys for squeezing further challenges, and the depths of trees. It requires that the body hash the statement into the transcript, and bars any raw calls, inputs, path steps or public words. The second, `tagK`, checks that keys and round words are the format's, that queries have at most 32 levels, and that all the bits of a position are bits. These are facts about forms, which it tests on the 128 basis values of each register.

**Lemma 3 (layout, `child_inv`).** Let `okH` and `tagK` hold, with a few side conditions on the format and body (`Regd`). If the format's routine runs to its end, then its calls hold a run of the body's protocol.

*Proof sketch.* We use induction on the body, keeping track of the chaining value, the words not yet hashed, the round and the roots. A query climbs, as its bits direct, to a node of an upper tree that all the queries share, and that tree's root is tied to the committed one. ∎

So far the body could be any protocol. If the compiler had dropped a check, the decompiled body would lack it too, and every test up to here could pass. The reference supplies an independent standard. It lists the same kinds of event on variables, with checks $\tau=0$ or $\tau\ne 0$ on terms in them. Lean generates it from the format, program and schedule, and proves that values which meet it lead $p_B$ or $p_T$ to accept, given conditions on sizes that are tested (`runU`, `runS`).

The test `agree` compares the two. It walks through the body, computing with forms over the registers, and records *facts*: that a register equals a sum of products, a quotient or a table value, that a sum of products is zero, or that a form is nonzero. The advice gives a form for each variable of the reference. The events must then match in order, with equal forms, skipping the nonce and filler before a challenge and any events after the last.

Each term of the reference is evaluated to a form from the bottom up. Its products and quotients must be recorded facts, along which long sums are cut. Bits of a position must be views with values in $`\{0,1\}`$, and compositions of views, Frobenius powers included, are tested on a basis. Each check must normalize to a recorded zero or nonzero fact, and so must the grinding bits of each challenge.

**Lemma 4 (body and reference, `agree_sound` with `cell_ex`).** Let `agree` hold, let each logged hash input have one output, and let the values of public tables ignore trailing zeros in their arguments, as ours do. Then a run of the body's protocol meets the reference, event by event, with the same calls.

*Proof.* In an accepted run all the facts are true. Give each variable the value of its form. By induction on terms, each term has the value of its form, so each check holds. The test's hash tables and pointers serve only to find candidates. ∎

### Putting the lemmas together

*Proof of Theorem 2 for batch and block proofs, given safety.* For the batch, apply Lemma 2(a), and then Lemma 1 to those constraints and the format's routine. The routine's statement is the first 4,096 words read, which are the items and are tested to be whole words (`heads`). Lemmas 3 and 4 give a run that meets the reference. Columns are tested to fill whole hash blocks, so the same calls are a run of $p_B$ (`run_ex`), and their counters put them on the slice (`node_nar`).

The block proof needs no translation, because $C_T$ interprets the reference itself (`chk_ok`, `checkRef_ok`). One pass proposes values and paths. A second makes every call and tests every event and check, using verified code for the public tables.

The hypotheses of safety concern the schedule, the queries and the grinding bits. They are tested directly, on certificates in the advice. ∎

*Proof sketch for wallet proofs.* The check $c_j$ proposes lanes and then tests every wire, constraint and call, so $C_j$ passes if it does (`check_ok`). From there we repeat the batch's argument over Keccak. The places are now lanes, wires and products of two wires. The program $P_j$ yields constraints on them, which all hold if $C_j$ passes (`tb_ok`). The analogues of Lemmas 1, 3 and 4 are `KeccakPrograms.check_sound`, `body_ex` and `agreeK_sound`, the last two with the tests `okK` and `agreeK`.

The protocol $p_j$ consists of the reference's events, followed by the condition that hints exist that meet its checks, and the lanes supply those hints. The reference is generated from the wallet's circuit, whose additive gate tables are compared with Lean's own on every unit input that Lean's tables read: each bit of a block's words, of which there are at most 78, and each position of the layer below that a gate reads. ∎

*Proof of Theorem 1(a) and (b).* (a) Lemma 2(b) gives the bytes, and it remains to tie the items $L$ to the block's list. The test `checkL` runs the matcher on the program's constraints, for a longer routine. That routine runs the body on $L$. Then for each even $i$ it reads $(D,\alpha)$, hashes them in one call under the tag's chaining value, and equates the result with $L[i]$. A test outside `okBase` shows that this chaining value is that of $`H_{27}`$.

The test `checkL` also checks that the forms of $L$ are the words read first, and that there is a bit-valued view $\beta_i$ for each $i$ with these properties.

- For odd $i$, slots $4i$ and $4i+1$ are $\beta_i$ times the forms of $L[i]$.
- For even $i$, slots $4i$ to $4i+3$ are $\beta_i$ times the forms of $(D,\alpha)$. Moreover $`d_0,\ldots,d_{12}`$ are bit-valued views, $`d_{13}=d_{14}=0`$ and $`d_{15}=\beta_i`$.

A listed $y_J$ is some $s_i$ of the same parity. It is not zero, so $\beta_i=1$. On bits, $\tilde{\alpha}$ is one entry of the list of anchors, so $\alpha$ is listed (`clientL`).

(b) The test finds every wire, map and constraint of $P_j$ in $U$, under the renaming. The renaming shifts the calls of $P_j$ into those of $U$, and uses public lanes 0–3 for $V$ and 4–7 for $S$. Wires are tested to name only earlier wires, so $C_j$ computes the same values as $U$, and its constraints hold (`Emb.sat`, `long_iff`). ∎

## 4. Why the tests of the circuits are sound

### The constraint test

The statements $V$ and $S$ are each written once in Lean, over an abstract algebra of gates. Run on values, a statement is a predicate. Run on symbols, it produces *terms*: some for the public values, some for the ports, and some that must vanish. Evaluation is a homomorphism, so those vanish exactly when the predicate holds.

The *constraint test* checks a circuit against these terms. Its advice is a list of operations, an index of the constraints and a layout. The layout gives a form for each variable and fresh value, and a block for each hash call or adder. The test executes the operations on registers, each of which holds a term, forms for its outputs, and flags that mark bits. An operation checks its side conditions, such as that its block is in range and its selector is flagged. It then emits constraints, which are matched as in Section 3. Last come the constraints "form = 0" and "form = column", and the terms in their registers must be the statement's.

**Lemma 5 (the constraint test, `CompiledCircuits.check_sound` and `rel_sound`).** Let the constraint test pass, and let $w$ meet the constraints and the conditions on blocks, with 1 in the constant column. Give each variable the value of its form. Then the statement holds, the item to which its public values hash is the word in the columns of $y$, and its ports are the words in the columns that the test names for them.

*Proof.* Constraints over $F'$ are first split in three. For the operations that lead to the statement's terms, the invariant is that forms have the values of their terms and that flagged values are bits. The emitted constraints hold, so it is enough to see that they force each operation.

- A linear operation needs no constraint, and a sum of products needs one for each output.
- The constraint $a^2=a$ makes $a$ a bit, and 64 bits with a sum split a word. Gating $a$ by a bit $b$ is $ba=u$.
- For a hash call, constraints fix the block's control word (length, flags and "on"), and connect the counter, chaining value and message.
- In a path step, the control word is affine in the direction bit, so the selectors equate the current word with one half of the message. The sum of both halves then gives the sibling.
- For an adder with carry in $b$, the carry word plus $\theta b$ must be a bit. This forces the block's carry in to be $b$, and the sum, carry and AND are then the block's.

$V$ and $S$ use no other operation. The public values that they hash are typed, so numbers decode to 64 bits and flags to bits. By the invariant, the last constraints make the terms that must vanish 0, and equate the others with their columns. ∎

### Signatures

The circuit of $S$ does not verify signatures in the ordinary way. In each layer of [our hash-based signature](../signing/stateless-hash-signer.md), a message is encoded as 64 digits from 0 to 3, whose sum is 71. If digit $i$ is $d$, the signature reveals a value $d$ steps before the end of hash chain $i$. The circuit cannot know in advance which chains need steps, but it knows their total. So it has just 71 *units*, each of which takes one step, and the prover routes them to the chains. We must show that no routing cheats (compare Lemma 5 of that page).

*Proof of Theorem 1(c)* (`s_plain`, `met_verify`). Apply Lemma 5 to $S$, and to two copies of the circuit's signature verifier, tied to it by ports. That verifier shares all its code with the ordinary one, except for the digit sum, which it computes with adders, and the hash chains.

A unit hashes under an address that holds its position in the chain. Its output may be the end of a chain $i$, chosen from a window of 15 that the unit's number fixes, and then the unit carries the label $2^i$. Or its output is the input of the next unit, with the same label. This can happen at most twice in succession, and never at the last unit. So the input of a unit with label $2^i$ and $n$ such successors reaches the end of chain $i$ in $n+1$ steps.

For each of $n=0,1,2$, a constraint equates the XOR of the labels of the units with $n$ successors to the 64-bit word whose bit $i$ says that digit $i$ exceeds $n$. So a chain with digit $d>0$ has a unit with $d-1$ successors, and the decoder takes its input. If $d=0$, it takes the end of the chain. ∎

### The history proof

The hash calls of $p_H$ form a fixed list of events, and a map in the advice places them in the circuit of $V$. The test `checkAsk` checks their sizes and blocks, and finds their constraints.

**Lemma 6 (the history proof's calls, `rows_ex`).** Let `checkAsk` pass, let $C_H(y,w)$ pass on $\Lambda$, and let the arithmetic of $p_H$ hold on the mapped columns. Then $\Lambda$ holds a run of $p_H$ whose words are columns of $w$.

*Proof sketch.* We use induction on the steps of the transcript. The constraints switch the blocks on, start from the format's digest, and chain the steps under slice tags that hold their numbers. They also fix the squeezed challenges, the grinding bits, the mask and the roots. For a query, they make the index the AND of the challenge and the mask. Each Merkle node, tagged by level, height and index, is then forced to name the digest below it, up to a root in the transcript. ∎

*Proof sketch of Theorem 1(d) and Theorem 3* (`v_plain`, `checkAsk_sound`, `h2`, `link`, `VH_safe`). Apply Lemma 5 to $V$, whose own calls have counter 0 and so lie off the history proof's slice. Apply it again, with no blocks allowed, to the arithmetic of $p_H$ on the columns of Lemma 6. This also ties $x$ to the ports, and $w$ supplies the hints.

It remains to compare that arithmetic with `VH`. The test `okAll` checks the order and lengths of the rounds. The circuit also evaluates a table of weights by a fast formula, in place of its definition. The test `omOk` expands both into monomials over $`\mathbb{F}_2`$, codes each monomial as a product of primes, and checks that the sorted list pairs off. So the two agree in characteristic 2. Neither test reads the files, and both are proved to return true (`okAll_chid` and `omOk_true`, which the build checks at this history proof's format). The expansion is too long for the kernel, so the proof evaluates both sides at 57 families of points (`omOk_slices`), which suffice because the degree is at most 1 in each variable or group of variables that they fix. With some identities that are proved once, it follows that `VH` accepts whenever the arithmetic holds. Its bad challenges therefore serve for $p_H$, and part (e) finishes the proof. ∎

*Proof sketch of Theorem 1(e)* (`holds`, `child_inner`, `h_plain`). Unpack the constraints along $1,Y,Y^2$, and the bits along the powers of $\theta$. Each live line is then a read. The sum over all lines gives a first line to each port in use. From there the chain continues, or starts again under $\mathit{hist}$, until a line with an end bit, which shows $\ell$. This is the argument for Lemma 4 of [the page on the history proof](../sets/pruned-epoch-nonspend.md). ∎

*Proof sketch of the Proposition* (`rel_named`; `child_complete`, `rows_of_holds`). One part of the test works in the opposite direction. It gives each operation its own block, maps the circuit's columns there by advice, and finds that each constraint of the circuit is either trivial or emitted by an operation. For $R_H$, the program lays the reads end to end, one on each line. Each line copies the digest of the earlier record that the line before it names, so one line must follow the last read. It holds that copy and zeros, and all later lines are zero. Lines of both kinds meet their constraints, because the unpacking in the proof of (e) can be reversed, and only reads add to the sum. ∎

### Differences from the written ledger

By our reading, S1, S2, V1 to V7, the reads and the signature verifier match the written analysis clause by clause, with the exceptions below, in the notation of Appendix B. Several leave a duty to whoever builds a ledger on these circuits. Part 2 of [the ledger's supplement](hash-signature-ledger-games.md) has more.

- The items are hashed, so the ledger must compute $D$. Every $D$ has fields for the flags, $u$, $e$, $\mathit{fee}$, $\mathit{cm}^{\circ}$ and $\mathit{vb}$, the value leaving the pool. Each group subtracts its own $\mathit{vb}$, so the ledger must put 0 there after the first group. The running sum is computed modulo $2^{64}$, and it is the ledger's limits on $\mathit{vb}$ and on the number of actions that turn it into an equation of integers.
- V8 leads to the chains of [the history proof](../sets/pruned-epoch-nonspend.md), in place of the Merkle forest of [the written ledger](hash-signature-ledger.md). Only the anchor ties $\mathit{hist}$ to the epoch $e$. Reads compare words as little-endian numbers, and an epoch's tree sorted in another order would hide spent notes.
- No hash tag names the signature scheme, the consensus branch, the memo or the group size. So any other circuit for $S$ that is admitted under the same tags can open every account key $\mathit{avk}$. The ledger's size limits, and the lag that lets an epoch settle, appear in no constraint.
- S3 is a policy for shared accounts. A threshold of 0 acts as 1, and at threshold 2 the two seats must differ, though the keys in them need not.
- The circuit of $S$ rejects a valid signature whose steps cannot be routed within the windows. The honest signer searches for one that can.

The other differences are small. Numbers wrap around, V5 holds in every group, the anchor has a fourth word, and a nullifier hashes a zero word. $S$ hashes $A'$ but tests nothing about it. No proof is lifted to a newer anchor, and $R_j$ omits the constraints on calls in blocks that are switched off.

## 5. What must be read

Lean checks a proof, but a person must check that the theorem says something. To see how much reading that takes, [a listing tool](../../lean/systems/proof-tower-machine-checks/TextListing/Closure.lean) starts from the constants in each theorem's statement and unfolds their definitions. It follows no proofs, and it only counts the names from Mathlib and from the standards of [note 000014](../../../000014-standards/). Its output is the *trusted text*, of [about 6,100 lines](../../lean/runs/TrustedText.out).

The test, $C_T$ and $c_j$ occur as hypotheses, so they have to be run and not read. The tool leaves them folded, except for the parts that restrict the auxiliary data or fix tags. [Its input](../../lean/systems/proof-tower-machine-checks/tools/groups.txt) lists every name that it leaves folded.

Appendix A sorts the trusted text into parts. Part I gives the meaning: the hashes, the formats, $V$, $S$, the signer and the reads. Part II has the relations, decoders and inner checks, Part III the protocols and extractors, and Part IV the Proposition.

It may seem that the decoders need no reading, and that Theorem 1 could simply say that passing children exist. But a hash-based proof is only computationally sound. By counting, we expect passing proofs of false items to exist, so that theorem would be vacuous. Saying that a decoder exists is no better, since the axiom of choice could pick those proofs out. So the theorems name their objects, except for the auxiliary data of Theorem 2 and the protocol in the theorem `leafV`, which joins Theorems 1(d) and 3 and says only that some protocol that is sound round by round accepts on the calls of each table of $V$. The reader must see that each decoder reads its output off the table. An extractor may use choice to pick a codeword near the committed table, but never to pick whatever satisfies the relation.

Some of Part II can be skipped. Each of $R_T,R_B,R_j,C_B,C_j,C_H$ is the conclusion of one theorem and the hypothesis of the next, so it drops out when Lean's theorems are chained. It does not drop out if extraction comes from the written proofs, as in [the end-to-end analysis](tower-design-end-to-end.md).

The trusted text shows these limits.

1. *Extractors are not programs.* They choose a codeword that is close to a table on a set of points (`decode`, `ex`). That the set is large and the codeword unique appears only inside the proofs, so condition (i) does not transfer to any decoding program. Likewise, the wallet protocols accept if hints exist.
2. *Children are long forms.* $C_B$ leaves the block proof's own bits, indices and pads free, $C_j$ reads lanes, and $C_H$ reads the table of $V$. No theorem maps these back to the bytes that a prover sent, so the lower games of the security argument must take them as the verifiers.
3. *Runs omit some tag fields* that the written formats fix: zeros, the session id, numbers, lengths and the padding byte 0x9f. The routines fix them, up to collisions. For wallet proofs this relies partly on `agreeK`, which occurs in `leaf_verifier` and is left folded. [A short unverified script](../../code/systems/proof-tower-machine-checks/layout-facts/), run on our files, confirms the padding byte and the numbers of hash blocks. Filler bytes are free.
4. *$`R_T`$ has its anchor condition at every item.* The written relation implies this only if the odd items have empty anchor slots. The test does not check that, and the same script finds it true.
5. *Theorem 1(a) gives membership only.* It keeps no multiplicities from the multiset, and does not pair a $V$ with an $S$. Listing the right anchors is the caller's job. Parts (a) and (d) agree on $D=y_J$ and $\alpha$ up to a collision.
6. *Digests are constants.* The circuit digest and the formats' digests are real hash values, fixed before $\Lambda$, whereas the games of [the short tower](../recursion/short-proof-tower.md) obtain them through an interface, Name, that we do not model. The batch's digest omits one number that $p_B$ reads, so two different sets of files could share it.
7. *Only $`R_H`$ has a member in the kernel*, which fits a payment that meets V1 to V8 (`member`). [A compiled run](../../code/systems/tower-specification/circuits/members.out) finds a prover's tables in $R_V$ and $R_S$, and what the decoders return meets the clauses. Honest proofs of the other levels pass (Section 7), and if the relations were empty that would take a bad challenge or a collision.

## 6. What is trusted, and what is only tested

Besides the trusted text, the results rest on the following.

- Lean's kernel, its three standard axioms and Mathlib.
- Lean's compiler, a C compiler and the runtime, with its pointer equality, sharing and tasks, because the test runs compiled. The test declares nothing opaque, unsafe, external or reimplemented, and its compiler rewrites are proved equations (`csimp` theorems such as `kmul_fast`). The advice holds memory addresses, which no theorem models; by our reading they serve only as keys of memo tables.
- [The drivers](../../code/systems/proof-tower-machine-checks/) that hand the files and proofs to Lean, and the listing tool with the names that it leaves folded.
- The circuit digest and the test parameters.
- That five definitions in Lean are the standard hashes. BLAKE2b, Keccak-f and its last 12 rounds are taken from [note 000014](../../../000014-standards/), while BLAKE3 has two definitions here. [We test all five](../../lean/shared/hash-vectors/README.md) on fixed vectors, in the kernel, and against library code on random inputs. Python's library also gives the same circuit digest and the same digests for the wallet proofs.

The parsers need no trust. A wrong parser would give true theorems about Lean's checks, though these would then differ from the checks of the verifier that validators run.

**The verifier in C** is only compared with Lean's. On our circuit files, [that verifier](../short-proofs/short-tower-block.md) gives [the same verdicts](../../code/systems/proof-tower-machine-checks/compare.out) on 465 proofs, of which 16 are honest and the rest altered. On the same wallet and batch proofs, the checks of the long and the transmitted form agree. Nothing is proved of that verifier, on these files or on others.

**The match with the written analysis** rests on our reading and on the script of Section 5. We find that Lean's protocols follow [the inner protocols](../short-proofs/tower-inner-protocols.md) round for round, with two differences. They skip filler words, and $p_B$ omits the rejection at $\sigma_7=0$ in step 4(c) of Section 5 there. This comparison does not cover the evaluators of weights, the batch's reference or the definitions that place the history proof's events.

**Sound verifiers are not enough.** The part `okBase` pays no attention to what the wallet circuits mean. To see what that allows, take [hollow circuit files](../../code/systems/proof-tower-machine-checks/hollow.out) for our own design, in which the circuit for $S$ is empty or lacks the signature verifier. They pass `okBase`, and $C_T$ accepts a block proof made without any signature. By our reading, the conclusions of Theorems 2 and 1(b) still hold there, as does that of 1(a) for those files' own tag: the proofs are sound, but for a circuit that says too little. The constraint test rejects these files.

## 7. Runs and related work

[Our programs](../../code/systems/proof-tower-machine-checks/) compile the circuit files, make the advice and run the compiled test. It [returns true](../../code/systems/proof-tower-machine-checks/test.out), and the block proof's formats have the required flag.

Two side tests also return true. The test `setB` says that the formats' digests are computed off the slices. The test `tie` says that the formats of $V$ and $S$ have different identifiers, which their digests hash; this also follows from the main test. Neither is a hypothesis here, but [the inner protocols](../short-proofs/tower-inner-protocols.md) use both facts, and [the end-to-end analysis](tower-design-end-to-end.md) uses the first.

Lean's checks accept honest proofs of $V$ and $S$, batch proofs and block proofs in all seven formats. A history proof is checked only as part of a table of $V$.

The test must also return false on faulty files. It rejects [55 mutants](../../code/systems/proof-tower-machine-checks/mutants.out) of the circuit files. One more, which matches lists by position, passes the test and lacks the flag. Each mutant gets freshly computed advice, and its circuit digest is not compared. Eight of them are each missing one check of the batch's verifier, and only the comparison with the reference (Lemma 4) catches these, because the advice adapts to the loss.

Translation validation is due to [Pnueli, Siegel and Singerman](https://doi.org/10.1007/bfb0054170) (TACAS 1998). [Ozdemir, Kremer, Tinelli and Barrett](https://eprint.iacr.org/2023/091) apply it to compilers for zero-knowledge proofs, with an SMT solver for finite fields. [Ozdemir, Wahby, Brown and Barrett](https://eprint.iacr.org/2023/778) define correctness for such compilers. Our condition (ii) is their *demonstrable soundness*, except that they ask for an efficient decoder.

[Firsov and Livshits](https://eprint.iacr.org/2024/768) make the case for verifying the verifier. [Oechsner, Pereira and Scholl](https://eprint.iacr.org/2025/1835) and [Kobeissi](https://eprint.iacr.org/2026/670) study gaps between a machine-checked model and what it was meant to capture, which is the concern of Section 5.

For compilers and circuits with proofs of correctness, see [Chin et al.](https://eprint.iacr.org/2021/651), [Jiang et al.](https://eprint.iacr.org/2022/1557), [Liu et al.](https://eprint.iacr.org/2023/547) and [Coglio et al.](https://eprint.iacr.org/2023/1278), while [Pailoor et al.](https://eprint.iacr.org/2023/512) detect underconstrained circuits automatically. [Kwan, Dao and Thaler](https://eprint.iacr.org/2024/1841), [Ke, Liang and Li](https://eprint.iacr.org/2025/2204) and [Biswas, Dao, Ross and Thaler](https://eprint.iacr.org/2026/2157) verify parts of zero-knowledge virtual machines.

[Avigad et al.](https://arxiv.org/abs/2109.14534) prove in Lean that an algebraic encoding of the Cairo machine is correct. A sequel by the same authors (ITP 2023), as Kwan, Dao and Thaler describe it, proves compiled programs correct while leaving the compiler unverified, as we also leave ours. Biswas et al. report that the Lean library ArkLib targets completeness and round-by-round knowledge soundness for sumcheck, FRI, WHIR and Binius, among others. Ozdemir, Wahby, Brown and Barrett discuss PinocchioQ, an earlier certified compiler by Fournet, Keller and Laporte (CSF 2016).

Machine-checked proofs of security include those of [Almeida et al.](https://eprint.iacr.org/2021/1149), [Bailey and Miller](https://eprint.iacr.org/2023/656), [Barbosa et al.](https://eprint.iacr.org/2026/134) and [Spitters](https://eprint.iacr.org/2026/604).

## Appendix A. A reading order for the trusted text

Each row gives the Lean names to start from, and what to compare their definitions with. Section and theorem numbers are those of [the inner protocols](../short-proofs/tower-inner-protocols.md) unless another page is named.

| Part | Start from | Compare with |
|-|-|-|
| I | `pin_eq`, `tests`, `has_top`, `top_verifier` | The circuit digest and format in Sections 3 and 4 of [the short tower](../recursion/short-proof-tower.md), and its condition (i); BLAKE2b |
| I | `top_decodes`, `item_hash` | The block proof's Chk; BLAKE3 |
| I | `batch_verifier`, `batch_decodes`, `leaf_verifier`, `leaf_long` | The batch and wallet formats of Section 9; Keccak-f |
| I | `rowsS` | S1 to S3 of [the ledger](hash-signature-ledger.md); [the signer](../signing/stateless-hash-signer.md) |
| I | `rowsV`, `fill_own`, `leafV` | V1 to V7 of the ledger; the history format of Section 9 |
| I | `rowsH`, `joined`, `list33` | The chains of reads and the near tables of [the history proof](../sets/pruned-epoch-nonspend.md) |
| II | $R_T$ and $C_B$; $R_B$ and $C_j$; their decoders | Section 6; Section 5 |
| II | `cel_iff`; $R_H$; their decoders | Section 4; Section 7 |
| II | `setB`, `tie` | The formats' digests in Section 9 |
| III | The routines of block, batch and wallet proofs | Section 3 of the short tower; Section 9 |
| III | The formats, protocols and extractors of block, batch, wallet and history proofs | Theorems 3, 2, 1 and 4 |
| IV | `fullS`, `fullV`, `fullH`, `member` | The Proposition on this page |

## Appendix B. The statements in plain words

This appendix follows [the Lean definitions](../../lean/systems/proof-tower-machine-checks/TowerChecks/PlainStatements.lean) clause for clause, and [the page on the ledger](hash-signature-ledger.md) explains why these are the clauses. Its letters are local. A *word* here has 32 bytes. Numbers have 64 bits and wrap around, and $\langle\cdot\rangle$ packs up to four of them into a word. The largest amount is a constant $`M<2^{51}`$. To *climb* a path of (bit, sibling) pairs is to hash with each sibling in turn, on the side that its bit names. Whatever is not public is part of the witness.

Each group of a transaction publishes one word $A$, its *descriptor*. Both statements open it, and $A'$ is the descriptor of the group before. The ledger closes the groups into a ring: the first group's $A'$ is the last group's descriptor, which is its own if there is only one group. Each descriptor hides a running sum of values, which must therefore return to where it began, and this is what makes a transaction balance.

### The statement S

The public values are $A$, $A'$, the transaction id $\mathit{tx}$ and the group's index $k$. The item is $`H_{26}(A,\mathit{tx},k,A')`$. The clauses say that the group's four keys belong to one account, with key $\mathit{avk}$, and that this account signed a range of groups that includes this one.

- **S1.** $`A=H_{16}(H_{13}(\gamma,H_1(\mathit{avk},\beta_1),\ldots,H_1(\mathit{avk},\beta_4)),\mathit{rest})`$.
- **S2.** $`\mathit{lo}\le k<\mathit{hi}`$.
- **S3.** $`\mathit{avk}=H_{192}(\langle\mathit{th},1,4\rangle,\mathit{root},\mathit{hv})`$, with threshold $\mathit{th}\le 2$. For each of two keys, $`H_{194}(\mathit{key},\mathit{uw})`$ climbs 4 steps by $`H_{193}`$ to $\mathit{root}$. If $\mathit{th}=2$, the first key has the lower *seat*, or position in that tree. Each key has a signature on $`H_{20}(\mathit{tx},\langle\mathit{lo},\mathit{hi}\rangle)`$ that passes the verifier in Section 2 of [the signer](../signing/stateless-hash-signer.md), under our chain id.

The words $\mathit{hv}$ and $\mathit{uw}$ are free. In the design, $\mathit{hv}$ is a hash of the account's view root, and $\mathit{uw}$ is the key's *upgrade word*, reserved for a later change of signature scheme.

### The statement V

The item is $`H_{27}(D,\alpha)`$, where $\alpha$ is the anchor and

```math
D=H_{25}(\langle\text{flags},0,\mathit{vb},\mathit{fee}\rangle,A',A,u,\mathit{cm}^{\circ},e,\text{four pairs of words}).
```

The flags are *first*, *last*, *hasid*, and *used* for each of the group's four positions. The number $\mathit{vb}$ is the value leaving the shielded pool, $u$ is the hash of an input from the transparent pool (the public coins), and $e$ is the epoch. A circle marks the fee note, which returns whatever the fee leaves of an amount $v^{\circ}$. Each position publishes one of the pairs.

A position is a spend or an output. It has a key $\mathit{ak}$, a blinding word $z$, a value $v$, a path of 57 steps, and a note commitment $\mathit{cm}=H_5(\kappa,\psi,v)$, in which $\kappa$ stands for the owner and $\psi$ is a nonce. An output has $\psi=H_9(\rho,s)$, where $\rho$ is the group's seed for nonces. A spend has

```math
\kappa=H_4(\mathit{rcm},H_3(\mathit{ak},H_2(\mathit{nk}))),\qquad\mathit{mk}=H_6(\mathit{nk},\mathit{ak},\mathit{rcm},\psi),
```

and its nullifier in epoch $f$ is $\mathit{nf}(f)=H_7(\mathit{mk},0,f)$. We write $\chi$ for the chaining value of that hash just before it reads $f$, and $\mathit{born}$ for the last 20 bits of the path.

The seed $\rho$ has to be tied to an input of the transaction, and a bit $o$ says that this is still owed. A group may start a seed, with the bit *new*. It may tie the seed to $u$, with the bit *cu*, or to a spent note, with that spend's bit $r$. We write *clear* for "*cu*, or $r$ in some used spend". A descriptor hides this state, along with the running sum $\sigma$ and a last epoch $\bar{e}$:

```math
\mathrm{cell}(\mathit{rk},B,\rho,\sigma,o,\bar{e})=H_{16}(\mathit{rk},H_{15}(B,\rho,\langle\sigma,o,\bar{e}\rangle)).
```

- **V1 (the anchor).** $`\alpha=H_{17}(e,\mathit{rt},\mathit{hist},\mathit{sp})`$. Here $\mathit{rt}$ is the root over all notes, and $\mathit{hist}$ is the newest record. The word $\mathit{sp}$, in the design a root over recent anchors, is free.
- **V2 (the previous group).** $A'=\mathrm{cell}(\mathit{rk}',B',\rho',\sigma',o',\bar{e}')$.
- **V3 (this group).** $`A=\mathrm{cell}(H_{13}(\gamma,\mathit{ak}_1,\ldots,\mathit{ak}_4),H_{14}(a_1,\ldots,a_4,a^{\circ}),\rho,\sigma,o,\bar{e})`$. A position's $a$ is $`H_{10}(z,\mathit{cm})`$ for a spend, $`H_{11}(z,\mathit{cm})`$ for an output, and 0 if it is unused. If *last*, then $`a^{\circ}=H_{12}(\kappa^{\circ},\langle v^{\circ},\mathit{cap}\rangle)`$, and otherwise $a^{\circ}=0$. The sum $\sigma$ is $\sigma'-\mathit{vb}$, plus the used spends, less the used outputs, and less $v^{\circ}$ if *last*. The bit $o$ is (*new* or $o'$) and not *clear*.
- **V4 (the seed).** If *first*, then *new*. If *new*, then $o'=0$, and otherwise $\rho=\rho'$. If *clear*, then $`\rho=H_{34}(\tau,g)`$. If *cu*, then *hasid* and $g=u$. If a used spend has $r$ set, then $g$ is its $\mathit{cm}$.
- **V5 (ranges and the fee).** $e\le\bar{e}$, $\mathit{fee}\le\mathit{cap}\le v^{\circ}\le M$, and every $v\le M$. If *last*, then $\mathit{cm}^{\circ}=H_5(\kappa^{\circ},A,v^{\circ}-\mathit{fee})$.
- **V6 (the pairs).** A used spend publishes $(\mathit{nf}(e),\mathit{nf}(e+1))$, and a used output publishes $(\mathit{cm},\psi)$.
- **V7 (membership).** A used spend's $\mathit{cm}$ climbs its path by $`H_{18}`$ to $\mathit{rt}$.
- **V8 (history).** There are eight ports $(\mathit{on},\chi,\ell)$. A used spend with $`\mathit{born}<e`$ has a port with $\mathit{on}=1$, its own $\chi$, and $\ell\le\mathit{born}$.

### The history statement

The statement $x$ is a list of 64-bit numbers. It *shows* the ports if entries 0 to 3 are $\mathit{hist}$, and entries $6+6j$ to $11+6j$ are the $\chi$, $\ell$ and $\mathit{on}$ of port $j$.

Let $T$ be TurboSHAKE128 on one block. A *read* under a record $c$ opens a leaf of one epoch's sorted four-way Merkle tree. It has a word $\mathit{prev}$, epochs $`f,\ell<2^{24}`$, a format byte $`\varphi<2^8`$, and quadruples of words $`q_0,\ldots,q_{14}`$, from the leaf up. It must meet three conditions.

1. The record is $`c=T(\mathit{prev},q_{14},f,\ell,\varphi)`$, hashed in a domain of its own.
2. For each $`i<14`$, one word of $`q_{i+1}`$ is $T(\text{chain id},q_i)$, hashed in the domain for leaves if $i=0$ and for nodes otherwise. When $i>0$, we may have $`q_{i+1}=q_i`$ instead.
3. The nullifier $\mathit{nf}(f)$, finished from $\chi$, lies strictly between two neighbors in $q_0$.

A *chain* for $\chi$ is a read under $\mathit{hist}$, followed by any number of reads, each under the $\mathit{prev}$ of the one before. Finally, $\mathit{Reads}(x)$ says that every port with $\mathit{on}=1$ has a chain for its $\chi$ whose last read has the port's $\ell$.
