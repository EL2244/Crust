# Graded towers of hash-based proofs: what the reductions cost, and how often honest provers abort

This page continues [our analysis of graded towers](graded-proof-towers.md), which we call the main page. A *tower* is a fixed stack of proofs, each verifying those below it, and the analysis removes one level at a time by a reduction. Besides running the attacker, the reduction has to keep a record of the hash oracle, replay the honest parties' work and decode the proofs. It then becomes the attacker of the level below, so every gate that it spends weakens the bound there. Here we count those gates and look for ways to save them.

The record is affordable. With quantum RAM we count about $2^{17}$ to $2^{19.5}$ gates per query, where a textbook circuit for the hash itself takes about $2^{16}$ to $2^{18}$ (Sections 1 and 3).

Honest provers raise a subtler question. They sometimes abort, and an attacker who influences their inputs could look for one on which they always do. We show that, for almost every oracle, a prover whose hash calls grow from fresh randomness keeps its low abort rate on every input (Lemma 10). Section 2 proves that circuit files may be chosen after the oracle, from a fixed family with a common layout, if the oracle itself hashes them (Theorem 2). The loads and prices behind the main page's figures, with a fast decoder and a bound on collisions, are in Sections 6 and 7, and [these programs](../../code/recursion/graded-proof-towers-proofs/README.md) compute them.

## The setting

We keep the main page's notation and numbering. Theorems 1 to 6, Lemmas 1 to 9, the rules R1 to R4 and conditions such as (Tk) and (V1) are stated there. Several extend results on [the short tower](short-proof-tower.md).

**The levels.** The tower design stacks four levels of proof. Wallets make *wallet proofs*, which hash with SHAKE128 and come in two *shapes*. One shape verifies a *history proof*, under BLAKE3, that a note stayed unspent. A *block prover* gathers wallet proofs into *batches* under BLAKE3, and batches into a *top* under $G$, a single BLAKE2b call. A *seal* replaces the batches and the top by one proof under $G$. At each level the statement is a *list* of items, and the verifier's fixed data are its *circuit files*. A list's *children* are the lower proofs or witnesses behind it, which must pass a predicate $\mathsf{Chk}$.

**The model.** All our bounds idealize one hash at a time. On the *slice* $\mathcal{X}$ of inputs that a level's proofs use, of density $\nu$, the hash's cipher is replaced by a random function $f$. A fixed *background* $E^{\circ}$ answers elsewhere. For the two BLAKE3 levels, this includes our assumption that [keyed calls act as a random oracle](../systems/hash-modes.md). The attacker $\mathcal{A}$ is quantum unless we say otherwise. It makes $q$ *queries* in superposition, and all parties together make $c$ classical *calls*, for $Q=q+c$ *steps* in all. We put $p=2^{-256}$. The honest parties form the game $\mathcal{G}$, which reaches $f$ through three interfaces: Name hashes circuit files or a list's items, Check runs the verifier $\mathsf{V}$, and Make runs the prover $\mathsf{P}$.

**The reduction.** The reduction $\mathcal{B}$ turns $\mathcal{A}$ into an attacker on a *box*, an ideal functionality that accepts a list only when handed children that pass $\mathsf{Chk}$. A *deferred* box asks for them only at the end, for the lists that the game picks. $\mathcal{B}$ finds the children in its *record* of $f$, a compressed oracle in the sense of [Zhandry](https://eprint.iacr.org/2018/276), with an entry for each *cell* (oracle input) in use. A cell has a *class*, read from its tag, and it *names* the digests of other cells, as a Merkle node names the nodes below it. A *walk* follows names from a root down to the committed columns, which $\mathcal{B}$ decodes. The classical proof also assigns entries a *place*, their position in a tree or a transcript, when they are first called.

**The prices.** A step costs $\mathcal{A}$ $g$ gates, a guessed fraction of the textbook count $g_0$. The reduction pays $s$ gates per step for the record and $e$ per call of the background. In all it pays $t_1$ for the interfaces and $t_2$ for decoding. Honest work is capped at a stated *load*, and a relayed top or seal carries *tickets*, proofs of work by which an attacker pays for the checks that it causes.

## 1. An index on the record

Lemma 5 of [the short tower](short-proof-tower.md) keeps the record in a hash table, searched by input. To answer an inverse query or to follow a name, $\mathcal{B}$ must also search by output or by digest. That takes a second table, an *index*.

The table's layout may depend only on its contents, since any trace of the order of insertion would spoil interference between queries. So each bucket is kept sorted. Taking key 5 from the bucket (2, 5, 7, empty) must leave (2, 7, empty, empty), with no scratch bit that remembers where the 5 stood. To find the spot, we compute for each slot whether it holds a key below 5. These bits are (1, 0, 0, 0) both before and after the removal, so computing them a second time erases them.

For $Q\le 2^{\mu}$ steps, a table has $2^{\mu+\theta}$ buckets of $B$ slots, sorted by $K$-bit keys, and $\rho$ bounds the probability that a step meets a full bucket or a repeated key. A swap with quantum RAM costs one gate per bit of address and contents. Cells have inputs of $\lambda$ bits and values of $\lambda'$ bits. An index maps a *word* of $\lambda_1$ bits to $\lambda_2$ bits that identify the cell, so a slot, with its key and a flag for "full", has $W_1=\lambda_2+K+1$ bits. Our widths are these.

| Level | $\lambda$ | $\lambda'$ | Index for inverses: $\lambda_1,\lambda_2$ | Index for walks: $\lambda_1$ (with $\lambda_2=\lambda$) |
| --- | --- | --- | --- | --- |
| Wallet proof | 1336 | 1344, or 1600 with inverses | 1600, 1336 | 320 |
| Batch | 774 | 512 | 1024, 262 | 518 |
| History proof | 816 | 512 | 1024, 304 | 320 |

**Lemma 5 (index gates).** At these widths and for $K\le 200$, an index that takes $s_h$ gates to hash a word and undo the hashing costs at most

```math
2\bigl(s_h+B(3W_1+14K+20)+2(\mu+\theta+W_1+\lambda_1+\lambda')+4K\bigr)
```

gates per step.

*Proof.* The circuit *Take* gets a word, a control bit $a$ and a zeroed slot $y$, and does the following.

| Operation | Gates |
| --- | --- |
| Hash the word to its bucket and its key $u$; undo at the end | $s_h$ in all |
| Swap the bucket in, and out at the end | $2(\mu+\theta+BW_1)$ |
| Negate $u$; restore at the end | $2K+2$ |
| For each slot $i$, set $c_i$ if it is full with a key below $u$; repeat at the end | $B(12K+6)$ |
| Under the controls $`c_{i-1}\oplus c_i`$, copy the flag and key of the first slot with $c_i=0$; undo after the next line | $B(2K+4)$ |
| Set $h$ if $a=1$ and that slot is full with key $u$ | $4K+1$ |
| For $i=B-1,\ldots,0$, swap $y$ with slot $i$ if $h=1$ and $c_i=0$ | $B(W_1+4)$ |
| Clear $h$ and the key in $y$ | $K+1$ |

Each $c_i$ is read from the carry of $\text{key}+\neg u+1$, by $K$ majority steps of 3 gates, 3 gates to read and $3K$ to go back. On a sorted bucket, with $a=1$, Take moves the pair with key $u$, if there is one, to $y$ and closes the gap. The $c_i$ are unchanged by this, so repeating their computation clears them. Apart from hashing, Take costs $3W_1+14K+14$ gates per slot and $2(\mu+\theta)+7K+4$ more. *Put* is its inverse. A step makes two accesses: it takes the cell's old word before the cell is updated, and puts the new word afterward.

In the index for inverses, the word is the cipher's key with the cell's value, or the queried point if the step is backward. Forming it costs $2\lambda'$ per access. The control $a$ is set if the step is backward, or if it is on $\mathcal{X}$ and the cell is full. A forward step clears $y$, for $\lambda_2+2$ per access. Once per step, we add the point in $y$ to the answer ($\lambda'$ gates), test for the slice and control the query by the result ($4(\lambda'-\lambda_2)$), and discard the background's answer, where it is not wanted, by a swap with a register in uniform superposition ($2\lambda'$). Apart from hashing and slots, the sum is $4(\mu+\theta)+14K+11\lambda'-2\lambda_2+12$. With six gates for $a$, this is within the bound if $2K+7\lambda'+2\le 4\lambda_1+6\lambda_2$.

In the index for walks, an access clears $y$ in $\lambda+2$ gates, and forms the class and digest in under 1,500 more. This is within the bound if $K+1510\le\lambda+2\lambda_1+2\lambda'$. A look-up is Take, a measurement and Put. Both inequalities hold at our widths. ∎

[Built gate by gate](../../code/recursion/graded-proof-towers-proofs/take_circuit.py), without the hashing and the two bucket swaps, Take meets its count exactly. The table gives the cost of a whole step as $\log_2s$, rounded up, [with the parameters chosen](../../code/recursion/graded-proof-towers/mode_bits.py) to minimize it on $2^{\mu+30}$ qubits. The index for inverses roughly doubles the cost, and is needed only if the attacker calls the cipher inside the hash, in both directions. The figures take the main table from Lemma 5 of the short tower. They leave out the index for walks, which the deferred box does not need.

| $\mu$, $-\log_2\rho$ | Hash only: wallet proof, batch, history proof | Cipher: wallet proof, batch, history proof |
| --- | --- | --- |
| 68, 152 | 18.01, 17.37, 17.40 | 19.17, 18.48, 18.50 |
| 73, 170 | 18.14, 17.53, 17.54 | 19.32, 18.66, 18.68 |
| 77, 180 | 18.29, 17.69, 17.72 | 19.45, 18.82, 18.84 |

These gates keep the main table within about $3Q\sqrt{\rho}$ of the record, a distance that is added to $`\sqrt{P_{\mathcal{B}}}`$. At $Q=2^{\mu}$ it is $2^{-6.4}$, $2^{-10.4}$ and $2^{-11.4}$ in the three rows, and $2^{-5.4}$ at the parameters of Section 3. An index for inverses adds about as much again.

For these three levels our computed bounds take $\nu=2^{-264},2^{-248},2^{-206}$, which lie above the densities in Section 5 of [the main page](graded-proof-towers.md). The nested bound of its Section 8 rounds the history proof's values up further, to $\nu=2^{-204}$, $\lambda=820$ and $\lambda_2=308$.

## 2. Classical attackers, and circuit files chosen later

### A classical record

Against a classical attacker nothing needs to be reversible, and the record can be a log with three ordinary hash tables. Theorem 5 of [the main page](graded-proof-towers.md) says that, for $Q\le 2^{128}$ and $e\ge g$, a step then costs $\mathcal{B}$ at most $`\max(0.28g_0,\,e+s_1)+g_0/1000`$ gates on average. Here $s_1=2363+4(\lambda_1-148)$, and $\lambda_1$ counts the bits of the cipher's key and state. Walks and decoding cost at most $3^8t_2$, and the bound on the attacker's success grows by $Q2^{-141}$. The tables are large: they take $2^{78}$ gates to set up and $2^{157}$ bits of memory, or $2^{159}$ bits over four levels.

*Proof sketch of Theorem 5.* For $G$, use Lemma 2 of [the short tower](short-proof-tower.md) with $\nu=2^{-1024}$, so that at every level an inverse call is a look-up. $\mathcal{B}$ writes its $j$-th entry $(x,y)$ at address $j$ of a log, with three pointers. These chain the entries into lists by three words: $x$, the low 276 bits of $y$, and the digest. Each word has an array of $2^{148}$ list heads, each a flag and 128 bits.

A word's address is its low 148 bits plus a *tabulation* of the rest, which adds up one entry of a random table for each 64-bit chunk. The tables are filled once, and an address costs 148 gates plus 572 per chunk. Distinct words share an address with probability at most $2^{-148}$. Words with equal addresses and equal upper bits are equal, so only the upper bits need comparing.

A backward step computes the address (1,292 gates) and swaps the head in and out (554). If the head is set, it swaps in and out the entry's pointer (512, with addresses), its key and the upper bits of $y$, branching on each of these bits and its counterpart (4 gates per bit). On a match it reads $x$, and on a miss it calls $E^{\circ}$.

A forward step tests for the slice, in at most $`1024<s_1`$ gates, and off the slice calls $E^{\circ}$. On the slice it looks up $x$ in the same way. If $x$ is new, it draws $y$, writes the entry and exchanges three heads, all in under $`572\lceil(\lambda-148)/64\rceil+4\lambda+3\lambda'+5300<0.28g_0`$ gates.

The answers do not depend on the tables, so on average a step meets at most $Q2^{-148}$ entries with another word, at under $g_0/10$ gates each. By Markov's inequality these cost over $g_0/1000$ per step with probability at most $100Q2^{-148}$, and then $\mathcal{B}$ halts. It also halts if two entries share 276 bits of $y$, which has probability at most $Q^22^{-277}$. Four entries share a digest with probability at most $Q^4p^3/24$. Walks use the third array, and the next lemma bounds their cost. ∎

The difficulty with walks is that the inner blocks of a batch's columns do not say which column they belong to. Such a block takes its place from its *parent*, the older placed entry whose digest it holds as its *link*, so $\mathcal{B}$ has to search backward. Walks follow *true names*, the names that a cell holds for its place. A *hit* is the unlikely coincidence of digests that Lemma 3 bounds.

**Lemma (walks).** Take $G$ or a layout of Section 5 of the main page, with $q=0$ and $Q\le 2^{128}$. Let $`n_{\mathrm{pl}}`$ bound the number of places (nodes and blocks) in the trees of all lists that $\mathcal{B}$ decodes. Let $a$ be the price of hashing a digest, reading its head and one whole entry, and testing the entry's class, digest and number. Let $t_2$ be $`n_{\mathrm{pl}}a`$ plus the gates of decoding. Let $\mathcal{B}$ halt when a look-up meets a fourth entry with its digest, or when its walks have met more than $`410n_{\mathrm{pl}}`$ entries with another digest.

With no hit and no halt, $\mathcal{B}$ finds the placed walks below all roots. In every case it spends at most $`1640n_{\mathrm{pl}}a`$ gates on them, so walks and decoding take under $3^8t_2$. The second halt has probability at most $Q2^{-148}$, and all the halts of the sketch above, with this one, have probability below $Q2^{-141}$.

*Proof.* $\mathcal{B}$ plays Check, so it knows the verifier's transcript and list, and walks in trees only. To follow a true name, it goes down the third array's list for that digest and finds the place of each entry with that digest, of which there are at most three. The input shows the place under $G$, in wallet and history proofs, and at the nodes and first blocks of a batch.

That leaves a batch's block $x$ of class $(4,b)$ with $b>0$, whose link has class $(4,b-1)$. Places are set at the first call and never change. So the parent of $x$ is a placed entry of that class, with that digest and a smaller number in the log. With no hit there is at most one, by Lemma 3(1). So $\mathcal{B}$ looks up the link and finds the place of each such entry by recursion, which also returns the chain of parents. A name of class $(4,b)$ thus takes $`u_b\le 1+3u_{b-1}`$ look-ups, with $u_0=1$. That chain is the rest of the column, so only the last block's name is followed. A column of $\ell\le 8$ blocks takes at most $(3^{\ell}-1)/2\le 410\ell$ look-ups, and any other place takes one.

A look-up costs at most $3a$, and $a$ more for each entry with another digest, which gives $`(3+1)\cdot 410n_{\mathrm{pl}}a`$. A root takes only one look-up, which leaves room for the entry that causes a halt.

Without the halts that depend on addresses, the log and the digests looked up are independent of the tabulation, and two digests share an address with probability at most $2^{-148}$. So the walks meet on average at most $`410n_{\mathrm{pl}}Q2^{-148}`$ entries with another digest, and Markov's inequality bounds the second halt. The halts sum to at most $101Q2^{-148}+Q2^{-149}+Q2^{-384}$. ∎

### Circuit files chosen after the oracle

Theorem 1 takes its circuit files from a menu fixed independently of $f$. They must be *admissible*: (i) the protocol has an extractor that succeeds unless a challenge lands in a set $\mathrm{Bad}$ of density at most $\varepsilon$, (ii) what it extracts decodes to passing children, and (iii) none of this depends on $f$. To let the files be chosen later, we hash them on the slice, so that $\mathcal{B}$ can read them from the record like everything else. The transcript is a chain of calls, its *stages*, and the files become a further chain below the first stage.

The price is that a cell's names must now be read without knowing the files, so they are *pooled* over all shapes. This can raise the constant $k$ of (Tk), the number of digests of one class that a single entry can rule out.

We use the terms of Section 4 of the main page: a *family* $\mathfrak{F}$ of admissible files with a test for membership, the *file chain* that Name calls, its *closing cell*, whose digest is the start value, and the conditions (V1′) to (V3′).

**Theorem 2 (later files).** Let the cells, their classes, names and links, and the set $`\mathcal{X}_s`$ of points that supply further challenges be the same for all files in $\mathfrak{F}$. Assume (Tk), (Tm), (Tp) and (V1′) to (V3′). Let each answer of Name carry the kind and length of its argument beside the digest, as in Theorem 1, and let every prefix have under $b$ bits, counting the files and the start value. Then Theorem 1 holds with $\mathfrak{F}$ in place of the menu, for files that are chosen at any time.

*Proof.* $\mathcal{B}$ is as in Theorem 1, except that it answers Name on files by calling their chain. It knows the files behind each circuit digest in a list, since Name gave that digest, and takes the context of a root set, the extractor and the decoder from them. Two sets of files with one answer are a failure, like two sequences of items. We follow the proof of Theorem 1.

*The lemmas.* Lemmas 1 and 2 use only (Tk), (Tm) and (F). The new readers are still deterministic, look up only names of earlier answers, and make boundedly many look-ups, since a reader stops at lengths that add up to $b$ bits or more. So (F) holds. In Lemma 4, take the union over all strings of under $b$ bits that parse as a prefix with files in $\mathfrak{F}$ and any start value. Each fixes its $\mathrm{Bad}$ and its injection $\zeta$, neither of which depends on $f$, and $\Upsilon$ is independent of the rest of $f$ because $`\mathcal{X}_s`$ is fixed. So $\beta$ is unchanged, and under a good table every prefix that a reader can return has a set $\mathrm{Bad}$ of density at most $\varepsilon'$.

*Fixing the table.* This step does not look at the files. Calls are recorded, so Name gives equal answers to equal files, and it gives new answers to new files until a failure. $\mathsf{Chk}$ is a fixed function of the files. So the box agrees with $R_2$ until $\bot$ or a failure.

*A failure makes the record bad.* Let $Z$ be clean. Files and items get different answers, since an answer carries its kind. Suppose that two sets of files got one answer. Both chains are in $H$, and their closing cells have one class and digest, so they are equal. They then hold the same lengths and the same link, and going down both chains in step, each cell is the only match of the link above it. So the chains are equal, and the files are too. Now let $\mathsf{V}$ accept a list. Its start value came from Name, on files in $\mathfrak{F}$ whose chain is in $H$. By (V1′) the first stage names the closing cell, and in a clean record the reader of a challenge cell on $\mathsf{V}$'s chain follows the only matches. By (V2′) it reads those files, and then, as before, $\mathsf{V}$'s list, clear values and challenges. The files come before the first root, so they fix the context that $\mathcal{B}$ listed, and below the roots the reader finds $\omega$.

*The record is rarely bad, and back to single points.* The measurements are on walks from root sets, as before, and the cells of file chains lie in $`\mathcal{X}_t`$. Outside $H$, $\mathcal{B}$ still reads only $`\mathcal{X}_t`$. Both steps carry over word for word, and so does the deferred box.

*The case $q=0$.* Lemma 3 puts no limit on the number of places. With no hit, claim (3) and (V3′) place the cells of a file chain that Name called, and then the stages of $\mathsf{V}$, at places that record the files and the start value. The true names of a stage are read from its place, so they are those of its own files. Two sets of files with one answer would give two placed cells of one class and digest, against claim (1). The rest is as in Theorem 1. ∎

The files of the level above are then compiled from Name's answer, so for them (ii) must hold for every answer. The heuristic that passes from one level to the next is stated only for the tower design's own files (Section 2 of the main page), and any other set has to be judged afresh.

**Pooled layouts (sketch).** Pooling leaves $k$ small. The mode $G$ keeps $k=m=1$ for all files, where $m$ is the constant of (Tm), provided that the cell of its session id names the list's root at every height. The three lower layouts, in the notation of Section 5 of the main page, fare as follows. There $w_0,w_1,\ldots$ are the 32-byte *windows* of an input. In each, the first stage loses its fixed place, and its $w_0$ becomes the link to the closing cell.

- *Wallet proofs have $k=4$*, with one verifier program for all files. Let the file chain have four more kinds of cell, for a head, the circuit, its expansion and the lengths. Each kind is a class and gives a digest and, but for the head, a link. So $\tau=0$ still, and $`\nu<2^{-268}`$. Each of a stage's four windows names all roots, and a bottom node names each class $(2,j,4i+a)$ once.
- *Batches have $k=2$*, since the rest of their layout does not depend on the format. The only targets are the links of first blocks of lists, one for each length. We take $\tau=2^{32}$ in Lemma 3. The constant $m$ is the number of columns in a batch's trees, so we admit only formats with at most $2^{25}$.
- *History proofs have $k=2$.* Both windows of a stage name all roots. In a tree, the XOR of the indices of a node and its child narrows the child's window down to two. In binary and up to a shift, it is 0, 1, 101 for $w_0,w_1,w_2$ at odd $b$. At even $b$ it is 0, 11 or 101 for $w_0$, 111 for $w_2$, and a single bit for $w_1$ or $w_2$. Condition (Tp) needs more: the tag must hold the height $h$, so that the offsets can be read from the cell, and the stages must be linked, at places (files, $i$). Five bits of the counter's constant can hold $h$, which raises $\nu$ and $\nu_c$ by a factor $2^5$.

## 3. A cheaper bucket, by binary search

The sorted buckets of [the short tower](short-proof-tower.md) are expensive because every step swaps in a whole bucket and compares all $B$ keys. For $B\le 15$, four comparisons suffice, and the RAM's own addressing can shift the entries. Let $W=\lambda+\lambda'+K+2$ be the width of a slot, and put $u=\mu+\theta$. Lemma 6 of [the main page](graded-proof-towers.md) replaces the $B(4W+16K+20)+2u+16K$ gates that sorted buckets spend on slots and keys by

```math
2B(W+2u+64)+104K+20u+700
```

per step. For an access to an index, its count is $B(W_1+2u+64)+92K+18u+702$.

*Proof of Lemma 6.* Encode the record in sorted buckets as before, but in two arrays addressed by bucket and rank: one for the flags and keys, and one for the rest. One address in each bucket stays empty. Consider a step $V$ at the cell $x$, and exclude the event that its bucket holds $B$ other entries or another with its key.

Four probes of the key array find $`j<B`$, the number of keys below that of $x$. A probe at rank $j'$ answers whether $`j'<j`$, whether or not $x$ is present. One more probe tests rank $j$ for the key of $x$, and gives a bit $b$. Now swap a zeroed register with memory $B$ times. If $b=0$, every swap uses the empty address. Otherwise the first $j$ swaps do, and the others use ranks $B-1,\ldots,j$. This takes the entry out and closes the gap.

Clear the entry's key under the control of $b$, apply $V$, which may change $b$, and run everything backward. The probes give the same answers as before, so they are erased. Thus the circuit acts on the encoded record as $V$ acts on the record, outside the excluded event, which is what the proof of the short tower's Lemma 5 needs.

Here are the gates of the forward half. A 5-bit counter holds the complement of the rank. Adding 1 to $i$ bits takes $3i-2$ gates, so forming a 4-bit address from the counter and the constant $B$ takes at most $4+10+7+4+1=26$. Forming it and swapping in a flag and key is a *read*, of at most $u+K+31$ gates.

| Operation | Gates |
| --- | --- |
| Set the counter's top bit | 1 |
| Four probes, each a read, a comparison of $4K$ gates, both undone, and 6 gates for the result | $4(10K+2u+68)$ |
| Test rank $j$: a read and its undoing, and a test of equality | $8K+2u+63$ |
| $B$ times: add 1 to the counter (13), choose the address and undo that (38), swap with both arrays ($W+2u+8$) | $B(W+2u+59)$ |
| Clear the flag and the key | $K+1$ |

The sum is $B(W+2u+59)+49K+10u+337$, and twice that is below the count for a step. An access to an index does the forward half at the width $W_1$, takes $B$ off the counter (at most 34 gates) and undoes the first two rows. That makes $B(W_1+2u+59)+89K+18u+644$, which leaves room for the control bit $a$ of Section 1. ∎

[Built gate by gate](../../code/recursion/graded-proof-towers-proofs/chain_circuit.py) and run on basis states, the circuits for a step and for an index access behave as described, at 11 settings.

At the widths of $G$, with $K=139$ and $B=12$, the circuit has 60,788 gates, where the formula for sorted buckets gives 109,800. A bucket takes $16(K+1)+(B+1)(W-K-1)$ qubits. If we also tabulate in longer chunks, of up to $\mu+18$ bits, a whole step becomes about half a bit cheaper. [We compute](../../code/recursion/graded-proof-towers/tables.py) these values of $\log_2s$, rounded up, at $\mu=66$ and $\rho=2^{-146}$, on $2^{\mu+30}$ qubits. Those for sorted buckets follow Section 3 of [the short tower's supplement](short-proof-tower-recording.md).

| Level | Hash only: sorted buckets | Hash only: binary search | Cipher: sorted buckets | Cipher: binary search |
| --- | --- | --- | --- | --- |
| Top or seal | 17.48 | 16.94 | 17.73 | 17.18 |
| Batch | 17.32 | 16.79 | 18.42 | 17.95 |
| Wallet proof | 18.00 | 17.44 | 19.10 | 18.57 |

In the main page's nested bound, the table of the last level is held to $2^{\mu+24}$ qubits, with $\mu\le 79$.

## 4. Honest provers: aborts and retries

An *attempt* is one run of the prover. In a round it *grinds*: it searches for a nonce that makes some bits of the hash vanish, and the same hash gives the round's challenge. To bound honest work, rule R4 of [the main page](graded-proof-towers.md) stops an attempt at four times its mean number of calls. A few challenges are also unusable. So honest provers sometimes abort. The box allows for this by letting the attacker abort any Make, and the bounds on hiding pay the probability $`P_{\mathrm{ab}}`$ that a real one aborts.

### Aborts that an attacker cannot steer

A low average rate is not enough, because the attacker influences what is proved. Suppose that a deterministic prover aborts on one input in a million. An attacker who can vary the input tries about a million, and submits one on which the prover aborts every time.

Fresh randomness should cure this, if it reaches all the calls that matter. But by the time the attacker picks the input, it has already queried $f$ in superposition. We avoid reasoning about those queries by proving a property of $f$ itself, which holds for all inputs at once. The closest earlier work is that of [Devevey et al.](https://eprint.iacr.org/2023/245), who analyze signing loops that end for almost all oracles but not for all, and bound their length for each message and key.

Call a hash call *rooted* if it holds 256 bits of raw fresh randomness, or 256 bits of a rooted call's output. The bits must fill one of the at most eight aligned positions of its input, up to a bijection fixed beforehand. Calls at equal points count once.

**Lemma 10 (attempts).** Let an attempt of $\mathsf{P}$ have arguments of at most $2^{34}$ bits and make at most $2^{33}$ calls. Let $y\in[0,1]$ be a function of the attempt, such as the indicator of an abort, or the number of calls divided by their cap. Suppose that, for all arguments, $y$ has mean at most $\alpha$ when rooted calls get fresh values, whatever table answers the other calls. Put $\alpha'=\alpha+2^{-68}$. Then for all $f$ but a share $2^{-2^{40}}$, and for all arguments, the mean of $y$ over the prover's randomness is at most $\frac{9}{8}\alpha'$.

*Proof.* Fix the arguments, and imagine running $j=2^{119}$ attempts in turn, revealing $f$ as it is called. They reveal at most $2^{152}$ cells. A rooted call meets one of the cells older than its 256 bits with probability at most $2^{155}p$, which makes $2^{-68}$ over the calls of an attempt. So, given the past, $y$ has mean at most $\alpha'$. By Chernoff's bound, $\sum y\ge\frac{17}{16}j\alpha'$ has probability below $\mathrm{e}^{-2^{41}}$. But for any fixed $f$ under which the mean is above $\frac{9}{8}\alpha'$, the same event has probability above 1/2. So such $f$ have a share below $2\mathrm{e}^{-2^{41}}$, and a union bound over the arguments finishes the proof. ∎

The number of queries does not appear. Outside the exceptional $f$, a game with $m'$ Makes of up to $j$ attempts each, every attempt on randomness drawn afresh once its arguments are fixed, has

```math
P_{\mathrm{ab}}\le m'\left(\tfrac{9}{8}\alpha'\right)^j.
```

Theorem 1 of [the short tower](short-proof-tower.md) compares an event's probabilities against $\mathcal{A}$ and $\mathcal{B}$. It bounds $`\sqrt{P_{\mathcal{A}}}`$ by small terms plus $`\sqrt{P_{\mathcal{B}}+\Phi^{\prime 2}}`$, and likewise with the two swapped. Both bounds now hold for boxes that never abort, with $`P_{\mathrm{ab}}`$ added to the sum under that square root: apply them to "event and no abort" and to "event or abort".

A wallet proof is easy to root, because its columns are salted and everything else is hashed from them. Its *masks* are the random values that hide the witness, and its *squeezes* are the calls that draw further challenges from a stage's digest.

**Lemma (rooted wallet proof).** Take the wallet proof's layout from Section 5 of the main page. Let the salt stand at the start of each column's first block (Part 5 of [the supplement on masked proofs](../zero-knowledge/masked-proof-hiding-completeness.md)), and let all roots be absorbed before the first challenge (Section 9 of [the inner protocols](../short-proofs/tower-inner-protocols.md)). If the masks, which include the salts, are raw fresh randomness, then all blocks, nodes and squeezes are rooted, as are all stages from the first root on. So when rooted calls get fresh values, all challenges and grinding bits are uniform and independent, whatever table answers the other calls. If the column key, which the prover sends first, is also raw fresh randomness and fills a window of stage 0, then all calls are rooted.

*Proof.* The window $w_0$ of a first block is 256 bits of salt. That of a later block or a node is the digest of a block or node below it. The stage that takes the first root holds it in a window. Each later stage holds the digest of the stage before in $w_0$, at every nonce, and a squeeze holds the digest of its stage. Now use induction. Stages and squeezes differ in number, nonce or kind, so they are distinct points, and digest, challenges and grinding bits are disjoint parts of the output. ∎

The same induction covers tops and batches. In a top, count positions from the end of the 8-byte tag, so that cv and a node's children are aligned, and let 32 raw random bytes, fresh for each attempt, fill an aligned position of the session id's input. The first step and all first blocks hold the session id, and every later step or block, and every node above the columns, holds the digest of an earlier one. So all of these are rooted. In a batch, let 32 such bytes fill a window of one first block of the first tree. Then the rest of that column is rooted, and so are the nodes above it, the first stage, which holds the root, and all later stages and squeezes. The calls that give challenges are distinct points, in a top by their tags and nonces, and in a batch by their kinds, nonces, links and squeeze numbers, where the proof of Lemma 10 pays for a repeated digest. So if the digest, the challenges and the grinding bits are disjoint parts of the output, then here too, when rooted calls get fresh values, all challenges and grinding bits are uniform and independent, whatever table answers the other calls.

An attempt with no fresh randomness can repeat its abort. Section 4 of [the page on completeness](../systems/honest-prover-completeness.md) treats such provers, the basic history prover among them, and shows how to salt them. Theorem 2(c) there extends Lemma 10 to salts of 120 bits.

### The abort rates

It remains to find $\alpha$. R4's stop is rare because much of a prover's work is fixed. If it makes $c_1$ calls to build its trees, the factor of four leaves $3c_1$ calls of slack, which the nonce searches have to use up on top of their own allowance.

**Lemma (stop).** Let an attempt make $c_1$ calls besides its nonce searches. Let search $i$ have $w_i$ grinding bits, and let each try be one call that passes with probability at least $1/m_i$, given the past. Read R4's stop as ending the attempt once its calls pass $4(c_1+\sum 2^{w_i})$.

(a) For $`0<x<1/\max m_i`$, the stop has probability at most

```math
\mathrm{e}^{-3xc_1}\prod_i\frac{\mathrm{e}^{-4x2^{w_i}}}{1-xm_i}.
```

(b) If $m_i=2^{w_i}\le 2^w$ for all $i$, it has probability at most $\exp(-2.94c_1/2^w)$, even if the allowance $4\cdot 2^{w_i}$ is granted only when search $i$ starts.

*Proof.* Let search $i$ take $y_i$ tries. A stop needs $\sum(y_i-4\cdot 2^{w_i})>3c_1$. Given the past, $y_i$ is dominated by a geometric variable of mean $m_i$, so $`\mathbb{E}\,\mathrm{e}^{xy_i}\le 1/(m_i(\mathrm{e}^{-x}-1)+1)\le 1/(1-xm_i)`$. Markov's inequality gives (a). For (b), put $x=0.98/2^w$. As $\mathrm{e}^{-4u}\le 1-u$ on $[0,0.98]$, the products $`\prod_{i\le j}\exp(x(y_i-4\cdot 2^{w_i}))`$ form a supermartingale that starts at 1, and the maximal inequality applies. ∎

Other pages bound the remaining ways to abort, at nearby parameters. We assume that their list is complete and that their bounds carry over.

**Assumption (coin tests).** Take the shapes of Section 8 of the main page, and children that pass $\mathsf{Chk}$. An attempt aborts only by R4's stop, by a search that exhausts its nonces, or by a test on challenges (condition (R3) of [the page on completeness](../systems/honest-prover-completeness.md)). Tops and batches take the least nonce whose grinding bits vanish. On uniform answers, the following hold.

1. A wallet follows the nonce rule of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md), which skips answers whose challenges fail certain tests, and the shares in the proof of Lemma 6 there apply. So, of the answers whose grinding bits vanish, a share below $2^{-15}$ fails. The exception is the round of that page's test (N2), where the failing share $\theta$ has mean at most $2^{-31.3}$.
2. In a top, failed tests and exhausted searches have probability below $2^{-86}$. (Proposition 9 of the same page has $2^{-87}$ at its formats.)
3. In a batch, failed tests have probability at most $48\cdot 2^{-64}+3157\cdot 2^{-128}$ (Section 3 of the page on completeness), and exhausted searches at most $2^{-83}$.

Under this assumption, [we compute](../../code/recursion/graded-proof-towers-proofs/stop_rates.py) the following rates.

*Wallet proofs.* The two shapes have 53,248 and 55,296 columns of ten blocks or more (Section 5 of [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md)), so $c_1$ is at least ten times the number of columns. The searches are those of Appendix A of [the inner protocols](../short-proofs/tower-inner-protocols.md), with four more bits each: there are 2, 30, 15, 27 and 1 searches of 9, 10, 11, 12 and 17 bits. One more, for the opened points, takes 17 bits in the first shape and 15 in the second. By Markov's inequality, $\theta\le 1/2$ except with probability $`2\cdot 2^{-31.3}<2^{-30.2}`$. So put $m_i=2^{w_i+2}$ in the round of (N2), which is one of 11 bits, and $m_i=2^{w_i}/(1-2^{-15})$ elsewhere. Part (a) at $x=0.93\cdot 2^{-17}$ bounds the stop by $2^{-24.5}$, and exhausted searches add under $2^{-360}$, so $`\alpha<2^{-24}`$. A finer count in Section 3 of the page on completeness gives $2^{-28.1}$ for wallet proofs under a seal.

*Batches.* The first tree has $2^{21}$ columns of eight blocks, and $w=20$. Part (b) bounds the stop by $2^{-67.8}$, so the tests on challenges dominate and $`\alpha<2^{-58.4}`$.

*Tops.* In each format the first tree has at least $2^w$ columns of seven blocks, where $w$ runs from 20 to 22. Part (b) gives $`\alpha<2^{-29}`$.

Where a bound pays $`P_{\mathrm{ab}}`$ for tops, one attempt is too few. Fifty years, or $2^{24.3}$ blocks, with 32 attempts at a top in each block (the *closes* of Section 6) hold at most $2^{29.3}$ Makes of a top. Over these the tops' term is about 1 for one attempt each, and below $2^{-57}$ for three. With one batch to a top, the batches' term is below $2^{-28}$ for one attempt and $2^{-145}$ for three.

For wallet proofs we go on with $\alpha=2^{-21}$, which leaves a margin of three bits.

### Numbered retries

Even $2^{-21}$ is too much for Theorem 3, which says that wallet proofs hide their witnesses. That theorem allows one attempt for given arguments, so its abort term reaches 1 after about two million proofs.

Retrying takes some care. The masks are hashed from a seed, fresh system randomness and a digest of the arguments, and the theorem asks only that one of the first two be hidden. With a hidden seed, then, the generator may be cloned or stuck, and under a stuck one a plain retry would repeat its abort. The remedy is to count the attempt's number among the arguments. The theorem already pays for the attacker's finding a hidden word, and after that step of its proof each numbered attempt has randomness of its own, so Lemma 10 applies. With six attempts, the sketch below brings the abort term down to $m'2^{-124}$, plus the probability of a collision of the digests.

The sketch adapts the five *hops* of the hiding proof (Section 2 of the main page). There Make returns only a *handle*, and the proof appears when the game calls Show on it. Hop (0) delays the prover until Show. Hop (1) gives its secret calls fresh values, and hop (2) drops the entries that are never shown. Hop (3) simulates the proof and *plants* the opened blocks in the record, and hop (4) tests that the planted cells and their digests are new. A hop costs $(d,h)$ if it turns a probability $P$ into $P'$ with $\sqrt{P}\le d+\sqrt{P'+h}$.

*Proof sketch of Theorem 3 with numbered attempts.* Makes with equal arguments share a handle and one run of the prover. Halt first at a collision of the digests of arguments, so that the attempts of one wallet have distinct mask calls. Let $m'$ and $c$ count all real attempts, unshown ones too. A *band* is the set of points that hold one of the hidden words. Take the hop on bands first, while $f$ is still exact, and pass to the look-up run after it: $\mathsf{P}$ alone reads a second function on the bands. A step differs if its point or its least preimage lies in a band, or if its point is a value of the second function. That value is either one that $\mathsf{P}$ read, as in the proof of Theorem 3, or one of the others, which are uniform and unread. The bands hold a share $m'p$ of the $\nu N$ points of the slice, so the latter has probability at most $m'p\nu$, where $`\nu<2^{-269}`$ by Section 5 of the main page. Hence a step differs with probability $p'\le m'p(1+2^{-268})$, and the theorem's sums still fit.

Now each attempt has randomness of its own, whichever word is hidden. First blocks hold salts, the first stage holds words of the key, and every other call holds a digest of such calls, so all are rooted, by Lemma (rooted wallet proof). By Lemma 10, at $\alpha=2^{-21}$, six attempts all fail with probability at most $`(\frac{9}{8}\alpha')^6<2^{-124.9}`$, for all $f$ but a share $2^{-2^{40}}$, and hop (0) pays for both with $m'2^{-124}$. Failed attempts are never shown. Hop (2) drops their blocks and they plant nothing, and $\mathcal{B}$ can replay their stops because these depend only on challenges and grinding bits, by the theorem's hypothesis (Z) of zero knowledge. ∎

## 5. Why a proof is not its own ticket

A ticket is extra work, and its *price* is, roughly, a lower bound on the steps that a quantum attacker spends on it. Yet a top already commits to large Merkle trees, whose columns are hashed starting from the *session id*, a digest of the circuit files, the list and a salt. By the formula for trees, the first of these would have [a price](../../code/recursion/graded-proof-towers/ticket_prices.py) of $2^{22.1}$ to $2^{26.2}$, depending on the format. The *relay tree* that [the main page](graded-proof-towers.md) adds as a ticket has only $2^{20.4}$. But a top's own trees do not limit the number of tests, because one set of trees serves for many strings.

**Example.** $\mathcal{A}$ builds its trees once, on all-zero codewords. Then it changes one message, grinds the later rounds again by Grover search, and opens the same trees at the new points. Even if it redoes every round, [the searches take](../../code/recursion/graded-proof-towers-proofs/load_counts.out) $2^{13}$ to $2^{14}$ iterations in all. Each string so made passes every hash test, so $\mathcal{B}$ spends about $2^{36}$ gates to reject it. Allowing one test per session id is no cure. Each node would still make a test of its own, and an outsider could use up an honest prover's id.

A relay tree grows from a digest of the whole string, so every change to the string needs a new one.

## 6. Loads and counts

Section 8 of [the main page](graded-proof-towers.md) nests the reductions, and bounds the probability that a quantum attacker creates value (against *supply integrity*) or steals. A bound's *bits* are $\log_2$ of the attacker's budget, in Keccak calls, at which it reaches 1. They depend on the price $g$, and on whether the attacker calls only the hash or also the cipher inside it. Against callers of the cipher, $\mathcal{B}$ pays either $e=g$ or the cost of the *counted circuits* of Section 7. The least figure over these cases is the *low end*. Honest work counts too, and leaves an *idle bound* even when the attacker does next to nothing.

This section gives the loads behind those figures, and three assumptions on which they rest.

### The loads

A *close* is one attempt at a block proof, which is a top with its batches or a seal. For each kind of work [we count](../../code/recursion/graded-proof-towers-proofs/load_counts.py) the hash calls and the other gates, from the sizes of the protocols. [Our bounds charge](../../code/recursion/graded-proof-towers/ladder.py) each count with a margin of 0.3 bit, rounded up. The table gives $\log_2$ of both. Calls marked † are means. R4 stops an attempt only at four times its mean, so the bounds multiply these charges by four. The rows per payment are for closes of 500 or 6,000 payments.

| Work | Calls: counted, charged | Gates: counted, charged |
| --- | --- | --- |
| Close: a top of 500 payments | 23.93, 24.3† | 43.45, 43.8 |
| Close: a top of 6,000 payments | 25.54, 25.9† | 45.23, 45.6 |
| Close: batches, per payment | 16.10, 16.4† | 37.90, 38.2 |
| Close: a seal, per payment | 16.32, 16.7† | 37.49, 37.8 |
| Close: redone rounds of wallet proofs, per payment | 22.33, 22.7 | |
| Make a top's tickets, at their caps | 23.36, 23.7 | |
| Make a wallet proof | 20.04, 20.4† | 39.22, 39.6 |
| Make a history proof, at R4's stop | 27.75, 28.1 | 44.97, 45.3 |
| Test a relayed top or seal | 14.86, 15.2 | 36.05, 36.4 |
| Test all the proofs under a header | 18.20, 18.5 | 40.75, 41.1 |
| Test a batch | 13.88, 14.2 | 34.09, 34.4 |
| Test a payment's two wallet proofs | 10.49, 10.8 | 32.70, 33.0 |
| Decode a batch | | 44.37, 44.7 |
| Decode a block's tops | | 47.10, 47.4 |
| Decode a block's seals | | 49.66, 50.0 |
| Decode one top or seal | | 47.28, 47.6 |
| Decode a wallet proof | | 39.88, 40.2 |
| Decode a history proof | | 43.68, 44.0 |

We charge for proving each payment 32 times, with a full history proof each time, and for remaking a top's tickets 64 times per block. The last five rounds of a wallet proof read only public data, and a block prover may redo them. The nonce rule of [the page on masked proofs](../zero-knowledge/masked-proof-hiding.md) caps each of these ten searches at $2^{w+8}$ nonces, where $w=11$, and we charge that many calls. Supply integrity decodes one wallet proof and one history proof for each payment, and theft decodes a single payment.

At the short tower's sizes the count gives $2^{19.29}$ and $2^{19.23}$ calls for the two wallet proofs, and [our prover](../../code/shared/wallet-proof/tests.out) makes $2^{19.36}$ and $2^{19.31}$ on average, well within the margin.

**Sizes.** We take the protocols from [the inner protocols](../short-proofs/tower-inner-protocols.md) and [the seal](masked-wallet-aggregation.md), and, for the wallet and history proofs, from [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md). Tops use the levels in Appendix A of [folded openings](../short-proofs/folded-tower-openings.md), but with rows lengthened by a factor of $16/14$, which exhausts the room a top has for a larger batch verifier. ([Our graded files](../../code/short-proofs/graded-tower-seal/proofs/graded.txt) overshoot that by under 4%.) The graded batch has rows of $25\cdot 2^{15}$ symbols. Its columns number $2^{21}$, $2^{19}$, $2^{17}$ and $2^{16}$, and it opens 228, 72, 48 and 32 of them. The batch's folds grind 18 bits and [its points 20 at most](../../code/recursion/graded-proof-towers-proofs/levels.py).

**Gates.** $\mathcal{B}$ may compute the provers' messages by any algorithm, and accordingly [we count circuits](../../code/recursion/graded-proof-towers-proofs/gates.py) of NOT, CNOT and Toffoli gates with fixed wiring. With Karatsuba's method applied down a tower of quadratic extensions, multiplying in $\mathrm{GF}(2^{128})$ uses 14,285 gates, multiplying by an element of $\mathrm{GF}(2^{32})$ uses 5,780, and multiplying within $\mathrm{GF}(2^{32})$ uses 1,445. Tests do without subfields and multiply in the polynomial basis in 10,425 gates. Additive FFTs encode the rows. A sumcheck on bits runs its first rounds the way [Bagad, Dao, Domb and Thaler](https://eprint.iacr.org/2025/1117) do, adding up weights under products of bits, and moves to the field once the tables are short. Most of a batch's gates go to the 24 layers of Keccak.

Some of the work is proportional to the number of terms in the circuit files, so we cap those.

**Assumption (program sizes).** The programs that verify a payment's two wallet proofs have at most 360,000 and 290,000 terms (views, multiples and products), a view takes on average no more gates than a product, and the stages of a batch or seal open at most 20,000 factors. The constraints that join the blocks of a wallet circuit have at most $2^{19}$ terms. In a top's program a term reads a word through a view (Section 2 of [the page on machine checks](../systems/proof-tower-machine-checks.md)). There are at most $2^{23}$ terms, of which $2^{19}$ have a coefficient other than 1, at most $2^{20}$ pairs of a form and its role in a slot, $2^{20}$ pairs of a word and a view, which read $2^{26}$ bits in all, and $2^{11}$ pairs of a view and a place within a call. A form over $\mathrm{GF}(2^{64})$ in the history proof has at most $2^8$ bits.

[A script](../../code/recursion/graded-proof-towers-proofs/program_sizes.py) reads the sizes of the wallet circuits, their verifiers and the top's program from our circuit files, and all are below these caps. The two verifiers have about 244,000 and 229,000 terms in [the graded files](../../code/short-proofs/graded-tower-seal/proofs/sizes.out), and 229,000 and 206,000 in the short tower's. The graded batch opens [16,044 factors](../../code/short-proofs/graded-tower-seal/proofs/files.out). The tests of tops, seals and wallet proofs depend on the caps most, and Section 8 of the main page shows what larger loads would cost.

**Limits on a block.** An attacker may pack a block to make decoding as expensive as it can. We let a block of $2^{21}$ bytes hold at most 13,443 payments and 27 block proofs, as it must if a payment takes at least 156 bytes and a block proof at least 75,000. The verifier insists on the least format with room for a top's list: one batch serves up to 512 payments, and $2^j$ batches up to $768\cdot 2^j$ for $j\ge 1$. When each payment has two items, 27 tops therefore name at most [$32+2\cdot 2+24=60$ batches](../../code/recursion/graded-proof-towers-proofs/decoder_counts.py). We charge for 96, which we take as the limit if payments may have other numbers of items. The row for decoding a block's tops is counted on the formats that two-item payments allow. For supply integrity we charge for decoding a full block at every height, with the costliest mix of formats.

### A fast decoder

A prover commits to a table whose rows should be Reed–Solomon codewords. From the record, $\mathcal{B}$ gets some of its columns, the *found* ones. The others are *erased*, and a few of the found columns may be wrong. $\mathcal{B}$ has to recover the rows, and speed matters, because it decodes every proof on the chain.

The method is syndrome decoding, with additive FFTs for the long sums and the interpolation. The errors of all rows lie in the same few columns, so we mix the rows at random and locate the errors once, in the mixture. Its *syndromes* $s_0,s_1,\ldots$ are weighted sums that vanish on codewords. If only the point $x$ is wrong, they have the form $s_i=c(x+\beta)^i$, with a fixed shift $\beta$, and the ratio $s_1/s_0$ gives $x$ away. With $e$ wrong points they are a sum of $e$ geometric sequences, which the Berlekamp–Massey algorithm separates from $2e$ terms.

The mixing weights must be fresh. An attacker who knew them could change one column in a way that cancels in the mixture, and the decoder would refuse.

In this subsection letters are local, and $e$ counts errors. As in Section 2 of [the inner protocols](../short-proofs/tower-inner-protocols.md), $`F=\mathbb{F}_2(\mathsf{x})`$ has $2^{128}$ elements and a Cantor basis $\beta_0,\beta_1,\ldots$, and point number $a$ is $\omega(a)=\sum a_i\beta_i$, over the bits of $a$. The polynomial $\sigma_j$ vanishes on the first $2^j$ points and has derivative 1. Polynomials are written in the basis $X_i$ of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), where $X_i$ is the product of the $\sigma_j$ over the bits of $i$. They also decode erasures in this basis, in $O(n\log n)$ field operations for codes whose length $n$ is the size of the field.

The table $U$ has $w$ rows $U_i$ over $F$, on some of the first $2^D$ points, with $D\le 32$. Rows over a subfield $B$ that holds the points are first packed, $[F:B]$ at a time, using the powers of $\mathsf{x}$. Polynomials *fit* $U$ at a point if they take its values there, and packing preserves this. The decoder gets a set $Y$ of $k+2e$ points inside a coset $\mathcal{W}$ of the first $M=2^d$ points, with $d\le D$. Let $k\le K=2^{\kappa}\le M$, and put $\beta=\beta_D$.

1. Compute $`Z=\prod_{x\in\mathcal{W}\setminus Y}(X+x)`$.
2. Mix the rows into one word $\mathsf{u}$, with fresh uniform weights.
3. Compute $`s_i=\sum_{x\in Y}\mathsf{u}(x)Z(x)(x+\beta)^i`$ for $`i<2e`$.
4. By Berlekamp–Massey, find the monic characteristic polynomial $\Lambda$ of a shortest recurrence for the $s_i$. Refuse unless $\deg\Lambda\le e$ and $`Y'=\{x\in Y:\Lambda(x+\beta)=0\}`$ has $\deg\Lambda$ points.
5. Put $Z'=Z\cdot\Lambda(X+\beta)$. For each row, interpolate $Z'U_i$ on $\mathcal{W}$, and refuse unless the degree is below $k+\deg Z'$. Divide by $Z'$ on a coset of $K$ points in $\mathcal{W}+\beta$.

[A C program](../../code/recursion/graded-proof-towers-proofs/locator.c) tests the method on random errors, at lengths up to $2^{21}$. [An extractor](../../code/shared/wallet-proof/batch) runs it on accepted batches of the short tower whose prover committed 7,175 false columns, with columns erased and errors planted up to the bounds at every level. It recovers all 1,024 slots, and refuses one error more or an error built for known weights. The lemma says that the decoder is correct and fast, and that it can serve as the extractor of our proofs.

**Lemma (decoder).** (a) If $w$ polynomials of degree below $k$ fit $U$ on all but $e$ points of $Y$, then the decoder either returns them or refuses. It refuses with probability at most $e/|F|$ over its own randomness.

(b) On every input, it returns rows in the basis $X_i$ or refuses, within this many products:

```math
M\left(\tfrac{3}{4}d(d+1)+\tfrac{7}{2}d+w+6\right)+w\left(M\left(\tfrac{d}{2}+2\right)+K(\kappa+1)\right)+2e^2+520e+256.
```

In (c) and (d), let columns be found or erased, and let the verifier reject erased ones. The extractor may now refuse, with the probability in (a) for each decoding.

(c) Take Theorem 1 of [the page on folded openings](../short-proofs/folded-tower-openings.md). There an opening has levels of its own, each of which folds a table $R$ times into one row $g$ and hands that to the next level, and the analysis allows a slack of $j$ points per fold. The theorem holds, with the same densities of bad challenges, if at each level the extractor decodes with $e=Rj$, taking for $Y$ any $k+2e$ found points that $g$ fits. For points and fields as above, the hypothesis of (a) holds there, on accepted transcripts with no bad challenge. Given the columns, and $g$ in the basis $X_i$, finding these points takes at most $2^D(D/2+2^R)$ products.

(d) Take Theorem 1 of the inner protocols, on the wallet proof, whose *response* is a combination of the rows with polynomial multipliers of degree at most $r_0$. The theorem holds with the same densities if the extractor decodes with $e=r_0$, taking for $Y$ any $k+2e$ found points that the response fits. Again the hypothesis of (a) holds there.

*Proof.* (a) Put $`Z_Y=\prod_{x\in Y}(X+x)`$. The product $ZZ_Y$ is $\sigma_d$ plus a constant, so its derivative is 1. Hence on $Y$, $Z$ is the inverse of the derivative of $Z_Y$, and Lagrange's formula gives $`\sum_{x\in Y}h(x)Z(x)=0`$ whenever $\deg h\le|Y|-2$. So the true rows drop out of the syndromes, which leaves $s_i=\sum c_x(x+\beta)^i$ with $c_x\ne 0$, over the at most $e$ points where $\mathsf{u}$ differs from the mixture of the true rows. As $\mathcal{W}+\beta$ misses both 0 and $\mathcal{W}$, the $x+\beta$ are distinct and nonzero. So $2e$ terms fix $\Lambda$, and $Y'$ is this set of points.

An interpolant that passes step 5 vanishes where $Z'$ does, so it is $Z'$ times a polynomial of degree below $k$ that fits on $Y\setminus Y'$. Since $Y'$ holds only wrong columns, this polynomial meets the true one on at least $k+e$ points, and they are equal. A wrong column stays out of $Y'$ with probability $1/|F|$. If none does, all rows pass, as $k+\deg Z'\le M$.

(b) On the two halves of a coset of $2^j$ points, $`\sigma_{j-1}`$ takes two values that differ by 1. So $2^{j-1}$ products reduce $`h_0+\sigma_{j-1}h_1`$ to both halves, and a *transform* (evaluation in the basis $X_i$, its inverse or its transpose) takes $j2^{j-1}$. The $\sigma_j$ lie in $`\mathbb{F}_2[X]`$, so changing between the $X_i$ and monomials takes only additions.

Build $Z$ up the tree of cosets. At size $2^j$ the product is either $\sigma_j$ plus a constant, or has degree below $2^j$ and takes three transforms and $2^j$ products. The sum is $M(\frac{3}{4}d(d+1)+d)$. Four transforms of length $M$ evaluate $Z$ and $\Lambda$ on $\mathcal{W}$ and $\mathcal{W}+\beta$, and a transposed one on $\mathcal{W}+\beta$ gives the $s_i$. The word $\mathsf{u}Z$ takes $(w+1)M$ products, the values of $Z'$ take $2M$, and their inverses $3M+256$. Step $i$ of Berlekamp–Massey takes as many as the present and previous lengths of the recurrence, which sum to at most $i$, and at most 260 more, including an inversion. A row takes $M$ to multiply by $Z'$, a transform of length $M$, under $M$ to reduce to $K$ points, $K$ to divide, and two transforms of length $K$.

(c) Read erased columns as zero, and call $g$ valid only if it fits on $A$ found points, where $A\ge k+2Rj$ is that page's threshold. If it fits on fewer, call a tuple of opened points bad when they all lie among those. The density is unchanged, and any other tuple holds an erased column or gives a false equation. The rest of the proof stands. By Lemma 2 there, the table fits all but $Rj$ of the points that a valid $g$ fits. To find the points, evaluate $g$ by one transform and fold each column in under $2^R$ products.

(d) In general the response shows only that the rows are fractions $\varphi_i=P_i/\Delta$, with a common denominator of degree at most $r_0$. We show that the later rounds force them to be polynomials. Use Theorem 2 of [the page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md), with the found points as its $\mathcal{D}'$. Let its reading map return the $\varphi_i$ if all are polynomials of degree below $k$, and no witness otherwise. In the first case, keep the old bad sets.

In the second, write $`\varphi_i=\sum_{j<16}X_j\varphi_{i,j}(\sigma_4)`$. Some $`\varphi_{i,j}`$ has a nonzero class in $F(T)$ modulo $`F[T]_{<k/16}`$. The protocol $\Pi_0$ in Section 4 of the inner protocols ends with a polynomial $h$ of degree below $k/16$, which should equal $`h^{*}=\sum y'_iy''_j\varphi_{i,j}`$. The class of $`h^{*}`$ arises from the vector of all classes in steps. Packing eight rows by $1,\mathsf{x},\ldots,\mathsf{x}^7$, a basis of $F$ over the rows' field $B$, is injective on classes from $B(T)$. The last five rounds of that protocol's step 3 and the last two of its step 4 each fold a digit by Lagrange polynomials, of at most half the round's degree, and the challenge $b$ enters with degree 2. A nonzero vector turns to zero at no more challenges than this degree. Call these bad, and nothing else in $\Pi_0$. Outside them $`h\ne h^{*}`$, and Theorem 3 on polynomial multipliers applies as before.

So on an accepted transcript with no bad challenge, the $\varphi_i$ are polynomials and give a witness. The response fits on at least $k+3r_0$ found points, and the $\varphi_i$ fit on all of these but the at most $r_0$ roots of $\Delta$. ∎

Part (a) extends Lemma S1 of [the seal's supplement](masked-wallet-aggregation-layouts.md) to sets $Y$ that hold the point 0, and Theorem 2 of [the page on the seal](masked-wallet-aggregation.md) gives its hypothesis at the seal's levels. So $\mathcal{B}$ may run this decoder, and count refusals among the failures of Theorem 1. They are rare. A wallet proof has $e\le 2^8$, the values of $e$ in a batch, top or seal sum to at most $2^{17}$, and history proofs have $j=0$ and so $e=0$. Over fifty years, or $2^{24.3}$ full blocks, refusals add [less than $2^{-79}$](../../code/recursion/graded-proof-towers-proofs/decoder_counts.py).

### What decoding costs

At [the sizes of a batch](../../code/recursion/graded-proof-towers-proofs/decoder_counts.py), with $2^{21}$ points, 32 packed rows and up to 14,364 errors in its first level, parts (b) and (c) put the count at $2^{31.8}$ products. The extractor [counts](../../code/shared/wallet-proof/batch/extract.out) $2^{31.4}$ when the bounds are those of the short tower, and $2^{31.6}$ when the first level has twice as many errors and the second has 8,192. The table's "Decode" rows convert products to gates by pricing each one according to the fields of its factors. The products that build $Z$ lie in $B$, and each product in a transform has one factor in $B$. A valid row fits $A$ of the $n$ points. Hence we let $\mathcal{W}$ be the fullest coset of size $M$, where $M$ is the smallest size with $A\ge(k+2e)\lceil n/M\rceil$. The counts take in the removal of the salts, the folding of every column or the application of the multipliers to it, and one look-up of $2^{14.5}$ gates at each node and block of the trees (Lemma 5 of [the short tower](short-proof-tower.md)). All of this is independent of the record. With these prices, the extractor's $2^{31.4}$ products correspond to $2^{43.6}$ gates, and for the short tower's batch we count $2^{44.02}$. The history proof has $e=0$. Over its field of $2^{192}$ elements, which contains $B$ too, steps 1 and 5 apply without change. [An extractor](../../code/sets/pruned-epoch-nonspend/child/decode_times.out) run on a full history proof performs $2^{31.4}$ products in $\mathrm{GF}(2^{64})$. By Karatsuba's method as above, each product costs 4,591 gates, for $2^{43.5}$ gates altogether. The table has $2^{43.68}$.

### Testing a wallet proof in one pass

If wallet proofs do not also carry tickets, an attacker who sends them spends only one gate per bit, while $\mathcal{B}$ bears the cost of the test. A payment's two wallet proofs have at least $2^{20.2}$ bits (rule R1), and the table of loads accordingly charges $2^{12.8}$ gates and $2^{-9.4}$ calls per bit. This load sets the bound on theft: whenever the load doubles, the bound loses a bit or so.

The count is for one pass over the verifier's program, while nodes make two. The reduction can skip the second, which only recomputes what the first has found.

A *program* $P$ (Section 2 of [the page on the seal](masked-wallet-aggregation.md)) keeps the inputs of its Keccak-f calls in 64-bit lanes $\mathrm{In}$, and their outputs in $\mathrm{Out}$. Further lanes of $\mathrm{In}$ hold *hints*, such as inverses. Its constraints are on lanes and *wires*. A wire is a public word, a *view* that reads lanes, or a *sum* of a constant and of multiples and products of earlier wires. A node's first pass starts with zero lanes and runs a list of *ops*, which fill the lanes from the proof and make the calls. It then evaluates the wires in order and sets the hints, and it may refuse. The second pass, $`\mathsf{C}_P`$, takes the final $\mathrm{In}$, makes all calls and evaluates all wires anew, and tests the constraints (Section S5 of [the seal's supplement](masked-wallet-aggregation-layouts.md)).

The *one-pass test* runs the first pass, and tests the constraints on its wires and final lanes. Call a program with its ops *single* if the following hold.

- (O1) Each call is made once, and no later op, not even a swap, can write one of its input or output lanes.
- (O2) Each hint is set once, and no wire evaluated before then reads its lanes.
- (O3) Wires and constraints read only the lanes of calls and hints.

**Lemma (one pass).** If the program is single, then for every function in place of Keccak-f and every string, the two tests give the same verdict and call the same points.

*Proof.* A refusal in the first pass is common to both tests. Hints have lanes of their own, so by (O1) each call is made on its final input. So both passes call the same points and have the same $\mathrm{Out}$. Now use induction on the fixed list of wires. By (O3), a view reads only $\mathrm{Out}$, the inputs of calls, which are final because the ops precede the wires, and hints, which are final by (O2). A public word is the same in both passes, and a sum reads earlier wires. So wires and lanes agree, and so do all constraints. ∎

The two tests thus give $\mathcal{G}$ the same view and the record the same entries.

**Assumption (single programs).** The wallet proofs' programs in the menu of circuit files are single.

This is a finite, [mechanical check](../../code/recursion/masked-wallet-aggregation-layouts/lemma-check/). Conditions (O1) and (O2) belong to parts (a) and (c) of the check in Section S5 of the seal's supplement, and (O3) is also used in Lemma 1 of the page on the seal. Charging two passes instead would cost the seal and the bound on theft up to a bit.

### Collisions

The last reduction ends in a collision or a preimage, so we need a quantum bound with a small constant. The record gives one directly, as in [Zhandry's analysis](https://eprint.iacr.org/2018/276). The $i$-th step has at most $i$ digests to hit, so it adds an amplitude of about $\sqrt{ip}$, and $Q$ steps reach a probability of about $Q^3p$.

We use the notation of Section 2 of the main page. There $\mathsf{W}$ is the ideal model, a $(q,c)$-run has at most $q$ queries and $c$ calls, and $H$ holds the entries of the record that were called classically. The term $\delta_0$ pays for answering inverse calls from the record, and is zero if there are none.

**Lemma (collisions).** Let cells be single points, whose values have 32-byte digests, each digest of density at most $p$. Fix a 32-byte value $\mathsf{z}$, and take a $(q,c)$-run in $\mathsf{W}$. The probability $P$ that two entries of $H$ share a digest, or that one has the digest $\mathsf{z}$, satisfies

```math
\sqrt{P}\le\delta_0+\tfrac{2}{3}\sqrt{8p}\,(Q+1)^{3/2}.
```

So $j\ge 2^{10}$ forward steps, whether queries or calls, find two points of $\mathcal{X}$ with one digest, or one with the digest $\mathsf{z}$, with probability at most $`\frac{32}{9}(j+3)^3p<3.6j^3p`$.

*Proof.* Pass to the run that answers inverse calls from the record (Lemma 2 of [the short tower](short-proof-tower.md)). Let $\Pi$ project on the records $Z$ that have such entries. It annihilates the starting state, and commutes with $\mathrm{Rec}$, with steps that are diagonal in $Z$, and with steps at cells of $H$. A backward call is a look-up followed by a call of the point found.

Group the $i$-th steps of all branches. Such a step is block diagonal in its cell $x$ and the rest $Z'$ of the record, with $`|Z'|<i`$. On a block, $\Pi$ is either 1 or the projection on the set $L$ of values whose digest is $\mathsf{z}$ or a digest in $Z'$. This set has density at most $ip$. As the query $O$ commutes with $L$, the operators $LU(1-L)=L(U-O)(1-L)$ and $LS(1-L)=L(S-1)(1-L)$ have norm at most $\sqrt{8ip}$, by (N1) and (N2). So the norm of $\Pi$ on the state grows by at most $\sqrt{8ip}$, and $`\sum_{i\le Q}\sqrt{i}\le\frac{2}{3}(Q+1)^{3/2}`$. For the last claim, call the points found, so that $Q\le j+2$ and $\delta_0=0$. ∎

For collisions under XOR queries, Lemma K4c of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) has 8/3 in place of 32/9. Both bounds are for a random function. We assume the larger for the two real hashes in which the last reduction ends, BLAKE3 and TurboSHAKE128. The latter has twelve of Keccak-f's 24 rounds ([Bertoni et al.](https://eprint.iacr.org/2023/342)), and we price it at half a Keccak-f call. The work of finding the attacker has to count, because some small machine simply prints a collision.

**Assumption (generic collisions).** Take BLAKE3 or TurboSHAKE128 with 32 bytes of output, as the ledger and rule R2 call it. Let $g$, the price of one call of its cipher, be at most the least amortized cost of such a call. Suppose that someone exhibits a machine of $t\ge 2^{10}g$ gates, counting honest code and the work of finding the machine, and put $q=t/g$. Then the machine outputs two inputs with one value, or a preimage of zero, with probability at most $3.6q^3p$.

## 7. Circuit prices

Two prices remain. The attacker's price $g$ should be a lower bound, since cheaper calls buy it more queries. We can only guess it. The reduction's price $e$ should be an upper bound, which we can get by building circuits.

We build [reversible, in-place circuits](../../code/recursion/graded-proof-towers-proofs/cipher_circuits.py) for the three ciphers, and check them against known outputs. As in [the short tower](short-proof-tower.md), NOT, CNOT, Toffoli and Fredkin gates count one each. If the direction of a call is known, the background takes two passes of such a circuit, one to compute and one to uncompute. If the direction is in superposition, [three passes](../../code/recursion/graded-proof-towers-proofs/cipher_counts.py) serve both directions, with one of them acting on a register in uniform superposition. For the BLAKEs, the count of three passes comes from a formula that slightly overstates the built circuits.

| Gates, in units of $g_0$ | BLAKE2b ($g_0=2^{17.65}$) | BLAKE3 ($g_0=2^{15.85}$) | Keccak-f ($g_0=2^{17.22}$) |
| --- | --- | --- | --- |
| One pass of the built circuit, rounded up | 0.83 | 0.84 | 1.37 |
| $e$, direction known: two passes and a copy | 1.66 | 1.67 | 2.74 |
| $e$, direction in superposition (the counted circuits) | 2.54 | 2.60 | 4.16 |
| $g$, the *first price* | 0.75 | 0.75 | 0.9 |

An attacker that fixes most of its input bits, and specializes the circuits to those bits, may pay less than the first price. When 64 input bits are free and 64 output bits are wanted, [the textbook circuits shrink](../../code/shared/tower-ladder/sparse_inputs.py) to $0.72g_0$ for BLAKE2b and $0.67g_0$ for BLAKE3, in both cases below the first price. For Keccak-f the same circuits shrink to $0.91g_0$, roughly matching it, and cleverer circuits may do better. Hence [the main page](graded-proof-towers.md) mostly uses the lower guesses $g_0/2$ and $g_0/4$.

The gap between $g$ and $e$ is paid at every level. [We compute its cost](../../code/recursion/graded-proof-towers-proofs/priced_ladder.py) in the cases of Section 6 of the short tower, for callers of the cipher, under a seal or a top. Charging two or three passes in place of $e=g$ lowers the bits by 0.5 to 2.0 when there is no history proof, and by up to 3.9 with one. The graded tower loses less. At $g_0/4$ and 32 closes of 500, the counted circuits take [its supply integrity](../../code/recursion/graded-proof-towers/graded_bits.py) from 60.1 bits to 58.0.
