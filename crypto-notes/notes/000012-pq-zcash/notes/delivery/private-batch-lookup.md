# Private batch lookup from one lying server, tied to block headers without a key

A shielded wallet that does not read the whole chain has to ask a server whether anyone has paid it, and whether any of its notes has been spent. Each question looks up a key that must stay secret, and most of the answers are "absent". Private information retrieval from lattices hides the keys, and it is cheapest when a whole batch is encrypted under one secret. This page makes such a lookup safe against a server that lies.

The wallet can catch a false row, since every row can carry a Merkle path. But catching the lie is itself a leak. Suppose that the server wonders whether the wallet wants row 7. It garbles row 7, answers honestly for the garbled table, and watches whether the wallet gives up. This is known as *selective failure*.

To decrypt a reply $b$, the wallet computes $b+cs$, where $s$ is its secret and $c$ is a *hint* that depends on the table. The attack needs the hint of the garbled table. With the true hint it fails: the query has a random-looking entry for every row, so garbling row 7 throws the reply off whether that row was wanted or not. Any lie is now the true reply plus a shift that the server knows. A large shift is refused whatever was asked, because only the true rows have Merkle paths. A small one is refused if it pushes the decryption noise over a threshold, and the wallet adds noise of its own, a *flood*, so that this too says nothing about the keys.

So the wallet needs true hints, and on a blockchain it need not trust anyone for them. Tables are computed in public from the blocks, and hints from the tables. Any server can prove, with hashes and no secret key, that its rows and hints follow from the blocks under the wallet's headers. We call the lattice scheme the *box* and this proof the *tie*. One tie serves every wallet.

![One session between a server and a wallet, and what becomes of each kind of lie](figures/private-batch-lookup-1.svg)

*The server builds rows, hints and tie once for each range of blocks. The wallet checks the tie before it uploads anything.*

Our main result, Theorem 5, is that box and tie together act as an ideal lookup. Whatever the servers do, and even if the wallet is cloned or rolled back, its answers are true of the chain under its headers. From the lookup the servers learn which headers and tables it reads, the layout and padded size of each batch, and whether a session is an exact replay. They can make it abort, but not in a way that depends on the keys in a batch.

The theorem rests on key-dependent Ring-LWE, on hash functions (some modeled as random oracles), and on four hypotheses. (A) The wallet has fresh or secret randomness, and runs in fixed time. (B) The blocks, and the keys that the wallet may look up by a short hash, are fixed before the tables are salted, and the sets of rows that it may ask together do not depend on the tables' random code. (C) The blocks are valid, and record no hash value of all ones. (D) The tie's circuits are correct, and a witness can be extracted from it. For (D) we have a construction and a proof, under further assumptions that Section 4 states, one of them a heuristic about recursion.

All proofs here cover classical attackers. Beside the assumptions' terms, the theorem has an error from chance matches, because one of our tables stores only 44 bits of each key's hash. For a wallet with 116 notes it is about $2^{-23}$ per send, for each header that the adversary can try (Appendix A). The theorem sums it over sends and wallets, so the bound is best read for one wallet at a time (Section 5). Read as plain Ring-LWE, our lattice instance costs $2^{113}$ classical operations by the core-SVP estimate, less than ML-DSA-44 (Section 2). The tie's bound says nothing from about $2^{85}$ hash queries on, unless more hashes are taken as random oracles (Section 4).

Section 6 builds on the lookup a *stateless wallet*, one that can find its payments from its seed alone. Under the hypotheses of Proposition 2 in Appendix B, among them a cache that only honest sessions wrote, its session rules meet the wallet's part of (B), so Theorem 5 covers its reads. At 3 and 10 payments per second, [we compute](../../code/delivery/private-batch-lookup/costs/daily.py) that on a fixed schedule it reads 8.5 and 16.7 MB per day. A *scanning wallet*, which tries to decrypt every payment, reads 591 and 1,965 MB. The *baseline wallet*, our costing of Tachyon's delivery flow on the same tables, keeps state and reads 5.1 and 6.1 MB. ([Chapter 9](../../09-delivery.md) compares the ways of finding payments.) The saving has a price. Whoever holds an address sees every payment to its key, the pattern of reads leaks more than a scan does, and our bound on that leak is a conjecture. Servers have to prove a new tie every ten minutes.

## 1. The lookup that we want

### The chain

We use the chain of [the recursive design](../systems/recursive-design.md), a shielded pool under proof of work that checks sums and signatures inside hash-based proofs that anyone can merge. Blocks come every 75 s, and 4,096 of them make an *epoch*. A *place* is a height and an index within the block, and a *branch* is one set of consensus rules.

The shielded part of a transaction, its *bundle*, consists of *actions*, each of which spends or creates a note. When we give a load, a payment is one group of four actions. An action shows two 32-byte *words*, dated by consecutive epochs: either two nullifiers, which mark a note as spent, or a note commitment and padding. The chain *records* the word dated by the block's own epoch. A bundle also has a memo for its payees, whose *version* field names its format.

Headers commit by hash trees to three things. The first is every byte of every bundle. The second is the *leaves*: the actions' first words, the notes that pay fees, and notes created in the clear (*mints*). The third, 512 blocks after an epoch closes, is its *epoch tree*, the sorted Merkle tree of its words, in which a spender proves that a nullifier is absent.

### Tables and wallets

A *table* is a multimap or an array, named by a kind and a *range* of blocks that ends at a *tip*. The usual range is a *window* of 512 blocks. The table is a public function of those blocks, defined whatever they contain. Its *public data*, such as counts and roots, is sent whole.

The rest is read through a *layout*, an arrangement of the table in rows, whose *shape* is the number and length of the rows. One query and its reply make a *pass*. A pass serves up to $g$ *jobs*, each asking for a row, and the layout fixes this *size* $g$. What the wallet wants to know, be it a key, an object or a list, is a *need*, and a need makes one or more jobs.

A wallet holds a seed, and a cache that may be lost, cloned or rolled back. We model it as a deterministic *program* $\Pi$. Its inputs are its keys, the user's request, a snapshot of the cache, headers, public data, shapes, randomness and the answers so far. From these it either stops or chooses its next *turn*. A turn asks for whole tables, or it lists tables, layouts and needs, and assigns their jobs to passes. A *pad* is a dummy need, which fills a job but asks for no row and gets no answer. A clock can only abort $\Pi$.

A wallet that was rolled back may repeat its randomness, and two different queries under the same secret and errors would reveal their difference. So the randomness is derived from three things: a fresh value $\mathit{fr}$, a secret hedging key $\mathit{hk}$, and the identifier $\mathit{sid}$ of the *session*, which fixes everything else that $\Pi$ reads. It holds:

- the parameter set $\mathsf{par}$, the headers, and each root $\rho$ that is read (a digest of tables and hints, defined in Section 3);
- the request and the seed's *birthday*, the height from which the wallet reads;
- hashes of the cache, the answers and verdicts so far, the keys, the wallet's *role* (such as syncing or sending) and $\Pi$ itself;
- a value kept from the last session.

A *verdict* is the wallet's decision to accept or refuse a reply. A refusal *aborts* the session.

### The ideal lookup

The adversary plays all servers and their other clients, the network, miners, payers and provers. It can clone wallets, roll them back and replay $\mathit{fr}$. It sees their acknowledgments, retries and sends, and it chooses many of the keys that they look up.

The ideal lookup $\mathcal{F}$ runs $\Pi$ on the first blocks supplied under the client's headers, as follows.

- For each triple $(\mathit{fr},\mathit{hk},\mathit{sid})$, one uniform table supplies the randomness and, for each string of verdicts, the kept value.
- The adversary chooses $\rho$, which $\mathcal{F}$ treats as an opaque label, and for each table a shape that can hold it, from a list in $\mathsf{par}$. It sees the headers, which triples are equal, and which tables are named or taken whole. As each pass starts, it sees the table, layout and size.
- The adversary may abort at the start, at a pass or at a whole read. An abort ends $\mathit{sid}$, and so does a whole read or a new $\rho$.
- Once all the jobs of a need have passed under one $\mathit{sid}$, the program gets the true answer, which may be that the key is absent.

### Why the hint must be true

The reply to a batch decrypts to the sum of the rows asked. The server stores the rows in a redundant linear code, so that the client can take this sum apart. That makes selective failure worse, because it couples the fates of all the rows in a pass.

**Proposition 1 (coupling).** Let one secret $s$ select a set $I$ of rows, and let the client decrypt the sum of their codings from $b+cs$ and solve linearly for the rows. Suppose that the sum decrypts correctly for every matrix that the server may store, whether or not it is a valid coding, and that the server chooses the hint $c$ along with the reply $b$. Then for any set $Z$ of rows, it can leave all outputs right if $I$ misses $Z$, and spoil them all if $I$ meets $Z$, except with probability negligible in the length of a row.

*Proof.* The server adds uniform entries from $`\{0,\pm 1\}`$ to all entries of the coded rows in $Z$, and answers honestly, hint included, for the new table. If $I$ misses $Z$, the sum is unchanged. Otherwise each of its entries is shifted independently, by any given value with probability at most 1/3. The error in each symbol of a solved row is a nonzero linear function of these shifts, and different symbols depend on different shifts. So it vanishes with probability exponentially small in the number of symbols in a row. ∎

So it does not help for the wallet to keep quiet about a failure. The server pays the wallet, and the row of that payment is fetched in the same pass as some hidden key. The payment is acknowledged only if the hidden key's row is outside $Z$, and bisection then finds that row. Schemes designed for an honest server do not claim to resist this.

A separate secret for each key avoids the coupling (compare the default mode of [non-spend proofs over pruned epochs](../sets/pruned-epoch-nonspend.md)). But each key then pays for a whole query, and a wallet may have a hundred notes to ask about.

Selective failure goes back to the first single-server scheme, by Kushilevitz and Ostrovsky, as [de Castro and Lee](https://eprint.iacr.org/2024/341) recount. Authenticated retrieval, by [Colombo et al.](https://eprint.iacr.org/2023/297), resists it with one server if the client has an honest digest of the table. De Castro and Lee's VeriSimplePIR lets the server make the digest, for a client that keeps state, and vReinsPIRe, by [Akhavan Mahdavi et al.](https://eprint.iacr.org/2026/1934), carries its check over to the packing of Section 2. [Dietz and Tessaro](https://eprint.iacr.org/2023/1804) also let the server make the digest, under the decisional Diffie–Hellman assumption, and keep privacy under aborts when it is malformed. Our wallet has no such digest or state to rely on, but it has headers.

### Hashes

$\mathsf{O}$ is a random oracle with separate domains, called outside every proved circuit, and $Q_H$ bounds the number of queries. The tie's transcripts use further domains, which circuits do evaluate. $\mathsf{P}$ is a PRF (keyed BLAKE3), and $\mathsf{PRF}$ is the advantage against it. $\mathsf{CR}$ bounds the probability of finding a collision or a preimage of 0, in our trees, in the chain's hashes $H$, or in the hashes that make up $\rho$, $\mathit{sid}$ and the chain value of Lemma 8.

## 2. The box

Start from the simplest lattice lookup, the SimplePIR of [Henzinger et al.](https://eprint.iacr.org/2022/949) The table is a matrix $D$ of small numbers, and $W_0$ is a public uniform matrix with as many rows. To ask for a set $I$ of rows, the client sends one number modulo $q$ for each row of the table,

```math
w_0=-W_0s+e+\Delta 1_I,
```

where $s$ and $e$ are short, $\Delta$ is large and $1_I$ is the indicator vector of $I$. The server returns $D^{\top}w_0$. The client adds $(D^{\top}W_0)s$, and is left with $\Delta$ times the sum of the rows in $I$, plus a little noise.

Three changes make this into the box. The rows are coded, so that a sum of several can be taken apart. The hint $D^{\top}W_0$, which is far longer than the reply, is packed into a few ring elements. And the client floods the noise and tests it against a threshold.

### Parameters

The ring is $\mathcal{R}=\mathbb{Z}[X]/(X^n+1)$ with $n=2048$, and $\bar{s}=s(1/X)$. The plaintext modulus is $p=257$, and $q=p\Delta+1=2^{53}-25255935$ is a prime with $q\equiv 1\bmod 2n$. Absolute values $|\cdot|$ are of centered representatives modulo $q$. The Gaussian $`\mathcal{D}_{\sigma}`$ on $\mathbb{Z}$ is proportional to $e^{-\pi x^2/\sigma^2}$, and $\sigma_0=6.4\sqrt{2\pi}=16.04$.

Packing needs encryptions of images of $s$ under $s$ itself, a *key cycle*. So we assume key-dependent Ring-LWE (KD), as in Definition A.5 of [Sabhnani and Wu](https://eprint.iacr.org/2026/1816), who adapt it from YPIR. For $s$ and $e$ of width $\sigma_0$ and uniform $`a\in\mathcal{R}_q^m`$, it says that $(a,sa+e)$ is pseudorandom, even given an oracle that returns a fresh $(a',sa'+e'+\iota s(X^{\ell}))$ for any $`\iota\in\mathbb{Z}_q`$ and odd $\ell$. We write $`\mathsf{KD}_m`$ for the advantage.

The degree, modulus size and noise follow YPIR, by [Menon and Wu](https://eprint.iacr.org/2024/270), and InsPIRe, by [Akhavan Mahdavi et al.](https://eprint.iacr.org/2025/1352); the prime is ours. Read as plain Ring-LWE, the instance has [block size 386](../../code/delivery/private-batch-lookup/terms/box_parameters.py) by the core-SVP estimate, against 423 for ML-DSA-44. That is $2^{113}$ classical or $2^{102}$ quantum operations.

### Taking a sum apart

A layout has rows $T_i$ of $L$ bytes, for $`i<R`$, and a test $\mathsf{Chk}(i,\cdot)$ that recognizes row $i$ by its Merkle path. A coded row has $G$ *slots*, each as long as the row. For example, let row $i$ hold $T_i$ in slot 0 and $Y^iT_i$ in slot 1, for some multiplier $Y$. A client who asks for rows 3 and 7 learns $T_3+T_7$ and $Y^3T_3+Y^7T_7$, and solves for both.

The tie will have to prove this coding, so we want multiplication by $Y$ to be a mere movement of bits. That is what $p=257$ gives. Let the byte $y$ stand for $y+1\equiv y-255/2$ in $`\mathbb{F}_p^{*}`$. Doubling then rotates its eight bits and flips the one that wraps around. In $`\mathbb{F}_p[Y]/(Y^l-2)`$, with $l$ a power of two, multiplication by $Y$ is the same kind of rotation on $8l$ bits. We read a row as $L/l$ elements of this ring, and use one of two codes.

- The *exact code* extends the example. It needs $R\le 16l$, and slot $j$ holds $Y^{ij}T_i$.
- The *sparse code* serves larger batches, and puts each row in only eight slots. Here $l=16$, and the slots form eight *bands* of $G'=G/8$. In each band, a uniform permutation deals $R/G'$ rows to each slot, with $R$ padded to a power of two, and each row is multiplied by a uniform power of $Y$ below 256. These choices come from $\mathsf{O}(\mathit{salt},\text{layout},\text{shape})$, in a domain of their own, the *code's domain*. The salt is a hash of a header (Section 3).

The coded table $D\in\mathbb{Z}^{R\times GL}$ holds the coded bytes minus 128, and 0 in slots that a row does not use. The solver adds back 129 for each asked row in a slot. A set of rows is *unsolvable* if the sums do not determine them.

**Lemma 1 (codes).** (a) In the exact code, any $g\le G$ rows can be solved from the sums in slots $`j<g`$. (b) In the sparse code, fix $g'$ rows independently of the code's randomness. The probability that some set of at most $g$ of them is unsolvable is at most

```math
\varepsilon_g=16\sum_{1\le j\le g}\binom{g'}{j}256^{j-1}\pi_j^8,
```

where $R$ is the padded number of rows and $\pi_j\binom{R}{j}$ is the coefficient of $y^j$ in $\big(\sum_i\frac{1+256(-256)^{-i}}{257}\binom{R/G'}{i}y^i\big)^{G'}$.

*Proof.* (a) A root of $Y^l-2$ has $8l$-th power $2^8=-1$, so it has order $16l$. Hence the differences $Y^i-Y^{i'}$ are units, and so are the Vandermonde determinants.

(b) The ring splits as $`\mathbb{F}_p^{16}`$, with roots of order 256, so a uniform power of $Y$ is a uniform unit at each root. Fix a root, and a linear combination of $j$ rows with nonzero coefficients. The fraction above is the probability that $i$ uniform units sum to 0, and the numbers of these rows in the slots are hypergeometric. So the combination vanishes in all slots of a band with probability $\pi_j$. The eight bands are independent. Sum over the roots, and over the combinations up to scale. ∎

For $g=g'=56$ in 64 slots [we compute](../../code/delivery/private-batch-lookup/terms/sparse_code.py) $\varepsilon_g\le 2^{-58}$, and for 120 in 128 slots $2^{-52}$, at table sizes $R$ up to $2^{18}$. A slightly looser bound gives $2^{-57}$ and $2^{-51}$ for every $R\ge 1024$, and is proved in Lean (`unsolvable_le`). A small batch can be picked freely after the code is known: in 128 slots, all sets of 16 among $R=2^{17}$ rows are solvable, except with probability $2^{-51}$, or $2^{-49}$ by the looser bound (`short_passes`). We write $\varepsilon(g',g)$ when both numbers matter. A subset of a solvable set is solvable.

### Packing the hint

The tool is key switching. Suppose that decryption needs a term $ys'$, where the server knows $y$. Let the client send a *key*, an encryption $-as''+e+\gamma s'$ of multiples of $s'$ under a secret $s''$, with a public uniform *mask* $a$. The server writes $y=\langle d,\gamma\rangle+r$, with small *digits* $d$ and a small *remainder* $r$. Then

```math
ys'=\langle d,\text{key}\rangle+\langle d,a\rangle s''-\langle d,e\rangle+rs'.
```

The server adds the first term to its reply, and the last two are noise. What decryption still needs is $\langle d,a\rangle s''$. The digits depend only on the table and the masks, so the server computes them once for all clients, with no key. We call this computation *Build*.

All masks come from $\mathsf{O}$ on a seed in $\mathsf{par}$, which is fixed before any query, so that the reductions can program them. They are uniform modulo $q$, and our code draws them by rejection from 53-bit words. One ring element for every $n$ rows gives $`W_0\in\mathbb{Z}_q^{R\times n}`$. These elements come from a separate *segment* of the oracle's output for each layout and each window number modulo 15. The keys have masks $`\chi\in\mathcal{R}_q^5`$ and $`\lambda,\mu\in\mathcal{R}_q^2`$. All wallets share the masks, so our bounds concern a first break, and say nothing about the cost of further ones. [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) call this concern "all for the price of one".

Build first packs each *panel* of $n$ columns of $D$. On a panel, the linear map $s\mapsto D^{\top}W_0s$ can be written as $`\sum_{\ell}\alpha^{(\ell)}s(X^{\ell})`$, over $\ell=\pm 5^j$. InsPIRe's packing (also Figure 1 of Sabhnani and Wu) switches the terms of $j$ to $j-1$, from the top down. We do so with five digits in $[-128,128)$, of weights $2^{13+8i}$, and drop the lower bits. What is left to decrypt is $\alpha_0s+\alpha_1\bar{s}$, and the switches add up to an integer matrix $U$ that acts on one key, $y^1$, as in Section 3.3 of [ReinsPIRe](https://eprint.iacr.org/2026/1934). Section 3.1 of Sabhnani and Wu does the same in the NTT domain.

One more switch would leave one ring element of hint for each panel. We go further, and let a *group* of panels $0,\ldots,k-1$ share one hint, each under a different secret. The panels join one at a time. Those already in the group move on to their next secrets, which turns their hint into some $c'$. The new panel sends its excess $\alpha_0-c'$ over to $\bar{s}$ and back, and ends with a hint $c_i$ that differs from $c'$ by a small combination of the masks $\lambda$. The earlier panels make up that difference with encryptions of zero.

In formulas, let $\gamma=(2^{19},2^{36})$, and write $\mathrm{dig}(y)=d$ where $y=\langle d,\gamma\rangle+r$ with $|d|\le 2^{16}$ and $|r|\le 2^{18}$. We call these the ring digits. For panel 0, put $d_0^A=0$, $d_0^B=\mathrm{dig}(\alpha_1)$ and $c_0=\alpha_0+\langle d_0^B,\lambda\rangle$. For panel $i>0$, with its own $\alpha_0$ and $\alpha_1$, put

```math
d_i^S=\mathrm{dig}(c_{i-1}),\qquad c'=\langle d_i^S,\mu\rangle,\qquad d_i^A=\mathrm{dig}(\alpha_0-c'),
```

```math
d_i^B=\mathrm{dig}(\alpha_1+\langle d_i^A,\bar{\lambda}\rangle),\qquad c_i=c'+\langle d_i^B,\lambda\rangle.
```

The hint $c$ is the top 31 bits of the last $c_i$. Any prefix of a group is again a group.

### A pass

The client first makes a *key set*. It draws secrets $`s=s_0,\ldots,s_{k-1}`$ and all errors $e$ from $`\mathcal{D}_{4\sigma_0}`$, and we write $x$ for the vector of all these. It sends the top 38 bits of the following keys, for $`i<5`$ and $`1\le j<k`$, each with its own error.

| Key | Use |
| --- | --- |
| $y_i^1=-\chi_is+e+2^{13+8i}s(X^5)$ | Packs a panel |
| $y^2=-\lambda s+e+\gamma\bar{s}$ | Switches $\bar{s}$ to $s$; its conjugate switches back |
| $`y_j^S=-\mu s_j+e+\gamma s_{j-1}`$ | Moves a panel to its next secret |
| $y_j^0=-\lambda s_j+e$ | Encrypts zero |

That takes $48.6+19.5(2k-1)$ kB, or 185 kB for $k=4$. A truncated number is always read as the midpoint of its interval.

To ask for a set $I$ of at most $g$ rows, the client sends the top $u=\lceil 37+\log_2R'\rceil/2$ bits of $w_0$, that is, multiples of $q/\lfloor 2^u\rfloor$. Here $R'$ is the number of rows in a slot; the table of an epoch tree takes half a bit more. For panel $i$ of a group that ends at $i'$, the server sends the top 9 bits of

```math
b=D^{\top}w_0+Uy^1+\langle d_i^A,\overline{y^2}\rangle+\langle d_i^B,y^2\rangle+\sum_{i<j\le i'}\big(\langle d_j^S,y_{j-i}^S\rangle+\langle d_j^B,y_{j-i}^0\rangle\big).
```

The client then does the following, in fixed time.

1. It computes $`v=b+cs_{i'-i}+f`$, where the flood $f$ has an entry from $`\mathcal{D}_{\sigma_f}`$ for each column.
2. It rounds $pv/q$ and solves for the rows.
3. It codes those rows again, to get their sum $V$ over the integers. For the true rows, $V=D^{\top}1_I$.
4. It accepts if $\mathsf{Chk}$ passes on every row and $`|v-\Delta V|<\theta=\Delta/2-g`$ in every column.

The last test is what makes the verdict safe. Whether rounding and solving succeed on a shifted reply may depend on the rows asked. The test is stricter than both, and for the true rows it looks only at the noise and the shift.

### Why the verdict hides the query

The noise is a linear function of the client's secrets, and the server has some say in that function, through the table and the digits. So we bound it in the worst case, and let the wide modulus absorb the result.

Write all of the client's samples, rows and keys together, as $w=-W\mathbf{s}+e+\Delta(1_I,0)$, where $`\mathbf{s}=(s_0,\ldots,s_{k-1})`$. Write the true reply as $Mw$, and the client's hint terms as $\mathrm{Rot}(c)\mathbf{s}$. Let $E$ collect the dropped bits, the remainders and the rounding of the hints. The entries of $D$ and the packing's digits are signed bytes, and each of the $n$ automorphisms has its own digits. Suppose that the packing's dropped parts are at most $B_0$, the ring digits $B_d$, their remainders $B_r$ and the hints' rounding $B_c$. Build gives $B_0=2^{12}$, $B_d=2^{16}$, $B_r=2^{18}$ and $B_c=2^{21}$.

**Lemma 2 (identity and norm).** Modulo $q$ we have $MW+E=\mathrm{Rot}(c)$, and hence

```math
Mw+\mathrm{Rot}(c)\mathbf{s}=\Delta V+\Gamma x,\qquad\Gamma=[E,M].
```

Let at most $K$ panels be read in at most 16 passes, with $k$ panels in every group but the last of a pass. Let $N_D$ be the largest number of nonzero entries of any $D$, and put $\hat{n}=2n/\pi+1$. Then the part $\Gamma_j$ of $\Gamma$ that acts on $s_j$ and the errors of its samples has spectral norm at most $\beta$, where

```math
\beta^2=2^{14}(N_D+5n^3K)+8K\hat{n}^2B_d^2+\Big(B_0n^{1.5}\sqrt{K}+2\hat{n}B_r\sqrt{K}+\hat{n}\sqrt{KB_r^2+(K/k+16)B_c^2}\Big)^2.
```

*Proof.* Every step of Build is a key switch. For an earlier panel, $y_j^S$ turns $`c_{i-1}s_{j-1}`$ into $c's_j$, and $y_j^0$ turns that into $c_is_j$. In panel $i$ itself, $(\alpha_0-c')s$ moves to $\bar{s}$ by $\overline{y^2}$ and back by $y^2$, which leaves $c_is$. This gives the identity.

For the norm, $\Gamma_j\Gamma_j^{\top}$ is a sum over the kinds of variable, so we add their squared norms. Each pass acts on row errors of its own, and a spectral norm is at most the Frobenius norm, which gives $2^{14}N_D$. The matrix $U$ and the packing's dropped part are combinations, with small coefficients, of the $n^2$ maps $y\mapsto X^iy(X^{\ell})$, which are orthogonal and have Frobenius norm $\sqrt{n}$. The ring steps act root by root, and at a root of $X^n+1$ a polynomial is at most $\hat{n}$ times its largest coefficient. The errors of $y^2$ meet the $K\times 2$ matrices $d^A$ and $d^B$. In each panel, $s$ meets their two remainders, and either the remainder of the next $d^S$ or, at the end of a group, the hint's rounding. The other secrets meet fewer terms. ∎

The next theorem extends Theorem 9 of [non-spend proofs over pruned epochs](../sets/pruned-epoch-nonspend.md) to large batches and worst-case tables. Part (a) says that the verdict depends only on the noise $h$ and the server's shift $\delta$. Part (b) says that the query would stay hidden even if we gave the server all of $h$, so that it could work out the verdicts for itself.

**Theorem 1 (box).** Consider one key set, drawn with true randomness and exact samplers, whose run ends at its first refusal. Fix $K$ in advance, read within the limits of Lemma 2, and let $(4\sigma_0)^{-2}+\beta^2/\sigma_f^2\le 1/(\sigma_0^2+64)$, which holds for $\sigma_f=18.67\beta$. Put $\varepsilon=2^{-144}\dim x$, and let $m$ be 7 more than the number of ring elements in all the masks of $\mathsf{par}$. Suppose that:

- $(M,E)$ has the form that Build gives, with $D$ the coding of $T$ and with any digits and remainders within the bounds. It satisfies the identity of Lemma 2, and is known before the first upload.
- $\mathsf{Chk}(i,T_i)=1$ for every $i$, and no row of $W$ is used twice under one secret.
- In the run in which all passes accept, the sets $I$ are independent of $(x,f)$. For (a) and (c) they are also solvable.

Let $w$ hold the samples of that run, unrounded, so that every run uploads a first part of it. Put $h=\Gamma x+f$ and $\delta=b-Mw$. Then:

(a) For any reply, the client accepts if and only if $`|h+\delta|<\theta`$ in every column, and it then holds the true rows $T_I$, unless a second row passes some $\mathsf{Chk}(i,\cdot)$.

(b) Given $W$, $M$, $E$ and all of the earlier view, the advantage in distinguishing $(w,h)$ from its distribution for empty sets is at most $`2k(\mathsf{KD}_m+8\varepsilon)`$.

(c) Let $k\le 16$, $K\le 2048$ and $R'\le 2^{38}$. On every efficiently chosen table, the true reply with Build's digits is refused with probability at most $`k(\mathsf{KD}_m+4\varepsilon)+2^{-40}+2Kne^{-z^2/2}`$, where

```math
z=\frac{0.4965\Delta-q/2^{10}}{\sigma'},\qquad\sigma^{\prime 2}=\frac{\sigma_f^2}{2\pi}+\frac{q^2}{12}\Big(2^{14}R'4^{-u}+20n^32^{-64}+(k+1)n2^{-42}\Big).
```

*Proof.* (a) With $V$ the true sum, $v=\Delta V+O$, where $O=h+\delta$ and $|V|\le 128g$. Also $pv/q=V+(pO-V)/q$. If $`|O|<\theta`$, then $`|pO-V|<q/2`$, so rounding gives $V\bmod p$ and every step passes. Conversely, if the client accepts, then its rows pass $\mathsf{Chk}$. So they are $T_I$, and the residual that it tested is $O$.

(b) This follows the Hint-MLWE reduction of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623): given a noisy linear function of it, a Gaussian secret is still Gaussian, and wide enough to hide a challenge in. We replace the samples by uniform ones, one secret at a time. The keys under each secret encrypt the one before, so we take the four samples under $`s_{k-1}`$ first, continue down to $s_1$, and end with the rows under $s$.

In the hop for $s_j$, the reduction programs the masks from its challenge and waits for $(M,E)$. It draws all the other variables, and draws $`h_j=\Gamma_jx^{*}+f^{*}`$ from a fresh $`x^{*}`$ and $`f^{*}`$. Given $h_j$, the part $x_j$ of $x$ on which $\Gamma_j$ acts is a Gaussian on the integers, with

```math
\Sigma^{-1}=(4\sigma_0)^{-2}+\Gamma_j^{\top}\Gamma_j/\sigma_f^2,\qquad\text{so}\qquad\Sigma\ge\sigma_0^2+64.
```

We now use [Peikert's](https://eprint.iacr.org/2010/088) convolution theorem, in the form of Lemma H1 of [fixed-size merging to a capped depth](../recursion/capped-fixed-size-merging.md). If $(\Sigma_1^{-1}+\Sigma_2^{-1})^{-1/2}$ is at least the smoothing parameter $`\eta_{\varepsilon}(\mathbb{Z}^d)`$, then a sum of Gaussians for $\Sigma_1$ and $\Sigma_2$ is within $2\varepsilon$ of the Gaussian for $\Sigma_1+\Sigma_2$. Here $`\eta_{\varepsilon}^2\le 32`$. So $x_j=x^0+x^1$, where $`x^0\gets\mathcal{D}_{\sigma_0}`$, and the reduction can draw $x^1$ to within $2\varepsilon$ by Lemma H2 there.

The samples are linear in $x_j$. Those at $x^0$ are the challenge, with the keys for $s(X^5)$ and $\bar{s}$ taken from its oracle. The reduction adds those at $x^1$, the keys' other messages, and $\Delta 1_I$. After the hop, $h_j$ is independent of the replaced samples, the remaining samples have their real distribution to within $4\varepsilon$, and given $`x^{*}`$ the flood is fresh for the next hop. At the end the rows are uniform, and hide $I$. Undo the hops with $I$ empty.

(c) The rows of $\Gamma$ have norm below $5.1\cdot 10^8$, so $0.0035\Delta-g$ is over 9.39 standard deviations of an entry of $\Gamma x$, which gives the $2^{-40}$. For the true reply, $\delta$ comes from rounding and is a function of $w$. Under KD, $w$ is uniform, once each variable is split by the convolution theorem, and each key into a key plus a plain sample, as the width $4\sigma_0$ allows. The roundings of $w$ are then subgaussian, the rows of $U$ have norm at most $128n\sqrt{5n}$, and the rounding of the reply is at most $q/2^{10}$. ∎

The tie proves slightly wider ranges than Build achieves: $B_0=4{,}224$, with $B_d$ and $B_r$ larger by a factor of 1.012 and $B_c$ by 1.127. We take $\beta$ at those. For $(K,k)=(384,4)$ or $(512,8)$, and $N_D=5\cdot 10^{10}$, [we compute](../../code/delivery/private-batch-lookup/terms/box_parameters.py) $\log_2\beta\le 35.7$ and $z=8.4$, so that apart from the KD term a true reply is refused with probability about $2^{-30}$. The largest epoch trees that Section 8 costs have 1,584 panels and $N_D=5.4\cdot 10^{10}$. They use $(2048,8)$, for which $\log_2\beta\le 36.6$, $z=8.3$ and the probability is about $2^{-26}$. Our tables have $m\le 2^{14}$, and $\dim x\le 2^{20}$ at up to 100 payments per second. Then $\varepsilon\le 2^{-124}$, and the reduction adds time $(\dim x)^3\le 2^{60}$.

[Our implementation of the box](../../code/delivery/private-batch-lookup/README.md) has both codes, Build, key sets and passes, with the flood sized for these ranges. One of its tests shifts replies to the edge of the threshold, and [finds](../../code/delivery/private-batch-lookup/box/edge.out) them accepted equally often whether rows are asked or not.

## 3. The tables and what must be true of them

Theorem 1 assumes that every row passes its test. If a single row were malformed, the wallet would fail exactly when it asked for that row, and selective failure would be back. The same goes for anything else that the wallet checks or acts on after decoding. So the tie must vouch for the whole table, down to its offsets and unused bytes. Appendix A of [the page on the tie](keyless-window-tie.md) writes the relation out field by field.

### Four tables

A range is either an aligned window, or the last 512 blocks below a tip whose height is a multiple of 8. The second kind is served for 16 blocks. Each range has its own layouts, tie and *salt*. The salt is $\mathsf{O}(\text{header})$ for the range's last header or, for an epoch tree, the first header that commits to it. A key's *print* is $\mathsf{P}(\mathit{salt},\text{kind},\text{key})$.

| Table | The wallet asks | Size | Code |
| --- | --- | --- | --- |
| Words | At which places in this range was this word recorded? | 8 | exact |
| Tags | Which memo entries with this nonce carry this tag, and where? | 56 or 120 | sparse |
| Bodies | Which bundle is at this place? | 4 | exact |
| Files | Where does this word fall in a closed epoch's tree? | 120 | sparse |

**Words** is a hash table. The low bits of a word's print choose a bucket, and a row has two buckets. An entry takes 9 bytes, for the next 44 bits of the print, an in-use bit and a place, and the entries of a bucket may be in any order. Entries that are in no bucket go in the *surplus*, a list of bounded length that is sent in the clear.

**Tags** serves the payment protocol of Section 6, in which each memo entry has a nonce and a short tag. The public *filter* is a sorted list with one short item for each entry, on which a wallet tries its keys. The table holds the entries in the filter's order, at 20 bytes each: the tag, the payer's mark or the entry's index, and the place. A job asks for a *run*, the entries of one nonce. Consecutive rows overlap by 15 entries, so a run of up to 16 lies within one row.

**Bodies** holds bundles and mint leaves in chain order, and each row has the paths of the leaves at both its ends. The *boundaries*, pairs (row, place) that say where each row starts, are sent in the clear.

**Files** holds an epoch tree. A row is an aligned stretch of words, with the siblings needed to climb the tree, and neighboring rows share their end words. The 32-bit *prefix* of each row's first word is public, and so is the last row.

Every row ends with its path to a *cap*, the top nodes of a Merkle tree over the rows, and $\mathsf{Chk}$ tests that path. Our trees are binary, and cover all the bytes of a row in 32-byte units. Files uses the chain's own 4-ary tree, and there $\mathsf{Chk}$ also refuses a row unless the bytes that no hash covers have their fixed values: all ones in the words past the tree's last leaf, and 0 after the siblings. If by $\mathsf{par}$ a table is cheaper to download than to read privately, it is sent whole. The wallet then rehashes it to the cap or the headers, and aborts on a mismatch.

### The relation

Everything sent outside the box is *clear data*. It includes the public data, which the blocks determine, and some values that the prover chooses. The *root* $\rho$ hashes $\mathsf{par}$, the tip, salt, counts and shapes, and for each layout a digest of its cap, hints and clear data. Each role (sync, send, or reading Words alone) opens the layouts that it reads, and every surplus, and the relation is required of those.

*Read* denotes the client's steps from rows and clear data to an answer. In Bodies it takes heights from the boundaries and walks from one object to the next by offsets. It neither tests nor outputs spare bits or neighboring objects, except that it tests their leaves. The *direct tests* climb the chain's own trees, for leaves and for epoch trees, outside any proof.

$\mathsf{Rel}(\text{headers},\rho)$ holds for a witness consisting of blocks (the parts that tables read), rows $T$ and matrices $(M,E)$, if the blocks are those under the headers and the following hold.

- **T1.** Public data is a function of the blocks and headers. The other clear data is the prover's choice. It consists of the surplus, the boundaries, and the shapes, chosen from a list in $\mathsf{par}$, except for the row length of Files and the filter's widths, which follow from the counts. It enters no answer and no need's number of jobs, and only the shape enters the size of a pass.
- **T2.** $\mathsf{Chk}(i,T_i)=1$ for all $i$, and every direct test passes. $\mathsf{Chk}$ reads every byte, so two rows that pass at one index and cap give a collision.
- **T3.** For each hint that the client holds, $(M,E)$ is as in Theorem 1, with $W$ from $\mathsf{par}$, with $D$ coded under the salt, and within the ranges that the tie proves.
- **T4.** Read gives the true answer, unless two prints *match*, that is, agree in the bucket and the stored bits. A fetch from Bodies returns the asked bundle alone, or none. The rows asked in a sparse layout depend on the key, blocks, salt and shape, and not on the code's randomness.
- **T5.** The number of jobs of a need follows from the need and public data, or from a *head*, which is itself a need that has passed under the same $\mathit{sid}$. Their rows follow from these and the clear data under $\rho$.

### What the tie checks

The tie checks concrete clauses that imply T1–T5. Say that an action *emits* its recorded word. A memo emits a filter item and tags for each of its entries if, and only if, it has a live version, the exact length and at most 32 entries. Everything is emitted with its place.

- *Chain.* The objects, counts, roots and leaves in Bodies are those under the headers, and each is met once.
- *Bodies.* The first boundary is at row 0 and on the first object, and the boundaries' rows and places rise strictly. The row of a boundary holds the objects whose places run from that boundary's up to the next one's or the end of the range, linked by offsets, and the true leaf paths at both ends. Each used unit holds one word of one object or path, unused units are 0, and nothing lies past row $R$.
- *Wide bundles.* A bundle is *wide* if it has over 128 memo words or actions, whatever the shape. It is stored in parts, as many as its counts fix. Its head is the first part. The other parts lie at rows fixed by their index and by a base that the prover chooses, which is named in the head and never output. If only the memo is wide, the head holds all the actions, and the other parts hold the memo. If the actions are wide, the head is alone between two boundaries. No direct test runs on a head with wide actions, on the other parts, or on an empty answer.
- *Paths.* Each row ends with its true path to the cap.
- *Words.* All buckets exist. The tuples (bucket, print bits, place) of the used entries and the surplus are the emitted ones, as a multiset. Unused entries are constant.
- *Tags.* The pairs (filter item, entry), taken by rank, are the emitted ones in order, and overlapping copies agree. The client refuses a filter with a run longer than 16, before any upload.
- *Files.* The rows are those under the tree's size and cap, the prefixes are true, and the last row fixes the size.
- *Hints.* T3 holds.

**Theorem 2 (the clauses suffice).** Let the blocks be valid and record no word of all ones, and let the cap of Files be the one under the headers, which the client tests itself. Then the clauses imply T1–T5 for each table, unless the witness and the client's runs show a collision or a preimage of 0.

*Proof.* T3 is *Hints*. For T2, each row passes $\mathsf{Chk}$ by *Paths*. The index and the shape fix every turn of a path and its length, and every byte of a row enters some hash on it or has a value that $\mathsf{Chk}$ fixes. So for two different rows that pass, the highest hash on the path whose inputs differ is a collision. In Bodies, the direct test runs on the leaves of all the consecutive objects between two boundaries, since a bundle whose actions are not wide has them all in that row. They are the true leaves by *Chain*, and the row has the true paths at both ends, so the test reaches the blocks' roots. In Files it climbs a true row to the true cap. For T1, the counts of objects are true by *Chain*, those of words and entries are the sizes of the emitted multisets, and the size of an epoch tree is fixed by its last row. The filter's widths and the row length of Files follow from these, and a pass's size is a constant of the shape. The rest of T1, with T4 and T5, we take table by table.

*Words.* A need has one job, which asks for the row of the key's bucket, which depends on the key, the salt and the shape. Read collects the used entries with the key's bucket and print bits, from that bucket and from the surplus. These are, as a multiset, the emitted entries with that bucket and those bits. They include every place of the key, and nothing else unless the print of another word matches. Where the prover puts an entry changes nothing.

*Tags.* The emitted filter items depend on the blocks and the salt, and sorting them leaves only the order of equal items open, so the filter is a function of the blocks and headers. It is sorted by nonce before the bits of tags, so the first rank of a run depends on the blocks alone. If rows start $s-15$ ranks apart and hold $s$ entries, the row in whose first $s-15$ entries a run starts holds all of it. So a need has one job for each run that it lists, and Read returns each run's entries as a set. The refusal of a long run depends on public data only.

*Bodies.* Each object is met once, in chain order, and the boundaries rise strictly from row 0 and the first object. So the object at a place, if there is one, lies in the row of the last boundary at or below that place, and the walk by offsets reaches it. On valid blocks its counts are true, so Read delimits it correctly and outputs it alone. A bundle that is not wide takes one job. For a wide one, the head is a need of one job, its counts fix the number of parts, and its base names their rows. No unit holds two things, so a part overlaps no other object, and Read takes only the part's own units. This gives T5, and the base and the boundaries choose rows but change no answer, since a need is read under a single $\rho$.

*Files.* On valid blocks the tree's words are sorted, and the size that the last row fixes determines the rows and prefixes. Let $i$ be the last row whose first word is at most the key, or row 0 if there is none. Neighboring rows share their end words, so row $i$ shows the key or the gap in which it falls. If the prefix of row $i$ differs from the key's, then all later rows have prefixes at least the key's, so $i$ is the row before those with the key's prefix, or before the place where they would be. The client asks for all these rows, which it finds from the key and the prefixes.

The code's domain of $\mathsf{O}$ enters none of these choices. ∎

## 4. The tie

The tie proves $\mathsf{Rel}$. It uses BLAKE3, SHA-256 and the chain's hashes. There is one proof for each range, and one for each epoch tree. We give the part that proves the hints in detail, and summarize the rest from [the page on the tie](keyless-window-tie.md). Letters introduced in this section are local to it.

Most clauses are about hashing, for which a proof over a binary field is the natural tool. T3 is the awkward one. It is an identity modulo a 53-bit prime, about the very bytes that the binary-field proof has committed to. We call the part of the tie that proves it the *link*.

### The link

The link gets from one kind of arithmetic to the other in three moves.

First, it tests the matrix identity $MW+E=\mathrm{Rot}(c)$ on three random vectors $\varphi_t$. In effect the prover answers three noiseless queries whose secrets are public. Second, it writes the resulting ring equations over $\mathbb{Z}[X]$, by committing to quotients, and evaluates them at a random point $\zeta$ modulo the prime $P=2^{127}-1$. What remains is a sum of bytes times numbers modulo $P$.

Third, it moves that sum into an exponent. This device is Soukhanov's, as described by [Bloemen et al.](https://eprint.iacr.org/2026/2141) The binary field $\mathbb{F}'=\mathbb{F}_2[\psi]/(\psi^{127}+\psi+1)$ has exactly $P$ nonzero elements, so $a\mapsto\psi^a$ turns addition modulo $P$ into multiplication in $\mathbb{F}'$. It is only a change of representation, and hides nothing. For example, the claim $3b_0+5b_1=8$ about two committed bits becomes

```math
\big(1+b_0(\psi^3+1)\big)\big(1+b_1(\psi^5+1)\big)=\psi^8.
```

Each factor is linear in its bit. A tree of such products can be proved layer by layer with sumchecks (the GKR protocol), without committing to anything more.

One obstacle is left. The packing applies all $n$ automorphisms of the ring to a key, and the link needs the value of each image at $\zeta$. The prover simply sends these values, and one random combination checks them all. The weights of that combination satisfy a short recurrence, so the wallet can compute them in a few thousand steps.

One link proves a *slice* of one layout: whole groups, with at most 32 panels, $2^{17}$ rows and $2^{32}$ bits. A *limb* is $n$ signed bytes, and a wider ring element is a sum of shifted limbs, which is how ranges are enforced. Let $a_e$ run over the masks in $W$ other than $\mu$, with a further index for $a_1=1$. Let $\mathrm{gd}_e$ be the message of key $e$ as a function of $s$, and 0 for a row or for $a_1$. The automorphism $`\tau_{2j+\iota}`$ maps $X$ to $X^{(-1)^{\iota}5^j}$, and $Z(i)$ is the value of $X^i\bmod(X^n+1)$ at $\zeta$.

Panels are indexed by $\nu$, and $`D_{\nu i}`$ is column $i$ of panel $\nu$. The remainders $`r_{\nu}^S`$, $`r_{\nu}^A`$ and $`r_{\nu}^B`$ go with the digits $`d_{\nu}^S`$, $`d_{\nu}^A`$ and $`d_{\nu}^B`$. The noiseless query for $\varphi_t$ has one ring element $w_t[e]$ for each $a_e$. We write $w_t[\lambda]$ for its part with the masks $\lambda$, and $w_t$ without an index for its part on the rows. All challenges come from the Fiat–Shamir transform.

1. Absorb a digest of $\mathsf{par}$, the layout, salt, place, $R$, cap and hints, and with it $R$ itself, whose bits the verifier reads. That digest, and the digest of the hints inside it, come from $\mathsf{O}$. Commit to the rows $T$, to the packing's digits and dropped parts $`d_{\nu,e,m}`$ (5 + 2 limbs, for $a_e=\chi_i$ and $a_e=1$), to the ring digits and remainders, and to the quotients for equation (c) below. There $`c_{\nu}`$ stands for $`\langle d_{\nu+1}^S,\gamma\rangle+r_{\nu+1}^S`$. The challenges are a point $r$, and a seed that $\mathsf{O}$ expands to $\varphi_0,\varphi_1,\varphi_2$ with 40-bit entries.
2. Commit to the noiseless queries $w_t[e]$ (7 limbs), and to the quotients by $q$ and $X^n+1$ (7 and 14 limbs) that make equations (a) and (b) hold in $\mathbb{Z}[X]$. The challenges are $\zeta,\eta_1,\eta_2$ modulo $P$. Put $w=\sum_t\eta_tw_t$, with $\eta_0=1$.
3. Send $`J_{e,m}=\tau_m(w[e])(\zeta)`$ for $a_e=\chi_i$ and $a_e=1$, and the four values of $w[\lambda]$ and $\overline{w[\lambda]}$ at $\zeta$. The challenge is $\xi$, which must not be $\pm 1$. Put $\xi_j=\xi^j/(1-\xi^{n/2})$, $x_j=\psi^{\xi_j}$ and $`\Theta_i=\sum_{j<n/2}\xi_jZ(i5^j)`$.
4. Product trees with leaves $1+\text{bit}\cdot(\text{weight}+1)$ now define the following tables, none of which is committed. They give $`Y_{e,i}=\psi^{w[e]_i}`$, taken as 1 on rows past $R$, and its inverse. They also give $\psi$ to the value of each limb at $\zeta$, the products $`\prod_iY_i^{D_{i,\cdot}}`$, and powers $B^a=\prod_j(B^{2^j})^{a_j}$.
5. Demand that these tables pass tests (i) and (ii) below.
6. Run GKR over $\mathbb{F}'$, down to claims about the leaves' bits.
7. Turn claims about coded bits into claims about the rows. The exact code rotates bits, and takes a sumcheck that ends in small automata for the carries. The sparse code is a table of zeros and ones that wires $Y$ to $D$.
8. Merge the claims about bits, and move them to $`\mathbb{F}=\mathbb{F}_{2^{128}}`$, where the commitments are opened. Apply the ring switch of [Diamond and Posen](https://eprint.iacr.org/2024/504), which turns claims about bits into claims about the 16-byte symbols that pack them, in the form of Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster). Open both commitments at once, as one interleaved Reed–Solomon word, within the unique decoding radius.
9. Whatever follows from the challenges, $\mathsf{par}$, the salt and the hints is *public*: $\psi$ to the values of the $a_e\varphi_t$ and of the hints at $\zeta$, one value of a table that holds $Z$, $\Theta$ and $x$, and two forms in the sparse code. The verifier takes these as inputs, and the wallet recomputes them. The link's *export* is $\tilde{T}(r)$, the multilinear extension at $r$ of the rows, read as symbols. The rest of the tie uses it to check that these are the rows under the cap.

Equation (a) says that the queries are well formed, and (b) that the replies to them decrypt:

```math
\text{(a)}\quad a_e\varphi_t-\mathrm{gd}_e(\varphi_t)\equiv w_t[e],
```

```math
\text{(b)}\quad\sum_iX^i\langle D_{\nu i},w_t\rangle+\sum_{e,m}d_{\nu,e,m}\tau_m(w_t[e])+\langle d_{\nu}^A,\overline{w_t[\lambda]}\rangle+\langle d_{\nu}^B,w_t[\lambda]\rangle\equiv(c_{\nu}+r_{\nu}^A)\varphi_t+r_{\nu}^B\bar{\varphi}_t.
```

The other two chain the panels of a group. Equation (c) is $`\langle d_{\nu}^S,\mu\rangle+\langle d_{\nu}^B,\lambda\rangle\equiv c_{\nu}`$, for every panel but the first. Equation (d) says that at the last panel the hint is $`\langle d_{\nu+1}^S,\gamma\rangle`$ less a remainder. It holds over $\mathbb{Z}$, for the integer that the client reads from the hint's bits, and so needs no quotient. What Build leaves at 0 is free within its range: $d^A$ and $r^A$ at a group's first panel, the packing's digits at the last automorphisms, and its dropped part at the first. Theorem 1 allows this, since it uses only the identity and the bound of Lemma 2, which counts all $n$ automorphisms and these terms in every panel.

The tests of step 5 are these.

- (i) The values sent are correct: $`\prod_jx_j^{J_{e,2j+\iota}}=\prod_iY_{e,i}^{\Theta_{\pm i}}`$, where the sign is $(-1)^{\iota}$, and $\psi$ raised to each of the four other values equals $`\prod_iY_{e,i}^{Z(\pm i)}`$.
- (ii) Equations (a)–(d) hold at $\zeta$ in the exponent, with (a) and (b) summed by the weights $\eta_t$.

Every table is laid out down to the bit in Appendix E of [the page on the tie](keyless-window-tie.md), in the same way as in [the program](../../code/delivery/keyless-window-tie/link). The rounds are *ground*: requiring $\mathsf{g}$ additional bits of the oracle's answer to vanish multiplies the round's error by $2^{-\mathsf{g}}$. Steps 1, 2 and 3 grind 2, 7 and 5 bits, and step 8 grinds as stated below.

**Theorem 3 (link).** Let $q$ be prime, with $`2^{40}<q<2^{56}`$, and let the link's domain and the expansion of its seed be random oracles. Suppose that the link's verifier and the wallet accept. Then decoding both commitments from the log of oracle queries gives $T$ and $(M,E)$, within the limbs' ranges, for which T3 holds on the slice and the export is true. The error is at most $Q_H2^{-121}+2(Q_H+1)^22^{-256}$, counting the verifier's queries in $Q_H$.

*Proof.* The link uses its oracle as a recursive step does. So, as in Lemma (one step) of the page on the tie, the log fixes the messages before each challenge, outside an event that the second term covers. That term also covers a seed that was expanded before it was drawn, since a query for expansion has one field in place of three. It remains to give each round a bad set of density at most $2^{-121}$. If a commitment has no decoding, the bad sets of Lemma 6 suffice, and the verifier rejects. So let the first commitment decode before step 1's challenges, and the second before step 2's. The limbs give the ranges, and $D$ is defined as the coding of the first $R$ rows.

Let $\Lambda$ be the difference of the two sides of (b), with the left side of (a) in place of $w_t[e]$, as a linear map of $\varphi$ modulo $q$. The equation $\Lambda=0$, with (c) and (d), telescopes to T3 as in Lemma 2, and all three are fixed at step 1. A nonzero $\Lambda$ vanishes on all the $\varphi_t$ with probability at most $2^{-120}$, as $q>2^{40}$, while (a) and (b) give $\Lambda\varphi_t=0$. So if T3 fails, then outside that bad set some equation is false modulo $q$ and $X^n+1$, and hence in $\mathbb{Z}[X]$ with the committed quotients. The limbs bound its coefficients by $`2^{113}<P`$, so its $\eta$-weighted sum is a nonzero polynomial modulo $P$, of degree at most $2n$ in $\zeta$ and $\eta$. Outside a set of density $(2n+3)2^{-127}$, it does not vanish at the challenges. As $a\mapsto\psi^a$ is an isomorphism, (ii) then fails if the values sent in step 3 are true.

Suppose that they are not. A false one of the four values fails (i) at once. The true $J$ satisfy $`\sum_j\xi_jJ_{e,2j+\iota}=\sum_iw[e]_i\Theta_{\pm i}`$, by Lemma ($\xi$-test) of the page on the tie. A false $J$ adds, up to a unit, a nonzero polynomial in $\xi$ of degree below $n/2$. So (i) fails outside a set of density $(n/2+1)2^{-127}$.

In each case a test fails for the true values of the trees. By Lemma (layout) in that appendix, which applies Lemmas 3 to 5 below, this or a false export leads to rejection or to a false claim about the committed symbols, and Lemma 6 catches that. With the bits ground, every round has error at most $2^{-121}$. ∎

### Following a false claim to the commitment

Let $\mathsf{W}$ be the contents of both commitments, as a table of bits in $N$ variables. Write $\mathrm{eq}(r,x)=\prod_b(1+r_b+x_b)$ and $\tilde{f}(r)=\sum_x\mathrm{eq}(r,x)f(x)$. The tables of step 4 are functions of $\mathsf{W}$, the challenges and the values sent. A *claim* $(v,\Phi)$ is true if $v=\Phi(\mathsf{W})$.

We want each round to turn a false claim into a false claim. Suppose that some open claim is false and the round's tests pass. The round *has degree* $d$ if $\mathsf{W}$, the transcript and the prover's message then fix a nonzero polynomial of total degree at most $d$, such that some new claim is false unless the challenges are a zero of it. Its error is $d$ over the size of the challenges' field. Moves on several claims may share challenges, since we need follow only one false claim.

We use four moves, in any field of characteristic 2. They are cases of (M), (I) and (O) in Section 2 of [the inner protocols of a proof tower](../short-proofs/tower-inner-protocols.md).

- To *merge* claims, add them with linearly independent polynomial weights. The degree is that of the weights.
- In a *sum round* on $\sum_xf(x)g(x)$, the prover sends a quadratic $h$, and the verifier tests $v=h(0)+h(1)$. The new value is $h(y_b)$, for a challenge $y_b$. The degree is 2, and rounds on all the variables leave a claim on $\tilde{f}(y)\tilde{g}(y)$.
- An *eq round* on $\sum_x\mathrm{eq}(r,x)f(x)g(x)$ is the same, with the test $v=(1+r_b)h(0)+r_bh(1)$.
- To *open* $\Phi=\Gamma(\Phi_1,\ldots,\Phi_s)$ for a public $\Gamma$, send $v_1,\ldots,v_s$ and test $v=\Gamma(v_1,\ldots,v_s)$. If $v$ is false, so is some $v_i$.

Step 6 walks down the product trees. Exponentiation costs little here, because squaring is linear in characteristic 2: a claim about $B^{2^j}$ at $r$ is a claim about $B$ at $r^{2^{-j}}$.

**Lemma 3 (trees and powers).** The following hold over $\mathbb{F}'$.

(a) For a public $c$, the statement that $G(x)=c(x)$ for all $`x\in\{0,1\}^m`$ becomes the claim $(\tilde{c}(r),\tilde{G}(r))$ in a round of degree $m$. A test between two tables is this for their sum and $c=0$, then opened.

(b) If $G(x)=G'(x,0)G'(x,1)$, a claim on $\tilde{G}(r)$ becomes one on $\tilde{G}'$, in rounds of degree at most 2.

(c) If $G(x)=1+\beta(x)(\omega(x)+1)$, it becomes claims on $\tilde{\beta}(y)$ and $\tilde{\omega}(y)$, in rounds of degree 2.

(d) If $\omega(j,x)=B(x)^{2^j}$ for $`j<128`$, a claim on $\tilde{\omega}(s,y)$ becomes one on $\tilde{B}$, in rounds of degrees 7 and 2.

(e) Claims on one table at $2^m$ or fewer points become one claim, in rounds of degrees $m$ and 2.

*Proof.* (a) Merge with the weights $\mathrm{eq}(r,x)$. (b) We have $\tilde{G}(r)=\sum_x\mathrm{eq}(r,x)G'(x,0)G'(x,1)$. Run eq rounds, open to the two factors, and merge with weights $1+z$ and $z$, which gives $\tilde{G}'(y,z)$. (c) As $\sum_x\mathrm{eq}(r,x)=1$, the value $v+1$ is a claim on $\sum_x\mathrm{eq}(r,x)\beta(x)(\omega(x)+1)$. Run eq rounds and open.

(e) Let the points be $y_j$, and merge with weights $\mathrm{eq}(s',j)$. The claim is now on $\sum_x\Omega(x)B(x)$, where $\Omega(x)=\sum_j\mathrm{eq}(s',j)\mathrm{eq}(y_j,x)$. Run sum rounds and open; the extension of $\Omega$ is public.

(d) Squaring is a ring automorphism that fixes bits. So $\mathrm{eq}(y,x)=\mathrm{eq}(y_j,x)^{2^j}$ for $y_j=y^{2^{-j}}$, taken coordinatewise, and $\tilde{\omega}(s,y)=\sum_j\mathrm{eq}(s,j)\tilde{B}(y_j)^{2^j}$. Open to the values $\tilde{B}(y_j)$, of which there are 127 since $`y_{127}=y_0`$, and use (e) with $m=7$. ∎

Step 7 is where $p=257$ pays off. The coded table is several times larger than the rows, but it need not be committed, since each of its bits is a bit of a row, moved and perhaps flipped.

Write $T(i,\varpi,z)$, with $`z=c+lu<8l`$, for bit $u$ of byte $c$ of element $\varpi$ of row $i$. Byte $c$ is the coefficient of $Y^c$, where $Y$ is the variable of Section 2. Append the complemented bits, by $T'(i,\varpi,z+8la)=T(i,\varpi,z)+a$ for $`a\in\{0,1\}`$. Then $\tilde{T}'=\tilde{T}+y_a$, where $y_a$ is the top coordinate. With a subscript, $Y_i$ is $\psi$ to the entry of $w$ at row $i$, for every row of the cube, and step 4 reads it through the table $Y'$ below.

**Lemma 4 (codes in the link).** (a) Bit $z$ of $Y^e$ times an element is $T'(i,\varpi,z-e\bmod 16l)$.

(b) Let $`g\in(\mathbb{F}')^{*}`$, and let $y$ be a byte with bits $y_u$. Then $g^{y-128}$ is the product of the leaves with bit $y_u$ and weight $g^{2^u}$, for $`u<7`$, and the leaf with bit $1+y_7$ and weight $g^{-128}$.

(c) In the exact code, let $C_j(i,\varpi,z)$ be the coded bits of slot $j$, given by (a) on all rows of the cube. For public $o_j$, a claim on $`\sum_jo_j\tilde{C}_j(r)`$ becomes one on $\tilde{T}$, in rounds of degree 2. The public factor is a sum over $j$ of products of $\log_2 16l$ matrices of width $j+1$. A claim on $`Y'_i=1+[i<R](Y_i+1)`$ becomes one on $Y_i$.

(d) In the sparse code, let $\sigma$ run over positions (slot, rank). Let $\mathrm{Cd}(\sigma;i;e)$ be 1 if row $`i<R`$ is dealt to $\sigma$ with power $e$, and 0 otherwise. Let $Y'(\sigma)$ and $C(\sigma;\varpi,z)$ be $Y_i$ and the coded bits of the row at $\sigma$, or 1 and 0 if there is none. In rounds of degree at most 2, claims on $\tilde{Y}'$ and $\tilde{C}$ become claims on $Y_i$, on $\tilde{T}$, and on two linear forms in $\mathrm{Cd}$, each with at most $8R$ terms. The inverses $1/Y_i$ are wired in the same way.

*Proof.* (a) We have $y-255/2=\frac{1}{2}\sum_u2^u(2y_u-1)$ and $Y^l=2$, so the element is $`\frac{1}{2}\sum_{z<8l}Y^z(2T(z)-1)`$. Bytes name the units of $`\mathbb{F}_p`$ one to one, so this form is unique. As $Y^{8l}=-1$, multiplying by $Y$ moves bit $z$ to $z+1$ and flips the bit that wraps, which shifts $T'$ by one modulo $16l$.

(b) We have $`y-128=\sum_{u<7}2^uy_u-128(1-y_7)`$, and a leaf is its weight if the bit is 1, and 1 otherwise. Let $g$ come from the table $Y'$, with inverse table $I'$. At $(s,\rho)$ the weights extend to $`\sum_{u<7}\mathrm{eq}(s,u)\tilde{Y}'(\rho^{2^{-u}})^{2^u}+\mathrm{eq}(s,7)\tilde{I}'(\rho^{2^{-7}})^{128}`$, as in Lemma 3(d); open and use Lemma 3(e). The leaves' bits extend to those of the bytes plus $\mathrm{eq}(s,7)$. Where $Y'$ and its inverse are read as 1, all leaves are 1, just as for $D=0$.

(c) Split $r=(r^{(1)},r^{(2)},r^{(3)})$ along $(i,\varpi,z)$, and give $r^{(3)}$ a top coordinate 0. By (a), the claim is on $`\sum_{i,z'}\Omega(i,z')\tilde{T}'(i,r^{(2)},z')`$, where $`z'<16l`$ and

```math
\Omega(i,z')=\mathrm{eq}(r^{(1)},i)\sum_jo_j\,\mathrm{eq}(r^{(3)},z'+ij\bmod 16l).
```

Run sum rounds, ending at $(y^{(1)},y^{(3)})$, and open. To evaluate $\tilde{\Omega}$ there, add $z'$ and $ij$ from the lowest bit up: $`z'_b+ji_b+c_b=z_b+2c_{b+1}`$ with $c_0=0$, so the carry $c_b$ is at most $j$. As $R\le 16l$, the index $i$ has at most $\log_2 16l$ bits; missing bits are 0 and contribute a factor 1. All the weights are products over $b$. So the term for $j$ is the sum of row 0 of $M_0M_1\cdots$, where $M_b[c,c']$ sums $`\mathrm{eq}(r_b^{(1)},i_b)\,\mathrm{eq}(y_b^{(1)},i_b)\,\mathrm{eq}(y_b^{(3)},z'_b)\,\mathrm{eq}(r_b^{(3)},z_b)`$ over the bits $`i_b,z'_b`$ that take carry $c$ to $c'$. For $Y'$, use Lemma 3(c). The extension of $`[i<R]`$ is 1 if all rows are present, and otherwise $`\sum_{b:R_b=1}(1+y_b)\prod_{b'>b}\mathrm{eq}(y_{b'},R_{b'})`$.

(d) A position holds at most one row. So $`Y'(\sigma)+1=\sum_{i,e}\mathrm{Cd}(\sigma;i;e)(Y_i+1)`$ and, by (a) with $16l=256$,

```math
C(\sigma;\varpi,z)=\sum_{i,e,z'}\mathrm{Cd}(\sigma;i;e)\,[z\equiv z'+e]\,T'(i,\varpi,z').
```

At a point, these are sums over $i$, and over $(i,z')$, of a weight linear in $\mathrm{Cd}$ times $Y_i+1$, or times $\tilde{T}'(i,r^{(2)},z')$. Run sum rounds and open, which leaves a claim on each weight. $\mathrm{Cd}$ has a single 1 for each row and band. ∎

The claims now concern committed bits, but at points of the wrong field. Step 8 reads them as identities of polynomials over $`\mathbb{F}_2`$, which can be tested in any binary field.

**Lemma 5 (change of field, and ring switch).** (a) Take claims $(v_a,\tilde{\mathsf{W}}(r_a))$, where each $r_a\in(\mathbb{F}')^N$ has at most $N'$ coordinates outside $`\mathbb{F}_2`$. They become one claim on $\sum_ak_a\tilde{\mathsf{W}}(\rho_a)$, with public $k_a\in\mathbb{F}$ and $\rho_a\in\mathbb{F}^N$, in a round of degree 1 over $\mathbb{F}'$ and one of degree $126(N'+1)$ over $\mathbb{F}$.

(b) Let $(e_c)$ be a basis of $\mathbb{F}$, and let $`f(J)=\sum_{c<128}e_c\mathsf{W}(J,c)`$ be the symbols. Take the claim left by (a), with its terms in groups that agree in the coordinates for $c$, and claims linear in $f$ with public weights, such as the export. If there are at most 8 groups and linear claims in all, they become one claim on $\sum_J\alpha(J)f(J)$, with $\alpha$ public, in a round of degree at most 10.

*Proof.* (a) Merge with independent challenges $\gamma_a\in\mathbb{F}'$, to get $v=\sum\gamma_av_a$. Let $`\hat{g}\in\mathbb{F}_2[\psi]`$, of degree at most 126, represent $g\in\mathbb{F}'$, and put $`\hat{\Phi}=\sum_a\hat{\gamma}_a\sum_x\mathsf{W}(x)\prod_b(1+\hat{r}_{a,b}+x_b)`$, which has degree at most $126(N'+1)$. The prover sends a quotient $`\mathsf{q}\in\mathbb{F}_2[\psi]`$ of degree at most $126(N'+1)-127$, and the challenge is $\vartheta\in\mathbb{F}$. The new claim is that $\hat{v}+(\psi^{127}+\psi+1)\mathsf{q}$ and $\hat{\Phi}$ agree at $\psi=\vartheta$, so $`k_a=\hat{\gamma}_a(\vartheta)`$ and $`\rho_a=\hat{r}_a(\vartheta)`$. Reduction to $\mathbb{F}'$ is a ring map, and takes the sum of these two polynomials to $v+\sum\gamma_a\tilde{\mathsf{W}}(r_a)$. If that is not 0, their sum is a nonzero polynomial over $`\mathbb{F}_2\subset\mathbb{F}`$.

(b) Split $`\rho_a=(\rho'_a,\rho''_a)`$ along $(J,c)$. For a group $h$, let $`\rho''_h`$ be its common part, and $w_h(J)$ the sum of its terms $`k_a\,\mathrm{eq}(\rho'_a,J)`$. Open the claim, by the weights $`\mathrm{eq}(\rho''_h,c)`$, to values $`s_{h,c}`$ for $\sum_Jw_h(J)\mathsf{W}(J,c)$. Squaring fixes bits, so true values satisfy the claims $`(\sum_ce_cs_{h,c}^{2^j},\sum_Jw_h(J)^{2^j}f(J))`$ for $`j<128`$. If the errors $\delta_c$ of a group are not all 0, some $\sum_ce_c\delta_c^{2^j}$ is not 0, since raising it to the power $2^{-j}$ gives a system whose matrix $`(e_c^{2^{-j}})`$ is the invertible Moore matrix of a basis. Merge these claims with weights $\mathrm{eq}(\varsigma,(h,j))$, giving each linear claim an index $(h,0)$ of its own. The challenge $\varsigma$ has at most $3+7$ coordinates, and the weights are public, since $`(k\,\mathrm{eq}(\rho',J))^{2^j}=k^{2^j}\mathrm{eq}(\rho'^{\,2^j},J)`$. ∎

Here $N'\le 33$, so the degree in (a) is at most 4,284, or 4,350 when the quotient is sent in whole words. Six ground bits bring that round below $2^{-121}$.

### The opening

It remains to check one linear claim about the committed symbols. The opening shrinks it level by level: fold the committed polynomials into one, commit to that one afresh, and spot-check it against the old commitment. This is step 8 of S2 in [the supplement on the flat ledger](../systems/flat-ledger-theorems-details.md), here with stratified queries, powers of one challenge as weights, and two trees.

A *level* $(\mu,k,\ell,t)$ commits, by columns, to the values of $2^{\mu}$ polynomials of degree below $k$ on $\ell$ distinct points, of which $t$ are opened. Put $`\varrho=k/\ell<1`$ and $A=\lceil(\ell+k)/2\rceil$. At level 0 the coefficients are the symbols $f$. The word there is $U=(U^1,U^2)$, the two commitments on the same points and with the same $k$, filled out with zero rows.

At each level, $\mu$ sum rounds on the row index, the *folds*, leave a linear claim on one polynomial $g$. Either the next level commits to the coefficients of $g$ over $\mathbb{F}$, with $k=2^{\mu^{+}}k^{+}$, or $g$ is sent whole. A *round of points* then draws $t$ points $x_s$ and an independent $\gamma\in\mathbb{F}$. The points come in groups, and a group has one uniform point in each of as many equal *strata*. The columns at $x_1,\ldots,x_t$ are opened. The equations that say that $g(x_s)$ is the folded column are added to the claim with weights $\gamma^s$. If $g$ was sent, sum rounds on the remaining variables reduce the claim to one value of $\tilde{g}$, which the verifier computes.

A tuple of polynomials *fits* a column if the commitment holds that column and it has the tuple's values. A column that the commitment does not hold reads as 0, cannot be opened and never fits. The word $U$ holds a column if both commitments do.

**Lemma 6 (opening).** At most one tuple fits a level's word, or $U^1$ or $U^2$ alone, on $A$ columns, and unique decoding finds it row by row. Each fold has a set of bad challenges of density at most $(\ell+2)/2^{128}$, and each round of points one of density at most $((1+\varrho)/2)^t+t/2^{128}$, fixed before the round's challenges. For the last sum rounds the density is $2/2^{128}$. Suppose that the verifier accepts and no challenge is bad. Then a tuple fits $U$ on $A$ columns, its parts are the decodings of $U^1$ and $U^2$, and the claim is true of it.

*Proof.* Two such tuples share $2A-\ell\ge k$ points in each row, and a row has at most $\ell-A\le(\ell-k)/2$ errors. Write $\pi$ for the tuple of a level, if it has one.

For all but $\ell$ challenges of a fold, a tuple that fits the folded word on a set of $A$ or more columns is the fold of a tuple that fits the previous word on that set. This is the step *Folds* in the proof of Theorem S2.2 of [that supplement](../systems/flat-ledger-theorems-details.md). It uses the proximity gap of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), Theorem 4.1; [Diamond and Gruen](https://eprint.iacr.org/2024/1351) treat interleaved codes in their Theorem 3.1. Call these $\ell$ challenges bad. If $\pi$ exists and its claim is false, call the two roots of the sum round bad too.

Call $g$ *valid* if its claim holds and it fits the fully folded word on $A$ columns. In a round of points, nothing is bad unless $g$, as sent or as read from the next level's $\pi^{+}$, is invalid. If it fits fewer than $A$ columns, the bad tuples of points are those that lie among these columns. Their density is the product of the columns' shares in the strata, which by the inequality of means, group by group, is at most $`((A-1)/\ell)^t<((1+\varrho)/2)^t`$. For any other tuple of held columns, the claim or one of the equations is false, and the at most $t$ values of $\gamma$ that make their sum true are bad.

Now let the verifier accept with no bad challenge. The summed claim is true of the $g$ that was sent, by the last sum rounds, so that $g$ is valid. A valid $g$ is the fold of its level's $\pi$, whose claim holds after the folds, and so before them. Above level 0 this is the summed claim, so the $g$ read from $\pi$ is valid one level below. At level 0, the parts of $\pi$ fit $U^1$, $U^2$ and the zero rows on $A\ge k$ columns. ∎

So the bits of step 1 are fixed by the first commitment alone, and those of step 2 by the second. Where a commitment has no decoding, only the opening's bad sets are needed.

With 22 ground bits, a round of points errs with probability at most $2^{-121}$ under the *condition on rate and queries*,

```math
((1+\varrho)/2)^t+t2^{-128}\le 2^{-99}.
```

It holds for $t=240$, 148, 120, 112 and 104, which we use when $\varrho$ is 1/2, 1/4, 1/8, 1/16 and 1/32. For a fold, $\max(0,\lceil\log_2\ell\rceil-6)$ ground bits suffice. The other rounds have degree at most 10, and need none.

### The other clauses, and recursion

These are checked by hash circuits over $\mathbb{F}$. Small gadgets each open one digest, and what they emit is matched against what others consume by a product test, at challenges from an oracle that no circuit computes. Every bit that the prover may choose is hashed into a list first. The products have up to $2^{25.5}$ factors, so 19 bits are ground at these challenges. The client has a part in this too: it multiplies the surplus into the product itself, hashes the other clear data that it reads, and tests the row counts, the boundaries, the filter, the size of an epoch tree, and that the slices cover every hint that it holds. Section 3 and Appendices D and E of the page on the tie list these tests in full.

**Lemma 7.** Let all challenges come from random oracles. On a range of valid blocks of one branch, accepted runs of these circuits, with the client's part, give every clause but *Hints*, for the links' tables $T$. Beside that of Theorem 3, the error is at most $\mathsf{CR}+2Q_H2^{-121}+2(Q_H+1)^22^{-256}+2\sqrt{Q_H\mathsf{CR}}$, with $\mathsf{CR}$ under the roots taken at twice the time. Here $\mathsf{CR}$ covers collisions and preimages of 0 under every hash that Appendix C of the page on the tie lists, and the bound holds for all accepted ties together. The same holds for an epoch tree in which no word is all ones, the value that pads it.

*Proof.* For a range this is Lemmas M, C, B, N and T of the page on the tie, and for an epoch tree Theorem K with the first part of Lemma T. The proof of Theorem Rel there turns their conclusions into our clauses. A multiset test shows that whatever is emitted is consumed. Descending from the headers, labels carry levels that fall, so every object is opened once. A token threads the objects in chain order, which places the boundaries and fills the rows. The circuits that hash rows sum their shares of $\tilde{T}$ at the link's point, and compare the sum with the export. An epoch tree is proved by layered sumchecks through the rounds of its hash. ∎

The two square roots come from forking arguments, and are the weakest terms. For a generic 256-bit hash they are vacuous at about $2^{85}$ queries, and sooner if extraction takes much longer than the adversary (end of Section 3 of the page on the tie). They become $Q_H^22^{-256}$ if the hashes that the circuits compute are treated as random oracles.

The parts are joined by recursion. The recursive step and the final proof are those of [the one-proof design](../systems/one-proof-design.md). A *software release* fixes all the circuits and shapes by a *circuit digest*. The client holds that digest, and rebuilds the final proof's public input itself. Circuits of rising rank verify the proofs below them, each rank in its own hash domain. Of these proofs' transcripts, only the final proof's is hashed by no circuit. So it alone, beside the oracle for the product test, can honestly be modeled as a random oracle with a log. For the levels below, we assume what the model would have given.

**Assumption Ex (in outline).** Take a level below the top, and the adversary together with the extractors of the levels above. Then some efficient straight-line extractor, in the same execution, achieves the conclusion and the error bound that this level would have if its hash domains were random oracles. Section 3 of [the page on the tie](keyless-window-tie.md) gives the exact statement, which also lets the adversary exchange messages with clients, as in the games of Theorem 5.

**Theorem 4 (tie).** Take the hypotheses of Theorem Tie on that page, chiefly Assumption Ex, round-by-round knowledge soundness of the recursive step, and circuits that are the ones defined there. Then on valid blocks that record no word of all ones, a straight-line extractor finds a witness for $\mathsf{Rel}$ from every tie that a client accepts, its test of the branch included, except with the probability $\kappa$ stated there.

*Proof.* This is Theorem Tie. It extracts from the final proof by its log, and then from each lower level in turn by Assumption Ex. The links give *Hints*, by Theorem 3, Lemma 7 gives the other clauses, and Theorem 2 applies. ∎

Assumption Ex is used three times, nested. The version whose cost Section 8 reports uses it up to five times, or six when a send joins several ties. Theorem 4 covers that version too, under the further hypotheses of Theorem S on that page, and each further level adds one more bracketed term to $\kappa$. That version adds two recursive steps and a proof of the circuits' own tables, which cuts the wallet's circuit files from [263 MB to 11.7 MB](../../code/delivery/keyless-window-tie/release.out). The soundness of the recursive step has only a proof sketch on its page, although the Reed–Solomon bound under it is proved in full on [the page on folded proofs](../short-proofs/folded-tower-openings.md). Only finitely many shapes have circuits, which is how (D) limits the load. Section 8 and the appendices also price larger shapes, with up to $2^{17}$ rows in Bodies and $2^{18}$ in Files. These need a wider link than the one that we lay out, which takes $2^{15}$ rows in the exact code and $2^{17}$ in the sparse one.

[Our code](../../code/delivery/keyless-window-tie) proves and checks whole ties on synthetic blocks. Its two shapes for ranges [hold up to](../../code/delivery/keyless-window-tie/hash/capacity.out) 3.6 and 11.1 payments per second, and 7 or 4 blocks of junk overflow them at 3 or 10 per second. Those for epoch trees hold up to 5.1 and 10.2. A range that no shape fits has no tie, and the wallet must wait or download its bundles.

## 5. Box and tie realize the lookup

Theorem 1 is about one key set, drawn with true randomness, on tables that are known to be good. A wallet has none of this for free. It gets its tables from a stranger, it may be rolled back, and its next question may depend on the last answer. The following client runs the program $\Pi$, and is built to meet the theorem's conditions anyway.

### The client

**Step 0: check what is public.** The client holds the circuit digest of one software release. It tests the headers' links and proof of work, back to the header of each salt, and derives the ranges, salts and segments. It refuses a range whose headers name two branches. It refuses any shape that is not on the list in $\mathsf{par}$, which bounds $N_D$. It also refuses a shape with more than $K$ panels, with more rows than its segment covers, or with $R>16l$ in the exact code. Before any upload, it verifies the tie for each root $\rho$ of the session, with the client's part of Section 4, checks its role's clear data against $\rho$, and checks the chain's roots and the caps of epoch trees directly against the headers.

**Step 1: derive the secrets.** Key set $j$ has the seed $`\mathit{sd}_j=\mathsf{O}(\mathit{fr},\mathit{hk},\mathit{sid},j)`$, and draws its $x$ and $f$ from $`\mathsf{P}(\mathit{sd}_j,\cdot)`$. The randomness of $\Pi$ and of step 2, and the kept value below, come from further domains of $`\mathsf{P}(\mathit{sd}_0,\cdot)`$.

**Step 2: ask.** A pass asks for the set $I$ of its jobs' rows as in Section 2, reducing $w$ modulo $q$ before truncating it. If those rows are unsolvable, it asks for the empty set, and the jobs are then split at random into halves. A reply is accepted only if it also passes the direct tests. A need is answered once all its jobs have passed under one $\mathit{sid}$, and one that an abort cuts short is redone from its head.

**Step 3: never use a row of $W$ twice under one secret.** The client derives these rows itself. It moves to the next key set for a second pass on a segment, for a 17th pass, or for panels past $K$. Every group but the last of a pass has $k$ panels.

If the tip is no longer served, or is lost in a fork, $\Pi$ restarts. Between sessions the client keeps the value $`\mathsf{P}(\mathit{sd}_0,\text{verdicts})`$, which it renews at every write of the cache.

It matters that $\mathit{sid}$ names every root before the first upload. The server chooses $\rho$, and has some say in the row where an object lies. If it could choose later, then a replayed $\mathit{fr}$ would give it queries for two different sets of rows under the same secret and errors.

### The hypotheses

The delicate hypothesis is (B). By Lemma 1, a set of rows is rarely unsolvable if it is chosen independently of the code. But the code is public, the adversary chooses many of the keys, and an unsolvable pass shows, because it is followed by its halves. Prints are short and have the same weakness. So we ask that the keys come first and the salt after. Call something *early* for a table if it is determined before $\mathsf{O}$ is first called on the header that gives the table's salt. Honest wallets' seeds may be taken as drawn at the start, so they are early.

- **(A) Randomness and time.** Either $\mathit{fr}$ is fresh or $\mathit{hk}$ is secret, so that one of them is 256 uniform bits that the adversary does not know. The client and $\Pi$ run in fixed time.
- **(B) Keys before salt.**
  - (i) The blocks under the header that salts a table are early for it.
  - (ii) For each wallet, table and sparse layout there is a *family* of pairs $(S,g_S)$, where $S$ is a set of rows. The family is determined by early values and the salt, through a function that makes no query to the code's domain of $\mathsf{O}$. Whenever the tables read satisfy $\mathsf{Rel}$ and $\Pi$ has received true answers, every pass of $\Pi$ on that layout asks for at most $g_S$ rows, all from $S$, for some pair in the family.
  - (iii) Under the same condition, the keys that it asks in Words lie in an early set, of a size that can be enumerated.
- **(C) Valid blocks.** The blocks under the headers are valid, and record no word of all ones. Recorded words are values of $H$, and [the chain's specification](../systems/recursive-design-specification.md) assumes that nobody finds a preimage of that word.
- **(D) A sound tie.** The circuits of the software release are correct, and a straight-line extractor finds a witness for $\mathsf{Rel}$ from every tie that a client accepts, except with probability $\kappa$ in all, as in Theorem 4.

In (A), a secret $\mathit{hk}$ is used only as an input of $\mathsf{O}$, and is otherwise independent of all that the adversary sees, the outputs of $\Pi$ included. Suppose instead that $\mathsf{P}$ derives it from a uniform secret, which the wallet otherwise uses only as a key of $\mathsf{P}$ on other inputs, or hashed into $\mathit{sid}$. Until the adversary queries $\mathsf{O}$ at $\mathit{hk}$, that hash matters only as a name for the wallet. So to bound the chance of such a query we can replace $\mathsf{P}$ under that secret by a random function, which adds $\mathsf{PRF}$ for each wallet to the error $\varepsilon_0$ below.

Part (i) of (B) is about the chain. One expects it to hold, since the header commits to the blocks by hashes, but those hashes are computed in circuits and are not oracles, so we assume it. Parts (ii) and (iii) are properties of the program. The adversary may steer $\Pi$ to any set that its family allows after seeing the code, so a program needs either few sets of full size or small passes. Proposition 2 in Appendix B proves both parts for the wallet of Section 6.

### The theorem

Let $Q_K$ count the key sets of honest clients, and take $\mathsf{PRF}$ against non-uniform attackers. Advantages are for the time of the adversary, the honest clients and the extractor, plus $(\dim x)^3$ for $`\mathsf{KD}_m`$. There are four new errors.

- Derived randomness costs $\varepsilon_0=Q_K(\mathsf{PRF}+Q_H2^{-256})$.
- The Gaussian samplers err by $`\varepsilon_{\mathrm{sm}}`$ per key set.
- Unsolvable passes cost $`\varepsilon_{\mathrm{co}}=Q_H2^{-256}+\sum_{(S,g_S)}\varepsilon(|S|,g_S)`$, with the sum over the family. A solver that can fail on a solvable set adds its own error for each pass.
- Matching prints cost $`\varepsilon_{\mathrm{pr}}=\mathsf{PRF}+\bar{f}`$. Here $\bar{f}$ is the expected number of pairs of a key in the early set and another word of the table whose prints agree in the bucket and the stored bits, for a random function.

The last two are summed over wallets, and over the salts and shapes that a server can present. The number of salts is the number of tips times $\omega$, which bounds the queries to $\mathsf{O}$ on headers of valid work at one height.

**Theorem 5 (box and tie realize the lookup).** Assume (A)–(D), and let $\mathsf{par}$ meet the conditions of Theorem 1 at the ranges that the tie proves. Then the following hold for any servers, replies, replays, clones and other clients.

(a) *Privacy.* There is a simulator for $\mathcal{F}$, which runs the client on empty sets with true randomness and exact samplers, and uses the extractor only for blocks that were never published. The advantage in distinguishing the adversary's real view, with all outputs, from the simulated one is at most

```math
2\kappa+4\mathsf{CR}+\varepsilon_0+Q_K\big(2k(\mathsf{KD}_m+8\varepsilon)+\varepsilon_{\mathrm{sm}}\big)+\sum(\varepsilon_{\mathrm{co}}+\varepsilon_{\mathrm{pr}}).
```

(b) *Binding.* The client accepts a false row, or a false answer of "absent", with probability at most $\kappa+\mathsf{CR}$. Ruling out a false match adds $`\sum\varepsilon_{\mathrm{pr}}`$, and ruling out a number of passes other than $\mathcal{F}$'s adds $`\varepsilon_0+\sum(\varepsilon_{\mathrm{co}}+\varepsilon_{\mathrm{pr}})`$.

(c) *Direct tests.* The leaves, note commitments and rows of Files that the direct tests cover are true except with probability $\mathsf{CR}$, even without (A), (B) or (D). Everything else rests on (D), including memos, heads, actions' second words, answers from Words, and the filter.

(d) *Correctness.* On tied tables that steps 0 and 3 admit, with Build's digits, a key set refuses a true reply with at most the probability of Theorem 1(c) plus $`\varepsilon_0+\varepsilon_{\mathrm{sm}}+\kappa+\mathsf{CR}`$.

*Proof.* We pass through five games.

*Game 1: true randomness.* Barring a collision, sessions with equal $\mathit{sid}$ have equal inputs. By (A), we can give each $(\mathit{fr},\mathit{hk},\mathit{sid},j)$ a uniform seed, and then use true randomness and exact samplers.

*Game 2: true tables.* Extract a witness at each accepted tie. Stop if it fails $\mathsf{Rel}$, or if two witnesses differ in the blocks under one header or in the rows under one $\rho$. For each $\mathit{sid}$ and each of its hints, keep the first $(M,E)$ extracted.

*Game 3: verdicts from the noise.* Accept a reply exactly when $`|h+\delta|<\theta`$, and then return the true rows $T_I$. Return the true rows for whole reads too. By Theorem 1(a), T2 and T3, this changes nothing short of a collision. The proof of Theorem 1(a) holds for every $x$, $f$ and solvable $I$, so it needs neither Game 1 nor independence. With T4, this gives the first claim of (b). As $\mathit{sid}$ fixes the inputs of $\Pi$, the jobs, sets and panels of the run in which all passes accept are now functions of $\mathit{sid}$ and the program's randomness, and are independent of $x$ and $f$.

*Game 4: ideal answers.* Give $\Pi$ the answers of $\mathcal{F}$, and never split a pass. By T1, T4 and T5, and because needs are answered whole, the first difference from Game 3 is an unsolvable pass or a match of the prints of unequal words. Until then all answers were true, on tables that satisfy $\mathsf{Rel}$, so (B) applies. The difference needs one of two events for some salt: a pair $(S,g_S)$ has an unsolvable subset of at most $g_S$ rows, or a key in the early set matches another word. Fix everything up to the query that makes the salt, which fixes the early values. The salt is uniform, so the code's domain has not been queried at it, except with probability $Q_H2^{-256}$. Then the code is independent of the family, and Lemma 1(b) bounds the first event. The second can be tested with oracle access to $\mathsf{P}(\mathit{salt},\cdot)$, given the early values as advice, so its probability is within $\mathsf{PRF}$ of that for a random function. This gives the rest of (b).

*Game 5: empty queries.* One key set at a time, give $(w,h)$ to the adversary and replace every $I$ by the empty set, by Theorem 1(b), which does not need the sets to be solvable. The reduction holds the wallet's keys, extracts before the first upload, and adds $\Delta 1_I$ as each pass comes due. A refusal ends $\mathit{sid}$, so every run under one triple, replays included, uploads a first part of the same $w$, and its verdicts are functions of $(w,h)$, $M$ and the replies. Any other triple has a fresh $x$. The verdict is now whether $`|v|<\theta`$, which needs no witness, so we drop the stop of Game 2. This is the simulator's game, which gives (a).

The direct tests do not use the tie, which gives (c). Part (d) is Theorem 1(c) in Game 3, where $(M,E)$ is extracted before the first upload and the sets are independent of $x$ and $f$. ∎

Appendix A evaluates the errors for the wallet of Section 6, at $\omega=1$. Unsolvable passes cost about $2^{-47}$ per window. The weak point is the 44-bit print, which costs up to $2^{-23}$ per send for a wallet with 116 notes. Each further bit of print would halve that. The theorem sums this term over wallets, where it [reaches 1](../../code/delivery/private-batch-lookup/terms/summed.py) after about $10^7$ sends. It can instead be read for one wallet alone, by counting the other wallets among the clients that the adversary plays. Then $Q_K$ and the sums cover that wallet only, while $Q_H$ and the time count the others' work. For one wallet over a year, the prints cost about $2^{-15}$ at one send per day, and the lattice term carries a factor $2kQ_K\approx 2^{14}$. The flood's sampler settles about one draw in $2^{39}$ by a slower path, so [our code](../../code/shared/box-arithmetic/arith.h) does not quite run in the fixed time that (A) asks.

We have no quantum form of the theorem. The proof of Theorem 1 never rewinds, and fixes the masks before the adversary starts, so it holds against quantum attackers if KD does. But a Grover search would turn $Q_H2^{-256}$ and the tie's $Q_H2^{-121}$ into terms of order $Q_H^22^{-256}$ and $Q_H^22^{-121}$, the second of which reaches 1 near $2^{60}$ queries. *Early* values, $\omega$ and the extractor's log all rest on a list of queries, which superposition removes. The forking arguments behind Lemma 7 rerun the prover.

### What goes wrong without the hypotheses

All the secrets of a key set come from its seed, and the adversary sees when the client acts, hence (A). Each of the other three rules out an attack on our client.

Without (B), the adversary picks keys after seeing the code. It chooses $g-1$ slots, and $g-1$ rows that lie within them and span them. A pass with these rows and one hidden row is unsolvable exactly when the hidden row lies within those slots too. In [a test](../../code/delivery/private-batch-lookup/session/adaptive_keys.py), a greedy choice among 101 known rows was enough in half of 20 codes for a pass of size 56, and among 150 for size 120.

Without (C), a tied table can hold a row that fails the client's tests. Let a miner commit to an epoch tree in which two neighboring words $`a<b`$ of row 7 are exchanged. The clause *Files* still holds, since these are the rows under the header's cap. A wallet that tests the order of the words refuses exactly when it asks for row 7. One that does not finds a gap for $a$, between its predecessor and $b$, and takes a spent note for unspent.

Without (D), a server that forges a tie chooses the hints, and we are back at Proposition 1. Since one tie serves every wallet, so would one forgery.

## 6. A payment protocol on the lookup

A stateless wallet does not know which row to ask for, since it keeps no record of who might pay it. So the payer attaches an 8-byte *tag*, computed from the payee's address and the payment itself. The wallet downloads about 11 bytes for each payment on the chain, tries all its keys on each, and fetches the matches privately.

The catch is built in: whoever can pay an address can compute its tags, and so can recognize them. [The protocol's own page](../wallets/flat-lookup-payments.md), which calls it FL, has the complete rules. Theorem 5 covers the wallet's reads, under the hypotheses of Proposition 2 in Appendix B. What the tags and the pattern of reads reveal about payments is a further question, on which we have a conjecture and a list of leaks. Letters introduced in this section are local to it.

### What we start from

In the recursive design, an untrusted computer, the *host*, lays out a payment as a *plan*. A stateless *device* holds the seed and shows the plan for approval, with a fingerprint of each payee's address. The design's *eight-key memo* (Appendix A of [its specification](../systems/recursive-design-specification.md)) has one ML-KEM *entry*, perhaps a filler, for each group of four actions. It also has a *record*, from which the payer recovers the change and the *fee note*, which returns the unused part of the fee allowance.

Addresses are reusable, and a wallet scans under 8 KEM keys per account. The *closure* of a seed is what its reader finds in all the blocks above its birthday. We use two results on this memo.

- *Delivery.* Given witnesses for the chain's proofs, an approved bundle pays just what was shown, and payer and payee find their notes from their seeds. It assumes that the transparent pool spends each coin once and creates distinct mints. The exceptions are a break of the hash and a KEM decryption error, on randomness that the host influences. This is `whole_paid` [in Lean](../../lean/shared/recursive-ledger/LedgerRules/DefaultMemoEnds.lean), and Theorems 9 and 10 of [a simplified ledger](../systems/recursive-pruned-ledger.md).
- *Privacy.* On valid chains the memos can be simulated from a stated leak, if each key is declared known or secret when it is made. This is Theorem MS in Appendix G of the specification, which has the other hypotheses. Its game has no caches, clones or time, and it stops if a hash or note commitment of an honest plan is mined in some other bundle. That this is unlikely, and that the theorem composes with the ledger's own privacy, is Conjecture MJ there.

### Tags and marks

The tags fit in bits that the memo can spare, so seeds and wallets change, but no length, consensus rule or proof does. The format has to be adopted at genesis. It uses no dates or counters, and an address can be paid any number of times.

A seed has one of two *kinds*, which its addresses' fingerprints bind. Kind 0, the default, scans as before. Kind 1 reads by tags. It has a single, unshared account with 4,096 KEM keys, and is funded only by shielded payments, never by mints or from the transparent pool of public coins.

Let $A$ be the hash that a bundle's last group publishes. It is signed, unpredictable, and can be mined only once. If entry $a$ of the bundle's $c$ entries is for the KEM key $\mathit{ek}$, then

```math
\nu_a=H(A,a),\qquad k=H(\text{memo parameters},H(\mathit{ek})),\qquad\text{tag}=\text{AES-256}_k(\nu_a,z),
```

where $z$ names the branch and the chain. One entry for each displayed payee of kind 1, the payer's own addresses included, carries such a tag, and the others carry $H(k_1,A,a)$. So that the payer can find its own bundles, the memo also has a *mark*, which is $H(k_0,\nu_0,z)$ for a payer of kind 1 and $H(k_1,A,c)$ for kind 0. Here $k_0$ and $k_1$ are secrets of the payer. Nonces $\nu$, tags and marks are all cut to 8 bytes.

A host could make a payment unfindable by writing a wrong tag. So the device recomputes the mark and every tag. It also checks the kinds, the widths of the fields, the memo's version and length, that the fee note, if any, is the payer's own, that there is one if the payer is of kind 1, and that $c\le 32$. A reader of kind 1 opens an entry only if the tag is its own, the memo's version and length are right, and $`a<c\le 32`$. It counts a bundle as its own, or *marked*, if the mark matches and the record opens.

For each entry, the filter of Section 3 holds the nonce and the top 27 bits of $s\cdot\text{tag}$, and for $a=0$ the top 15 bits of $s'\cdot\text{mark}$. The products are in $`\mathbb{F}_{2^{128}}`$, with *multipliers* $(s,s')=\mathsf{P}(\mathit{salt},\text{version},\text{branch},\nu)$. Since these are drawn after the tags are mined, a wrong tag matches only by chance (Lemma Q in Appendix B). Sorting saves bits of the nonces, so that an item [takes 89 bits](../../code/delivery/private-batch-lookup/costs/daily.out) at 10 payments per second. The wallet tries every key on every item, and skips no run that matches. A run is a *hit* if a whole tag or mark in it is right.

### Syncing and sending

The lookup hides which rows are read, but not when or how many. So a wallet reads each window on a *schedule*, at some time from 10 to 58 blocks after it ends. If it was asleep, it reads on waking, and pads the number of windows to a power of two. Only an always-on host acknowledges payments unprompted, 64 blocks after the window. The *window cursor* and the *epoch cursor* are the heights up to which it has read windows and epoch trees.

After a fork, a *sync* first drops what it knows of the first window that has lost a block and of all later ones, and starts again from the seed if the fork reaches below the epoch cursor. It then makes a fixed series of passes for each window: one over Tags, and two over Bodies, each with two jobs for received bundles and two for its own. Whatever does not fit is *backlog*, and waits for a scheduled hour, when it is worked off oldest first. Last, it reads the unread epoch trees in order, 116 notes to a pass, but only up to the lowest backlog. So the epoch cursor never passes a hit that is unread. The words of the wallet's own bundles, and the notes that they spend, are kept until the epoch cursor passes the bundle.

A *send* first checks that its inputs are unspent, along with the first input of each earlier plan whose fate is unread. It asks for their nullifiers, eight to a pass, in the unread epoch trees and then in Words, for all later windows and the range at the tip. The tip is the newest that lies at least 10 blocks below the wallet's newest header. The send also fetches two rows of Bodies. A spent input ends the payment, but the reads run to their end.

A user who cannot wait may ask for a *look* at the range at the tip, which moves no cursor. A payer can also hand over a bundle with its paths. The wallet checks the paths against the headers and, if that bundle is 10 blocks deep, tries it under the one key that the payer names. It takes the note only if the bundle lies above the epoch cursor.

### What holds

**Theorem 6 (credit and sync).** Let devices, readers and tables agree on the chain's identifier, memo versions and kinds, and let birthdays be true. Take the hypothesis and the exceptions of Delivery, with any bound on decryption errors multiplied by $4096/8=512$.

(a) For any hosts, and whatever funded it, an approved and mined bundle has its change and fee note in the payer's closure. Each payee's note is in that payee's closure, if the fingerprint was honestly issued and the user compared it. A reader of kind 1 that sees only the hits and their bundles finds exactly the closure.

(b) Run the wallet over $\mathcal{F}$, with a cache that honest sessions wrote on any valid chains, and suppose that no run is longer than 16. Then every hit below the window cursor has been read or is in the backlog. Below a height that lies under the window cursor and all backlog, the wallet has found every note of the closure and every marked spend. A note that it holds as unspent was not spent below the epoch cursor. A send accepts no input that was spent in a tied range below its tip, which is 10 to 17 blocks deep, apart from the windows too large for any shape, which it skips with a warning. Given honest servers with archives, the backlog at the start of a scheduled hour is settled in finitely many passes.

*Proof of (a).* The device tests the memo's length, so all its entries are in Tags. The fingerprint binds the kind and $H(\mathit{ek})$, so payer and payee hold the same $k$. Both $A$ and $a$ are signed, the fields that were shortened to make room for the tag are still encoded one to one, and a reader's tests look at one bundle alone. Delivery does the rest. ∎

*Proof of (b).* We show that every write of the cache keeps four facts, relative to the chain of its newest header. (1) What it holds is true of blocks of that chain. It was read as true answers, or from a bundle that was handed over, whose paths to the headers fix it barring a collision. (2) Each hit below the window cursor is read or in the backlog. (3) The epoch cursor lies at or below the window cursor and all backlog, and the words of each marked bundle read above it are kept. (4) Each note held as unspent is in no epoch tree below the epoch cursor.

An empty cache has both cursors at the start of the birthday's epoch. The window cursor passes a window only once all its matching runs have been asked, with each hit read or recorded as backlog, or the need for them recorded. A hit matches in the filter, and the keys do not change, so no window has to be searched twice. Backlog is removed only when it is read or replaced by smaller backlog. The epoch cursor passes a tree only when neither the window cursor nor backlog lies below the tree's end, and every note held that was born below that end, and is not spent below it by a marked bundle, has its rows or is spent by a later marked bundle. Notes found in the tree are marked spent, and a note that a valid later block spends was unspent in that epoch. A note learned later is born above that cursor. Windows and backlog lie above it by (3), and J4 in Appendix B asks it of looks, sends and handovers. In a fork, the window cursor falls to the start of the first window lost, if it was higher. Everything about the blocks from there on is dropped, and by J6 no note or marked bundle from lower blocks is, so (1) and (2) survive. Epochs are whole numbers of windows. An epoch tree is a function of its epoch's blocks, so (3) and (4) survive unless the fork reaches below the epoch cursor, in which case the cache is emptied. That covers a note whose marked spend is dropped: a valid chain spent it above the cursor, so it is in no tree below.

Facts (2) and (4) are two of the claims. Below the window cursor and the backlog all hits are read, which by (a) gives the closure. A marked spend is a word of a marked bundle, and by (3) it is tested against notes that are learned in either order. For a send, (4), the unread trees and then Words cover each input from its birth to the tip, apart from windows too large for any shape, which have no tie and which a send skips with a warning. Tips are 8 blocks apart, which gives the depth. Last, an owed need takes at most 14 passes and a whole read, each pass over Bodies settles a debt or a part of one, and newer backlog waits its turn. ∎

The 64-bit nonce sets some limits. Seventeen equal nonces would make our wallets refuse a window for good. [That takes](../../code/delivery/private-batch-lookup/terms/chance_passes.py) about $2^{63}$ queries to $H$, or at most $2^{36}$ quantum ones by 16 Grover searches for one nonce. A repeated nonce also repeats a tag.

**Theorem 7 (repeats and copies).** Model $H$ as a random oracle and AES as an ideal cipher, and omit the terms that separate a random permutation from a random function. Let honest hosts make $m$ tags under one key $k$ in one branch. Take an attacker that sees these tags and makes $Q$ queries to $H$ and AES, among them those for the nonces of its entries. Let $H(\mathit{ek})$ be uniform and independent of all else that it is given, so that it holds no address with that key. Except with probability $\binom{m}{2}2^{-64}$ the nonces are distinct, and then the tags look uniform unless the attacker queries $H$ at the input that gives $k$, or AES under $k$, which has probability at most $Q2^{-256}$. If the attacker writes $r$ entries in bundles whose hash $A$ is not that of an honest plan, then one of them has the right whole tag under $k$ with probability at most $(Qm+r)2^{-64}+Q2^{-256}$.

*Proof.* Each query names $H(\mathit{ek})$ or $k$ with probability $2^{-256}$. Each honest plan has a fresh $A$, so its nonces are uniform. The attacker's nonces come from queries at other values of $A$, and each such query meets a given honest nonce with probability $2^{-64}$. At a nonce that has not been shown, the tag is uniform. The same holds for the marks of kind 1, with $H$ under $k_0$ in place of AES. ∎

A different bundle with an honest plan's $A$ could simply repeat that plan's tags. That the ledger's proofs and signatures keep such a bundle off the chain is part of Conjecture MJ.

A copy makes its wallet fetch up to three rows of Bodies, where a sync pads to four. So a server can notice two copies, or one beside two real receipts. Among a year's payments at 10 per second, an attacker [can copy](../../code/delivery/private-batch-lookup/terms/chance_passes.py) some tag of our protocol with $2^{36}$ queries, or about $2^{17.5}$ by a Grover search with quantum access to the list of nonces. Copying one tag twice takes about $2^{50}$, but two copies need not be of one tag to reach one wallet. Suppose that these payments go to a million wallets, equally often and at random times, and that the attacker mines all its copies in one window. Then 1,200 copies, for $2^{46}$ queries, include two for one wallet with probability 1/2. With the same probability, 12 copies, for $2^{39.4}$ queries, include one for a wallet that has two or more real receipts in that window. Two copies of a chosen entry take about $2^{65}$ queries, or $2^{33}$ by Grover search.

**Conjecture 8 (what leaks).** Assume (A), (B)(i), (C), (D) and the hypotheses of Privacy and of Proposition 2. Model AES and the hash of $\mathit{ek}$ as ideal, and let no payment be funded from the transparent pool. Then the adversary's view can be simulated efficiently from the eight-key memo's leak and the following:

- the kinds of the addresses that it holds, and every entry to their keys;
- the draws made in issuing addresses, and the verdicts on bundles that are handed over;
- which sessions are replays, and the times, network endpoints, headers, tables and passes of the client when it is run on the hits alone, with a copied tag counted as a hit, and on the further rows of Files for nullifiers that the adversary has seen.

The error is that of Theorem 5 and Lemma 8 below, and of Privacy at 4,096 keys, plus the repeats of Theorem 7 and the terms of Appendix B.

This is Conjecture F5 of the protocol's page, whose Appendix B has our evidence. An address counts as held in the sense of Theorem MS, which includes some whose strings are never shown. The error adds up over honest wallets, and a wallet's honest payers of kind 1 have to be counted with it. In brief, once Privacy is applied, only the tags read an $\mathit{ek}$ that lies under a secret viewing key and in no held address. So its $k$ is uniform, and its tags can be programmed when an address with that key is first held. Runs that match by chance do so independently, and the wallet reserves jobs for them, so their number does not show unless it overflows the reserve.

The terms for chance matches come to about $2^{-23}$ per year, and those for epoch trees reach about $2^{-10}$ when a tree is filled with junk, both times $\omega$ (Appendix B). The second figure is for nullifiers that the adversary has not seen. The conjecture leaves out the transparent funding by which newly issued coins enter the pool.

### What it gives up

The protocol buys its bytes with privacy. Its addresses are reusable, but payments to them are not [unlinkable for those who hold them](../../goals.md#r41). These are its main leaks and attacks.

| Who | With the eight-key memo | With tags, for kind 1 |
| --- | --- | --- |
| Anyone reading the chain | Sees the number of groups | The same. Transparent funding or a long text shows kind 0 |
| A holder of two of a wallet's addresses | Links them with probability 1/8 | 1/4,096, and some pair among 75 with probability 1/2 |
| A holder of one address | Learns nothing more | Sees every payment to its key, for life, and can censor them |
| A server, honest or not | Sees the endpoint, time and height | Also the role, time asleep, birthday, cursor, a lost cache, load beyond the pads, backlog and class of hardware |
| A server with a payer | Finds the endpoint, by delays | Finds the endpoint, or a spend that follows a look, for at most one fee |
| A server with a holder | The same | Finds the endpoint or detects receipts by making up to 5 payments, and detects sends by making up to about 100 |
| A server that has seen a dropped plan | Learns nothing more from reads | Can force an extra pass and so find the endpoint, with about $2^{40}$ hashes and 240 or 480 mined words (Appendix B) |
| Anyone filling blocks with junk | Raises reads to 2,400 MB of bundles per day | To 20–24 MB in the worst pattern that we cost (Section 8), if servers can prove such shapes. A holder [adds 0.1–0.6 MB](../../code/wallets/flat-lookup-payments/flood.py) per entry, at one to three rows, up to about a scan |

So a public address needs a second seed, of kind 0. Even without a server, a holder can hide a receipt from a look by sending 16 tagged entries, or 32 where a pass over Tags has size 120.

The wallet also learns of its own payments late. A clone or a rolled-back wallet can *pay twice*, settling one debt with two valid payments. It shows a warning when it has fallen further behind than a window or has unread marks, among other cases, and the user is then to hold back any retry. With no warning it can still miss the last $512+17$ blocks, and a plan usually expires within 46, which makes 575 blocks or 12 hours, against one hour with the eight-key memo. If a send is dropped, which costs an attacker nothing, a retry waits for an epoch tree: on average half an epoch, the tree's 512 blocks and 34 for the schedule, or 54 hours.

Last, money now rests on the tie. Finding payments depends on it, as do knowing that a note is unspent and paying only once. A server that forged a tie could make a mined plan look unpaid, even to a wallet whose cache is intact (Section 3 of [the protocol's page](../wallets/flat-lookup-payments.md)). A credited note would still be a real note of the wallet's, by Theorem 5(c).

### A variant with channels

The filter grows with the traffic because it has an item for every payment. An idea for avoiding this is to use [the fee note as a channel](../wallets/fee-note-channel.md). A later payment between two parties is then found by a nullifier that the payee can compute, which is a lookup in Words, and only first payments need a tag. Theorem 6 and Proposition 2 do not cover such a wallet, since a hit would teach it new keys.

## 7. A lower bound

The box uploads a number for every row, and downloads little more than the rows that it wants. Longer rows shrink the upload and swell the reply. Could both be small? Not if the reply is linear in the table and in the query. Roughly, the product of the two lengths is then at least the size of the table times that of the batch. Letters in this section are local to it.

Here is the model. The table $D$ ranges over $F^N$, for a finite field $F$, and the client knows nothing else about it. The client sends $x\in F^a$ under ideal encryption, and some clear data $u$ that is independent of its needs. The server returns an encryption of $T_u(x)D\in F^r$, where the entries of the matrix $T_u(x)$ are polynomials in $x$ of degree at most $d$. A set $S$ of $Q$ positions is *served* if, for some $x$, the reply determines $D$ on $S$ for every $D$. If $S$ is not served, then any decoder errs on at least half of the tables.

**Theorem 9 (product bound).** For each $u$, at most $\binom{r}{Q}\binom{a+dQ}{dQ}$ sets are served. If $d\ge 1$, $1\le Q\le r\le N$, and each $S$ is served with probability at least $1-\delta$ over $u$, then

```math
N(1-\delta)^{1/Q}\le r\Big(\frac{e(a+dQ)}{dQ}\Big)^d.
```

For $d=1$ and $\delta=0$, this says that $r(a+Q)\ge QN/e$.

*Proof.* We give each served set a polynomial, and show that these are linearly independent in a small space. If $x_S$ serves $S$, then the unit vector of each position in $S$ lies in the row space of $T_u(x_S)$. So some $Q\times r$ matrix $L_S$ makes $L_ST_u(x_S)$ the projection to $S$. Let $c_i(x)$ be column $i$ of $T_u(x)$, and put

```math
g_S(L,x)=\det\big(Lc_i(x)\big)_{i\in S}.
```

At $`(L_{S'},x_{S'})`$ this is 1 if $S=S'$, and otherwise 0, since some column vanishes. So the $g_S$ are independent. By the Cauchy–Binet formula, each is a combination of products of a $Q\times Q$ minor of $L$ with a monomial in $x$ of degree at most $dQ$. This gives the count.

Some $u$ serves at least a fraction $1-\delta$ of the $\binom{N}{Q}$ sets. Now use $\binom{N}{Q}/\binom{r}{Q}\ge(N/r)^Q$ and $\binom{i}{j}\le(ei/j)^j$. ∎

Over a field with at least $N$ elements, a Vandermonde code like our exact code needs only one symbol to a row, and has $d=1$, $a=N$ and $r=Q$. For $Q$ much smaller than $N$, that is within a factor of about $e$ of the bound.

The model covers the box as a reader of arbitrary arrays, but not our tables, which have structure and clear data. It counts symbols and not bits, and schemes with two levels of encryption or several rounds lie outside it. [Ostrovsky and Skeith](https://eprint.iacr.org/2007/064) prove earlier algebraic lower bounds for computing on encrypted data.

## 8. Costs

### Keeping headers

Step 0 tests every header under every table that it reads. A send reads the closed windows since the last epoch tree, of which there are 1 to 8. Rereading the headers of 4.5 windows, at $512\cdot 1.5$ kB each, would add 3.5 MB. Our costs assume that the wallet keeps a summary of each window instead.

**Lemma 8 (kept headers).** Let the cache be a single snapshot, under a 128-bit MAC computed by $\mathsf{P}$ with a secret key of the wallet, which also covers $\mathsf{par}$, the software release and the wallet's keys. For each window whose headers a session has all tested, let it keep the last header, whether all its headers name that header's branch, the hash of the block before the window, the last *chain value*, a running hash of each block's head and root that starts from the hash of that earlier block (Section 2 of [the page on the tie](keyless-window-tie.md)), and whatever the rule for proof of work looks back on. For the newest window, let it also keep each block's branch, head, roots and hash. Let these values be written at steps of $\Pi$ that do not depend on the answers. The last header gives the window's salt and, for the first window of an epoch, the salt and root of the previous epoch's tree.

Let step 0 use each kept value only for its own blocks, and only if the kept windows chain without a gap to the newest, which in turn is linked to the tip by headers read now. Windows that have left the chain are dropped until one links, and any write of the cache saves this. For a closed window, step 0 gives the tie the kept chain value. If it needs the blocks' roots, it takes them from the clear data with the heads, and checks that they hash to that value. A range at the tip may start inside a kept window. Step 0 then uses that window's kept branches, heads, roots and hashes, or rereads its headers if these were not kept. Then Theorem 5 holds, with $\mathcal{F}$ also showing which headers are fetched, and with an added error of $\mathsf{CR}$, $\mathsf{PRF}$ for each honest wallet, and $2^{-128}$ for each load of a cache. Part (c) then also needs the MAC key to be secret.

*Proof.* Replace each wallet's MAC by a random function. Barring a forgery, every snapshot that loads was written in this way, even if it was cloned or rolled back. Step 0 uses headers to test links and work, to compare branches, to derive salts, to recompute the chain value, and to check roots and caps. The kept windows passed the first test when they were kept, and the headers read now are tested from the values kept for the newest window that links. Barring a collision, that window's last header fixes all earlier headers, so every kept value is the one that rereading would give, and heads and roots that match the chain value are the true ones. So step 0 decides as it would on rereading the headers. Last, $\mathit{sid}$ hashes the cache and the headers read now, which together fix all the headers that it names in Section 1, so the games of Theorem 5 are unchanged. ∎

The headers fetched show the newest window in the cache, and so how far behind the wallet is, or that its cache is lost or rolled back. They depend on no key and no answer.

With a gap between the windows, or with a separate MAC on each value, a cache could mix two forks.

### Bytes

[One script](../../code/delivery/private-batch-lookup/costs/daily.py) computes [all the byte counts](../../code/delivery/private-batch-lookup/costs/daily.out) of this section. A day's traffic includes headers and the wallet's uploads, and is for a wallet that pads its passes and sends once. It leaves out the tie's circuit files, which a wallet fetches once for a software release and keeps: [21.5 MB](../../code/delivery/keyless-window-tie/release.out), with the circuits that join a send's ties. From [the page on the tie](keyless-window-tie.md) we take 64 kB for the tie of a range, 69 kB for that of an epoch tree, and 4.7 kB on average for each further range that a send joins to the first. The filter is fetched separately, with a tie of its own. A payment has 2,272 bytes on chain, with ML-KEM-1024. For the baseline wallet [we estimate](../systems/payment-layer-costs.md) 416 bytes, or 2,016 for the first payment between two parties, which we take to be one in five.

| MB per day, by payments per second | 1 | 3 | 10 | 100 |
| --- | --- | --- | --- | --- |
| Scanning wallet | 198 | 591 | 1,965 | 19,632 |
| Stateless wallet with tags, on schedule | 6.2 | 8.5 | 16.7 | 108 |
| Baseline wallet, on the same schedule | 4.7 | 5.1 | 6.1 | 11 |

![Daily traffic against load, on logarithmic axes. The wallet with tags starts beside the baseline and then grows with the load, far below the scan.](figures/private-batch-lookup-2.svg)

*The cost model, dashed beyond ten payments per second.*

The first three figures with tags use a fixed list of shapes. The baseline and the last column choose shapes freely, and read Words by the sparse code. Blocks [hold](../../code/systems/recursive-design-specification/bytes.out) about 12 payments per second, and the relay rules admit 6.7. So the last column supposes larger blocks. It also reads the prefixes of Files privately, which $\mathsf{Rel}$ does not cover.

At 10 payments per second, a window or a look takes 6.5 MB, and a send 1.6 MB. Of the window, 4.3 MB is the filter and 0.8 is headers. Bodies takes 0.6, Tags 0.3, and the key sets and ties 0.5. So four fifths of it is downloaded in the clear, and it is mainly the filter that grows with the load.

Off schedule the wallet reads more. If it is opened once a day, it pads two or three windows to two or four, and with a look it takes 12.3 MB at 3 payments per second and 24.8 MB at 10. Restoring a year from the seed takes 2.6 and 5.5 GB, against 216 and 717 GB for a scan, and a seed with no birthday must start from genesis. When junk fills the blocks, the worst of five patterns brings the wallet with tags to 23.4, 23.0 and 20.0 MB per day at 1, 3 and 10 payments per second, on two shapes larger than those that the tie covers, with ties counted at the same size. Long memos bring the baseline wallet to 6.5, 6.3 and 6.9.

### Time and storage

The wallet saves far less computation than traffic. At 10 payments per second it makes 3.5 billion trials per day. On a server core [they take](../../code/delivery/private-batch-lookup/trial/time.out) 4.3 s with 512-bit AES instructions, or 10.5 s with 128-bit ones. A scan of one account's eight keys, at [6.7 µs per payment](trial-decapsulation.md), takes 5.8 s, and the eight accounts that a scanning wallet reads, which share part of the work, [take 23 s](../../code/delivery/trial-decapsulation/timing.out). A wallet that is online credits a payment after half a window and 34 blocks on average, or six hours.

Most of the work is the server's, and nothing in the design pays for it. On random tables of the shapes for 3 and 10 payments per second, [Build takes](../../code/delivery/private-batch-lookup/box/time.out) 26 and 63 core-seconds for a range. In batches of 16 clients, the three passes of a window, one over Tags and two over Bodies under two key sets, then cost the server 0.13 and 0.34 s for each client, and the client 22 and 39 ms. The client's times leave out expanding the masks and the sparse code, and hashing the rows' paths, since the test compares each row with the true one. They also leave out checking the window's two ties, where [a whole tie takes](keyless-window-tie.md) 42 or 68 ms on another machine. The bytes sent agree with the model. Every eighth block is a new tip, whose range is built and proved whole and is due within 10 blocks. Section 5 of [the page on the tie](keyless-window-tie.md) has the cost of the proofs. It is about the same however full a shape is, so junk cannot make a tie late on a server sized for the larger shape, but a few blocks of junk can leave a range with no tie at all (Section 4).

Since wallets read in the hour after each window, the peak load is about ten times the mean. The tables for restores grow by 2.8 or 6.0 TB per year, most of it the matrices $U$.

## 9. Two variants of the box

### Without a key cycle

The box needs key-dependent Ring-LWE because of the way it packs. Packing through subrings, as in HERMES by [Bae et al.](https://eprint.iacr.org/2023/1244) and VIA by [Liu, Wang and Zhang](https://eprint.iacr.org/2025/2074), gives key sets with no cycle. With two keys of two digits for each of the ring's 11 halvings, it would take 44 ring elements of packing key in place of 5. At 9,728 bytes each, that adds 0.38 MB to a key set of 185 kB. This count replaces $y^1$ alone. The key $y^2$, through which the panels of a group share a hint, encrypts $\bar{s}$ under $s$. That is a cycle too, and it would also have to be replaced. We offer this as an idea, for which the noise and the tie remain to be worked out.

### A check that accepts only the true reply

The box tolerates small shifts, and relies on Merkle paths to catch large ones. The client can instead refuse every reply but the true one by algebra alone, by making every shift look large. The client divides its query by a secret random unit $t$, and multiplies the reply by $t$. The true reply is linear in the query, so it comes back unchanged. A shift $d$ comes back as $td$, which the server cannot aim, and which is very unlikely to decrypt with small noise. We call this the *ring-unit check*. It still needs true hints. Letters and signs here are local to this section.

The closest earlier idea is the LWE scheme of [Colombo et al.](https://eprint.iacr.org/2023/297) (Construction 2), which checks a reply by a secret random number that scales the message. There small shifts pass, and the error is about the noise bound over the modulus, so a negligible error takes a 128-bit modulus or repetition.

The unit has to commute with the server's computation. So take the subring $\mathcal{R}'=\mathbb{Z}[X^{n/B}]$ of $\mathcal{R}$, of degree $B$, and pack only by automorphisms that fix it. Then $M$ is a matrix over $\mathcal{R}'$, with $MW=\mathrm{Rot}(c)+E$, and a reply is a vector of *components* in $\mathcal{R}'$.

The unit would also magnify any rounding done after the division, so the client rounds first. Let $q=q'P$, where $P$ is odd and $q'\equiv 1\bmod 2n$ is a prime above $p$. For a message $m$, the client forms

```math
w=Ws+e+\lfloor qm/p\rceil=P\tilde{w}+r,
```

with $r$ centered modulo $P$, and with the error of each key a sum of two draws. It sends $\tilde{w}/t\bmod q'$, for a uniform unit $t$ of $`\mathcal{R}'_{q'}`$. The true reply is $b=M\tilde{w}/t$, with no rounding. The client computes

```math
v=p\,(tb/q'-cs/q),
```

and accepts if every component is within $\theta$ of an integer vector, in Euclidean norm.

Here $`\theta=\theta_n+\theta_s<1/2`$ allows for two kinds of noise. Suppose that, except with probability $\varepsilon'$, the rounding noise $\nu=-pMr/q$ for uniform $r$ has norm at most $\theta_n$ in every component, and the rest of the noise has norm at most $\theta_s$. The ring $`\mathcal{R}'_{q'}`$ splits into $B$ copies of $`\mathbb{F}_{q'}`$, which we call *coordinates*. Put $l_j=(q')^{-j/B}$.

**Theorem 10 (ring-unit check).** Let $\mathsf{KD}$ be the advantage against KD at the modulus $q'P$, with one secret $s$ for all of $w$ and as many samples as the masks have ring elements. Let $s$, $t$ and the errors be drawn exactly, from true randomness, with $s$ and each draw of an error of width $\sigma_0$, and let them serve one upload only. Let $M$ and $m$ be fixed before these are drawn, and let $k\le B$ satisfy $`l_{k-1}>2\theta`$ and $l_k>\sqrt{2}(\theta+\theta_s)$. Among $Q_r$ replies to one upload, the client accepts only the true one, and decodes it, except with probability

```math
\mathsf{KD}+\varepsilon'+\frac{Q_r(B+1)}{(q'-1)^k}.
```

The upload and the verdicts can be simulated from $M$, within this error plus one more $\mathsf{KD}$.

*Proof.* Suppose that both noises are within their bounds. On the true reply, $v$ is $Mm$ plus the noises, modulo $p$, so the client accepts and decodes. Take the first false reply to be accepted, and let $d\ne 0$ be the shift in its first false component. Then

```math
\lVert u+\nu\rVert\le\theta+\theta_s\qquad\text{for some }u\in(ptd+q'\mathcal{R}')/q'.
```

This event, like a failure of the bound on $\nu$, can be seen from $w$, $t$ and the server's view, without the secret. So we may replace $w$ by a uniform vector. The reduction programs the masks from its challenge, and forms each key as a plain sample plus a key from its oracle. For uniform $w$, the upload $\tilde{w}/t$, the unit $t$ and the remainder $r$ are independent.

A nonzero element of an ideal of norm $N'$ has length at least $(N')^{1/B}$. Suppose first that $d$ has $`j<k`$ nonzero coordinates. Then $q'u$ lies in an ideal of norm $(q')^{B-j}$, so $`\lVert u\rVert\ge l_j\ge l_{k-1}>2\theta`$, which is too long.

Otherwise choose $k$ coordinates at which $d$ is nonzero, and fix $r$ and all the other coordinates of $t$. Then $u$ ranges over a coset of a lattice with minimum distance at least $l_k$. By Rankin's bound, a ball of radius below $l_k/\sqrt{2}$ holds at most $B+1$ of its points, and each point determines the $k$ coordinates of $t$.

The simulator sends a uniform upload, and accepts exactly the true reply to it. ∎

For example, take $B=32$, $k=3$ and $q'$ just under $2^{24}$. Then $l_2=2^{-1.5}$ and $l_3=2^{-2.25}$, which admits $`\theta+\theta_s<0.148`$, and the last term is $33\cdot 2^{-72}\approx 2^{-67}$ per reply. This [leaves little room](../../code/delivery/private-batch-lookup/terms/summed.py) for noise. In a component, $\nu$ has norm about $(p/q')\sqrt{B/12}$ times that of a row of $M$, read as an integer matrix, so $p$ times that norm must be below about $2^{20.5}$. At $p=257$ this allows a norm of about 5,900, while one switch with five uniform byte digits already gives $74\sqrt{5n}\approx 7{,}500$. So the example needs a smaller $p$ or smaller digits than the box has.

The check might replace a large cap. Instead of downloading 32 bytes for each node, the client would upload 3, and read hash tags of the nodes that it needs. Its answers of "absent" would then rest on KD. Our own caps have only a few hundred nodes, and gain nothing from this. Such a use would need a bound on $\varepsilon'$, which takes centered noise and a tie that proves randomized digits exactly, and an estimate for KD at the composite modulus.

## 10. Pitfalls, related work and Lean

### Two shortcuts that fail

The chain has Merkle trees of its own, and it is tempting to let their paths do the work of the tie. They do catch a false row. But they say nothing about the hints, so the server can still test which rows were asked, as in Proposition 1.

It is also tempting to give the whole filter one multiplier $s$. Then a holder of an address can write many tags that are all wrong by the same difference $d$. Whenever the top bits of $sd$ vanish, they all match at once. In [a toy version of our filter](../../code/delivery/private-batch-lookup/terms/chance_passes.py) with 5 bits and 40 such tags, all 40 matched under 43 of 1,500 salts. With a multiplier for each nonce, no more than 7 ever did.

### Related work

Besides the schemes named in Section 1, several make retrieval from one server verifiable. [Rathee, Lee and Popa](https://eprint.iacr.org/2025/1714) greatly shrink the state that VeriSimplePIR's client keeps. [Lu, Li and Wang](https://eprint.iacr.org/2026/1077) make authenticated retrieval incremental, and [Guskind et al.](https://eprint.iacr.org/2026/1651) treat updates and universally composable security. [Falk, Mishra and Shtepel](https://eprint.iacr.org/2024/964) compile any scheme into one that resists selective failure. These hold the server to a digest. Our tie adds that the digest is the right one for the chain.

Recovering a batch from a few encrypted linear combinations is the oblivious ciphertext compression of [Bienstock, Patel, Seo and Yeo](https://eprint.iacr.org/2024/215), who use random linear systems, and of [Giorgi, Grenet and Simkin](https://eprint.iacr.org/2026/329), who use Reed–Solomon codes. [Yeo](https://eprint.iacr.org/2022/1455) studies cuckoo hashing for keys chosen with knowledge of the hash functions, which is the situation that (B) excludes.

Several secrets share one mask in Spiral, by [Menon and Wu](https://eprint.iacr.org/2022/368), and in the homomorphic encryption of [Bae et al.](https://eprint.iacr.org/2024/1284) and [Bergerat et al.](https://eprint.iacr.org/2025/2112) Theorem 1(b) needs $\Gamma$ before the first upload; [Hwang et al.](https://eprint.iacr.org/2026/1585) give an adaptive form of Hint-MLWE. [The page on the tie](keyless-window-tie.md) credits its proof systems.

Scanning by trial decryption is how Zerocash, Sapling and Orchard deliver payments. Tags that a reader recognizes by trying every key are studied for RFID by [Juels and Weis](https://eprint.iacr.org/2006/137) and by [Damgård and Østergaard](https://eprint.iacr.org/2006/234), and for Bluetooth by [Fischlin and Sanina](https://eprint.iacr.org/2021/1597).

The other approach is to let the server do the detecting, as in the fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) and the oblivious message retrieval of [Liu and Tromer](https://eprint.iacr.org/2021/1256). For $2^{19}$ messages, each carrying a clue for the server, [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) report 4 MB of communication and about 25 s, with a detection key of 31 MB.

### Lean

[The Lean files](../../lean/delivery/private-batch-lookup) check the algebra and the counting. They prove Lemma 1, with part (b) at the looser bound (`exact_code_pow`, `sparse_regular`, `rowsR`, and `picked` and `short_passes` for short passes), and Lemma 2 (`MW_E`, `norm_s`, `norm_S`). They prove Theorem 1(a) (`box_verdict`), whose hypotheses Build satisfies at our parameters in both codes, for every table of each listed shape (`box_instance`, `sparse_instance`, `shapes`). They prove the statistical part of Theorem 1(b) for fixed $W$ and $\Gamma$ and ideal samplers (`hint_hiding`), and Theorem 9 (`served_count`, `floor`), with the Vandermonde code that almost attains it (`vandermonde_serves`). They also have steps of Section 4 (`fold_id`, `false_rows`, `xi_sound`, `proj_sound`) and the counting step of Theorem 10 (`unit_check`). Computational assumptions, oracles, extractors, samplers, tail bounds and running time are outside the model, so the pieces are put together on paper.

[The payment protocol's files](../../lean/wallets/flat-lookup-payments) work on the ledger's byte format, under the hypotheses of Delivery, with one memo format and their own model of the device. Barring a break of the hash or a KEM decryption error, an approved and mined payment to an honestly issued address is found by payer and payee, of either kind (`FL.final`). Given an ideal lookup and true headers and filter, an honest cache of kind 1 that has read from a true birthday up to some height, with no backlog below it, holds the notes and marked spends that a scan finds below that height (`FL.sync_exact`), and a note that was asked about from its birth up to some height, with nothing found, is unspent below that height (`FL.spends`). If the lookup lies about tags and words, but each body and mint that it serves below true headers is the chain's, in every field, then the notes and spends that the cache holds there are real (`FL.sync_lied`). The direct tests alone do not give that hypothesis, since memos, heads and second words rest on the tie (Theorem 5(c)). The last two theorems assume that only a note's spend records its words, which holds on an accepted chain barring a break of the hash (`FL.bytes_sync`). Cursors, the rules for sending, bursts of hits and privacy are not modeled, and the instances shown to meet the hypotheses use a toy KEM, cipher and signatures.

## Appendix A. The error terms evaluated

These are the terms of Theorem 5 for the wallet of Section 6, at $\omega=1$. Where two figures are given, they are for 3 and 10 payments per second.

**Terms from the assumptions.** [A script](../../code/delivery/private-batch-lookup/terms/summed.py) computes these figures and the yearly sums below. In $\kappa$, at the seven levels of a joined tie, and if the recursive step errs by at most $2^{-121}$ per round, the terms linear in the queries come to $9Q_H2^{-121}\approx Q_H2^{-117.8}$, and the square roots of Section 4 give out first. The statistical term $16k\varepsilon$ is at most $2^{-118}$ per key set for $k=4$, and $2^{-117}$ for $k=8$. Our samplers [are built](../../code/shared/box-arithmetic/arith.h) to err by less than $2^{-180}$ per draw, and at the entries tested their tables [are exact](../../code/delivery/private-batch-lookup/box/run.out) to within $2^{-190}$. On at most $2^{21}$ draws, we estimate $`\varepsilon_{\mathrm{sm}}\le 2^{-159}`$.

A wallet on schedule that sends once a day makes about six key sets per day, so over a year $2kQ_K\approx 2^{14}$ and the statistical term is about $2^{-107}$. As a rough model, take $`\mathsf{KD}_m`$ to be the running time divided by $2^{113}$, the classical core-SVP cost of plain Ring-LWE, and charge the reduction the $2^{60}$ of Section 2. The lattice term is then $2^{-39}$ before the adversary and the extractor do any work. It reaches 1 at time $2^{99}$, or at $2^{79}$ for a million such wallets taken together. If only the square of $`\mathsf{KD}_m`$ grew so, the term for one wallet would reach 1 at $2^{85}$.

**Unsolvable passes.** We sum [the exact bound](../../code/delivery/private-batch-lookup/terms/sparse_code.py) of Lemma 1(b) over the families of Proposition 2. Tags has one shape of $2^{13}$ rows with passes of size 56, and two of $2^{15}$ rows with passes of size 120. Over all three, the 30 lists and the short pass come to $2^{-46.7}$ for a window. For an epoch tree, the short passes contribute $2^{-51.0}$ at $2^{17}$ rows or $2^{-48.8}$ at $2^{18}$, and each list of 116 notes $2^{-52.6}$. The terms for short passes are shared by all wallets. A short pass cannot be much longer: for 24 rows among $2^{17}$ the bound is $2^{-22}$. Words and Bodies use the exact code, and contribute nothing.

**Prints.** A sync does not read Words, and so has no such term. For a send, take at most 128 words to a bucket on average, and at most ten tables, one of them at the tip. The choice of shape adds nothing, since a match in a shape with more buckets is also a match in the smallest shape that holds the table. Let the early set come from 116 notes, counting those spent since the trees that Proposition 2 names, and let the server pick among 48 tips, eight hours' worth. The range at a tip may span two epochs, and then a note has two nullifiers to ask about. That makes at most $9+2\cdot 48=105$ buckets for each note, and

```math
\bar{f}\le 116\cdot 128\cdot 105\cdot 2^{-44}\approx 2^{-23.4}.
```

The term grows in proportion to the notes. Theorem 5 also sums it over salts and wallets. A year of daily sends at this figure comes to $2^{-14.9}$ per wallet. Counting all 52,560 tips of a year, one in eight of them twice, gives $2^{-14.3}$ however often the wallet sends. So over a year the bound says nothing once 20,000 to 30,000 such wallets are taken together, and Section 5 reads it for one wallet at a time.

For nullifiers that nobody else knows, we expect that only the keys asked need be counted. A send that asks about eight notes makes at most 11 passes over Words, which would give $8\cdot 128\cdot 11\cdot 2^{-44}\approx 2^{-30.5}$.

**Refusals.** Cutting $\Gamma x$ at ten standard deviations turns the $2^{-40}$ of Theorem 1(c) into $2^{-49}$. [We evaluate](../../code/delivery/private-batch-lookup/terms/refusals.py) the theorem's last term with that cut, for the panels that the wallet actually reads. It is $2^{-34.2}$ or $2^{-32.8}$ for a window and $2^{-32.4}$ for a send, with $(K,k)=(384,4)$. For an epoch tree it is $2^{-63.3}$ with $(384,4)$, or $2^{-61.9}$ with $(512,8)$. With $k=8$ and the extra half bit, our program sets $K=2048$, which also accommodates the largest shape. Then the term comes to $2^{-29.5}$ at 10 payments per second, and $2^{-26.7}$ on that shape.

## Appendix B. The payment session and hypothesis (B)

Rules J1–J6 below are the parts of [the session rules](../wallets/flat-lookup-payments.md) that Theorem 5 needs. J2 and J4–J6 give the wallet the form of a program $\Pi$, and J1 and J3 make it meet (B).

Paired figures are again for 3 and 10 payments per second, at which a window has 115,200 and 384,000 entries. As worst cases we take the $139{,}264=17\cdot 2^{13}$ entries that the smaller shape of Tags can hold, and the $588{,}288=512\cdot 1{,}149$ of a window whose blocks are filled with entries.

The backlog has two parts. A need that could not be served is *owed*, and a hit whose bundle is still unread is a *debt*. The key $k_s$ is derived from the wallet's viewing key, and orders lists in a way that no cache can change.

**J1 (Tags).** The trials on the filter, the choice of rows in Files and the following rule are steps of $\Pi$. In the first pass over a range, four jobs serve pending plans whose runs match on the mark. The other runs that match on the mark form one need, which is asked if it fits. The runs that match on a tag form another, which is asked if the first is and if it fits too. The answer for marks is used only if it has at most 27 or 53 hits. The answer for tags is used only if it has at most 16 or 32 hits, and the marks had at most 4. An answer for marks counts only whole marks as hits, and an answer for tags only whole tags. The rest of the pass is a reserve for chance matches.

A need whose answer is not used is owed. All the runs that match in its way, on the mark or on a tag, are then split into $2^i$ *parts* by the top $i$ bits of $\mathsf{P}(k_s,\mathit{salt},\nu)$, for $i=1,2,3$ in turn. A pass asks for all the runs of one part, those of plans and those already answered included, or for none if they do not fit. The answer is used if it has at most $g-f_i$ hits. With $f$ at least $(17,13,10)$ or $(34,23,17)$, the chance matches overflow this reserve with probability below $2^{-33}$ in the worst cases. If eight parts do not suffice, the table is read whole.

**J2 (naming jobs).** The job for a hit is named by its place, and by its entry's index or its mark.

**J3 (Files and Words).** A key is asked only in tables that end above its birth.

- A *full pass* over the tree of epoch $e$ is made only if the epoch cursor is at the start of $e$, and the window cursor and all backlog lie above its end. Let $S_e$ be the notes born below that end, less those that an earlier tree shows spent and those that a marked bundle spends below it. They are sorted by $\mathsf{P}(k_s,\mathit{salt},\text{note})$ and cut into lists of 116. A full pass has a job for the first row of each note of one list, and for the first four further rows of the whole list, in order. Pads take the jobs of notes that already have their rows, or that a marked bundle spends above the end of $e$, so these notes keep their places in the lists. A note stays in the cache until the epoch cursor passes its spend, and is then dropped.
- Any other pass over Files is *short*, and asks for at most 16 rows. Short passes fetch the remaining rows of a list, and serve sends, at eight notes to a pass.
- A send asks only about cached notes. It pads a plan's first input if the cache no longer holds it, and pads, in Words, notes that an epoch tree has shown spent. It asks for both of a note's nullifiers in a range that straddles two epochs.

**J4 (acting on answers).** The wallet records or acknowledges only what comes from needs that were answered in full and used, or from a bundle that was handed over. The wallet takes a note from such a bundle, from a look, or from a bundle that a send fetches, only if the bundle lies above the epoch cursor and passes the reader's tests.

**J5 (wide bundles).** A part of a bundle is named by its place and number, and is kept as parsed words. The head is read again under each new $\rho$.

**J6 (forks and ties first).** Every session, a send included, first drops what a sync would drop in a fork. A note or a marked bundle falls with the window that holds its block, whichever session read it, and rows of an epoch tree fall with the header that commits to the tree. All the roots of a session are tied before it asks anything, on headers that are read or kept. The kept headers start at the end of the last epoch whose tree was out at the birthday. Each time that work on the backlog turns to a window, or a sync turns to an epoch tree, it opens a new session on that $\rho$, the cache, and all answers and verdicts so far. Each role multiplies the surplus of Words into the product test itself, as Section 4 says.

The wallet derives $\mathit{hk}$ from its viewing key, which adds the $\mathsf{PRF}$ that Section 5 counts after (A). Against a holder of that key, (A) needs a fresh $\mathit{fr}$.

**Proposition 2 (the session meets (B)).** Assume (B)(i), (C) and the hypotheses of Theorem 6, with a cache as in its part (b). Then, unless the paths of a bundle that is handed over give a hash collision, which adds $\mathsf{CR}$ to the error of Theorem 5, the wallet meets (B)(ii) and (iii), with these families.

- *Tags:* at most 30 sets of at most $g$ rows, and all rows with $g_S=4$.
- *Files:* $\lceil|S_e|/116\rceil$ sets of at most 120 rows, and all rows with $g_S=16$.
- *Words:* for a range that starts in epoch $e$, the nullifiers, in the epochs that it meets, of the notes in the closure that are born below its end and are in no tree up to epoch $e-2$.

*Proof.* The seed and, by (B)(i), the blocks under the salt's header are early. So are the closure and the marked bundles below that header, which are functions of these.

*Tags.* Let $M_0$ and $M_1$ be the runs that match on the mark and on a tag. By T1 the filter is the true one. So they depend on the keys, the blocks and the multipliers, which are a function of the salt, and by T4 so do their rows. The family has the rows of $M_0\cup M_1$, of $M_0$, and of the $2+4+8$ parts of each $M_i$, in each case if there are at most $g$. In a first pass the plans lie in $M_0$. If both needs are asked, the pass asks for all of $M_0\cup M_1$ in at most $g$ jobs. If only the marks are, the same holds for $M_0$. Otherwise it has at most four jobs. A later pass asks for a whole part or for nothing.

*Files.* As defined on the closure, $S_e$, its order and its lists are functions of the seed, the blocks below the end of $e$ and the salt, and by T1 and T5 the rows follow from the tree and its prefixes. While answers are true, the four facts in the proof of Theorem 6(b) hold. (A filter with a run longer than 16 is refused, and the window cursor does not pass it.) At a full pass the wallet has therefore found every note of the closure and every marked spend below the end of $e$. By J3 it has dropped only notes that are spent below the epoch cursor, and what it holds as unspent is in no earlier tree. Notes from looks, sends and handovers are in the closure by J4, and none of them is a note that was dropped. So it computes $S_e$ exactly. For each list the family has the rows of the 120 jobs of J3, and a full pass asks for these, less the pads.

*Words.* By J6 and fact (1), the wallet's notes lie in the closure on the session's chain. The tree of epoch $e-2$ is committed 512 blocks into epoch $e-1$, below the range's end. So each tree up to that one lies below the epoch cursor or is read by the send before it turns to Words. The cache holds no note of a tree below the cursor, by J3 and fact (4), and a note found in the other trees is not asked. ∎

[A small model](../../code/delivery/private-batch-lookup/session/model.py) tests the proposition. It computes the families from the blocks under each salt alone, and drives a wallet through floods, forks, aborts, rollbacks, lost caches, long-lived plans, looks, sends and handovers. All 862,352 passes lay in the families, and each of 16 changes to the rules [was caught](../../code/delivery/private-batch-lookup/session/model.out). The rules add nothing to the costs of Section 8. Their price is that a flood also holds back the epoch trees until the backlog is read, and sends meanwhile read those trees by short passes.

The reserve in J1 works because not even a holder of the keys can aim a wrong tag at the filter.

**Lemma Q (chance matches).** Let the filter show the top $X$ bits of $s\cdot\text{tag}$ and the top $X_0$ bits of $s'\cdot\text{mark}$, with the multipliers of Section 6 and with $\mathsf{P}(\mathit{salt},\cdot)$ taken as a random function. Fix the $N$ entries of one range in one branch, and a wallet with $q$ keys for tags, before the salt. Then different runs match on a wrong tag or mark independently, and the expected number that do is at most $N(q2^{-X}+2^{-X_0})$.

*Proof.* A tag that is wrong by $d\ne 0$ matches if the top bits of $sd$ vanish, and $sd$ is uniform. Distinct nonces have independent multipliers. Within a run, take a union bound. ∎

Here are the events that Conjecture 8 must count, for $X=27$, $X_0=15$ and $q=4096$. The probabilities are per window or per pass, and are to be multiplied by $\omega$. [A script](../../code/delivery/private-batch-lookup/terms/chance_passes.py) computes them. A note needs a second row of Files if its nullifier has the prefix of some row. That is rare for an unspent note, but a spent note's nullifier starts a row with probability 1/48 or 1/96.

| Event | 3 per second | 10 per second |
| --- | --- | --- |
| More than 32 or 80 runs match by chance, overflowing the reserve | $2^{-40}$ | $2^{-66}$ |
| The same in the worst case | $2^{-32.7}$ | $2^{-33.7}$ |
| A whole tag matches by chance | $2^{-35.2}$ | $2^{-33.4}$ |
| More than 4 of 116 unspent notes need a second row | $2^{-52}$ | $2^{-48}$ |
| More than 4 of 116 notes do, if 8 were spent without a mark | $2^{-22}$ | $2^{-27}$ |
| The same if 20 were | $2^{-14}$ | $2^{-19}$ |

The marks alone overflow their reserve with probability at most $2^{-40}$ in any of these tables.

An attacker with no keys can also aim at our wallets through an epoch tree. It grinds 240 or 480 words with a common prefix, enough to fill five rows, so that a wallet asking about that prefix may need an extra pass. A wallet with 116 notes has the prefix with probability $116\cdot 2^{-32}\approx 2^{-25}$. If half of an epoch's words are ground in this way, that rises to about $2^{-12}$, and if such words fill a table of $2^{17}$ or $2^{18}$ rows, to about $2^{-10}$. The grinding takes about $240\cdot 2^{32}\approx 2^{40}$ or $480\cdot 2^{32}\approx 2^{41}$ hash calls in all, however many prefixes are chosen, since a try may land on any of them.

The figures for Files are for nullifiers that the attacker has not seen. A plan that is broadcast and never mined shows its inputs' nullifiers for two epochs, and the wallet keeps its first input until the tree of the plan's last epoch is read. An attacker who gets 240 or 480 words with the prefix of such a nullifier mined in that nullifier's epoch gives the note five further rows, where a full pass has four. The extra pass is then certain, unless a marked bundle spends the note or a send has already read its rows, and a server sees which endpoint makes it. Theorem 5 allows this, since the number of jobs follows from the need and public data. Conjecture 8 counts such a pass in its leak, since no error term covers it.
