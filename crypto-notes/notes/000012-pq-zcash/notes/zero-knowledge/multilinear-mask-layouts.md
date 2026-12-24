# Two mask layouts that hide a multilinear proof

This page continues [hiding a plain hash-based proof with masks in the circuit](circuit-masks-hiding.md), which we call the *companion*. There, random cells in a circuit stop a sumcheck-based proof from revealing which witness was used, provided that the verifier's challenges meet two rank conditions. Those conditions concern linear maps as large as the whole trace. Where should the random cells go, so that a small test implies the conditions and usually passes?

We give two layouts. Over a 31-bit prime field, at practical sizes and with challenges in an extension of degree 5, the test fails with probability at most $2^{-115}$ (Lemma 4). Over $`\mathbb{F}_{2^{128}}`$, for one particular set of tables and 76 queries in a domain of size $2^{19}$, it fails with probability below 1/50 (Lemma 5). The prover runs the test and starts over on fresh randomness after a failure, so failures cost time and not privacy. Let the circuit have public wiring and follow the rules of Section 2, and let the masks be truly random. When the test passes, the clear messages and openings then have exactly the same distribution for all witnesses whose masked traces are valid, so this much holds against unbounded attackers.

To see what such a test looks like, let the cells lie in the prime field $F$, and let the verifier read them with weights from the extension $E$. One random cell moves an opened value only along a line in $E$. But take eight rows whose numbers differ in just three bits. A multilinear opening weights them by products of three challenges and their complements, from $(1-\theta_1)(1-\theta_2)(1-\theta_3)$ to $\theta_1\theta_2\theta_3$, times a common factor. Since $E$ has dimension only 5, these eight weights almost always span it, and then eight random cells make the opened value uniform. Most of our tests say, in this way, that a few weights span. To show that two witnesses look alike, we then cancel their difference one message at a time, using random cells that leave the earlier messages alone.

## 1. What the plain proof shows

We call the prime-field layout W and the binary one B. Their plain proofs are the two settings of Protocol M in the companion, that is, the WHIR stack and the binary stack of [the page on round-by-round soundness](../short-proofs/round-knowledge-soundness.md).

The trace is a set of tables, committed as one vector of *cells* in $F$. Challenges lie in an extension $E$ of degree $D$. In W, $`F=\mathbb{F}_p`$. In B, $`F=E=\mathbb{F}_{2^{128}}`$, and a cell packs 128 bits that columns may read separately. We write $\mathrm{eq}(\theta)$ for the vector of weights that gives a column's multilinear extension, or *value*, at the point $\theta$. The highest degree of a constraint in one variable, after the changes of Section 2, is $d$. The tallest table has $2^n$ rows, not counting *null* tables, which hold only unconstrained masks.

The verifier's *view* has three parts.

- **Lookups.** Rows pass tuples to each other over *buses*, and a GKR proof shows that each bus balances. An *endpoint* is one row's lookup, a tuple with a count. Indexed lookups are not covered.
- **Zerocheck.** A sumcheck with challenges $r$ shows that the constraints, weighted by $\mathrm{eq}(\tau)$, sum to zero. Its last $n$ rounds, top row bit first, reveal polynomials $q_1,\ldots,q_n$. A table of height $2^j$ joins for the last $j$ rounds. A further term, which we count among the lookup messages, ties them to the columns.
- **The linear part $\mathcal{L}$.** The prover sends the value at $r$ of each column, and of its *next view* (its shift by one row) if it has one. The WHIR commitment splits the cells into $2^K$ *words*, opens their Reed–Solomon encodings at $t$ queries, and answers $s$ out-of-domain *samples*. In $K$ sumcheck rounds with challenges $\rho$, it folds the words into one word $f_1$. Everything after that is a function of $f_1$ or of public columns, so we count all of $f_1$ as revealed.

At fixed challenges, $\mathcal{L}$ is linear in the cells over the prime subfield. The companion writes $\zeta,\sigma_i,\Delta,t',Y^{\rho}$ for our $\tau,q_i,d,s,f_1$.

## 2. Masks in the circuit

Both layouts follow two rules from Section 4 of the companion. We recall them in outline, and use them as they are stated there.

- **(M1) Tags.** The wiring is public: it groups the endpoints into *wires*, each carrying one *payload* that is affine in the endpoint's row. Each secret wire appends its own uniform *tag* of $D$ cells to its tuples, at the same adjacent places in all tuples of a bus. The lookup argument then reads only a weighted sum of payload and tag, the wire's *fingerprint*.
- **(M2) Cells.** Every other cell is public, witness, free or mask. *Free* cells ($\mathcal{A}$) may hold anything, because a public factor, the *switch* (the companion's gate), turns off every constraint that reads them, directly or through a next view. *Mask* cells ($\mathcal{M}$) are read, if at all, by constraints of the form (public factor) × (cell), and are zero where the factor is not. Both kinds are otherwise uniform.

A *move* changes non-public cells while keeping these zeros, the linear checks between cells (in B, a transposition) and every fingerprint. So the traces of two witnesses with the same fingerprints differ by a move. If two honest zerochecks end in the same column values, their difference lies in the space $\mathcal{S}$ of tuples $`(q_i)_{i\le n}`$, each of degree at most that of the tables in its round, with

```math
q_1(0)=q_1(1)=0,\qquad(1-\tau_i)q_i(0)+\tau_iq_i(1)=q_{i-1}(r_{i-1})\ \text{ for } i\ge 2,\qquad q_n(r_n)=0.
```

The challenges satisfy **Good** if the tag weights are a basis of $E$ over $F$ and the two rank conditions hold.

- **(R1)** Every move has the same effect on $\mathcal{L}$ as some move that changes no witness cell.
- **(R2)** The moves that change only mask cells, and have no effect on $\mathcal{L}$, change $(q_i)$ by every element of $\mathcal{S}$.

**Theorem 1 (witness indistinguishability).** In any characteristic, under (M1) and (M2), the view at any fixed challenges that satisfy Good has the same distribution for all witnesses whose masked traces are valid.

This is Theorem 7 of the companion. Its proof removes everything nonlinear: the tags make the secret fingerprints uniform, and the lookup messages are functions of the fingerprints. Then (R1) hides $\mathcal{L}$ and (R2) hides the rounds. Theorem 13 there adds the retries and the Merkle digests, up to a statistical error, given true rather than seeded randomness and that page's *coset leaves*, which are masked before they are hashed.

Call the circuit's own constraints *real*, and also all rows of its own tables that are not free. We need two hypotheses, our forms of the companion's (C0) and (C3).

- **(C0′) For soundness.** On real rows the switch is 1, and the real constraints and the lookups, with tags dropped, are the original ones. The tables of masks make no lookups. On a free row each endpoint has the public count 0, or the row's endpoints cancel each other whatever its cells hold (in B, the wiring maps the cell to itself). No real row reads a free one as its next row. First-row and last-row rules avoid the free rows, as do constraints that fix a cell to a public value. Masks and tags enter no real constraint, and tags hold fixed places in tuples. New claims are batched by challenges drawn after their values.
- **(C3′) For hiding.** The circuit meets (M1) and (M2) and has the layout and sizes of Section 3, for the degrees and the order that the prover uses.

Key generation should assert both, and [our prototype of W](../../code/zero-knowledge/circuit-masks-hiding/prototype/) checks them for its test circuit, testing identities in the cells on random fillings.

Under (C0′) the original constraints hold on the real rows, and if the tagged tuples balance then so do the data. In W the verifier just sees longer tuples, degree higher by one, $3d-2$ more constraints and a claim for each new column. In B the protocol also changes (Section 3 of [the soundness page](../short-proofs/round-knowledge-soundness.md)).

### Two tools

We say that a point $\theta$ *spans* if the entries of $\mathrm{eq}(\theta)$ span $E$ over $F$ or, in B, span $`\mathbb{F}_{2^{128}}`$ over $`\mathbb{F}_2`$. Adding a coordinate $\theta$ to a point takes the span $I$ to $I+\theta I$.

**Lemma 2 (spans).** Let all points be uniform over $E$.

- (a) Take an $F$-space of polynomials of total degree at most $j$, with dimension at least $D$. Their values at a point have codimension $i$ or more in $E$ with probability at most $(j+1)|F|^{-i}$.
- (b) If $I\subset E$ has codimension $i$, then $I+\theta I$ has codimension $i'\ge 1$ or more with probability at most $2|F|^{2i-D-i'}$.
- (c) For $`F=\mathbb{F}_p`$ and $D=5$, a point of three coordinates spans except with probability $4p^{-4}$.
- (d) A point of eight coordinates spans $`\mathbb{F}_{2^{128}}`$ over $`\mathbb{F}_2`$ except with probability $2^{-59}$.

*Proof.* (a) On a subspace of dimension $D$, the kernel of evaluation has mean size at most $j+1$, by Schwartz–Zippel. Apply Markov's inequality.

(b) Under the field trace, the dual of $I+\theta I$ is $I^\perp\cap\theta^{-1}I^\perp$, which on average has at most $|F|^{2i-D}$ nonzero elements.

(c) Each coordinate lies in $F$ with probability $p^{-4}$. Otherwise it generates $E$, and so enlarges any nonzero proper subspace. The dimension can then fall short of 5 only by going 2, 3, 4. For that, the second and third coordinates must each be a ratio of two elements of a given plane, which has probability at most $p^{-2}$ each.

(d) Apply (a) over $`\mathbb{F}_2`$ to seven coordinates and (b) to the eighth. This gives $`\sum_{i\le 64}8\cdot 2^{i-128}+8\cdot 2^{-65}<2^{-59}`$. ∎

The second tool steers the zerocheck. Let $f$ and $l$ be the selectors of the first and last rows. The constraint $f^eU=0$ only asks that the column $U$ start with a zero, whatever the exponent $e\ge 1$. But the exponent puts a factor $(1-X)^e$ into the column's share of each round polynomial, so different exponents reach different coefficients.

**Lemma 3 (zerocheck masks).** Let all $`r_i,\tau_i\notin\{0,1\}`$, let the constraints have nonzero batching weights, and let $e$ range over $1,\ldots,d-1$.

- (a) Take $E$-valued columns on $v\ge 2$ variables, under the constraints $f^eU_e=0$ and $l^eV_e=0$. Suppose that $\tau_2(1-r_2)(1-r_1)^j\ne r_2(1-\tau_2)r_1^j$ for $1\le j\le d-2$. Then their fillings with value 0 at $r$ reach all of $\mathcal{S}$ for these $v$ rounds.
- (b) Take columns under the constraints $a^eR_e=0$ and $bR'=0$, where $a$ and $b$ select the rows whose top $h$ bits are all 0 and all 1. Suppose that rows which share their top $h$ bits can take any value in $E$ at $`\tau_{>h}`$. Then these columns match rounds 1 to $h$ of any element of $\mathcal{S}$.

This is Lemma 8 of the companion, with (b) taken on the top $h$ bits. If the columns of (b) also have value 0 at $r$, then (a) on the last $n-h+1$ variables matches the remaining rounds. If they can set $`q_{h+1}(1)`$ as well, $n-h$ variables suffice. So only $d$ of the $3d-2$ columns need to be tall.

## 3. The two layouts

### The prime layout W

Here the last $K$ bits of the row number pick the word, so each *block* of $2^K$ consecutive rows folds to one entry of $f_1$. Every entry is revealed, so we spread the free rows through the blocks. In every table, they are the rows whose position in the block lies in $\Lambda=[\lambda,2\lambda)$. We take $D\le 8$ and $K\ge 7$. Test (2) below needs $\lambda\ge D+2$, so we take $\lambda=8$ for $D\le 6$ and $\lambda=16$ for $D=7$ or $8$. At $D=5$ and $K=7$ this costs one row in 16. The row before each run of free rows stays real, but by (C0′) its constraints cannot depend on the next row.

Each table has at least $2^{K+3}$ rows. A column with a next view has at least $2^{K+4}$, and its last block is zero. Of the tags and the $3d$ mask columns below, only $O_2$ has a next view.

- **Tall masks.** A table of height $2^n$, with $n\ge K+5$, holds an unconstrained column $O_2$, and the $R_e$ and $R'$ of Lemma 3(b) with $h=n-K$. A column $R_e$ may instead be shorter, down to $2^{K+4}$ rows, if it is as tall as every table of degree above $e$.
- **Short masks.** A table of height $2^{K+4}$ holds the $U_e$ and $V_e$ of Lemma 3(a), whose selectors read the last $K+1$ bits.
- **A null table** holds one column $O_1$ of $2^{K+3+a}$ rows, where $2^a>t+sD$. If it is taller than $2^n$, the zerocheck starts with further rounds, in which no table is active, so that $r$ is long enough to open it.

Let $\bar r$ and $\bar\tau$ be the last $K$ entries of $r$ and $\tau$. A column is opened at $(\hat r,\bar r)$, where we number $\hat r=(\ldots,\hat r_2,\hat r_1)$ backwards. Let $\mathcal{K}\subset F^{2^K}$ be the blocks with value 0 at $\rho$, which $f_1$ cannot see.

**Test W.**

- (0) The lookup challenge $\beta$, whose powers weight a tuple, generates $E$. The challenges that batch constraints, tables and claims are nonzero. In the last $n$ rounds $`r_i,\tau_i\notin\{0,1\}`$. The inequalities of Lemma 3(a) hold for the short masks, and $(1-\hat r_2)\hat r_1^2\ne\hat r_2(1-\hat r_1)^2$. The coordinates of a sample that select $O_1$ avoid 0 and 1.
- (1) The points $`(\hat r_{i+2},\hat r_{i+1},\hat r_i)`$ span, for $i=1,2,3$.
- (2) On the positions $b\in\Lambda$, the weights $`\mathrm{eq}(\rho)_b`$ span $E$. On their kernel, the weights $`\mathrm{eq}(\bar r)_b`$ and $`\mathrm{eq}(\bar r)_{b-1}`$ are independent over $E$.
- (3) The values of a block at $\rho$, $\bar\tau$ and $\bar r$ reach all of $E^3$.
- (4) On $\mathcal{K}$, the values at the $K+1$ points $`(\bar r_{\le i},0,\ldots,0)`$ are independent over $E$. So are those at the points $`(\bar r_{\le i},1,\ldots,1)`$.
- (5) On one word's part of $O_1$, the fillings that vanish at the queries reach all of $E^{s+1}$ at $\hat r$ and the samples.

Given a change of witness, the free cells of each block cancel its entry of $f_1$, and those of a column's first eight blocks cancel its value and next value, by (1) and (2). Then $O_2$ and $O_1$ absorb what is left in the folding rounds, queries and samples, by (0), (1) and (5). Tests (3) and (4) let the tall and short masks act as the $E$-valued columns of Lemma 3, with every block in $\mathcal{K}$.

**Lemma 4 (prime layout).** (a) In this layout, Test W implies Good. (b) Let $s\le 4$ and $d\le 100$, and let no table have more than $2^{30}$ rows. For $D=5$ and any 31-bit prime $p$, uniform challenges fail Test W with probability at most $2^{-115}$. For $D=4$ or $8$, with $K=7$ and $p=2^{31}-2^{24}+1$, the probability is at most $2^{-21}$.

*Proof.* Part (a) is Lemma 9 in the companion's Appendix S2. For (b), first let $D=5$. Suppose that seven triples span: the three in (1), the last three entries of each of $\rho$, $\bar\tau$ and $\bar r$, and the three entries of $\rho$ before its last. Suppose also that their 15 entries, $\beta$ and the samples' challenges lie outside $F$. By the proof of Lemma 2(c), all this fails with probability at most $(23+s)p^{-4}$. Each remaining condition then fails only at a root of a nonzero polynomial.

*Test (2).* Put $`x_j=r_{n-j}/(1-r_{n-j})`$. Write a filling of $\Lambda$ as $(A,B)$, its even and odd positions, each read as a multilinear polynomial in $x_1,x_2$. Up to units, its value is $A+x_0B$ and its next value is $x_3B+x_0SA$, where the linear map $S$ sends $1,x_1,x_2,x_1x_2$ to $x_1x_2,x_3,x_1x_3,x_2x_3$. If all $2\times 2$ minors vanished identically, any two fillings in the kernel would satisfy $AB'=A'B$ and $A\cdot SA'=A'\cdot SA$.

If the four weights of $\rho$ on even positions satisfy a relation $C\ne 0$, then $(C,0)$ and $(0,C)$ are in the kernel and break the first equation. Otherwise the $A$ fill a three-dimensional subspace of $F^4$. Write $A=a+x_1b$, so that at $x_1=0$ the second equation says $ab'=a'b$. The subspace holds a nonzero $(a,0)$ and a nonzero $(0,b')$, which break it.

*Tests (3) and (5).* To move the value at one point alone, use fillings $k\otimes F^8$, where $k\ne 0$ vanishes at the queries and the other points, with their last three coordinates dropped. It exists because $2^{K-3}>2D$ and $2^a>t+sD$. Its value at its own point is a nonzero polynomial in fresh challenges, and the factor $F^8$ then reaches all of $E$. A sample with challenge $\xi$ ends in $(y^4,y^2,y)$, with $y=\xi^{2^K}$. This spans because $y\notin F$, as $`E^*/F^*`$ has odd order.

*Test (4).* The weights of $\rho$ on the odd positions span $E$, so any filling of the even positions extends to a block in $\mathcal{K}$. The first $K$ points read only even positions and are independent there. Now fix a nonzero block in $\mathcal{K}$ supported on the odd positions. The last point is independent of the others unless this block vanishes at $\bar r$. For the second family, swap the parities.

The polynomial for each sample has degree below the height of $O_1$, hence below $p$, and all the other degrees sum to less than $p$. The total is at most $`(24+2s)p^{-4}<2^{-115}`$.

For $D=4$ or $8$, tests (1) to (4) ask that certain matrices have full rank, and their entries are polynomials in the challenges' coordinates over $F$. [We compute](../../code/zero-knowledge/multilinear-mask-layouts/pass_rates.py) one draw that passes, so each matrix has a minor that is not identically zero. Their degrees sum to less than 600, so they vanish with probability below $600/p$. The rest goes as before, except that $\beta$, and $y$ for each sample, must avoid the subfield of degree $D/2$. This fails with probability at most $p^{-D/2}$ and $2^Kp^{-D/2}$. ∎

The choice of $\Lambda$ matters: if only odd rows were free, $(1-r_n)$ times a column's value minus $r_n$ times its next value would read no free cell at all. So does the order of the bits: if the top bits picked the words, most entries of $f_1$ would miss the free rows.

The prototype runs Test W in its prover. On a table of $2^{13}$ rows it also [carries out the proof of part (a)](../../code/zero-knowledge/circuit-masks-hiding/prototype/m-couple.out) for two witnesses, and obtains equal views (Appendix S5 of the companion).

### The binary layout B

In B the top bits do pick the words, and WHIR draws its challenges from $`E'=\mathbb{F}_{2^{256}}`$. Two whole words of masks then hide all of $f_1$, so the free rows can sit together at the start of each column. The new difficulty is that constraints read single bits. The *ring switching* of [Diamond and Posen](https://eprint.iacr.org/2024/504) turns claims about bits into claims about cells by way of a *tensor*, which lists the values of all 128 bit planes at a point. Its messages join $\mathcal{L}$, so there are 128 values to hide at $r$ where a column of W has one or two.

**The machine.** The layout is for one *machine*: a fixed set of tables that runs a circuit of hash calls and gates, with the circuit given by public columns and wiring. It has degree 3, static wiring, selectors in closed form and no next view. Its cells lie in numbered *slots* of $U=2^h$ rows, with $h\ge 13$, and a word is 4, 8 or 16 adjacent slots. A *pair* is two slots $2m$ and $2m+1$. A narrow *hash table*, which computes the hash function, reads bits of slots and has $n=h+5$ variables: the first $h$ name a cell, and the last five name one of 32 of its bits. Another table reads whole cells, with a pair as each column. Slots 96 to 111 are public. The circuit's gates sit in *gate* and *pair-gate* tables of $2^g$ rows, with $g=h$ for all of them or $g=h+1$ for all, whose *gate columns* are slots or pairs above slot 127. Cells fixed to public values lie on last rows.

Slots 73 and 75, called TA and TB, are special. Each is a list of $128\times 128$ bit matrices, with one cell for each row, and the verifier checks that those of TB are the transposes of those of TA.

**The masks.** Put $\eta=h-4$, and let $f$ be 8 or 9. Tags fill slots 112 to 123 and further gate columns. A tag is a column of the same table as its payload, so it is a pair if the payload's columns are pairs, and it lies in the payload's row. Below slot 128 the slot numbers of tag and payload agree modulo 4. The set $\mathcal{M}$ is slots 124 to 127, the two words $H$ of the table, and any filler columns.

| Cells | Contents |
|-|-|
| First $2^f$ rows of slots 0 to 95, except TA and TB, and of every gate column that holds witness cells | Free |
| First 16 matrices of TA | Free, with their transposes in TB |
| Slot 127, called Z | Bit columns $R_1,R_2,R'$ for Lemma 3(b) on the top $\eta$ bits, with their own tensor |
| First 2,048 rows of slot 126 | The table Lo: four interleaved columns of $2^9$ rows for Lemma 3(a) |
| Slots 124 and 125, the rest of 126, and two words $H$ above slot 127 | Unconstrained masks |

Z is a table of $2^n$ rows, indexed like the hash table. Its row $(w,u)$ reads bits $u$, $32+u$ and $64+u$ of cell $w$ as $R_1$, $R_2$ and $R'$, and the last 32 bits of each cell are unconstrained. In Lo, the last two bits of the row number pick the column.

**What is read.** Ring switching runs a sumcheck over slots 0 to 127, with challenges $r'$, of which the first seven are for the slot number. The challenges $z$ and $r''$ batch column values and tensors; they are $z'$ and $r''$ in Section 2 of the soundness page. WHIR takes one sample $y\in E'$. Its other claims are at $r'$, on the table of pairs (two claims, at $`r_{5..n}`$), on the gate columns and on Lo. It draws its $t$ queries independently from a domain of size $2^\Delta$. They come in groups, and a group of $\iota$ takes one uniform point from each of $\iota$ equal parts of the domain. Repeats count once. A query $x$ gives cell $j$ of a word the weight $X_j(x)$, where $X_j$ is the polynomial of degree $j$ in the basis of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458) (see Section 2.3 of Diamond and Posen). The sample gives cell $j$ of the whole vector the weight $X_j(y)$. These weights are products over the bits of $j$.

We track three things on a slot, all of them $F$-linear in its cells.

- $T$ is its tensor at $`r_{1..h}`$, whose row $i$ is the sum of the cells $w$ for which bit $i$ of $`\mathrm{eq}(r_{1..h})_w`$ is 1. This is equivalent to its values at the 128 conjugates of that point (see Section 1.3 of Diamond and Posen).
- $c$ is the weighted sum by which ring switching proves a second tensor of TB, at $`(r_{1..h-7},z_7,z_8,r_{h+1..n})`$: the rows of the tensor at that point, summed under $\mathrm{eq}(r'')$. That tensor serves to check the transposition.
- $\Phi$ is the $5+t$ values that WHIR reads: the value $\sigma$ at $`r_{6..n}`$; the value at Lo's point, which reads the first 2,048 rows at $`r_{\eta+1..n}`$ and two entries of $z$; the value at $`r'_{\ge 8}`$; the sample's two coordinates over $F$; and the queries.

That makes $134+t$ elements of $F$, which the free rows must cover. For TA and TB we also need the vectors $`e=\mathrm{eq}(r_{h-6..h})`$, $`\zeta=\mathrm{eq}(z_7,z_8,r_{h+1..n})`$, $`\upsilon=\mathrm{eq}(r_{h-1..n})`$, $`b=\mathrm{eq}(r_{h-10..h-8})`$ and $`b'=\mathrm{eq}(r_{h-5..h-3})`$, and the basis $\omega$ by which a cell packs its bits. A vector $a$ of 256 bits has a value $a(\theta)$ at each point $\theta$ of eight coordinates, and its two *halves* $a_0,a_1\in F$ are its first and last 128 bits, packed by $\omega$. We call $F$-linear functions *independent* on a space if together they map it onto all tuples of values.

**Test B.**

- (T0) The entries of $r$, $\tau$ and $r'$ avoid 0 and 1, and $r_i\ne\tau_i$ for $`\eta<i\le h`$. The inequality of Lemma 3(a) holds for Lo. The tag weight and the challenges that batch constraints and tables are nonzero. The fold's weights on $H$ are a basis of $E'$ over $F$. Finally $`X_U(x)(1+r'_7)\ne r'_7`$ at $x=y$ and at each query $x$.
- (T1) The point $`r_{h-f+1..h}`$ spans. Let $N$ be the bit vectors on the free rows that vanish there. Then $c$ and $\Phi$ are independent on $N\otimes F$.
- (T2) The points $`r_{h-7..h}`$, $`\tau_{\eta+2..n}`$ and $`r_{1..8}`$ span.
- (T3) The two vectors $`\mathrm{eq}(r_{h-9},r_{h-8})\otimes e`$ and $`\mathrm{eq}(r_{h-9},r_{h-8})\otimes\zeta`$ map bit vectors onto $F^2$, and $`r_{h-10}\notin\mathbb{F}_{2^{64}}`$.
- (T4) Let $N_5$ be the bit vectors, on the rows with bits $\eta-1$ and $\eta$ equal to 01, that vanish at the five points $`(r_{1..\eta+i},\tau_{\eta+i+1..h})`$ with $0\le i\le 4$. Then $c$ and $\sigma$ are independent on $N_5\otimes F$.
- (T5) The four vectors $b\otimes e$, $b\otimes\zeta$, $b'\otimes\upsilon$ and $b'\otimes\omega$ map bit vectors onto $F^4$. Also, some vector $a$ of 256 bits that vanishes at $`r_{h-7..h}`$ has $`a(r_{h-2..n})\ne 0`$ and $`(1+r_{h-2})a_0+r_{h-2}a_1\ne 0`$.

**Lemma 5 (binary layout).** (a) In this layout, Test B implies Good. (b) If $t\le 2^f-134$, uniform challenges fail Test B with probability at most $134t/2^\Delta+2^{-54}$.

Hiding uses only (a). In (b) the queries dominate. At $t=76$ and $\Delta=19$ [we compute](../../code/zero-knowledge/multilinear-mask-layouts/pass_rates.py) a bound of 1/51.4 for one attempt, so 4 attempts all fail with probability at most $2^{-22.7}$, and 16 with at most $2^{-90.9}$. [A model of the messages](../../code/zero-knowledge/multilinear-mask-layouts/binary-model/) at $h=13$ runs Test B, which passed on 1,000 draws out of 1,000 at these sizes. It also carries out the steps of the proof of (a) on random moves, for words of 4, 8 and 16 slots, and no message of $\mathcal{L}$ changes.

With 256 slots in words of 8, slots 112 to 127 and $H$ take one eighth of the cells, not counting the tags of the gate columns. At $g=h=13$ and $f=8$ the free rows are one in 32, but one in 4 in TA and TB.

The lemma holds for any circuit that the machine runs. But the machine's shape matters: we do not cover $h\le 12$, wider hash tables, a Keccak table, other forms of pair-gate table, words of two slots, or any number of samples but one.

*Proof of (a).* We first list what must be canceled. Column values and tensors read $T$, $\sigma$, TB's second tensor and Lo's values. The last $h$ rounds of ring switching read $F'$, the sum of slots 0 to 127 under $`\mathrm{eq}(r'_{1..7})`$.

Its first seven rounds read $T$, $c(\mathrm{TB})$ and sums $v_1,\ldots,v_7$. Here $v_i$ adds up $c$, under $`\mathrm{eq}(r'_{<i})`$, over the slots whose number differs from 75 in bit $i$ and agrees with it after that. So $v_7$ reads the even slots, and $v_6$ those that are 1 modulo 4, such as 73 and 125. We can ignore $v_6$, because it follows from $c(F')$ and the rest.

WHIR reads $f_1$ and, for each word, weighted sums of $\Phi$ over its slots. Each claim's weights are a product over the bits of the index, so these sums are combinations of *pair sums* $w_0\Phi(2m)+w_1\Phi(2m+1)$. The weights $(w_0,w_1)$ are $(1+r_5,r_5)$ for $\sigma$, $(1,0)$ for Lo's point, $`(1+r'_7,r'_7)`$ at $r'$, and $(1,X_U(x))$ for the sample or a query $x$. Lo's point selects slot 126, so in each word it reads only the slot in that position. If $g=h$, the claim on the gate columns also reads $\sigma$ on single slots.

For (R1), take a move, undo its changes to mask cells, and cancel what remains in four steps. By (T0), every entry of $\mathrm{eq}$ at coordinates from $r$, $\tau$ and $r'$ is nonzero, so we ignore such common factors.

*(1) The transposed slots.* Let $M$ be the sum of the changes to TA's matrices under $`\mathrm{eq}(r_{1..h-7})`$, a $128\times128$ matrix over $F$. A bit plane of TA is a column of its matrices, and a bit plane of TB is a row of them. So the three tensors of TA and TB, listed by bit planes, are $e^\top M$, $Me$ and $M\zeta$. By (T3), four free matrices cancel $Me$ and $M\zeta$ row by row, after which $e^\top M$ lies in $`\{e,\zeta\}^\perp`$, for the dot product on $F^{128}$.

Now fill the 16 free matrices with a product $a\otimes k$. The 256 bits of $a$ are indexed by the last bit of the matrix's number and by the row, and the 1,024 bits of $k$ by the other three bits and the column. Let $\tilde k\in F^{128}$ be the sum of $k$'s eight parts under $b$, and keep $e\cdot\tilde k=\zeta\cdot\tilde k=0$. Such a move leaves $Me$ and $M\zeta$ alone. It adds $`a(r_{h-7..h})\tilde k`$ to $e^\top M$, which by (T2) is any multiple of $\tilde k$.

These $\tilde k$ span $`\{e,\zeta\}^\perp`$. For if $u$ is orthogonal to them all, then $u\cdot\tilde k=\ell(e\cdot\tilde k,\zeta\cdot\tilde k)$ for every $k$, with $\ell$ additive. Split $k$ in two by the first coordinate of $b$. Passing from $(\kappa,\kappa)$ to $(0,\kappa)$ multiplies $\tilde k$ by $`r_{h-10}`$, and by (T3) the first kind already reaches all of $F^2$. So $\ell$ commutes with multiplication by $`r_{h-10}`$, which generates $F$, and $\ell$ is $F$-linear. As $k$ with a single 1 gives a multiple of a unit vector, $u$ is a combination of $e$ and $\zeta$. Hence we can cancel $e^\top M$.

Last, with the $a$ of (T5) such a move changes no tensor. It changes $\sigma(\mathrm{TA})$ by $`a(r_{h-2..n})`$ times $(b'\otimes\omega)\cdot k$, and $\sigma(\mathrm{TB})$ by $`(1+r_{h-2})a_0+r_{h-2}a_1`$ times $(b'\otimes\upsilon)\cdot k$. By (T5) we can cancel both.

*(2) The free rows.* On these rows $T$ is onto and $N\otimes F$ is its kernel, so by (T1) they reach every value of $(T,c,\Phi)$. Slots 72 and 74 cancel their own $T$ and $c$, and the pair sums with TA and TB, in which they have nonzero weights. The first slot of a gate column of $2U$ rows does likewise. Every other slot with free rows cancels its own $T$, $c$ and $\Phi$. A tag column moves by an $F$-combination of the columns of its payload, row by row, so what vanishes on those vanishes on it, pair for pair. Now all pair sums vanish, and $T$ vanishes below slot 128. So does $\sigma$, since step (1) left none on TA and TB. Only $c$ remains on TA and on the tags of its payloads, and these slots are read by $v_6$.

*(3) Slots 124 to 126.* The $2^f$ rows that follow Lo cancel $T$ and $\sigma$ on slot 126, by (T1) up to scaling. Let slot 125 keep $F'=0$. A change to slot 124 then enters the pair sum with weight $`1+X_U(x)(1+r'_7)/r'_7`$, for the sample or a query $x$. This is nonzero by (T0). So by (T1) slot 124 can cancel $v_7$ and its word's sample and queries, whatever slot 125 has taken over from the others, while keeping its own $T$ and $\sigma$ at zero. (The word may give this pair the weight 0 at some $x$. Then it gives slots 126 and 127 the weight 0 too, and its other pair sums vanish already.) As $F'=0$, and $T$ and $\sigma$ vanish on all other slots below 128, they vanish on slot 125. In the same way this word's sum at $r'$ vanishes, since the other words' sums do. In this word Lo's point reads only Lo.

*(4) The folded word.* The two words $H$ cancel $f_1$. Their weights are a basis of $E'$, so any $F$-valued linear function that vanishes on all the other words now vanishes on both of them. This proves (R1).

For (R2), apply Lemma 3(b) to Z, whose bit columns reach all of $F$ at $`\tau_{>\eta}`$ by (T2). This matches rounds 1 to $\eta-1$ and $`q_\eta(1)`$. Those do not read the rows of $R_1$ and $R_2$ whose bit $\eta$ is 1, or the rows of $R'$ whose bit $\eta$ is 0. As $`r_{1..8}`$ spans and $\eta>8$, these rows set each column's 512 values at $`(r_{1..\eta},\cdot)`$ freely.

Choose these values so that the 96 bit planes of the three columns vanish at $`r_{1..h}`$, which makes $T=0$ and gives the columns value 0 at $r$. Each plane is then a function of four variables that vanishes at $`r_{\eta+1..h}`$. As $r_i\ne\tau_i$ there, its values at $`\tau_{\eta+1..h}`$ and $`(r_{\eta+1},\tau_{\eta+2..h})`$ remain free. Hence so do a column's values at $`\tau_{>\eta}`$ and $`(r_{\eta+1},\tau_{>\eta+1})`$. The first set round $\eta$. The second then set $`q_{\eta+1}(1)`$, since Z adds a linear polynomial in that round. Lemma 3(a) on Lo matches the last nine rounds, with value 0 at $r$ and so at Lo's point.

A change to Z from $N_5\otimes F$ keeps the zeros and $T$, and affects no round. It lies on rows with bits $\eta-1$ and $\eta$ equal to 01, which the columns read before round $\eta+1$ only at a multiple of the value at the first of the five points. In round $\eta+i$, for $1\le i\le 4$, it adds a linear polynomial that vanishes at $`\tau_{\eta+i}`$ and at $`r_{\eta+i}`$, and so is zero by (T0). Later rounds read it at the fifth point. By (T4), such a change cancels $c$ and $\sigma$ on Z. Steps (3) and (4) cancel the rest. ∎

*Proof of (b).* We use Schwartz–Zippel throughout. It shows that $m$ entries of $\mathrm{eq}(\theta_1,\ldots,\theta_j)$ are independent over $`\mathbb{F}_2`$ except with probability $j2^m/|F|$. Test (T0) fails with probability below $2^{-117}$, and each of the four spans in (T1) and (T2) with at most $2^{-59}$.

*(T1).* We add the functions one at a time, each with fresh challenges. The space $N$ depends only on $`r_{\le h}`$. If the 16 entries of $`\mathrm{eq}(r_{h-3..h})`$ are independent, $\sigma(k)$ is a nonzero polynomial in $`r_{>h}`$ for every nonzero $k\in N$. Take such a $k$ that is zero on the rows of one of Lo's four columns, and a $k'\in N$ that is not. In their minor for $\sigma$ and Lo's point, that column's weight has a nonzero coefficient.

On a bit vector, $c$ takes the value at TB's second point and combines its bits under $\mathrm{eq}(r'')$. Barring a relation among the four entries of $`\mathrm{eq}(r_{h-8},r_{h-7})`$, that value is a nonzero polynomial for each of the seven nonzero vectors in a three-dimensional subspace of $N$. Away from their roots it has rank 3 there, and then $r''$ makes $c$ independent of the first two functions. The point $r'$ is fresh. The sample fails only at a root of one of $|F|+1$ polynomials of degree below $2^f$. So far the failures sum to at most $2^{-109}$.

What is left is a space of dimension $2^f-134$ of polynomials of degree below $2^f$. After $`i<t`$ successful queries it has lost $i$ dimensions, so it has at most 134 common roots besides those queries. The next query fails only at one of them. This set of roots only grows. So in a group of $\iota$ queries, the roots that lie in each part when its query is drawn number at most 134 in all, and the group meets one with probability at most $134\iota/2^\Delta$. The sum over the groups is $134t/2^\Delta$.

*(T3).* Leave out $`r_{h-8}`$, to get a map from 256 bits to $F^2$. For $`r_{h-9}\notin\{0,1\}`$, as in (T0), its kernel has mean size at most $1+7^2$. If that size is $2^i$, then as in Lemma 2(b), $`r_{h-8}`$ fails to complete the span with probability at most $\min(1,2^{2i-128})\le 2^{i-64}$. The mean of this is at most $50\cdot 2^{-64}$, and the condition on $`r_{h-10}`$ adds $2^{-64}$.

*(T4).* Use the first 41 values of the top $\eta-2$ bits, hence $41\times 16$ rows, on which $N_5$ has dimension at least 16. Barring a relation among at most 41 weights, $\sigma$ and the value at TB's second point are nonzero polynomials in fresh challenges on the three nonzero vectors of a plane in $N_5$. Then $r''$ separates $c$ from $\sigma$. The failures sum to at most $2^{-83}$.

*(T5).* To name the challenges, take $h=13$. Leave out the first coordinate of $b$ and $b'$, to get a map from 512 bits to $F^4$. On a nonzero input its fourth, first, third and second outputs are polynomials in the fresh challenges $`r_{9,10}`$, $`r_{4,5}`$, $`r_{14..18}`$ and $`z_{7,8}`$, in turn. If none is identically zero, all vanish with probability at most $2\cdot 2\cdot 5\cdot 2/|F|^4$.

Barring relations among at most 32 weights, only the first or second can be identically zero. Each is so on $2^{4j}$ inputs, where $j$ is the codimension of the span of 128 weights, and by Lemma 2(a) both have $j\le 60$ except with probability $2^{-57}$. Such an input must still make two other outputs vanish (the third and second, or the fourth and first), which has probability at most $20/|F|^2$. There are at most $2^{241}$ of them, so they add less than 1 to the kernel's mean size. Outside the exceptions, that mean is at most 42.

The other 512 bits give the same map scaled by $(\theta_3,\theta_3,\theta_8,\theta_8)$, where $\theta_i=r_i/(1+r_i)$. A failure needs two nonzero elements of the image's dual that differ by this scaling. Either they determine $\theta_3$, which is fresh, or they lie in the last two outputs, which ignore $r_8$, and determine $\theta_8$. Bounding each case as in (T3) gives at most $2^{-55}$ in all.

At least $2^{128}$ vectors $a$ vanish at $`r_{h-7..h}`$, and on average at most 8 of them have $`(1+r_{h-2})a_0+r_{h-2}a_1=0`$. For any other, $`a(r_{h-2..n})`$ is a nonzero polynomial, as $\sigma$ is in (T1). Apart from the queries, all the failures sum to less than $2^{-54}$. ∎
