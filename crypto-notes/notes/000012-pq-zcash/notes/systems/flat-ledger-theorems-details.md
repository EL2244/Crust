# Supplement: the flat ledger's constraints, block proof and variants

This page continues [the theorems of the flat ledger](flat-ledger-theorems.md), which we call the main page. The [flat design](flat-design.md) is a shielded ledger with no recursion: validators derive every Fiat–Shamir challenge from digests on chain, so that no circuit has to. The main page's theorems on safety and privacy take two parts as given. One is a set of constraints that can be met exactly when a payment is valid. The other is a block proof from which every wallet's proof can be extracted.

Here we supply both. S1 writes a whole payment, its SLH-DSA signature included, as equations on rows of bits, which gives a wallet proof of 639 to 840 kB for two inputs. S2 builds a block proof that covers 910 of these in a little over 300 kB, and extracts them without rewinding.

We then ask how far the design bends. S3 carries safety across upgrades, and S8 traces each assumption to its source. The other sections explore costs and options outside the main theorems: small blocks (S4), a device that proves instead of signing (S5), other signers (S6, S7) and light wallets (S9).

## The ledger in brief

**Payments.** A *device* holds the seed and signs, and an untrusted *host* makes the proofs. A payment of *class* $n$ has $n$ inputs, some perhaps dummies, and $n$ outputs. The host lays it out as a *plan*, which the user *approves* in the device's call Approve. Its *memo* has an *entry* for each payee: a KEM ciphertext followed by one from a symmetric cipher, the DEM. A *version* is one proved instance of an approved payment, with a fee and an *anchor*, the chain state that it cites.

A note has a different nullifier in each *epoch* of $2^{15}$ blocks, and what goes on chain is the nullifier's *name*, a 32-byte hash. When an epoch closes, its names are sorted into a Merkle tree, the *epoch tree*, of which validators soon keep only the root. So a spend must prove its names absent from the trees of past epochs. Each such proof is a *read*, and every input makes the same number $K$ of reads, the *capacity*, whatever its age. The capacity is a public step function of the chain's age. A *type* fixes the circuit for one class and capacity, a *branch* names the rules and types in force, and $pid$ identifies the protocol.

**Proofs.** The *wallet proof* is a compiled interactive oracle proof (IOP). Beside its statement it has *ports*, values that it shares with the block proof, off chain. Each message is hashed to a digest under $h$, which is TurboSHAKE256, the sponge on twelve Keccak rounds of [Bertoni et al.](https://eprint.iacr.org/2023/342) The digests form the *stub*, which stays on chain, and the rest of the proof is its *body*. A wallet hands version, stub and body to strangers as a *release*.

Validators feed the stub to a random oracle $G$ and get the *record*: type, statement, stub and challenges. Some bits of each answer must vanish, so the prover *grinds*, trying nonces until they do. The algorithm Check tests a body against its record, calling only $h$, and Tie tests that the names on chain are those of the ports. A *block prover* shows, over a second oracle $G'$, that every record in a list has a body that passes both. The *reader* extracts these bodies from the log of queries to $G'$, except with probability $\kappa$.

**Theorems.** Theorem L gives the IOP two properties: (CK), that a witness can be decoded from the messages and enough committed columns, and (Z1), honest-verifier zero knowledge. Theorem C covers the compiler, and Theorem B is privacy. Theorem A, safety, bounds six events in a run of total work $T$: inflated supply (Sup), a double spend (Dbl), a payment that deviates from its approval (Dev), an output that its owner misses (Lost), theft (Thf) and a frozen note (Frz). Scan is how a wallet finds its notes on chain, and Restore is the claim that they can be spent from the seed, the account number and the chain alone.

These theorems, Sections 1 to 9, Lemmas 1 and 2, clauses 1 to 5 of the relation, and the numbered steps and hops of proofs are the main page's. We work under [the ledger's assumptions](flat-ledger-premises.md), whose entries we cite as items. Attackers are classical except in Theorem S8.1; [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md) treat variants of the ledger. Sizes are computed unless we call them measured or estimated.

**Three decoding bounds.** Both proofs commit to Reed–Solomon codewords and open a few columns. How many depends on how far from the code the analysis can decode. Our theorems use *unique decoding*, through Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) We also give sizes under two results that reach further, [the cube-root bound](../short-proofs/self-verifying-proof-coding.md) and [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). Those sizes rest on adaptations that we only sketch.

## S1. The wallet proof

The IOP of Section 6 commits to rows of bits. It proves equations that are linear in *row functions*, which are fixed polynomials of degree at most 4 in one committed row and a public row beside it. A payment is almost all Keccak, so its cost turns on how many rounds one row can cover.

We get three. A Keccak round has degree 2, and its inverse has degree 3. So from one committed state we run two rounds forward, from the next we run one round backward, and we ask that the two meet. Twelve rounds then take four rows.

### Rows and row functions

Sans-serif letters are local, and the others are those of Sections 3 and 6. Between bits or words, $+$ is XOR. A *row* has $k_0=1664$ bits, in 26 *lanes* of 64. One lane is spare: its lowest entries are the masking bits $H$, and entries 62 and 63 are two *selectors*. The other 25 lanes, numbered from 0, can hold a Keccak state.

Four rows make a *place*, 32 places a *strip*, and 64 strips a *row block* of 8,192 rows. On the grid of Section 6, $D_1$ indexes strips, $D_2$ indexes places, and $D'$ has four points for each of the $\mathsf{b}$ row blocks.

A round maps a state $\mathsf{s}$ to $\chi(\mathsf{Ls})+RC$, where $\mathsf{L}$ is linear and the public rows hold the constants $RC$. If $`\mathsf{s}_i`$ is the state after $i$ rounds, we commit to the rows $`\mathsf{r}_o=\chi(\mathsf{L}\mathsf{s}_{3o})`$. A hash call of twelve rounds fills one place, and a call of 24 rounds fills two. The nonlinear row functions, all with binary coefficients, are these:

- the state two rounds further on, $`\mathrm{Fw}(\mathsf{r}_o)=\mathsf{s}_{3o+3}`$, which on a call's last row is its output Out;
- $\chi^{-1}\mathsf{r}$, which on a call's first row gives its input, $\mathrm{In}=\mathsf{L}^{-1}\chi^{-1}\mathsf{r}$;
- a selector times the sum of two 64-byte windows of In, which serves to pick one of them, and the product of the two selectors;
- lane $u$ times lane $8+u$, bit by bit, for $`u<8`$, which an *AND row* equates with lane $16+u$.

Rows that are neither Keccak rows nor AND rows only copy bits.

**Addresses.** A type lists its equations in tables. Each table entry has an *address* and a public bit as coefficient, and none reads $H$. A bit equation is the sum of all entries at one address. A *local* equation reads one strip, and its address is (strip, row block, place, $\mathsf{i}$; $\mathsf{j}$), with $`\mathsf{i}<64`$ and $`\mathsf{j}<128`$. A *cross* equation is linear in copied bits and 16-byte words of the ports, and its address is two indices and $\mathsf{j}$.

The bit equations whose addresses differ only in $\mathsf{j}$, weighted by the basis $`\zeta_{\mathsf{j}}`$ of $`\mathbb{F}_{2^{128}}`$, form one equation $\iota$ of the IOP, which holds exactly when they all do. Its random weight $`\lambda_{\iota}`$ is a product of one challenge for each index, from six disjoint lists as long as the ranges of the six indices. These monomials are distinct, nonconstant and of degree at most 4, so they suit Section 6.

### Five gadgets

The payment's arithmetic is done in AND rows, on lanes with $\mathsf{xy}=\mathsf{z}$. Every bit of $\mathsf{x}$ and $\mathsf{y}$ is *tied*, which means that a linear equation fixes it. Write $`\mathrm{pre}\,\mathsf{z}`$ for the word whose bit $i$ is the XOR of the bits of $\mathsf{z}$ below $i$. This is linear in $\mathsf{z}$, which lets one product of lanes compute a whole chain of carries.

- *Gate.* All bits of $\mathsf{x}$ equal one named bit $\mathsf{g}$, so that $\mathsf{z}=\mathsf{g}\mathsf{y}$.
- *Add*, for $`\mathsf{u},\mathsf{u}'<2^{56}`$. Put $`\mathsf{x}=\mathsf{u}+\mathrm{pre}\,\mathsf{z}`$ and $`\mathsf{y}=\mathsf{u}'+\mathrm{pre}\,\mathsf{z}`$. The integer sum is $`\mathsf{u}+\mathsf{u}'+\mathrm{pre}\,\mathsf{z}`$, and it is tied on all 64 bits.
- *Less* says that $`\mathsf{u}<\mathsf{u}'`$. Take the same lanes on 256 bits with $\mathsf{x}$ complemented, and require that the bits of $\mathsf{z}$ have XOR 1.
- *Age* is Less on 64 bits without the requirement. Its value is bit 63 of $\mathsf{x}$, which for $`\mathsf{u},\mathsf{u}'<2^{63}`$ is 1 exactly when $\mathsf{u}\ge\mathsf{u}'$.
- *Step*, on bits $`\mathsf{g}_0,\ldots,\mathsf{g}_{\mathsf{n}-1}`$. Require $`\mathsf{g}_{\mathsf{i}}(1+\mathsf{g}_{\mathsf{i}+1})=0`$, so that zeros come before ones. Its value, the position of the first 1, is the XOR of $`(\mathsf{g}_{\mathsf{i}}+\mathsf{g}_{\mathsf{i}-1})\mathsf{i}`$ over $\mathsf{i}\le\mathsf{n}$, with $`\mathsf{g}_{-1}=0`$ and $`\mathsf{g}_{\mathsf{n}}=1`$.

### The equations

Inside a call, consecutive rows meet: $`\mathsf{L}\,\mathrm{Fw}(\mathsf{r}_o)=\chi^{-1}\mathsf{r}_{o+1}`$. Each call reads the values that Section 3 lists for its tag. Every bit of its In is a constant of the type (padding, tag, height, the sponge's capacity, zero fill) or an XOR of named values, and a named value is the same bits wherever it is read. In a later call of a sponge, all 1,600 bits of In are the previous Out plus the input block. Outs, truncated as in Section 3, are named values, and they give the ports $y^0,B$ and the public commitments $`cm'_j`$.

**An input** takes 50 calls. Eleven are ak, nk, pk, ow, cm (on the maker's $a\Vert j$), k1, k2, $y^0$, $y^1$, w1 and w2. The other 39 are the nodes of a Merkle path over the leaf $cm\Vert\beta\Vert 1$, where $\beta$ is the note's epoch of birth. Each node's child is the half of In that a free selector picks.

The bit *real* switches off a dummy's tests. With a free word $s'$, three Gates say that real times each of these is zero: the path's top plus the root $rt_l$; $s'+kx$; and $wr+k$ plus the two pads of clause 5. A fourth says that $(1+\text{real})v=0$, and a fifth gives the word $\text{real}\cdot c$. The call for the nullifier $y^d$ takes $s'\Vert pid$, $\text{real}\cdot c$ and the epoch number $e+d$, under the tag nf if the input is real and dm otherwise. The port $y^1$ is $p$ times its Out.

**A read** $(i,f)$, for input $i$ and epoch $`f<K`$, is a strip of 31 calls: nf, on the words of the $y^0$ call and the number $f$; nm, which gives the name; a leaf of the epoch tree; and 28 nodes. Two selectors with product 0 pick a pair of neighbors among the leaf's four entries, and two Less gadgets, little-endian, put the name between them.

A read with nothing to prove is sent to the empty epoch tree, whose root is $`R^{*}`$. Put $`R_f:=R^{*}`$ for $f\ge e$, and let $lv_f$ be the Age of $(f,\beta)$, both zero-filled, which is 1 exactly when the note was born by epoch $f$. The top of the path must equal $`R^{*}+lv_f(R_f+R^{*})`$.

**The plan** takes $2n+131$ calls: vk and kd; $n$ outputs, on the public $a\Vert j$; $n+2$ calls of $D$, on $ow_0$, the plan's numbers, the public $id$ and each $\text{real}\cdot c_i$; $B$; and 126 squeezes of st, the stream that encrypts the signature.

**The sums** take $2n+4$ Adds. In integers, with each $\ast$ a free word,

```math
\sum v+vbal^{-}=\sum_{j>0}v'_j+w+vbal^{+},\qquad v'_0+\mathrm{fee}=w,
```

```math
\mathrm{fee}+\ast=cap,\qquad cap+\ast=w,\qquad l+\ast=l_{\mathrm{max}}.
```

Zero fill limits $v,v',w$ to 51 bits, $\beta$ to 12, and $`cap,l_{\mathrm{max}},\ast`$ to 56.

**The signature** is SLH-DSA-SHAKE-128f (FIPS 205), and verifying it takes 11,963 calls of 24 rounds. Its 1,068 words of 16 bytes, plus the stream's words, are the port $ct$. One call digests word 0, $vk$, $pid$ and $m$, and the standard's hash addresses and the sides of its paths are fixed maps of that digest's bits. The 33 few-time trees take 7 calls each, and their roots take 5. Each of the 22 layers has 35 chains of 15 calls, 5 calls for the chains' ends, and 3 nodes.

A node on $(\mathsf{u},\mathsf{u}')$ has the child $\mathsf{u}+\text{side}\cdot(\mathsf{u}+\mathsf{u}')$, and its path word is $\mathsf{u}+\mathsf{u}'$ plus the child. The last node is the key's root.

A chain always runs all 15 calls, and Gates feed the signature's word $\mathsf{w}$ in at the right one. Its bits $`\mathsf{g}_0,\ldots,\mathsf{g}_{14}`$ form a Step whose value is the digit $\mathsf{d}$. The inputs of its calls are

```math
\mathsf{w}_0=\mathsf{w},\qquad\mathsf{w}_{\mathsf{i}+1}=\mathsf{w}+\mathsf{g}_{\mathsf{i}}(\mathrm{Out}_{\mathsf{i}}+\mathsf{w}),
```

and its end is $`\mathsf{w}_{15}`$. Digits 0 to 31 of a layer are read from the last node of the layer below, and those of layer 0 from the hash of the 33 roots. Adds on 9 bits, starting from 0, sum their values $15\oplus\mathsf{d}$, and that sum, written on 12 bits, gives digits 32 to 34.

**Lemma R (the constraints express the relation).** Let the statement pass the validator's tests. Then bits that meet all the equations give a witness for the relation of Section 3. Conversely, if the ports $y_i^1$ are 0 when $p=0$, as Tie requires, then every witness whose fields are in range (items 3 and 4) gives such bits, in one shape for all witnesses.

*Proof.* On bits, $\chi$ and $\mathsf{L}$ are bijections, so the rows of a call are the run of the permutation from In.

*Gadgets.* The majority of bits $\mathsf{u},\mathsf{u}',\mathsf{c}$ is $(\mathsf{u}+\mathsf{c})(\mathsf{u}'+\mathsf{c})+\mathsf{c}$. So in Add, $`\mathrm{pre}\,\mathsf{z}`$ is the word of carries. Sums are below $2^{57}$ and are read whole, so they hold in the integers. In Less, $`\mathrm{pre}\,\mathsf{z}`$ is the word of borrows of $\mathsf{u}-\mathsf{u}'$, so Less says that $`\mathsf{u}<\mathsf{u}'`$. In Age the top bits of $f$ and $\beta$ are 0, so bit 63 of $\mathsf{x}$ is 1 plus the borrow of $f-\beta$, that is, $lv_f=[f\ge\beta]$. A Step has $`\mathsf{g}_{\mathsf{i}}=1`$ exactly from its value on.

*Clauses.* Clauses 3 and 5 and the value $B$ can now be read off. So can clause 1, by cases on real, with $s=s'$ for a dummy. A real input has $s'=kx$, so its read $f$ computes $nf_f$, and has the top $R_f$ for $`\beta\le f<e`$. These reads exist, since the validator requires $e\le K$. That is clause 2.

*Signature.* In a chain, $`\mathsf{w}_{\mathsf{i}}=\mathsf{w}`$ up to $\mathsf{i}=\mathsf{d}$, and from there on $`\mathsf{w}_{\mathsf{i}+1}=\mathrm{Out}_{\mathsf{i}}`$. So the end lies $15-\mathsf{d}$ steps on from position $\mathsf{d}$. The partial sums of the digits are at most 480, so the last is the checksum. By induction on layers, this is the verifier of FIPS 205 on $ct\oplus h^{\mathsf{st}}(k)$, which completes clause 4.

*Converse.* Take $\beta=e$ for a dummy. If $p=0$, the call for $y^1$ is idle and its port is 0 by hypothesis. Reads outside $[\beta,e)$ climb the empty epoch tree, whose first gap holds every name. Partial sums of values stay below $17\cdot 2^{51}$, and idle calls are honest runs. ∎

[Lean](../../lean/systems/flat-ledger-theorems/) proves both directions for at most 16 inputs, as `rows_sound`, which reads the witness off the bits by an explicit map, and `rows_complete` (together, `rows_iff_form`). These work on words, with each hash call read as its function. Separate theorems show that the rows of a call are a run of rounds (`keccak_call_iff`) that is the permutation of FIPS 202 (`keccak_rounds`), that the row functions on these rows have degree at most 4 (`symbol_degrees`), and that the signature's equations, down to its Keccak rows, are satisfiable exactly when the verifier of FIPS 205 accepts (`shake_sig_iff`). The standards are those of [note 000014](../../../000014-standards/). What rests on the code of each type is that its tables are these equations, each alone at its address. [The prototype](../../code/systems/flat-ledger-theorems/) tests its tables against a checker that works in integers.

### Parameters and sizes

A chain takes a strip, and so does a read. Twelve row blocks hold 768 of the 770 chains, and one more holds everything else but the reads. So $\mathsf{b}=13+nK/64$, with one more row block for $n\ge 8$.

For $n=2$, in the letters of Section 6, we take $\mu=8$, $\sigma=X^8+X^4+X^2+X$, $k=13{,}312$, $s=7$, $t'=16$, $M=64\mathsf{b}+22$ and $m_3=4\mathsf{b}+1$, so that $\Delta\le 210$ up to $K=512$. There are $\ell=65{,}536$ columns, the agreement threshold is $A=39{,}424$, and $t=128$ columns are opened, from strata that are unions of cosets of $\ker\sigma$. These meet Theorem L's conditions: $2A=\ell+k$, $A\ge 14{,}336$, $8t'\ge t$ and $t\le 1{,}536$. The masks hide exactly 128 columns, so a prover must never use the same randomness under two different sets of challenges.

| Two inputs | $K=128$ | $K=256$ | $K=512$ |
| --- | --- | --- | --- |
| Age of chain covered, years | 10.0 | 19.9 | 39.9 |
| Row blocks | 17 | 21 | 29 |
| Hash calls of Check and Tie | 5,420 | 5,944 | 6,989 |
| Body, kB | 639 | 706 | 840 |
| Body on the cube-root bound, kB | 622 | 712 | 853 |
| Body with polynomial multipliers, kB | 285 | 324 | 400 |

The table comes from [the sizing scripts](../../code/systems/flat-ledger-theorems-details/). The prototype pads $m_3$ to 128, so that $\Delta=221$, and its bodies [measure](../../code/systems/flat-ledger-theorems/payment-proof/test-sizes.out) 644, 710 and 841 kB. At $K=512$ and these $\mu$ and $t$, classes 4, 8 and 16 have bodies of about 1.1, 1.7 and 2.7 MB. Without stub and memo, their versions put on average 441, 815 and 1,563 bytes on chain, against 254 for class 2.

**The bound.** The six rounds have [errors](../../code/systems/flat-ledger-theorems-details/sizing/payment_proof.out) of 96.0, 119.7, 120.7, 118.7, 117.3 and 93.86 bits. (The fourth is for $m_3=128$, and is a little better without the padding.) They grind $b_i=19,18,18,18,18,20$ bits. The stub is six digests of 52 bytes, and commitments have $\omega=57$ bytes.

With ideal oracles, Theorem A's bound $\varepsilon_0$ on Sup, Dbl and Dev then reaches 1/2 at $T=2^{112.1}$, and $2^{-20}$ at $2^{93.5}$, both rounded down. Here we count $Q=T$ queries and $2^{10}$ types, and take $\kappa=T\epsilon+2T^22^{-256}$ with $\epsilon=2^{-116}$ from S2. Collisions on $\mathsf{n}$ bits of $h$ have the work factor $2^{(\mathsf{n}-1)/2}$ that Section 2 derives from its designers' claim. A stricter reading of that claim, $2^{\mathsf{n}/2-1}$, gives 111.9 for 112.1, so we say about 112 bits. [With oracles made of chained BLAKE2b calls](hash-modes.md) on a weakly ideal cipher, the two readings give [111.1 and 110.9](../../code/systems/hash-modes/bits.out).

Aiming lower saves little. For 100 bits the proof opens 112 columns, its digests have 46 bytes, and its body is still 600 to 777 kB.

### Reaching past unique decoding

**The cube-root bound (a sketch).** Take a linear code of length $\ell$ and relative distance $1-\varrho$, and put $\varkappa=\varrho+\mathsf{h}$ with $`0<\mathsf{h}<1-\varrho`$. Combine two words by an MDS generator of dimension 2, such as $(1,y)$. Call the seed $y$ bad if the combination agrees with a codeword on a set of at least $\varkappa^{1/3}\ell$ positions on which one of the two words agrees with none. By Lemma 4(ii) in Appendix B of [the coding step of a self-verifying proof](../short-proofs/self-verifying-proof-coding.md), which follows [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), the number of bad seeds is at most

```math
\frac{\ell(1-\sqrt{\varkappa})}{\mathsf{h}}+\frac{2}{\mathsf{h}(\varkappa^{1/3}-\sqrt{\varkappa})}.
```

We use this count in Lemma 2, with $\varkappa=(A/\ell)^3$ and $\varrho=(k-1)/\ell$. The commitment may now fit a list of up to $\ell(A-k+1)/(A^2-\ell(k-1))$ tuples of codewords. Each adds $8/q$ to the first round's error, and the message $g$ fixes one of them for the later rounds.

All three capacities take $s=8$ and $b_1=18$. For $K=128$ and 256 we open $t=86$ of $\ell=86\cdot 760$ columns, with $\sigma=X^4+X$, $t'=22$ and $A=30{,}739$, and the list has 3 tuples. For $K=512$ we open $t=123$ of $\ell=123\cdot 528$, with $\mu=8$ and $A=38{,}324$. As the table shows, the body hardly changes.

**Seven rounds with polynomial multipliers (a sketch).** [The polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) combines the committed polynomials under random polynomials instead of random scalars, and can then decode from far fewer agreeing columns. We open 36 columns instead of 128, and the body falls below half its size. The IOP changes in three ways.

- Each multiplier $\alpha_i$ becomes a polynomial of degree $\mathsf{m}$ over $`\mathbb{F}_{2^{32}}`$. Its coefficient $\mathsf{j}$ is a product of challenges $`\mathsf{u}_{\mathsf{j},i_1}\mathsf{u}'_{\mathsf{j},i_2}\mathsf{u}''_{\mathsf{j},i_3}`$, with a distinct triple for each $i$.
- The combination $g$ and its uniform mask have degree below $k+\mathsf{m}$. The weights $\lambda$ are drawn after $g$, which makes a seventh round.
- The masks become [pad-column masks](../zero-knowledge/pad-column-masks.md). Fifty pad columns of sum 0 replace $Q$ and $v_0$, which needs $t'+52\le 64$, and $f'$ is uniform in the kernel of rd, with multiplier 1.

For $A\ge k+3\mathsf{m}$, the test's Theorem 1(b), the remark after it, and its Theorems 2 and 3 give (CK) with the first error

```math
(3/2^{32})^{\mathsf{m}+1}\binom{\ell}{k+2\mathsf{m}+1}\Big/\binom{A-\mathsf{m}-1}{k+\mathsf{m}}.
```

The round of $\theta$ has $16\mathsf{m}$ more roots, and $\max(A,k+128\mu+\mathsf{m})$ replaces $A$ in the last error. The decoder finds a denominator and adds $\mathrm{rd}(f')$ to all rows. (Z1) is Lemma O and Theorem RH-Z of the page on pad-column masks, in other letters, provided that $`r_1\notin\mathbb{F}_{2^{64}}`$ and that $r_3$ lies outside the field of $D_3$.

The table's sizes take $\mu=4$, $\mathsf{m}=1{,}023$ and $A=10{,}237$, with 8 strata of $2^{10}$ points and 28 of $2^{11}$. As these are unequal, the AM–GM inequality gives the last error as $((A-1)/t)^t$ divided by the product of their sizes, which is [94.5 bits](../../code/systems/flat-ledger-theorems-details/sizing/seven_round_proof.out). Six rounds grind 18 bits and the last grinds 20, and the stub is seven digests of 52 bytes. A close relative that keeps the masks of Section 6 is proved and implemented in S14 and S21 of [the quantum reductions' supplement on one parameter set](../quantum-proofs/quantum-ledger-reductions-set.md), where it takes 334, 366 and 430 kB.

### Other hashes

With SHAKE256 for $h$, every call has 24 rounds, those of Check included. The body grows to 706, 840 and 1,103 kB (the last with the grid regrouped so that $m_2=64$), or to 324, 400 and 552 kB on seven rounds.

The signer's hash matters most to the device. Signing twice and comparing takes [an emulated device](../signing/hash-signer-many-keys.md) [1,890 million cycles](../../code/shared/slh-signer/run.out) with SLH-DSA-SHAKE-128f, and 327 million with SLH-DSA-SHA2-128f, whose rows are in S7. On [Saarinen](https://eprint.iacr.org/2024/367)'s hardware hash unit, the two passes with SHAKE would take about 10 million.

## S2. The block proof

The bodies of a full block of 910 payments come to more than half a gigabyte, and the block proof must stand in for all of them. It never has to compute $G$, because validators already know every challenge of every wallet proof. What remains is Check and Tie, about 6,000 calls of the permutation Keccak-p per payment and some field arithmetic.

The block prover commits only to the inputs of those calls. Sumcheck turns the claim that all tests pass into claims about the calls' inputs and outputs. It then walks the claim on outputs backward through the Keccak rounds, for all calls of all payments at once, until that too is a claim on the inputs. One opening of the commitment settles both.

This is data-parallel GKR, followed by the ring switch of Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe beside their own, and an opening in the style of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187)'s Ligerito. Steps 1 to 7 below follow our [masked proof over many wallet proofs](../recursion/masked-wallet-aggregation.md). Here there are no masks, the challenges are public, the opening is simpler and a list may mix types, so we prove the variant afresh.

**Notation.** Letters are local. Let $F=\mathrm{GF}(2^{128})$ and $q=|F|$, and let $(e_j)$ be an $`\mathbb{F}_2`$-basis of the subfield $B=\mathrm{GF}(2^{32})$. The multilinear extension of $f$ is $\tilde{f}(r)=\sum_i\mathrm{eq}(r,i)f(i)$, where $\mathrm{eq}(r,i)=\prod_b(1+r_b+i_b)$. For a vector $\vartheta$, put $\vartheta^j=\prod_b\vartheta_b^{j_b}$. A Keccak round is $S\mapsto\chi(\mathsf{L}S)+RC$, as in S1.

### The constraints

A type fixes $C$ calls of Keccak-p, with inputs $`\mathrm{In}_m`$ and outputs $`\mathrm{Out}_m`$. A *public word* is a function of the record and the data that it names. A *view* is an $`\mathbb{F}_2`$-linear map from the bits of In and Out to $F$. A *wire* is 1, a public word, a view, or a *sum*, with fixed coefficients, of earlier wires and products of two earlier wires. A product is one deeper than its factors, and no wire has depth above 3. A constraint says that a wire is 0.

Check and Tie fit this form because the IOP's weights read only the type, the statement and the challenges, and its right sides are $`\mathbb{F}_2`$-affine in the port bits. We also use that a body's fields have fixed widths and that its Merkle paths share no nodes. The validator computes whatever depends on the challenges and not on the body. The rest falls into five groups of constraints, of which the first three are written word by word.

1. *Formats.* Padding, tags, zero fill, the first capacity of each sponge and the type's other constants have their values. A later capacity equals that of the Out before it, and a later input block is read as $`\mathrm{In}_m+\mathrm{Out}_{m-1}`$.
2. *Copies.* Up each path, $\mathrm{Out}=J_0+\beta(J_0+J_1)$, where $J_0,J_1$ are the parent's words and $\beta$ is a bit of the position. The paths end in the roots of the strata's subtrees, which stand for the root. These ends, and each untruncated digest, are copied into the next digest's input. The ports are copied into the calls of Tie.
3. *Cuts.* The digests and the names $a$ and $nf^0$ on chain are cut from Out. For the second name, which is shown only if $p=1$ (Section 3), $p(\mathrm{name}+nf^1)=0$ and $(1+p)y^1=0$.
4. *Columns.* These are all of Check's tests on an opened column, which are equations over $\mathrm{GF}(2^{16})$. With the parameters of S1 there are eight: $s=7$ on $g$, and one on $z$. Up to eight share a constraint, under a basis of $F$ over that field.
5. *Messages.* These are the sums and values of the polynomials sent, with traces taken through one-bit views, and the final test of the IOP's sumcheck, on the IOP's own formal polynomials. With weights, selectors and public columns, that test has depth 3.

**Lemma S2.1 (bodies and tables).** Let a record pass those tests of Check and Tie that read no body. (The validator runs them, and accepts no list otherwise.) Then the bodies that pass Check and Tie on this record correspond one to one to the tables In of its calls that meet all its constraints.

*Proof.* Each bit of In is either a bit of the body at its first use, plus a bit of the Out before it in a later call of a sponge, or is forced by group 1 or 2 from constants and earlier calls. By induction, In is what Check computes from the body so read. Groups 2 to 5 are then its other tests. ∎

As in S1, that a program's tables are these constraints rests on tests, [with bodies that fail one check each](../../code/systems/flat-ledger-theorems/block-proof/test.out) and [of the bits that the constraints fix](../../code/shared/keccak-block-proof/tables.out).

### The protocol

**Layout.** The list has $`N_{\tau}\ge 1`$ records of each of $M\le 8$ distinct types, in the order $1\le\tau\le M$, and the verifier tests each record's type. Type $\tau$ takes $`s_{\tau}`$ *slots*, which is $`N_{\tau}`$ rounded up to a multiple of 16 by repeating the last record.

Call $m$ of slot $i$ sits at the *site* $I=(\tau,i,m)$. Sites are bit strings of one length: a prefix for $\tau$, from a prefix-free code fixed by the types and the $`N_{\tau}`$, then $`\lceil\log_2 s_{\tau}\rceil`$ bits for $i$ and $`\lceil\log_2 C_{\tau}\rceil`$ bits for $m$. The shortest length for which Kraft's inequality holds will do. A site is *live* if $`i<s_{\tau}`$ and $`m<C_{\tau}`$. Elsewhere states and wires are 0, and the wire 1 is $`[i<s_{\tau}]`$.

A lane of In needs no commitment if it is a constant of the type, or such a constant plus an earlier lane of In. Every other lane gets a *place* $\pi$, and its bit $z$ in slot $i$ is $`W_{\tau}(i;\pi,z)`$. These bits are grouped in *units* $(\tau,\lfloor i/16\rfloor,\lfloor\pi/2^{11}\rfloor)$, outside which they are 0, and are packed 32 at a time into the coefficients of polynomials over $B$. The unit's number heads the index of the coefficient. One bijection of the 21 bits of position within a unit gives the rest of that index, the polynomial and, by five fixed bits of $(\pi,z)$, the basis element $e_j$.

The opening passes through *levels*. A level $(R,k,\ell,A,t)$ commits to $2^R$ polynomials of degree below $k$ on $\ell$ points, has the agreement threshold $A$, and opens $t$ columns. The levels and the grinding bits are those of the first entry that holds the units in the *level list*, a finite list whose sizes at most double from one entry to the next.

**Rounds.** The verifier keeps a claimed value $v$. We write "→ $y$ [$`d`$]" when it draws a uniform challenge $y$ in a round of degree $d$. Most rounds are *quadratic rounds*, in which $v$ is a linear form of a quadratic polynomial $H$. The prover sends two coefficients of $H$, and $v$ fixes the third. Then → $y$ [2], and $v:=H(y)$. There are three kinds.

- In a *sum round*, $v=H(0)+H(1)$, which fixes the linear coefficient.
- In an *eq round*, $v=(1+r_b)H(0)+r_bH(1)$, which fixes the constant coefficient, and afterward $r_b:=y$.
- A *cross round* halves the vectors in a claim $\langle\mathsf{a},\mathsf{b}\rangle+\Lambda$. With primes for their halves, $v$ is the middle coefficient of $H(Z)=\langle\mathsf{a}'+Z\mathsf{a}'',Z\mathsf{b}'+\mathsf{b}''\rangle+Z\Lambda$.

*Closing* turns the claim $\langle\mathsf{a},\mathsf{b}\rangle+\Lambda$ into a linear one. Cross rounds leave $\bar{\mathsf{a}}\bar{\mathsf{b}}+\varpi\Lambda$, where $\varpi$ is the product of their challenges. The prover sends $\alpha$, honestly $\bar{\mathsf{a}}$, and → $\gamma$ [1]. Now $v+\gamma\alpha$ is the claimed value of $\alpha\bar{\mathsf{b}}+\gamma\bar{\mathsf{a}}+\varpi\Lambda$.

**Steps.** Steps 1 to 3 run type by type.

0. *Commit.* The oracle $U$ holds the values, on $\ell$ points of $B$, of the $2^R$ polynomials over $B$ of degree below $k$.
1. *Batch the constraints.* → vectors $r,\vartheta$ [their total length]. Constraint $j$ gets the weight $\vartheta^j$, and $v=0$. The claim has, and keeps, the form $\sum_i\mathrm{eq}(r,i)\big[\sum o(w)w(i)+\sum o(w,w')w(i)w'(i)\big]$, over wires $w,w'$, with weights $o$ that do not depend on the slot $i$.
2. *Remove the products,* for depth 3, 2 and 1 in turn. Expand the sums of this depth, last first. Run eq rounds on $i$, taking this depth's products as two tables and the other terms as one. Group the products as $`\mathsf{a}_w=\tilde{w}(r)`$ and $`\mathsf{b}_w=\sum o(w,w')\tilde{w}'(r)`$, pad with 0, and close. The other weights take the factor $\varpi$.
3. *Sort the linear terms.* Expand the remaining sums. The verifier adds to $v$ the constants and $\sum_i\mathrm{eq}(r,i)\lambda_i$, where $\lambda_i=\sum o(w)w(i)$ over the public words. The prover sends the value $`v'_{\tau}`$ of the terms in In, which is added too. Sum rounds on $m$ then leave $`v_{\tau}=\langle u_{\tau},\widetilde{\mathrm{Out}}_{\tau}(r_{\tau},r'_{\tau})\rangle`$, with $`u_{\tau}\in F^{1600}`$.
4. *Join the types.* If $M=1$, put $\varrho=(r,r')$ and $u=u_1$. Otherwise → $\mu$ [$`M`$], and $`v=\sum\mu^{\tau}v_{\tau}`$. Eleven sum rounds on lane and bit, with challenges $\xi$, leave $\sum_I\Omega(I)\langle\mathrm{eq}(\xi,\cdot),\mathrm{Out}(I)\rangle$, where $\Omega$ is $`\mu^{\tau}\tilde{u}_{\tau}(\xi)\,\mathrm{eq}(r_{\tau},i)\,\mathrm{eq}(r'_{\tau},m)`$ under the prefix $\tau$, and 0 elsewhere. Sum rounds on $I$, with challenges $\varrho$, leave $\langle u,\widetilde{\mathrm{Out}}(\varrho)\rangle$, where $`u=\tilde{\Omega}(\varrho)\,\mathrm{eq}(\xi,\cdot)`$.
5. *Undo each Keccak round,* last first. Add $\langle u,RC\rangle\widetilde{\mathrm{live}}(\varrho)$ to $v$, and run eq rounds that renew $\varrho$. With $\Theta=\mathsf{L}S$, the claim $\langle u,\chi(\Theta)\rangle$ has linear terms and, for each five-bit row of $\chi$, the three products $\Theta_1(u_0\Theta_2+u_4\Theta_0)+\Theta_3(u_1\Theta_2+u_2\Theta_4)+\Theta_4u_3\Theta_0$. Close it, and let $u$ be $\mathsf{L}^T$ applied to the new weights.
6. *Join the claims on In.* → $\mu'$ [$`M`$], and add $`\sum\mu^{\prime\tau}v'_{\tau}`$. Move the constants, times the wire 1, into $v$. As $\mathrm{eq}(\varrho,I)$ splits into factors for the prefix, $i$ and $m$, what is left is $2M$ terms $`\sum_{\pi,z}u^{\circ}(\pi,z)\tilde{W}_{\tau}(r^{\circ};\pi,z)`$, where $r^{\circ}$ is $`r_{\tau}`$ or the $i$-part of $\varrho$. Sum rounds on $(\pi,z)$, padded to one width, leave $\sum_j\mathrm{eq}(\xi',j)\langle\Psi,W^j\rangle$. Here $W^j$ is the table of bits at $e_j$, $\xi'$ is five of the challenges, and $\Psi$ is public and vanishes past the units.
7. *Pass from bits to coefficients.* The prover sends each $\Xi_j$, honestly $\langle\Psi,W^j\rangle$, and the verifier tests $v$. Then → $\varsigma_l$ [1], for $`l<32`$. Now $v=\sum_l\varsigma_l\sum_je_j\Xi_j^{2^l}$ is the claimed inner product of the committed coefficients with $\sum\varsigma_l\Psi^{2^l}$.
8. *Open.* Run $R$ sum rounds, the *folds*, which leave a linear claim on one polynomial $g$. The next level, marked $+$, commits to the coefficients of $g$ in the same way, as $2^{R^{+}}$ polynomials over $F$, with $k=2^{R^{+}}k^{+}$. Then → $t$ points, each a 64-bit number modulo $\ell\le 2^{32}$, and their weights. Add to the claim the weighted equations "$`g`$ equals the folded column" at these points, and repeat this step. The last $g$ is sent whole. Then → $t$ points, and the verifier tests the claim and the columns.

The verifier's weights have short descriptions. Both $\tilde{\Omega}$ and $\widetilde{\mathrm{live}}$ are sums of $M$ products, and each term of $\Psi$ is a table on the units times a tensor.

**Compilation.** A query to $G'$ consists of a tag that gives its kind and position, data, and at most three *fields* of 32 bytes. Lengths are fixed by the type or prefixed. A *digest* is the first 32 bytes of an answer, and digests are used only as fields. A record is hashed by one query and a column by a chain of them, and a tree node holds two digests.

Numbered steps carry a state through $pid$, a digest of all this specification's tables (programs, layout and level list), the types, the $`N_{\tau}`$, the data that the statements name, all records in full, and then the messages and roots. The queries of one round share the state, the message and a nonce of $\mathsf{g}+8$ bits. Disjoint bytes of their answers give the new state, the challenges, and $\mathsf{g}$ grinding bits, which must vanish.

### Extraction

**Theorem S2.2 (the block proof).** Let $2A\ge\ell+k$ at each level. Let $\epsilon$ be the largest value, over all rounds, of $2^{-\mathsf{g}}$ times

- $(\ell+2)/q$ at a fold,
- $((A-1)(1/\ell+2^{-64}))^t+1/q$ at a draw of points,
- $d/q$ in any other round, of degree $d$.

For any program that makes $Q'$ queries to $G'$, the validator's included, and any number of proofs,

```math
\kappa\le Q'\epsilon+2(Q'+1)^22^{-256}.
```

Moreover, except with probability $Q'e^{-256}$, the honest block prover finds a proof whenever the program runs it on a list that fits the level list and whose bodies pass. Its queries count in $Q'$.

*Proof.* We mark some challenges of each round as bad, show that an accepted transcript without them yields the bodies, and then count the chances to hit one.

*Steps.* First fix a table that breaks a constraint, and follow steps 1 to 7 and the sum rounds of step 8 at level 0. The *defect* of a constraint or an open claim is its claimed value plus its true value. A round's new defects are the values, at its challenges, of polynomials of degree at most $d$ that were fixed before; a defect that the round leaves alone is a constant. These polynomials are all zero only if the old defects are, or a test fails. Call the zeros of the first nonzero one bad.

We check this for each kind of round. In steps 1, 4 and 6 the weights are linearly independent polynomials. In a quadratic round the old defect is a linear form of the sent $H$ plus the true $H$. Closing turns a defect $\delta$ into $\delta+(\alpha+\bar{\mathsf{a}})(\bar{\mathsf{b}}+\gamma)$. The rest of steps 2 to 6 are identities on the cube, because dead sites are 0, $\chi(0)=0$, the weights $o$ and $u$ do not depend on the site, and $\mathsf{L}$ commutes with folding. In step 7, squaring fixes bits and the matrix $(e_j^{2^l})$ is invertible. So without a bad challenge, a test fails or the last claim, that on the first $g$, is false.

*Folds.* Polynomials *fit* a column if they have its values. A missing column reads 0 and never fits, at any fold, which only removes bad values below. A fold combines the halves $U',U''$ of an oracle. Call $y$ bad if $(1+y)U'+yU''$ fits a tuple $P$ of polynomials on a set $X$ of at least $A$ points on which no pair of tuples fits $(U',U'')$.

At most $\ell$ values are bad. If there were more, Theorem 4.1 of Ben-Sasson et al. (the cited step of Section 6), applied polynomial by polynomial, would give a pair $(f',f'')$ that agrees with $(U',U'')$ on $A$ points in each row of the oracle. Then $P$ and the fold of this pair share $2A-\ell\ge k$ points in each row, so they are equal. The set $X$ holds a point where $(U',U'')\ne(f',f'')$. The folds agree there in every row, so the first row in which the pairs differ determines $y$. That leaves at most $\ell$ values after all.

At most one table $\varphi$ fits $U$ on $A$ columns. So if no fold is bad, a $g$ that fits the folded $U$ on such a set $X$ is the fold of $\varphi$, and $\varphi$ fits $U$ on $X$. At level 0, $\varphi$ lies over $B$, by interpolation.

*Descent.* Call $g$ *valid* if its claim holds and it fits $A$ folded columns. Beside the bad folds, the following challenges are bad:

- those marked in *Steps*, if the table $\varphi$ of level 0 breaks a constraint;
- at each fold of a later level whose $\varphi$ has a false claim, the two roots that would make it true;
- if the $g$ that is sent, or read from $\varphi^{+}$ where that exists, is invalid: the tuples of points among its fits, if it has fewer than $A$; and, for every other tuple of logged columns, the weights that make the merged claim true, which are zeros of a nonzero affine form.

These sets have the densities in the statement. In an accepted transcript with no bad challenge, the last $g$ is valid. A valid $g$ is the fold of its level's $\varphi$, whose claim holds after the folds, and so held before them. Hence $\varphi$, read as the $g$ of the level before, is valid, and at level 0 it meets all constraints. The reader follows this descent. It knows the last $g$, so it can test which logged columns fit it once folded. It interpolates $\varphi$ on $k$ of these, which gives the $g$ of the level before. At level 0 it applies Lemma S2.1 to the slots $`i<N_{\tau}`$.

*Log.* Count each query once. The digest of query number $c$ equals an earlier digest, or a field of a query up to $c$, with probability below $4c2^{-256}$. Suppose that this never happens. Then, when a round of an accepted proof is first queried, its records, messages and roots, and all columns that are ever opened, are already in the log and unique. Draw the round's answers at that moment. Its bad set is fixed and its challenges are fresh, so it passes the grinding with a bad challenge with probability at most $\epsilon$. The oracle $G$ plays no part.

*Completeness.* With no defect, all tests pass for all challenges. All $2^{\mathsf{g}+8}$ nonces of a round fail with probability $(1-2^{-\mathsf{g}})^{2^{\mathsf{g}+8}}\le e^{-256}$. ∎

The reader runs once, on the chain that Theorem A's adversary outputs or on which Theorem B's game halts, and its time counts in $T$. For $n=2$ [we count](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out) about $2^{32}$ field products for a proof of 16 slots, and about $2^{27}$ per slot at 1,024 slots. A chain has room for at most $2^{38}$ versions, and at worst each has a proof of its own. That makes about $2^{70}$, within the $2^{73}$ that Section 7 allows.

The theorem treats $G'$ as an ideal oracle. The proof does not commit to the inner Keccak rounds. For proofs of this shape, [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) give an attack on Fiat–Shamir built from circuits that compute the challenge hash. Accordingly, $G'$ must never be Keccak, the hash that our circuits compute. The circuits are fixed, and the depth they leave uncommitted is one Keccak-p per site plus degree 8. Whether that suffices is open.

### Sizes

We take $\epsilon=2^{-116}$. The first two rows below are [measured](../../code/shared/keccak-block-proof/means.out) at $K=256$, on our block prover with each of three openings. The third comes from [our size model](../../code/systems/flat-ledger-theorems-details/sizing/block_proof.py), which runs up to 10% below these measurements.

| Block proof, kB | Unique decoding | Cube-root bound | Polynomial multipliers |
| --- | --- | --- | --- |
| 16 payments | 189 | 128 | 91 |
| 910 payments | 311 | 213 | 152 |
| 8,192 payments | 422 | 297 | 212 |

Over seven-round wallet proofs, the model's last column is 71, 108 and 140 kB at 16, 128 and 1,024 slots. In [the tests](../../code/shared/keccak-block-proof/test.out), a second type adds 3.8 kB to steps 1 to 6, and a third adds 2.2 kB.

**The cube-root bound (a sketch).** Apply the count of S1 to the generator $(1+y,y)$ and the interleaved code, with $(A/\ell)^3>(k-1)/\ell$ and $`A<\ell`$. It replaces the $\ell$ bad folds. The table $\varphi$ now runs over a list of $L$ tables, bounded as in S1, so the other terms in $1/q$ gain a factor $L$. After each later root, → $\zeta$; the prover sends $\tilde{g}(\zeta)$, and this claim is merged too. At most one listed table has that value, except with probability $\binom{L^{+}}{2}\lceil\log_2 k\rceil/q$, which counts in $\epsilon$. Only that table is charged for the points.

**Polynomial multipliers (a sketch).** The last column takes the levels of the [masked proof](../recursion/masked-wallet-aggregation.md), which send values at out-of-domain points and end in the polynomial-multiplier test (its steps 0 and 7 to 9, Lemma 3 and Theorem 2, stated there for other formats). The reader must then correct errors, polynomial by polynomial.

**Three entries of a level list.** The levels below are for the prototype's layout, with unique decoding, $A=(\ell+k)/2$, one type and $K=256$. Each is written as ($R,k,\ell,t$; grinding bits at folds, at points). Their [largest error](../../code/systems/flat-ledger-theorems-details/sizing/block_levels.py) is $2^{-116.03}$, and the prototype grinds 4 to 9 bits in the other rounds.

| Slots | Levels |
| --- | --- |
| 16 | (7, 35328, 589824, 104; 8, 21), (3, 4416, 65536, 106; 5, 20), (3, 552, 4096, 118; 4, 20) |
| 128 | (7, 281600, 2359296, 114; 10, 21), (4, 17600, 294912, 104; 7, 21), (4, 1100, 18432, 105; 4, 20) |
| 1,024 | (7, 2252800, 18874368, 110; 13, 24), (4, 140800, 2359296, 101; 10, 24), (4, 8800, 147456, 101; 6, 24), (3, 1100, 8192, 113; 4, 24) |

**A whole level list.** The same script [gives](../../code/systems/flat-ledger-theorems-details/sizing/block_levels.out) a level list from $2^4$ to $2^{17}$ units whose folds and points meet $\epsilon$ in every entry. An entry reads only the number of units, so it serves lists that mix types. The degree of any other round is at most 8, or the number of bits that index a slot and a constraint, and degrees up to 4,096 meet $\epsilon$ with no grinding. A call has at most 25 places, and each type adds fewer than 16 slots of padding. On this count, for wallet proofs with S1's $\mu=8$ and $t=128$, a list of up to eight types from a block that room admits has fewer than 69,000 units, in any class and at any capacity, even if each type also checks the approval proof of S5. So every such block splits into lists that fit, and $\epsilon=2^{-116}$ serves them all.

**The prototype's choices.** [Our block prover](../../code/shared/keccak-block-proof/) runs steps 0 to 8 as specified, with nonces of $\mathsf{g}+8$ bits and no division by a challenge. It takes BLAKE2b for $G'$, tells its types, all of class 2, apart by their number of row blocks, and makes three choices that the proof of Theorem S2.2 allows.

- A unit holds $2^{15}$ lanes in a shape that depends on the entry, and the bits of a site come in another order. The proof uses only that the layout is injective, is fixed by the hashed tables and reads $j$ by five common bits. A unit may reach past the last slot. An honest prover puts zeros there. A cheating one may put other bits, which we read as calls with no constants. The identities of *Steps* hold for such calls too, no constraint joins two slots, and the reader applies Lemma S2.1 to the live slots alone.
- The records' digests enter the first state through a tree. The step *Log* covers any tree of queries with at most three fields.
- The tests of the messages $g$ and $z$ on all opened columns are added under their weights $\vartheta^j$ before the products are formed, so that each coefficient meets one public word, which reads $\vartheta$. This only regroups the claim of step 1, and the words are fixed before the next round.

## S3. Upgrades and the length of an epoch

A ledger that runs for decades will want to change its circuits and proofs. Such an upgrade is a new branch, which starts at some height. Pending approvals die there, because the signed message $m$ includes the branch. (The scheduled steps of $K$ need no new branch.)

An upgrade that changes only how payments are proved keeps safety, if the new proofs meet the same assumptions and the schedule of branches and their types is fixed in advance. Changing the timing is more delicate, because the test for double spends depends on where the epochs end. In Section 3, an epoch has $E$ blocks, an anchor $l$ can be cited for a *life* of $\Lambda$ blocks, and its *index* $e$ is the epoch of the block a *lag* $\gamma$ earlier. The names filed in epoch $f$ form the set $F_f$, and *room* caps what a block may hold, so that the trees never overflow.

### Keeping the timing

**Lemma B(a) (timing kept).** Let branches start at rising heights, each under a new name, and let the branches, their heights and their types be fixed before the run and the oracles (item 8). Let a branch set only its types, $K$ and block proofs, which meet the assumptions of Theorem A. It keeps the rest of Section 3, including $pid$, the epochs, $\gamma$, $\Lambda$, the trees' depths, room, the kind of epoch tree, formats, clauses 1 to 5, ports, Tie, the validator's other rules, the rules (Tr) for the *transparent pool* of public coins, the devices' calls and tests, and Scan. Let the old branch's versions become invalid at a start, and let validators keep the old tables. Then Lemma 1 (pruning) and Theorem A hold, over all types.

*Proof.* Epochs, $e$, $p$ and the state do not depend on the branch. A verdict at height $t$ reads the tables of the branch in force at $t$, and validators keep them all, so an undo below a start returns to the old ones. Theorem C takes all types at once, each with its own $\ell$, and the reader picks its tables by the block's height, with the one $\kappa$ of item 12. Steps (i) to (iv) and the arguments for Thf and Lost read only what every branch keeps. Frz counts only releases whose anchor has a type, of capacity $K\ge e$, and that pass the next block's test of the branch, and Stop is bounded as before, since every type and block proof has the nonces that Theorem A assumes. ∎

A branch may also add clauses, ports, validators' tests, or devices' tests that read only the request and $vk,vr$, as long as Scan gains no test. Theorem A then still holds apart from Frz, and Lemma 1 holds if the new tests read only what item 11 keeps. We claim nothing in that case for Restore, Theorem B or S5.

The lemma needs items 11 and 12 of the assumptions in every branch. Consensus rules on work or time must read only headers and a shared clock, or pruned and full validators could disagree. Frz needs the next block's header to be granted every rule on time, since malicious miners might otherwise leave no valid next time. It also needs nonces as long as those of Theorem S2.2, or honest block proving could stall. Supply integrity uses none of the three.

One fault lies outside the six events. The device's screen does not name the branch, so if a split leaves two live chains under one $pid$, the host picks which one pays (item 17).

### Moving the timing

A branch may also move the timing, within caps $`\gamma^{*}`$ and $`\Lambda^{*}`$ on the lag and the life that are fixed at genesis. Let branch $j$ start at height $t_j$, with $`0=t_0<t_1<\cdots`$, and be *in force* at the heights $`t_j\le t<t_{j+1}`$. It has its own lag $\gamma_j$, life $\Lambda_j$, room, depths, types and block proof. It also has its own list of *boundaries* $`0=b_0<b_1<\cdots`$, the heights at which at most 1,023 epochs begin, and $`\mathrm{era}_j(t)`$ is the epoch of block $t$ by this list. A version of branch $j$ with anchor $l$ has the index $`e=\mathrm{era}_j(\max(l-\gamma_j,0))`$, and $p=1$ exactly when $`\mathrm{era}_j(l+\Lambda_j-1)>e`$. Validators undo at most $\delta$ blocks. We ask the following.

1. The branches, their heights and all that they set are fixed before the run and the oracles. Each branch has a new name, its types and block proofs meet the assumptions of Theorem A, and the rules of items 11 and 12 on work, time and nonces hold in it. A branch keeps everything else that Lemma B(a) lists, old versions die at its start, and validators keep the old tables. Devices and hosts read room and the life from the branch that a request names.
2. Below $t_j$, branch $j$ has exactly the boundaries of branch $j-1$. It has $`\gamma_j\le\gamma^{*}`$ and $`\Lambda_j\le\Lambda^{*}`$, and every epoch of its list has at least $`\gamma^{*}+\Lambda^{*}`$ blocks.
3. The depths of the epoch trees and of the note tree's subtrees never shrink, and under branch $j$ all trees have its depths. At every height, the names and notes of the current epoch fit the depths in force. Once a branch that deepens the subtrees has started, no version cites an anchor below its start.
4. Block $t$ lies in the epoch $`\mathrm{era}(t)=\mathrm{era}_j(t)`$ of the branch $j$ in force at $t$. An epoch tree is fixed when the next block lies in a later epoch, by the list of that block's branch.
5. A pruned validator keeps $F_f$ up to height $`b_{f+1}+\gamma^{*}+\Lambda^{*}+\delta`$, where $b_{f+1}$ is the height at which era passes $f$, and anchors $`\Lambda^{*}+\delta`$ deep. It keeps the root of every epoch tree and of every closed epoch's subtree, at the depth at which the epoch closed, and the rest of item 11.

**Lemma B(b) (timing moved).** Under these conditions, a pruned validator that never undoes below its greatest height less $\delta$ gives the verdicts of one that keeps everything and undoes no deeper, and Theorem A holds, over all types.

*Proof.* *The window.* By condition 2 and induction on $j$, $`\mathrm{era}_j`$ agrees with era at all heights below $t_{j+1}$. Let a version of branch $j$ with anchor $l$ be mined in block $t$, so that $`l\le t<\min(t_{j+1},l+\Lambda_j)`$, and take boundaries from the list of branch $j$. Then $`e\le\mathrm{era}(t)\le\mathrm{era}_j(l+\Lambda_j-1)`$. As $`l-\gamma_j<b_{e+1}`$, we have $`l+\Lambda_j-1<b_{e+1}+\gamma^{*}+\Lambda^{*}\le b_{e+2}`$, so the last epoch is $e+p$. If $`f<e`$ then $`b_{f+1}\le l`$, so epoch $f$ has ended at the anchor, and by condition 4 its tree holds all of $F_f$.

*Pruning.* A verdict at $t$ reads $F_e$ with $`t<b_{e+1}+\gamma^{*}+\Lambda^{*}`$, or before epoch $e$ has ended, reads $F_{e+1}$ before that epoch has ended, and reads anchors less than $`\Lambda^{*}`$ deep. Epochs and the branch in force are functions of the height alone, so by condition 5 all of these are held at every height within $\delta$ of the greatest. Both kinds of tree fill from the left, their padding is constant, and heights count from the leaves. So a held root gives the root at any greater depth, one call per level. That yields each $R_f$ at the depth in force, and, with the frontier, $rt_l$ at the start of a branch that deepens the subtrees. An undo below that start finds the older roots as they were kept. The state is a function of the list of blocks, as in Lemma 1.

*Theorem A.* Theorem C and Stop are as in Lemma B(a). Step (i) descends the trees at the depths of the version's branch, and their true leaves are the same at every depth. Steps (ii) and (iv), Thf and Lost read no timing, and names read no depth. Step (iii) uses that the epochs of blocks never fall along the chain, and the two facts of the window. Frz counts only releases of the branch in force whose anchor has a type, so $e\le K$ for the index by that branch's list. The trees fit by condition 3, so the paths and reads exist, and by the window the host's search avoids all the names that the validator tests. ∎

As in Theorem A, no condition ties $K$ to the epochs, and Frz does not count a spend that is refused for want of capacity. This matters more here, because shorter epochs raise the index faster and use up the 1,023 epochs sooner. Since $`e\le\mathrm{era}(t)`$, every anchor that block $t$ may cite passes the test on capacity if the types that the branch in force fixes for it have $`K\ge\mathrm{era}(t)`$.

Conditions 4 and 5 are easy to overlook. Let the old list have a boundary at $t_j$ and the new one not, and suppose that the last old block fixed tree $f$. A note spent just after $t_j$ has its name in $F_f$ but not under $R_f$, and a version of index $f+1$ spends it again. Or suppose that a validator dropped $F_f$ by the lag and life in force. A later branch with a longer lag has anchors of index $f$ again, and a validator that reads the missing set as empty accepts a second spend.

### Choosing the length

Longer epochs mean fewer reads, and so smaller proofs. In exchange, validators hold more names, and the names shown by a payment that was dropped identify its inputs for longer. [The table](../../code/systems/flat-ledger-theorems-details/models/eras.out) gives three choices at genesis, with the trees' depths fitted to each. Ours is the middle one.

| Blocks per epoch, $E$ | $2^{14}$ | $2^{15}$ | $2^{16}$ |
| --- | --- | --- | --- |
| Days per epoch | 14.2 | 28.4 | 56.9 |
| Reads per input in year 10; in year 40 | 256; 1,027 (past the limit on $K$) | 128; 513 | 64; 256 |
| Data for one note's reads, kB per year | 48 | 25 | 13 |
| Days that a name lasts, mean (most) | 11.1 (18.2) | 18.2 (32.4) | 32.4 (60.9) |
| Second names $nf^1$, mean bytes per payment | 18 | 9 | 4.5 |
| Most names that a validator holds at 910 payments per block, GB | 1.2 | 2.2 | 4.1 |

The longest epoch does not fit the layout of S1 at our room. Its tree has depth 29, so a read has 32 calls, which leave no row of the strip for the read's gadgets. It needs another layout, or half the room, which keeps our depths.

Against our 2.2 GB, a validator that never pruned would hold 245 GB in year 10. A flood that fills every block's room raises ours to 19.6 GB.

The names do not vanish, though. At 910 payments per block, unpaid archives must keep 25 GB of them per year, and a wallet that is away for more than four days may need them. If an epoch's names are lost, every older note whose owner lacks that read is frozen. Relays [carry](../../code/systems/flat-ledger-theorems-details/sizing/wallet_reads.out) 670–880 GB of bodies per day at this load, or 300–420 GB on seven rounds.

Retries of a dropped payment can stay linked for longer than one name lasts, because a version near a boundary shows its names for both epochs. [We simulate](../../code/systems/flat-ledger-theorems-details/models/eras.py) retries whose gaps vary by a quarter. With mean gaps of 5, 7, 14 and 28 days, they stay linked for 126, 60, 31 and 22 days on average. With gaps of 3 days they stay linked through all 3,000 simulated days.

### Small models

Two [executable models](../../code/systems/flat-ledger-theorems-details/models/), with ideal proofs, signatures and KEM, test the main rules of Section 3 on small parameters. The first searches all pairs of spends for $E\le 5$ and finds no double spend, while each of 13 altered rules admits one. Under random forks, its pruned validator agrees with one that replays the chain, also when a note is mined again in another epoch. The same holds on some 8,000 schedules of two or three branches that move the lag, the life and the boundaries as in Lemma B(b). There, six altered rules, which break conditions 1, 2, 4 and 5, each give a double spend or a disagreement.

The second model runs the whole relation on SHAKE256. It refuses 27 scripted attacks on our ledger, each of which succeeds once the check against it is deleted (for one attack, two checks).

## S4. Small blocks and rival versions

In the prototype, the block proof is 311 kB for 910 payments and still 189 kB for a single payment. The flat ledger is therefore cheap under heavy traffic and expensive under light traffic. Excluding the memo, each payment adds about 1 kB of chain data when a block holds 910 payments, and 18 kB when it holds ten.

### Bytes by load

[Our simulation](../../code/systems/flat-ledger-theorems-details/sizing/closers.py) has blocks and payments arrive as Poisson processes and places no cap on a block's bytes. All payments are of class 2 with $K=256$, and memos are excluded from the count. Since a list holds at most 1,024 payments, a larger block carries several proofs. Every 15 s, each block prover proves its growing list again from scratch. Doing so uses 1 s of core time plus 49 ms per slot, a linear fit to [the prototype's times](../../code/shared/keccak-block-proof/times.out). We assume a proving time of 0.3 s plus a delay proportional to the number of slots, which grows to 7.5 s at 1,024 slots. This presumes roughly seven cores.

| Mean payments per block | 1 | 10 | 75 | 910 |
| --- | --- | --- | --- | --- |
| On-chain kB per payment, unique decoding | 95 | 18 | 3.6 | 1.04 |
| The same on the cube-root bound (sketched) | 59 | 12 | 2.6 | 0.89 |
| The same with polynomial multipliers, on seven rounds (sketched) | 36 | 7.4 | 1.85 | 0.82 |
| One block prover's core-seconds per block (estimated) | 1.6 | 8.8 | 28 | 143 |

The first row has the prototype's proof sizes, and the next two those of the model of S2. For a payment of the same shape, [we estimate](../../code/shared/tachyon-sizes/tachyon_sizes.out) that Tachyon leaves 0.77 kB at 910 per block and 0.99 kB at 75, with a block proof of 17.7 kB.

### Joining from an archive

A *joiner* is a new validator that gets the chain from an archive. The archive can save space by proving many small blocks again as one long list. For this, let headers commit to each block proof by its hash, with its length and its list in the clear.

**Claim (joiners).** Let the archive serve any block proofs, over any blocks, that verify and that list, for every version on the chain, the record that the joiner derives. Then Sup, Dbl, Dev, Lost and Thf keep their bounds for that joiner.

*Proof.* Take the chain as one list, and give each version its body from the first verified proof that lists it. The error $\kappa$ holds for any records and any number of proofs (Theorem S2.2). Tie reads one version at a time, and steps (i) to (iv) read no block proof. Room does not limit the archive's proofs, so the reader's time on them counts in $T$ in full. ∎

The claim covers neither Frz nor Theorem B. A joiner may accept a block that other validators refused because its own proof was bad, and somebody must keep the bodies and prove them again, unpaid.

It is an open problem to let later block proofs settle earlier versions on the chain itself. Such a consensus rule would have to fix the weights, what may be dropped, the depth of pruning and who fetches the bodies. Sections 4 and 5 of [the page on hidden openings](../short-proofs/hidden-opening-block-proofs.md) give a candidate rule and an extraction theorem for a related task, pruning the bulk of each block proof.

### Rival versions

A block proof covers its whole list or nothing. So whoever sends one version of a payment to a block prover, and has another version mined, spoils that prover's list for a single fee. Honest competition has the same effect. Under a backlog, each block leaves all provers but the winner without a list until they have proved a new one. At our assumed delay for 1,024 slots, about a tenth of all blocks arrive within that time.

Relays can make this dearer. If they keep the first seen among versions that share a name or a transparent input, and a replacement pays for the fees that it evicts, then we expect that a rival must win a race between relays, reach a miner or a block prover directly, or pay twice. Another remedy is to let a list carry versions that the block does not apply, at 0.6 kB and a memo each. But a miner could then put any release on chain forever, which would add to the leak (Section 5, line 3).

### Paying the block prover, or doing without one

A miner needs a block prover, its own or a hired one. To be paid, a block prover can attach a *payee pair* to its proof: a payee and a share, 40 bytes in the clear. To keep others from replacing the pair, we change S2 so that it enters every query of the proof.

**Claim (payee).** If a party outputs an accepted proof under a payee pair, and no other party has queried $G'$ under that pair, then that party's queries give all the bodies, except with probability $\kappa$.

*Proof.* The pairs split $G'$ into independent oracles. Apply Theorem S2.2 to the oracle of this pair, counting the proof's verification among the party's queries. ∎

A block proof has no masks, and a miner who has the bodies can prove the list again. So a block prover earns at most its cost plus the value of the delay that it saves. One that names itself as payee also tells the public who saw the releases.

Because lists of length one are valid, a wallet can also generate its block proof itself ([1.5 s](../../code/shared/keccak-block-proof/times.out) on the prototype) and release that in place of its body. Doing so goes around block provers but not around miners, and all 189 kB end up on chain. If the proof is canonical, with a null payee pair, zeros past the last slot and the least nonces, we expect privacy to carry over. In that case the simulator computes the proof from the simulated body, and the leak grows by one bit: the fact that the wallet proved its own list.

## S5. A device that proves

On the main page, the device's signature is part of the wallet proof's witness. The host must wait for it, twelve row blocks go to its hash chains, and the bound on theft has a term $\mathsf{euf}$ for forgery, which is the signature scheme's. Could the device authorize a payment beside the wallet proof instead of inside it?

It can, by making a small proof of its own. Give an account a secret $sk$, whose public key is the *approval word* $aw$. For each plan, the host blinds this word under a key $k$:

```math
aw=h^{\mathsf{aw}}(sk),\qquad rk=h^{\mathsf{ap}}(k,aw).
```

The wallet proof shows that $rk$ blinds the approval word of the notes being spent. The device's *approval proof*, which is bound to the payment's message $m$, shows that it knows a secret behind $rk$. The block proof checks that the two speak of the same $rk$.

Neither proof reads the other, so once $m$ is fixed they can be made [in either order](../../goals.md#r6), within the anchor's life. With the approval proof that we give below, the upload falls by about 100 kB. Theft from victims fixed in advance gets a bound of about 112 bits, with ideal oracles and an ideal PRF. The price is about 110 more bytes on chain, and a device that runs a prover.

[Chase et al.](https://eprint.iacr.org/2017/279) build signatures from proofs of knowledge of a preimage, and [Bellebaum](https://eprint.iacr.org/2025/1193) uses such proofs to blind keys. Our argument adapts Theorem 4 of [the ledger theorem with no oracle in any circuit](ledger-theorem-no-oracle.md), and for its sake $sk$ has 128 bytes, twice as many as $aw$. So many secrets share one approval word that a secret extracted from a thief is almost surely not the owner's, and the two give a collision.

### The rules

The variant is fixed at genesis. The identifier $pid$ binds this choice and the tags ap and aw, and no branch accepts signatures. Lemma B, on upgrades, does not cover it. Section 3 changes as follows.

- *Keys.* The secret $sk$ is drawn from the seed like the account's other keys. In the call kd, $aw$ replaces $h^{\mathsf{vk}}(vk)$, and the second input is still the upgrade word $uw$, a free word of the witness. Hosts, games and the wallet's witness get $aw$ in place of $vk$.
- *The blinding key* $k$ comes from the plan's randomness $ck_0$. It joins the request to the device, and the prover's randomness $ck_1$ reads it.
- *The wallet proof* has the port $rk$ in place of $ct$. Clause 1 reads $aw$, and clause 4 tests $rk=h^{\mathsf{ap}}(k,aw)$ in place of the signature. Clause 5 keeps the ports $wr_i$, which encrypt $k$ under each real input's keys. The constraints are those of S1 without the signature and the calls st and vk, plus one call ap on $(k\Vert 0,aw)$. Lemma R carries over.
- *The approval proof* has the statement $m$, the port $rk$, and a witness $(sk,k')$ with $rk=h^{\mathsf{ap}}(k',h^{\mathsf{aw}}(sk))$, where $k'$ is a word of 64 bytes, honestly $k\Vert 0$. Each branch fixes one type ty for it. A version with a new anchor or fee reuses the approval proof.
- *The device* computes $rk$ in Approve, and proves with the randomness $G(\text{seed},pid,\text{account},\mathrm{ty},\text{build},fr',m,k)$, its *tape*. Here build names the device's software, and $fr'$ is any string. If no input is real, the host does the same under its key $hk$, with a throwaway $sk$.
- *The validator* derives the approval proof's record on the version's own $m$ and the branch's ty. An entry of a list is now the ordered pair of records, and Tie also equates their ports $rk$.

We need the block proof to have error $\kappa$, and to be complete, on lists of such pairs. We call this the *assumption on pairs*. Lemma S5.2 proves it for a class of approval proofs that includes the two-round proof below.

### Safety

Recall that $U$ counts the accounts, that $\varepsilon_C$ is the bound of Theorem C, and that $\mathsf{prf}$ is the advantage against $h$ as a PRF. Below, $d_1$ is the first digest of an approval proof, and $W_1$ is the work factor for its collisions.

**Theorem A′ (safety with a proving device).** Take the ledger's assumptions other than the signer's, and the assumption on pairs. Let approval proofs be complete and have (CK) and (Z1). Put

```math
\varepsilon'=\varepsilon_C-\kappa+T/W_1+U2^{-511},
```

with $\varepsilon_C$ taken over the rounds of approval proofs, and with its $`W^{*}`$ for $h$ truncated to 62 bytes. Fix in advance a set of victims whose seeds are never revealed, and count Thf and Frz for them. Then Theorem A holds in this variant, with no cap on approvals, and with $`U\,\mathsf{euf}`$ replaced by

```math
\varepsilon'+3\,\mathsf{prf}+T^22^{2-|d_1|}.
```

Its $\varepsilon_0$ still runs over the types of wallet proofs. Its further term $\sum_iT/W_i$ pays for the clause of Stop that two nonces of a round give one digest, and runs over both kinds of proof. Seeds may be revealed adaptively, for $T^22^{-256}$ more, if the device adds to each $fr'$ 32 uniform bytes of its own, which it shows to no one. Otherwise adaptive revealing multiplies the new terms by $U$.

*Proof.* As in Section 4, the victim's opening $o$ and the ports give a key $`k^{*}`$ by clause 5. We replace the event Forge by *Forge′*: the run is clean, $`rk=h^{\mathsf{ap}}(k^{*},aw)`$ for the named account, and that account is unrevealed and never logged $m$. Here a clean run has the order of queries tested on all proofs, none of which is programmed yet.

*Outside Forge′.* Apply Theorem C to the wallet proofs alone. Steps (i) to (iv), Sup, Dbl, Dev and Lost read clause 1 only down to $kd$, and clause 4 only for $B$, so they stand. In Thf the witness has $o$, and so it has the account's $kd$ and $aw$, and $`k=k^{*}`$. Outside Forge′, then, $m$ is logged. Thf and Frz follow as in Section 4.

*The bound on Forge′.* This event is decided in time $T$, with no witness, so we can first change the game. Make the victims' tapes and secrets uniform, and simulate their approval proofs from $(m,rk)$, as in Theorem B's proof. The tapes and secrets are values of $G$ on hidden seeds, which the term for a queried seed covers. The unopened leaves cost one $\mathsf{prf}$, as in hop (3), and tries whose first digest is not new cost $2\,\mathsf{prf}+T^22^{2-|d_1|}$, by the argument with shadow keys. The simulator stores its answers by input, so clones and repeated requests get equal bytes.

If two accounts have one $aw$, then calls under aw collide or two secrets agree, and we select no proof. If a programmed query holds the triple $(\mathrm{ty},m,d_1)$ of the version's approval proof, then this triple was tried for another account's request on $m$, so first digests or calls under ap collide.

Otherwise select this proof alone, in Theorem 2 of [the ledger theorem](ledger-theorem-no-oracle.md), with the *label* $`(k^{*},aw)`$, a known preimage of its port. An extracted witness gives a collision under ap or aw, or holds $`k^{*}\Vert 0`$ and $sk$ itself. The extractor uses only reruns with the same label. These select a proof in Forge′ for the same account, so they leave it unrevealed, and they read $sk$ only through $aw$. So it hits an account's $sk$ with probability at most $2^{-512}$, as in Theorem 4 there, whose extension to seed-only signers covers adaptive revealing. The bounds of the two halves add. ∎

### Privacy

Approval proofs should add just one thing to the leak: whether two of them are the same. The port $rk$ repeats with the plan, but the leak already shows that a plan repeats. Lemma S5.1 is the last step of the argument, and Theorem B′ adds the others.

Recall from Section 5 that an environment drives the wallets by *moves*, and marks each key and plan as *open* (it may be disclosed) or *closed*. The move Job hands an open plan's witness to an outside prover. In the game Ideal, a functionality $\mathcal{F}$ *tells* the simulator Sim only the leak $L$. Much of it is *symbols*, which can only be compared, and for which Sim draws uniform values called *cells*. A version on chain has kind (a) if it has the statement of an earlier Release, and kind (b) if it is another version of a told open plan.

Five hops lead from the real game to a last game $\mathsf{L}$. The games *halt* on rare events, among them a *stray* chain, which soundness should exclude, a *stale* first digest, which has occurred before, and a *collision* of two hash calls. The *stops* are the halts and two events on repeated values, New and Repeat. We take the model in Section II.1 of [the last step of the privacy theorem](../zero-knowledge/privacy-theorem-last-step.md), with its letters and these changes.

- *Randomness.* The key $k$ and any throwaway $sk$ come from $ck_0$, alike in all builds. The first word of the call kd is always $aw=h^{\mathsf{aw}}(sk)$.
- *Plan and Job.* Plan runs Approve's tests and logs the request, which is the entry that Dev reads. It proves nothing. Job shows $k$ with the witness, and no approval proof. No move shows $sk$, a seed or a tape.
- *Release* also names $fr'$ and the *prover's build*, which is a device's, or a host's if no input is real. This build must list the branch and its approval type. The move runs both provers and shows both proofs, or nothing if one runs out of nonces. Keeping an approval proof is modeled by repeating the build and $fr'$.
- *Reply* is a new move. It takes a told open plan, a prover's build and $fr'$, tests the build in the same way, and shows the approval proof, or nothing if the nonces run out.
- *Leak.* A Release or Reply that passes its tests also tells the plan's symbol and the *approval symbol* (plan, prover's build, $fr'$). It makes the plan *answered*, even if the nonces run out. $\mathcal{F}$ also refuses a version of kind (b) whose plan has a real input and is not answered.
- *Halts.* A valid chain with such a version is stray. Stale is also tested at each new approval symbol, for open plans too, and the tries of both kinds of proof count. The halt Collision covers the tag ap, but not aw. Forge′ now says that the run is clean, $`rk=h^{\mathsf{ap}}(k^{*},aw)`$ for the named account, $m$ is no closed plan's, and no plan with this $m$ is answered.
- *Last game.* Hop (1) indexes $sk$ by account or plan, $k$ by plan, and an approval proof's tape by its symbol. Hop (3) simulates every approval proof from $(m,rk)$, once for each symbol. In hop (4), $k$ is closed exactly when the plan is closed and each real input has a closed $kx$ or $bl$. Then $`rk=\mathrm{RF}_k(aw)`$, for a random function $`\mathrm{RF}_k`$.

**Lemma S5.1 (last step with approvals).** In this model, under the ledger's assumptions other than the signer's, the following hold.

- (L1) $\mathsf{L}$ and Ideal run on common randomness with equal views up to the first stop, and $\mathcal{F}$ refuses only at a halt.
- (L2) $\mathsf{L}$, its tests included, reads each $sk$ only to compute $aw$.
- (L3) Take a clean run, outside the collision event (Sc) of Section 4, that halts by the new clause of stray alone. Then any witness of that version's wallet proof gives a collision of $h$ on $\omega$ bytes, or else Forge′ holds and the version's approval proof is untouched by programming.

*Proof.* For (L1) we follow Section II.2 of that page and its Lemmas 9 to 14. Sim is the one there, with one more table. At a new approval symbol it runs the proof's simulator on $(m,rk)$ and the cells of that symbol. It programs the points of all tries in its overlay of $G$, and stores the answer, even a failure, for when the symbol repeats. The invariant gains that the same plans are answered in both worlds, and that the tables of approval proofs agree.

*Cells (Lemma 9).* Besides the call ap, $k$ enters $ck_1$ and the approval tape, which go by symbol, the witnesses, which a simulated proof does not read, the log, where Dev reads no $k$, and the $wr_i$. So a closed $k$ is a key on the one input $aw$, which the plan fixes, and $rk$ is a cell of the plan. The pad of $wr_i$ under a closed $kx$ or $bl$ has the input $(\nu,i)$, and the stop Repeat makes $\nu$ new for each release. So the pad is read once, and $wr_i$ is a cell of the release, although $k$ repeats with the plan. The simulators' randomness goes by symbol, and all other inputs are as listed there.

*Plans, tuples, trials and names (Lemmas 10 to 13).* These proofs read signed data, names, commitments, memo entries and halts. They read no $k$, $\sigma$, $ct$, proof or call under aw. Kinds go by the statement and $m$, which hold no stub. So the lemmas stand.

*The leak suffices (Lemma 14).* Sim computes $m$ from the told plan's signed data, which that lemma gives it. Marks are static and a plan fixes its inputs, so $k$ has one mark. Sim reads it off the leak, which gives an input's note, with the marks of its address, exactly when $kx$ is open. If $k$ is closed, $rk$ and all $wr_i$ are cells.

Otherwise the plan has a real input with open $kx$ and $bl$, which tells the account $A$, or it is open and has no real input. Then $k$ is a cell of the plan, and $sk$ is a cell of $A$ or of the plan. Sim computes $aw$, $kd$, $rk$, and each $wr_i$ whose $kx$ and $bl$ are open. For an open plan these complete the witness, and $ck_1$, which reads no approval proof, goes by the release's symbol and the statement $x$. A simulated approval proof reads only $m$, $rk$, cells and its type, which the told branch fixes.

*Moves.* Approval proofs are told when they are made, and outside stale every query that holds a new first digest is fresh. So both overlays gain the same points. Both worlds run the same loops on the same cells, so they fail together. The new tests read constants, flags and the intent, which $\mathcal{F}$ holds, and Approve's verdict on a plan's request is that of Plan (item 16). At Post, one validator derives both records on one overlay and asks one $G'$. A version of kind (a) has an answered plan. So on a valid block, a refusal means a repeat, or an unanswered version of kind (b) with a real input, and both are stray. The other moves are as in II.2.

For (L2), no prover reads $sk$ after hop (3), tapes go by symbol, no move shows $sk$, and tests read a call under aw only through its output.

For (L3), let the version have the $m$ of the open plan $\pi$, of account $A$, with the real input $o$ in position $i$. The version does not depart from the plan, so that position shows the names of $o$. As the $rcm$, $bl$ and $nk$ of $o$ are open, $\mathsf{L}$ computes $y_f(o)$, $cm$, $ow$, $pk$, $ak$ and $kd$ by clear calls. Barring a collision, steps (iv) and (i) give the witness the opening $o$, and so the $kd$ and $aw$ of $A$. Clause 5 gives $`k=k^{*}`$, clause 4 gives $`rk=h^{\mathsf{ap}}(k^{*},aw)`$, and Tie makes this the approval proof's port.

Told plans differ in $a$ (Lemma 10), and so, outside Collision, in $m$. An untold plan with this $m$ would have the same signed data, and so would repeat the DEM part of a memo entry, which the stop New catches at an earlier move. So $m$ is no closed plan's and no plan with this $m$ is answered, which is Forge′. Finally, a programmed query holds the type of a wallet proof or the $m$ of an answered plan. On a clean run, different IOPs have different types, so no such query holds this approval proof's $(\mathrm{ty},m,d_1)$. ∎

**Theorem B′ (privacy with a proving device).** Take this model and the assumptions of Theorem B other than the signer's, with approval proofs and pairs as in Theorem A′, and with $\kappa$ for pairs whether or not $G$ is programmed. Let $|d_1|$ be the length of the shorter first digest of the two kinds of proof, and let $T$ also cover the approval provers, their shadow keys and the test of Forge′. Then Theorem B holds with $\varepsilon'$ in place of $`U\,\mathsf{euf}`$.

*Proof.* *Hops.* A tape's query holds the account, ty, the build, $fr'$, $m$ and $k$, and told plans differ in $m$, so distinct approval symbols have distinct queries in hop (1). Hop (3) simulates each approval proof when it is first asked for, and its salts join that hop's $\mathsf{prf}$. In the last layer of hop (4), all $wr_i$ of a closed $k$ are already uniform, so $rk$ becomes uniform too. Each new random value (a secret, a key $k$, or a salt or digest key of an approval tape) is first read by a hash call of its own, so there are at most $T$. With the $2T$ of II.2, repeats cost 4.5 units of $T^22^{-256}$ in place of 2. With the other 5 units there, this stays within the 16 of $\Delta$. By (L1), the last game is Ideal until it stops.

*Stale, Meet, Collision, Blind.* The tries of both kinds number at most $T$, and the keys of their first digests are uniform after hop (1). So the argument with shadow keys gives the same term, at the shorter $|d_1|$. The other three are as in Section 5, with the calls under ap among those counted.

*Stray.* Apply Theorem C in $\mathsf{L}$, stopped at the halt, to the wallet proofs of all versions not of kind (a), with Short the union of (Sc) and Forge′. They are untouched, since a programmed query holds a released statement or an approval type. The new clause is (L3). Of the old cases, only that of an open name under an open $bl$ used Forge. There $\mathsf{L}$ computes $kd$ and $aw$ by clear calls, and as in (L3) the approval proof's port is $`h^{\mathsf{ap}}(k^{*},aw)`$. So outside Forge′, $m$ is a closed plan's, or an answered plan's. In the first case the planted $B$ gives a collision, and in the second the version keeps to its plan by steps (i) and (ii). Hence a stray has probability at most $\varepsilon_0+\Pr[\mathrm{Forge}']$.

*Forge′.* In $\mathsf{L}$ the tapes and secrets are already uniform and all approval proofs simulated. A programmed approval query holds the $m$ of an answered plan, so in Forge′ the version's approval proof is untouched. By (L2), the last two steps in the proof of Theorem A′ apply, and bound Forge′ by $\varepsilon'$. ∎

An outside prover now need not hold the device's reply before release, as it must with a signature (Section 5, line 4). On the other hand, a wallet proof made early shows the wait in its anchor. And a second approval proof under a new $fr'$ is visible. So a device that draws $fr'$ at random, as Theorem A′ prefers against adaptive revealing, shows when a cloned or restored wallet asks it again. For the same reason, hosts should keep a throwaway approval proof just as they keep a device's.

### An approval proof in two rounds

Every round leaves a digest on chain, so we want few rounds. We take the three-round IOP in Appendix A of [the ledger theorem](ledger-theorem-no-oracle.md), which follows [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608)'s Ligero, and draw its first two challenges together. Unique decoding allows this, because the commitment alone then fixes the one candidate witness. Letters are local, with $\mathbb{B}=\mathrm{GF}(2^{16})$, $\mathbb{K}=\mathrm{GF}(2^{128})$ and $q=|\mathbb{K}|$.

**The table.** The relation has two hash calls: call 1 takes $sk$ to $aw$, and call 2 takes the blinding key and $aw$ to $rk$. Let $`s_0,\ldots,s_{11}`$ be the states before $\chi$ in the twelve rounds of a call. With $\mathsf{L}$ the linear map of S1, the call's input is $\mathsf{L}^{-1}s_0$ and its output is $`\chi(s_{11})+RC_{11}`$. We lay out these states, for both calls, as the values of 150 polynomials $f_i$ over $\mathbb{B}$ on 256 points $\mathsf{o}$. A bit of $s_r$ goes to the polynomial ($r\bmod 6$, lane) and the point ($\lfloor r/6\rfloor$, call, bit). The equations are these:

- $s_0^2=s_0$, entry by entry, so that the first states consist of bits;
- $`\chi(s_r)+RC_r=\mathsf{L}^{-1}s_{r+1}`$ for $`r<11`$;
- input lanes 16 to 24 of each call hold its constants;
- the eight output lanes of call 1 equal input lanes 8 to 15 of call 2, and those of call 2 equal $rk$.

By induction on $r$, they hold exactly when the table is the run of the two calls, with the blinding key read as a word of 64 bytes.

Let $i^{+},i^{++}$ index the next two lanes that $\chi$ reads for $f_i$. Each equation has three kinds of term: entries, squares of entries, and products $`f_{i^{+}}f_{i^{++}}`$ at a common point. It sets their sum equal to a constant, plus a bit of $rk$ for the output of call 2. We add the equations under weights $\lambda$, which are distinct monomials of degree 4 in the challenges. Let $`\mathsf{a}_i,\mathsf{b}_i,\mathsf{c}_i`$, of degree below 256, interpolate the resulting weights of the three kinds of term on the points $\mathsf{o}$.

**The protocol.** The $f_i$ have degree below 400, and are uniform given their 256 values. Five masks $`U,f'_0,\ldots,f'_3`$ over $\mathbb{K}$, of the same degree, are drawn as in that appendix. The prover commits to all of these on $\ell=2304$ other points, in 144 strata of 16. The first challenge gives the weights $\lambda$ and uniform multipliers $`\alpha_i,\alpha'_j\in\mathbb{K}`$. The prover sends the coefficients $`(\mathsf{g}_e)_{e<400}`$ and $`(\mathsf{p}_e)_{e<1168}`$ of two polynomials over $\mathbb{K}$. Here $1168=400+3\cdot 256$ holds the last mask's term, and the products have degree at most $2\cdot 399+255$.

The second challenge opens the column at one point $z$ in each stratum. The verifier tests that its entries satisfy

```math
\sum_ez^e\mathsf{g}_e=U+\sum_i\alpha_if_i+\sum_j\alpha'_jf'_j,
```

```math
\sum_ez^e\mathsf{p}_e=\sum_i\big(\mathsf{a}_i(z)f_i+\mathsf{b}_i(z)f_i^2+\mathsf{c}_i(z)f_{i^{+}}f_{i^{++}}\big)+\sum_jz^{256j}f'_j.
```

It also tests, once, that

```math
\sum_e\Big(\sum_{\mathsf{o}}\mathsf{o}^e\Big)\mathsf{p}_e=\mathsf{y}+\sum_{b<512}\lambda_b\,rk_b,
```

where $\lambda_b$ is the weight of output bit $b$ of call 2, and $\mathsf{y}$ is the weighted sum of the constants.

**Claim (two rounds).** Put $A=1352$. This IOP has (Z1), and it has (CK) with the errors $(\ell+5)/q$ and $((A-1)/\ell)^{144}$, that is, 116.8 and 110.9 bits.

*Proof.* As $2A=\ell+400$, Lemma 2 leaves at most one tuple of codewords that fits $A$ columns. So the commitment fixes the bad multipliers and the bad weights before either is drawn, and their densities, at most $\ell/(q-1)$ and $4/q$, add. If neither is bad and the accepted points within a set of columns have density above $((A-1)/\ell)^{144}$, then at least $A$ columns of the set fit both tests, by the AM–GM inequality over the strata. As in Lemma 8 of that appendix, the rows agree with the tuple on these columns, the second polynomial is the true one because $A\ge 1168$, and the last test makes the tuple a witness. (Z1) is that lemma's, with $k_0=256$, $t=144$ and $J=3$. ∎

With 6 and 8 grinding bits and two digests of 56 bytes, the stub takes 112 bytes and the body 121 kB. [Our prover and verifier](../../code/systems/flat-ledger-theorems-details/approval-proof/) have these sizes. The verifier refuses altered bytes, and proofs from tables that break one of the last three families of equations. [A model of the equations](../../code/systems/flat-ledger-theorems-details/models/two_round_layout.py) alone refuses a false table for each of the four families, and accepts it once that family is deleted. For the first family, this test also lets the entries of $rk$ be other than bits.

### Pairs in the block proof

The block proof of S2 never looks at what a type's constraints mean. So it can treat a wallet proof and its approval proof as one proof of a larger type, provided that the approval proof's tests are wires in the sense of S2.

Say that an approval type has **(Rw)** if three things hold. It is compiled under $h$ as in Section 2. Its body has fields of fixed widths and unshared paths, whose number, lengths and top nodes the type fixes. And those tests of its IOP that read the body say that certain wires, fixed by the type and built on its record and the calls of its Check, are 0.

A *joint type* is a type of this section's wallet proof, on the IOP of Section 6 with the row functions of S1, together with the approval type of a branch that admits it. A *joint record* is the two records in this order, hashed by one query to $G'$. A pair of bodies *passes* if both pass Check and Tie holds, the equality of the ports $rk$ included.

**Lemma S5.2 (pairs).** (a) Under (Rw), Lemma S2.1 and Theorem S2.2 hold for lists of joint records of at most 8 joint types, with $\epsilon$ taken over the rounds and the level list of the joint types. (b) Compile the two-round approval proof with field elements written on fixed $`\mathbb{F}_2`$-bases, with strata as subtrees and with unshared paths. Then it has (Rw), at depth 2, with $144\cdot 150=21{,}600$ products of two views.

*Proof.* (a) A joint type has the calls of the wallet proof's Check and Tie, and then those of the approval proof's Check, all to the one permutation of $h$. Its public words are functions of the joint record and the data that it names. Its constraints are:

- groups 1 to 5 for the wallet proof, whose IOP is that of Section 6 on other tables, with the port $rk$ for $ct$;
- groups 1 to 3 for the leaves, paths and digests of the approval proof, and the wires of (Rw);
- four constraints that equate the two ports $rk$, 16 bytes at a time. Each port lies in the input of a first digest, so these wires are views.

The tests that read no body include that the second record has the version's $m$ and the branch's type, and the validator derives it so. Apply the induction of Lemma S2.1 to each of the two lists of calls. The tables In that meet all but the last four constraints correspond one to one to the pairs of bodies that pass both Checks and the Tie of Section 3. The last four are the new clause of Tie.

Steps 0 to 8 and the proof of Theorem S2.2 use only a type's number of calls, its places, its public words, and that its constraints have depth at most 3 and coefficients that do not depend on the slot. The step *Log* uses only that the tables (which now include the approval proof's constraints), the named data and the whole records enter the state before the first challenge, with lengths fixed or prefixed. No query gains a field. So, except with probability $\kappa$, the reader returns a table that meets all constraints, and hence both bodies of every entry. Completeness follows as in Theorem S2.2. The versions of a block share one branch, so its lists have no more joint types than types of wallet proof.

(b) Take $\mathbb{B}\subset\mathbb{K}=F$. The widths of the two lists of coefficients enforce the bounds on degrees. Coefficients, opened entries and bits of $rk$ are views, and so is $f_i^2$, because squaring is $`\mathbb{F}_2`$-linear. The sums $`\sum_{\mathsf{o}}\mathsf{o}^e`$ are fixed coefficients. The values $z^e$, $\alpha$, $\alpha'$, $`\mathsf{a}_i(z)`$, $`\mathsf{b}_i(z)`$, $`\mathsf{c}_i(z)`$, $\lambda_b$ and $\mathsf{y}$ read only the type and the challenges, so they are public words. A public word times a view has depth 1, and $`\mathsf{c}_i(z)`$ times a product of two views has depth 2. Each path climbs four levels, to the root of its stratum's subtree. ∎

The approval proof also adds about 300,000 products with a public word, while the wallet proof loses calls. From counts of operations, [we estimate](../../code/systems/flat-ledger-theorems-details/sizing/joint_time.out) that the block prover works 5% more on a joint type than on a type with the signature.

### Costs and limits

[We compute](../../code/systems/flat-ledger-theorems-details/sizing/device_proof.py) the sizes for class 2, where the wallet proof shrinks to $1+nK/64$ row blocks. Their ranges run from $K=128$ to $512$, and the on-chain bytes use the model of S2, for one list of 910 payments.

| | Signature, unique decoding | Two-round approval proof, unique decoding | Signature, polynomial multipliers | Four-round approval proof, polynomial multipliers |
| --- | --- | --- | --- | --- |
| Device's reply, kB | 17 | 121 | 17 | 27 |
| Upload, kB | 639–840 | 541–743 | 285–400 | 181–295 |
| Stubs, bytes | 312 | 312 + 112 | 364 | 364 + 224 |
| On-chain bytes per payment, without memo | 900–909 | 1,008–1,019 | 770–775 | 986–993 |
| Device, million cycles for two passes | 1,890 (327 with SHA-2) | 1,160 | 1,890 (327) | 595 |

The last two columns rest on the sketches of S1 and S2, and the last also on the assumption on pairs. It borrows the four-round key proof of [the ledger with an end-to-end theorem](end-to-end-theorem.md), whose prototype differs in its tags, blinded key, oracle, digests and tape. On an emulated device, that prototype [takes](../../code/systems/end-to-end-theorem/key-proof/run.out) 595 million cycles for its two passes, and 57 kB of RAM.

The two-round prover keeps no table, and computes the rows again each time it goes over the columns. On an emulated device it [takes](../../code/systems/flat-ledger-theorems-details/approval-proof/run.out) 92 kB of RAM and 579 million cycles for one pass, a whole computation of the proof. The table counts two, as in its other columns. The host's proof loses twelve row blocks, as many as lie between $K=128$ and $K=512$. So we estimate from Section 7's times that it saves 0.22 s of 0.44 to 0.66 s, and it can be made before the user approves.

At the same decoding bound, ML-DSA (S6) costs less than either approval proof on every row of the table. With unique decoding its upload is about 100 kB smaller again. Against it, the proving device gains approving and proving in either order, a bound on theft with no term $\mathsf{euf}$, and a privacy theorem, which S6 leaves open.

With the two-round proof, Theorem A′ bounds theft from victims fixed in advance by 1/2 at $T=2^{112.1}$, and by $2^{-20}$ at $2^{93.5}$, the same figures as for supply integrity. We take ideal oracles, and leave out the KEM's term, which only Lost needs. We take $`\mathsf{prf}=1.5\,T^22^{-256}`$, after the multi-user bound of [Daemen et al.](https://eprint.iacr.org/2024/1618), and the whole level list of S2, which also holds joint types at $\epsilon=2^{-116}$.

For one victim fixed in advance, Theorem A gives [the same figures](../../code/systems/flat-ledger-theorems-details/sizing/device_proof.out) when $\mathsf{euf}$ is near $T2^{-128}$, so the gain is for many victims. Under adaptive revealing, that gain needs the device's secret bytes in $fr'$. Without them, the factor $U$ multiplies the term $T2^{-118.9}$ of the approval proof's last round, and for $U\ge 2^{10}$ the bound reaches 1/2 at about $T=2^{117.8}/U$. That is $2^{87.8}$ for $2^{30}$ accounts, against $2^{97}$ for $U\,\mathsf{euf}$ with SLH-DSA-128f (Section 9).

The device still keeps only a seed, and no counter. But it now runs a scheme of our own, and its output is public. A malicious device can leak its seed through that output, and a recorded proof hides $sk$ only as long as $h$ is a good PRF.

Faults are an open problem. The masks of our two-round proof hide exactly 144 columns, and each further column gives 16 linear equations on a polynomial's 256 bits. So answering two different challenges on one tape [reveals $sk$](../../code/systems/flat-ledger-theorems-details/approval-proof/run.py). A few such pairs of answers over a key's life do the same for our four-round proof. A fault that changes a challenge can produce such a pair, as in [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355)'s attack on deterministic signatures. In [our four-round prototype](end-to-end-theorem.md), a single bit flip [can even make](../../code/systems/end-to-end-theorem/key-proof/faults_run.out) the device send its seed. The table's second pass allows a comparison, and further countermeasures cost more.

## S6. ML-DSA as the signer

Verifying SLH-DSA fills more than twelve row blocks of the wallet proof. A lattice signature turns out to be much cheaper, even in a proof system that knows only bits. Apart from the reads, the whole relation takes two row blocks with ML-DSA-87 or ML-DSA-65 (FIPS 204) and one with ML-DSA-44, against thirteen, and the body shrinks by about 200 kB. We write out the equations, prove them right, and lay out the signature check in tables by a program. That a type's tables are these equations is Assumption (tables) below.

An ML-DSA signature is a hash $\tilde{c}$, a short response $z$ and a sparse hint $\eta$. The verifier expands $\tilde{c}$ to a challenge $c$ by the algorithm SampleInBall, and computes $w'=Az-2^{13}ct_1$ modulo $q=2^{23}-2^{13}+1$, using the number-theoretic transform (NTT). It rounds $w'$ to $w_1$ with the help of the hint, and tests that the message and $w_1$ hash to $\tilde{c}$. Three ideas keep this small.

- *Commit to the expanded key.* The account hashes its matrix after the NTT, so the circuit neither expands $A$ from a seed nor transforms it.
- *Let the prover supply the result.* For each coefficient of $w'$ it commits to a word $`W<2q`$ with $W\equiv-16w'$. There are two such words. The choice between them is the hint bit, and the rounded value is simply $W-1$ modulo 16.
- *Negate by complementing.* Put $H_w=(2^w-1)/2\bmod q$. If a word of $w$ bits is congruent to $x+H_w$, its complement is congruent to $-x+H_w$. So two bits of a multiplier, read as one of $\pm 1,\pm 3$, need only choose between two words and flip the result.

We describe ML-DSA-87 with deterministic signing, and give the changes for the other sets afterward. Letters that we define here are local, hats mark transforms, and $\bar{x}$ is the complement of $x$.

### What changes in the ledger

The expanded key is the $8\times 8$ matrix of polynomials $`M=(16\hat{A},-2^{17}\hat{t}_1)`$, so that $16\hat{w}'=M(\hat{z},\hat{c})$. Each coefficient $`M_{k'l}[n]`$, at the index $`n<256`$, is stored as 24 *digits*, bits with $`\sum_i(2b_i-1)2^i\equiv M_{k'l}[n]`$. In place of $vk$ the witness holds $E=(tr,b)$, which may be any bits. For a real key, $E(vk)$ has the standard's hash of $vk$ as $tr$, and each word of digits is below $q$. The call $h^{\mathsf{vk}}$ becomes a tree over $tr$ and 64 *key hashes* of six calls each, where hash $s$ holds indices $4s$ to $4s+3$ of all 64 polynomials.

Clause 4 now reads $\mathrm{Ver}'(E,m,\cdot)$. This is the standard's Verify on $tr$ and $M/16\bmod q$, with its test of the hint's weight, except that SampleInBall must stop within 272 bytes of its stream. A uniform stream needs more with probability $2^{-364.6}$. Clause 5 encrypts 4,800 bytes: $\tilde{c}$, the words $u=2^{19}-z$, and $\eta$ as a bitmap. The identifier $pid$ binds the parameter set, the order of these bytes, the tree and the number 272.

Approve logs a request as before, but withholds a signature that $\mathrm{Ver}'$ refuses. So the event Frz is restricted to requests that were answered and have a real input. In the argument for Thf, descending from $kd$ now gives $E(vk)$, and the event Forge first puts the decrypted signature in the standard's encoding. Forge now says that the account never *logged* $m$. The forger asks for a signature on every logged $m$, answered or not, and Thf and Frz use only that $m$ was logged.

### Arithmetic on bits

We add numbers in a *heap*, which is a pile of bits of degree at most 2 in each binary column. Column by column, replace three bits by their XOR and carry their majority, with 0 as the third bit if only two are left, until each column holds one bit. These bits are the sum, which we also call the heap. A carry of degree 2 stays a row function. Any other carry is *set*, which means that we commit to a new bit and equate the two. To reduce a sum $S$ to a word $x$, written $S\to x$, we commit to a quotient $\kappa$ and equate the heaps $S+2^{13}\kappa$ and $x+\kappa+2^{23}\kappa$.

Verification takes six kinds of row. The last three do the arithmetic, and we begin with them.

| Kind | One row handles | Rows | Bits per row | Widths of its heaps |
| --- | --- | --- | --- | --- |
| Byte | one byte of SampleInBall | 264 | 693 | none |
| Response | 16 words $u$ | 112 | 640 | 24 |
| Hint | 16 words $W$ | 128 | 749 | 8 |
| Butterfly | four butterflies with one root of unity $\zeta$ | 4,096 | 1,332 | 31 |
| Reduction | eight words of $\hat{z}$ and $\hat{c}$ | 256 | 1,248 | 32 and 27 |
| Product | four products | 4,096 | up to 1,173 | 50 or 52 |

A *butterfly* of the NTT takes words $a,b$ of 30 bits to $a\pm\zeta b$, and does not reduce them. It reads $b$ two bits at a time and looks up multiples of $\zeta$ in the public row. With the last XOR applied to all 23 bits of the word,

```math
y_0=a+C+\sum_{i<15}\big(T_i(b_{2i}\oplus b_{2i+1})\oplus b_{2i+1}\big),\qquad y_1=2a+17q-y_0.
```

Here $`T_i(x)\equiv\zeta 4^i(x-\frac{3}{2})+H_{23}`$ for a bit $x$, and $`C\equiv\sum_{i<15}(\frac{3}{2}\zeta 4^i-H_{23})`$. These constants lie below $q$ and take 713 public bits. The word $y_1$ is the heap, modulo $2^{31}$, of $2a$, $`\bar{y}_0`$ on 31 bits, and $17q+1$.

A *reduction* prepares a word $y$ of 31 bits for multiplying, as two words of 24 bits: $`y+H_{24}\to X`$ and $`3X+2q-2H_{24}\to X'`$. The quotients have 8 and 3 bits.

Two *product rows* test one coefficient $(k',n)$ of the matrix equation. For each $`l<8`$, take the digits $b$ of $`M_{k'l}[n]`$. For $`i<12`$, let $`X_{l,i}`$ be $`X'_l`$ if $`b_{2i}=b_{2i+1}`$ and $X_l$ otherwise, complemented if $`b_{2i+1}=0`$. The equation is

```math
\hat{W}+C'+\sum_{l,i}4^iX_{l,i}\to 0,
```

where $`C'\equiv-8H_{24}(4^{12}-1)/3`$ lies below $q$, and the quotient has 28 bits. The first row adds $\hat{W}$ (on 31 bits), $C'$ and the terms with $`l<4`$. Its heap is a 50-bit word of the second row, which adds the rest.

**Lemma S6.1 (arithmetic).** Take any bits of these widths that meet the equations. Then a butterfly has $y_0\equiv a+\zeta b$ and $y_1\equiv a-\zeta b$, and both are at most $a+17q$. If $`X_l,X'_l`$ are the reduction of a word $y^{(l)}$ for each $l$, then the two product rows give $`\hat{W}\equiv-\sum_lM_{k'l}[n]\,y^{(l)}`$.

*Proof.* Each step of a heap keeps its sum, so we need only see that nothing overflows. The word $y_0$ adds sixteen words of 23 bits to $a$, so $`y_0<a+16\cdot 2^{23}<a+17q<2^{31}`$. The integer $2a+17q-y_0$ lies in $`[a+8{,}249{,}377,\ a+17q]`$, so the heap modulo $2^{31}$ equals it. Both sides of the three steps $\to$ lie below $2^{32}$, $2^{27}$ and $2^{52}$, and the first product row's sum lies below $2^{49}$. So the equations hold in the integers, and $S\to x$ says that $S=x+q\kappa$.

If the $`i`$th pair of bits of $b$ has the value $v$, then its term in $y_0$ is congruent to $`\zeta 4^i(v-\frac{3}{2})+H_{23}`$, since complementing exchanges $v$ and $3-v$. The constant $C$ cancels the offsets. Likewise $`X\equiv y+H_{24}`$ and $`X'\equiv 3y+H_{24}`$. A pair of digits stands for some $`v\in\{\pm 1,\pm 3\}`$, so $`X_{l,i}\equiv vy^{(l)}+H_{24}`$, and $C'$ cancels the offsets. ∎

### The challenge, the response and the hint

Between bits, $+$ is XOR. To compare a word $x$ with a constant $\mathsf{c}$ of the same width, start from $`\mathsf{g}_0=1`$, and put $`\mathsf{g}_{i+1}=x_i\mathsf{g}_i`$ if $`\mathsf{c}_i=1`$ and $`\mathsf{g}_{i+1}=x_i+\mathsf{g}_i+x_i\mathsf{g}_i`$ otherwise. The last of these is $[x\ge\mathsf{c}]$. A $`\mathsf{g}_i`$ of degree 4 is set before the next step uses it.

**Response rows.** A word $u$ has 20 bits, with $[u\ge 121]=1$ and $[u\ge 2^{20}-120]=0$. Its output is the heap of $\bar{u}$ and $q-2^{19}+1$.

**Hint rows.** A word $W$ has 24 bits, with $[W\ge 2q]=0$. Set $\eta=1+[W\ge(q+1)/2]+[W\ge(3q+1)/2]$. The bits of $w_1$ are $`\bar{W}_0`$, $`W_1+\bar{W}_0`$, $`W_2+\bar{W}_0\bar{W}_1`$ and $`W_3+\bar{W}_0\bar{W}_1\bar{W}_2`$. The row also commits to a running *weight* of 7 bits. The heap of this weight and the row's sixteen $\eta$ must have bit 7 equal to 0, and its low seven bits are the output.

**Byte rows.** SampleInBall shuffles 60 signs into 256 cells, which start at 0. At step $\tau$ it skips bytes until it finds one with $j\le 196+\tau$. It then copies cell $j$ to cell $196+\tau$, and puts sign $\tau$ in cell $j$. We give each byte a row that holds the whole state: cells $(nz_x,sg_x)$ for $`x<256`$, a one-hot counter $`\mathsf{t}_0,\ldots,\mathsf{t}_{60}`$, the signs $`\mathsf{s}_0,\ldots,\mathsf{s}_{59}`$ and the byte $j$.

For $`v<16`$, set $lo_v$ and $hi_v$ as the products of four literals which say that the low or high half of $j$ is $v$. Writing $x=16x'+x''$, set the bit that accepts the byte,

```math
ac=1+\mathsf{t}_{60}+\sum_{i<59}\mathsf{t}_i\sum_{x>196+i}hi_{x'}lo_{x''}.
```

Set $gh_v=ac\cdot hi_v$, and let $O_x$ stand for $`gh_{x'}lo_{x''}`$. Set $P=\sum O_xnz_x$, $P'=\sum O_xsg_x$ and $`\mathsf{s}=\sum_{i<60}\mathsf{t}_i\mathsf{s}_i`$. With $`\mathsf{t}_i=0`$ for $`i<0`$, the outputs, of degree at most 3, are

```math
nz_x^{+}=nz_x+O_x\overline{nz_x}+\mathsf{t}_{x-196}P,\qquad sg_x^{+}=sg_x+O_x(sg_x+\mathsf{s})+\mathsf{t}_{x-196}P',
```

```math
\mathsf{t}_i^{+}=\mathsf{t}_i+ac\,(\mathsf{t}_i+\mathsf{t}_{i-1}).
```

### Tying the rows together

A *tie* equates two words bit by bit, with the shorter filled by zeros. Bytes are little-endian, and a word $W$ has the same polynomial and index as its $\eta$ and $w_1$.

- *Encryption.* The 64 bytes $\tilde{c}$, the 1,792 words $u$ and the 2,048 bits $\eta$ are $ct\oplus h^{\mathsf{st}}(k)$.
- *Hashes.* One call of SHAKE256 takes $tr\Vert 0\Vert 31\Vert pid\Vert m$ to the 64 bytes $\mu$. Nine take $\mu$ and the 2,048 words $w_1$, by polynomial and index, to 64 bytes that equal $\tilde{c}$. Two take $\tilde{c}$ to the stream of 272 bytes.
- *Stream.* In byte row $`\varrho<264`$, the byte $j$ is byte $8+\varrho$ of the stream, and $`\mathsf{s}_i`$ is bit $i$ of the stream.
- *Chains.* Byte row 0 has $`\mathsf{t}_0=1`$, and its cells and other $`\mathsf{t}_i`$ are 0. Each later byte row takes its cells and counter from the outputs of the row before, and row 263 has $`\mathsf{t}_{60}^{+}=1`$. The first weight is 52, and each later one is the output of the hint row before.
- *Challenge.* The word of $c$ at index $x$ is read from the outputs of row 263. Its bit 0 is $nz_x^{+}+sg_x^{+}$, its bits 13 to 22 are $sg_x^{+}$, and the others are 0.
- *Links.* The first level of butterflies takes the outputs of the words $u$ as polynomials 0 to 6, the words of $c$ as polynomial 7, and the words $W$ as polynomials 8 to 15. Each later level takes $y_0,y_1$ from the level before, in the order and with the $\zeta$ of FIPS 204. After level 8, index $n$ of polynomial $`l<8`$ is the word $y$ that gives $`X_l,X'_l`$ at $n$, and that of polynomial $8+k'$ is the $\hat{W}$ of $(k',n)$.
- *Key.* The product rows of $(k',n)$ hold copies of $`X_l,X'_l`$ at $n$, and of the digits of $`M_{k'l}[n]`$ in the input of key hash $\lfloor n/4\rfloor$. The call for $\mu$ and the tree read the same $tr$. Each node of the tree reads the outputs below it, and the root is the first word of the call kd.

**Lemma S6.2 (ties).** Read each hash call as its function. Fix $E,m,k,ct$, and let $(\tilde{c},u,\eta)=ct\oplus h^{\mathsf{st}}(k)$. Some bits, with $E$ as the input of the tree, meet the equations of the six kinds of row and all ties if and only if $\mathrm{Ver}'(E,m,\cdot)$ accepts $(\tilde{c},2^{19}-u,\eta)$. If $E=E(vk)$ and $\mathrm{Ver}'$ accepts, then Verify, with loops no shorter than ours, accepts the encoding of this triple under $vk$ and the context $pid$.

*Proof.* By induction, $`\mathsf{g}_i=[x\bmod 2^i\ge\mathsf{c}\bmod 2^i]`$. So the words $u$ pass exactly when $`\Vert z\Vert_{\infty}<2^{19}-120`$, and their outputs are $`z+q<2^{24}`$. A word $W$ passes exactly when $`W<2q`$, and then $\eta=[|W-q|>q/2]$ and $w_1=(W-1)\bmod 16$. A heap of weights is at most 143 and does not overflow, so their chain holds exactly when $52+\mathrm{wt}(\eta)\le 127$. This is the standard's bound of 75.

*The sampler.* Read the cells $(0,0),(1,0),(1,1)$ as $0,1,-1$. We claim that each byte row's counter shows the number $\tau\le 60$ of steps that SampleInBall completes on the earlier bytes, that the cells are its state, and that those from $196+\tau$ on are 0. This holds in row 0. Given it, $`ac=[\tau<60,\ j\le 196+\tau]`$ and $`O_x=ac\,[x=j]`$. If $ac=0$, then $P=P'=0$ and the outputs are the inputs.

If $ac=1$, then $(P,P')$ is cell $j$ and $`\mathsf{s}=\mathsf{s}_{\tau}`$. For $`j<196+\tau`$, cell $196+\tau$, being 0, becomes the old cell $j$, and for $j=196+\tau$ we have $P=P'=0$. In both cases cell $j$ becomes $`(1,\mathsf{s}_{\tau})`$ and the counter moves by one. So all bits are forced, and row 263 has $`\mathsf{t}_{60}^{+}=1`$ exactly when the sampler stops within 272 bytes. The words of $c$ are $0,1,q-1$ for $0,1,-1$.

*The ring equation.* By Lemma S6.1 and the links, the eight levels compute the NTT, and the product rows say that $W\equiv-16w'$, where $\hat{w}'=(M/16)(\hat{z},\hat{c})$. Apply Lemma 3(a) of [the page on hiding standard signatures](../signing/hidden-stock-signatures.md) to the integer $q-W\in(-q,q]$. It says that each pair $(w',\eta)$ has exactly one such $`W<2q`$, and that $\mathrm{UseHint}(\eta,w')=(W-q)\bmod 16$. This is $w_1$, since $q\equiv 1\pmod{16}$. The calls then say that $\mu$ and $w_1$ hash to $\tilde{c}$. The norm, the weight, the stop within 272 bytes and this equality are all the tests of $\mathrm{Ver}'$.

Conversely, if $\mathrm{Ver}'$ accepts, take this $W$, words $`X,X'<q`$ and the forced bits. A level adds at most $17q$, so the butterflies' inputs stay below $`121q<2^{30}`$, and $`y<138q`$. The three quotients are below 139, 5 and $2^{27}$, so they fit their widths.

Finally, $E(vk)$ has the standard's $tr$ and $`M/16=(\hat{A},-2^{13}\hat{t}_1)`$, and a sampler that stops within a prefix of the stream is the standard's run. Lemma 4 of the same page gives the encoding. ∎

### From equations to tables

Many ties equate row functions in two different strips, which neither kind of address in S1 allows. So we add three kinds, each with challenges of its own, one for each bit of an address. A *link* of the NTT has the address (level, group, index), with levels 1 to 9 and up to 124 bit equations, and its weight $\lambda$ is the product of the challenges at the 1 bits. The *chains* along byte rows, weights and the stream, and all *other ties*, are simply numbered, on 11 and 14 bits, and their weights have one further factor, as in S15 of [the quantum reductions' supplement on one parameter set](../quantum-proofs/quantum-ledger-reductions-set.md). These monomials are distinct, nonconstant and of degree at most 15, so the term $8/2^{128}$ in Theorem L doubles.

**Assumption (tables).** Each type for this signer has tables in the form of Section 6, on the grid of S1 with these addresses. Their row functions have joint degree at most 4 and read no masking bit in $H$ (nor the entry $`I^{*}`$, in the types of that supplement). Their bit equations stand alone at their addresses. These are the equations of the six kinds of row, the ties, copies of bits, and the equations of S1 for the hash calls and for the rest of the relation, changed as above.

This is the duty that S1 leaves to the code of each type. For class 2, [a program](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.py) lays out the signature check for all three sets, with its Keccak rows, in two row blocks (one for ML-DSA-44). It sets aside seven strips for the other 108 calls, which the prototype's tables fit sixteen to a strip. It checks the degrees and addresses, that no new row function reads the spare lane, and that every input bit of every call stands in an equation. Evaluated on bits, the tables agree with a library's verifier on honest and altered signatures.

Under this assumption, Lemma S6.2 holds for a type's constraints. Thf and Frz then rest on the unforgeability of the chosen set of ML-DSA, and on the other assumptions of S8 except that Ver accepts whatever Sign returns.

That exception leaves a question open. Let $`\mathsf{cor}_S`$ be the probability that the signer, with its loops bounded, gives no signature that $\mathrm{Ver}'$ accepts ([Kosuge and Xagawa](https://eprint.iacr.org/2025/904) state this notion of correctness in their Section 2.2). Do Restore and Theorem B hold with $`T\,\mathsf{cor}_S`$ added to their bounds? S15 of that supplement has partial results.

The tables are traced from [the model of the rows](../../code/systems/flat-ledger-theorems-details/mldsa-rows/), which also tests the norm and the weight at their edges, along with the rounding on every word $W$.

### The other two sets

| | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
| --- | --- | --- | --- |
| Steps of the sampler; first cell | 39; 217 | 49; 207 | 60; 196 |
| Bits of $u$; margin at each end of its range | 18; 78 | 20; 196 | 20; 120 |
| First weight (127 less the bound on the hint) | 47 | 72 | 52 |
| Polynomials; butterflies per row | 9; 3 | 12; 4 | 16; 4 |
| Products per coefficient (the factor in $C'$); their rows | 5; 1 | 6; 2 | 8; 2 |
| Reduction rows, one for each index | 256 | 256 | 256 |
| Bytes of $\tilde{c}$; calls that compute it | 32; 7 | 48; 7 | 64; 9 |
| Calls per key hash | 2 | 4 | 6 |
| Encrypted bytes | 2,464 | 3,440 | 4,800 |
| [Rows](../../code/systems/flat-ledger-theorems-details/mldsa-rows/test_rows.out), with all these hash calls and the stream st | 5,732 | 8,304 | 10,984 |

For ML-DSA-65 only these constants change. ML-DSA-44 has $u=2^{17}-z$, so its response rows add $q-2^{17}+1$. It also rounds to 44 values instead of 16, so that $`M=44(\hat{A},-2^{13}\hat{t}_1)`$, $\mathrm{Ver}'$ reads $M/44$, and $w_1$ can no longer be read off the low bits. A hint row then holds eight words $W$. For each it commits to $Q$ on 19 bits and $w_1$ on 6, requires $[w_1\ge 44]=0$, and equates the heaps $W+43$ and $44Q+w_1$ on 25 bits.

Lemmas S6.1 and S6.2 hold for both sets, by the same proofs. The sums of five or six products stay within the stated widths. For ML-DSA-44, the proofs of the two cited lemmas go through with 44 for 16, $\gamma=(q-1)/88$ and 18 bits for 20. Both new heaps lie below $2^{25}$ on any bits, so $w_1=(W-1)\bmod 44=(W-q)\bmod 44$, and the honest $Q$ is below $2^{19}$.

### Costs

The ML-DSA columns below are computed for the row blocks of that layout, which [fills](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.out) 81%, 56% and 73% of them. The last column has the parameters of S1, and as there, the two ways past unique decoding are sketches.

| Two inputs, $K=128,256,512$ | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 | SLH-DSA-128f |
| --- | --- | --- | --- | --- |
| NIST category | 2 | 3 | 5 | 1 |
| Row blocks | 5, 9, 17 | 6, 10, 18 | 6, 10, 18 | 17, 21, 29 |
| [Body](../../code/systems/flat-ledger-theorems-details/sizing/signer_prices.py), kB | 423, 490, 624 | 441, 508, 642 | 442, 509, 643 | 639, 706, 840 |
| On the cube-root bound, kB | 339, 429, 608 | 363, 452, 632 | 364, 454, 633 | 622, 712, 853 |
| With polynomial multipliers, kB | 156, 194, 271 | 167, 205, 281 | 168, 206, 283 | 285, 324, 400 |
| Device's reply, without and with the key, kB | 2.4, 3.7 | 3.3, 5.3 | 4.6, 7.2 | 17 |

The chain hardly notices the change. At 910 payments per block and $K=256$, [our model](../../code/systems/flat-ledger-theorems-details/sizing/block_proof.py) of the block proof [saves](../../code/systems/flat-ledger-theorems-details/sizing/block_proof.out) about 9 of some 900 on-chain bytes per payment. Check gains 4,700 to 5,800 row functions, with 9,700 to 12,700 field products. These have depth 2 once the third step of a comparison is joined to the second, so with their weights they stay within the depth 3 of S2. Validators derive 39 to 41 more challenges and the 713 entries of the butterflies' public column, and the new weights take them one product for each of 28,000 to 59,000 pairs of a row and an address.

The device gains most. ML-DSA-87 takes [an emulated device](../signing/stock-mldsa-proof.md) 40 million cycles on average, or 70 million with all of that page's checks. Expanding and hashing the key [adds](../../code/signing/stock-mldsa-proof/device/run.out) 5.7 million, for 45 to 76 million in all. Our format has 448 calls of $h$ for this hash, at about 5,000 cycles each in the prover of S5. Two passes of SLH-DSA take 327 or 1,890 million, depending on its hash (S1). For one pass of ML-DSA-44 on a board, without checks, [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) list 4 or 12 million, depending on the memory used.

**Quorums (a sketch).** A threshold scheme whose outputs are valid signatures for the chosen set needs no new constraint. The games would change, though. Approve, its log and Reveal need new definitions, as does the symbol that stands for a release in Theorem B's leak, since a fresh signature shows. Unforgeability becomes a threshold notion, an assumption beyond the single-signer EU-CMA of S8.

## S7. Rows for SHA-256

An emulated device signs five to six times faster with SLH-DSA-SHA2-128f than with the SHAKE variant (S1). SHA-256 looks a poor fit for our rows, because its additions are full of carries. Yet one step of a hash chain fits in eight rows, as with SHAKE, and a chain in one strip, so the wallet proof keeps its size.

The idea is that a sum is cheaper to test than to compute. One carry-save step turns three words into two with the same sum, and two words sum to $-1$ exactly when they are complements. So we can test an addition without committing to any carry.

Words have 32 bits, $+$ is modulo $2^{32}$, and $\bar{x}=-1-x$ is the complement. Letters are local or those of FIPS 180-4 and FIPS 205.

### Gadgets

Put $\mathrm{maj}(a,b,c)=a\oplus(a\oplus b)(a\oplus c)$, bit by bit. The carry-save step is $`\mathrm{cs}(a,b,c)=(a\oplus b\oplus c,\ \mathrm{maj}(a,b,c)\ll 1)`$. The test $\tau(a,b,c)$ asks that these two words be complements, so $\tau(x,y,\bar{s})$ says that $s=x+y$. Longer sums take further steps:

- $\tau_3(s;x,y,\eta)=\tau(\mathrm{cs}(x,y,\bar{s}),\eta)$, where $\eta$ may have degree 2;
- $\tau_4(s;x,y,z,w)=\tau(u',v,v')$, where $(u,v)=\mathrm{cs}(x,y,z)$ and $(u',v')=\mathrm{cs}(u,w,\bar{s})$.

A sum that is not committed is computed as a row function, $[a+b+t_0]=a\oplus b\oplus t$, with the carries $`t_{i+1}=\mathrm{maj}(b_i,a_i,t_i)`$. Every third carry, $`t_3,t_6,\ldots,t_{30}`$, is read from a committed bit and equated with its formula. If $b$ is a constant of the row function, not read from the public row, we commit to $`t_4,t_7,\ldots,t_{28}`$ instead.

All these have degree at most 4. They also have depth 2, in the sense of S2, once we write $t_3=b_2\oplus p_2(b_2\oplus b_1)\oplus(p_2p_1)(b_1\oplus t_1)$ with $p=a\oplus b$.

### Rows

- The *schedule rows* $S_1$ and $S_2$ hold $`W_{0..39}`$ and $`W_{24..63}`$, and each tests its words after the sixteenth by $\tau_4$. They put out $Z_t=[W_t+K_t]$, the first for $`t<34`$ and the second for $t\ge 34$.
- A *round row* $R$ covers ten rounds. It holds the state words $a,b,c,e,f,g,h$, and four words for each round: $X$, which should be $h+W_t+K_t$; $T$, the standard's $T_1$; and the new state words $a'$ and $e'$. The tests are $\tau_3(T;X,\Sigma_1(e),Ch)$, $\tau_3(a';T,\Sigma_0(a),Maj)$ and $\tau(d,T,\bar{e}')$. Each round puts out its own form of $Z_t$, as $[X+\bar{h}+1]$. The first $d$ is $[e'+\bar{T}+1]$ and the last $e'$ is $[d+T]$, and these replace their tests $\tau$.
- A row $P$ handles both ends of a compression. It runs rounds 0 to 3 as $R$ does, from the chaining value $cv$, with a committed copy of $d$; a fifth round idles on a free $X$. It also holds the final state, and the output $out$ with $\tau(cv,\mathrm{final},\overline{out})$. For Merkle paths it holds a *child*, equal to the half of bytes 22 to 53 of $S_1$ that a *side bit* there picks.
- A row $Y$ links the steps of a chain. Let $mid$ be the chaining value that follows the public seed's block. The row holds strings of 16 bytes: the first half of $mid$, the signature's value $\sigma$ for this chain, and four pairs $(a,y)$. It tests $\tau(a,mid,\bar{y})$ on each of their four words. For each pair, a gate bit $g$ gives $x=\sigma\oplus g(y\oplus\sigma)$.

A *call* takes nine rows: $P$, six rows $R$ for rounds 4 to 63, $S_1$ and $S_2$. We equate the two forms of each $Z_t$, consecutive states, the final state, and the two copies of $`W_{24..39}`$.

A *chain* does better, because its 15 steps agree on their first four rounds. So the steps have no $P$ of their own. One $P$, with $cv=mid$ and the $`Z_{0..3}`$ of step 0, feeds them all. Its final state is free, its $out$ and child are not used, and the wallet's build fixes the free bits.

In the chain's four rows $Y$, pair $s$ has $a$ equal to state words 0 to 3 after step $s$. These rows share $\sigma$, take $mid$ from $P$, and copy the gates $g_s$ from two further rows, where they form a Step as in S1. The $x$ of pair $s$ enters step $s+1$ for $`s<14`$, and that of pair 14 is copied out as the chain's end. Pair 15 has its gate tied to 0, and hands $\sigma$ to step 0.

**Lemma S7.1 (one compression).** Bits meet the equations of a call if and only if $out$ is the compression of $`W_{0..15}`$ from $cv$, and all other bits read are those of that run, of a side bit and of the idle round.

*Proof.* The test $\tau$ says that $a+b+c=-1$, so $\tau_3$ and $\tau_4$ say that $s$ is the sum. In a sum $[\cdot]$ the carries are true by induction. So $W$ is the schedule, and by induction on rounds $X=h+W_t+K_t$, $T=T_1$, $e'=d+T_1$ and $a'=T_1+T_2$. The idle round can be solved for each $X$, its $Z$ is not tied, and $P$ hands on the state after round 3. ∎

A whole signature takes 770 chains and 532 calls. One call takes the seed, two take the message (63 bytes with its context, where 6 to 69 would fit), three expand its digest, 240 give the few-time key, and 13 finish each of the 22 layers.

**Lemma S7.2 (the signature).** Tie each byte of each $`W_{0..15}`$, except the two halves of a Merkle node, to its hash address (made of bits of the message digest), value, padding or length. Tie each $cv$ to the initial value, to $mid$ (the seed call's $out$), or to the $out$ of the block before. Along a Merkle path, tie each child to the $out$ below, the top $out$ to the root, the side bits to the bits of the index, and each path word to the XOR of both halves and the child. Then the equations of the calls and chains can be met if and only if the signature verifies.

*Proof.* The words $`W_{0..3}`$ hold bytes 0 to 15 of the hash address, which are equal along a chain. So the one $P$ serves each step, and by Lemma S7.1 each $y$ is a value of the chain function. The gates, digits, checksum and induction on layers are as in Lemma R, and idle steps are honest calls. ∎

[Lean](../../lean/systems/flat-ledger-theorems/) proves, on words of 32 bits, that a call's equations are satisfiable exactly when $out$ is the compression of FIPS 180-4 (`ShaRows.call_iff`), and the signature's exactly when the verifier of FIPS 205 accepts (`ShaRows.sha_sig_iff`).

A chain takes 127 of its strip's 128 rows, and the signature $770\cdot 127+532\cdot 9=102{,}578$ rows. Fourteen calls fit in a strip, so the row blocks and bytes are those of S1. [The prototype's wallet proof](../../code/systems/flat-ledger-theorems/) implements these rows. Lean does not read its code, so only tests tie it to the lemmas: it [gives OpenSSL's verdict](../../code/systems/flat-ledger-theorems/payment-proof/test-sha.out) on signatures with flipped bits. Check gains 7,979 field products, or 8,849 at depth 2, and in [the benchmark of the flat wallet proofs](../../code/quantum-proofs/chained-blake2b-oracles/bench.sh) the wallet [takes](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) 25 to 39 ms longer.

## S8. Where the assumptions come from

Theorems A and B are stated in terms that suit a ledger, with many keys and malicious hosts. Here we trace each term to a standard notion and say what the reduction loses. We sort the assumptions into three boxes: (a) published notions, (b) ideal models and choices of modeling, and (c) properties of the system.

There are $U$ accounts with $J$ addresses each, and honest parties make $N$ memo entries, those of fillers (unused outputs) included, with $UJN\le T$. The DEM adds $t_D$ bits and is deterministic, correct and *tidy* ([Namprempre, Rogaway and Shrimpton](https://eprint.iacr.org/2014/206), Section 2): under each key it accepts only one string for each plaintext. A *uniform* DEM part is uniform over all strings of its length.

**(a) Published notions.**

| Term | Notion | Loss |
| --- | --- | --- |
| $`W_i,W^{*},W'`$ | Collision resistance of $h$, by explicit finders ([Rogaway](https://eprint.iacr.org/2006/281)) | $\sqrt{2}$ at success 1/2 (Section 2) |
| (CK) | Proved in Theorem L from unique decoding ([Ben-Sasson et al.](https://eprint.iacr.org/2020/654), Theorem 4.1); (Z1) and completeness are perfect | $\varepsilon_i$ |
| $\mathsf{euf}$ | EU-CMA ([Hülsing and Kudinov](https://eprint.iacr.org/2022/346), Definition 15; for signers that can fail, the modified definition of signatures in the random-oracle model of [Devevey et al.](https://eprint.iacr.org/2023/245)) | $U$ |
| $\mathsf{del}$ | The KEM's correctness error $\mathsf{cor}$ ([Xagawa](https://eprint.iacr.org/2021/1323), Definition 2.8) | $UJT$ |
| $\mathsf{spr}$ | Strong pseudorandomness of ciphertexts (Xagawa, Definitions 2.9, 2.10 and 2.13) | $UJN$ |
| $\mathsf{sp}$ | A variant of sparseness, from tidiness | $T2^{-t_D}$, and $`T/W^{*}`$ for credits beside an entry's own $cm$ |
| Blind hits | Collision resistance, by redrawing the value under $ak$ | $`5T/W^{*}+T2^{-256}`$ |
| $\mathsf{prf}$ | Multi-user PRF security of keyed $h$ ([Daemen et al.](https://eprint.iacr.org/2024/1618), Definition 3) | 8 uses |

**(b) Ideal models and modeling.** The values that we give to the work factors and to $\mathsf{prf}$ rest on the designers' security claim for TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342), Claim 1), used for truncations of up to 509 bits. The oracles $G$ and $G'$ are random, and no other scheme uses them under our keys and strings. The reader's error $\kappa$ is over $G'$, for any $G$; Theorem S2.2 bounds it, much as Theorem 7.1 of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) does for compiled IOPs in general.

Sections 2, 4 and 5 fix the scope: classical machines without advice, what $T$ counts, at most $2^{64}$ messages per key, disclosures that are static, and the functionality $\mathcal{F}$ with its leak $L$.

**(c) The system.** The compiler's extraction and simulation are proved, as Theorem 2 and Lemma 7 of [the ledger theorem](ledger-theorem-no-oracle.md), with Section 3 of [its supplement](ledger-theorem-extractor.md). Lemmas R and S2.1 and the prototype's tests support the following in part:

- the constraints express the relation, the tables pass their mechanical checks, and hash calls are sponge inputs;
- $id$ and all encodings are injective, numbers are unsigned, and the fill words, $t_D$, room, headers and timing are as [the ledger's assumptions](flat-ledger-premises.md) and Section 3 have them;
- provers take the least nonce, builds are canonical, and Ver accepts whatever Sign returns.

The rest is trusted. Enc always succeeds and has a fixed length, Sign is deterministic, and the reader and decoder run within $T$. Each account uses its own device, and transparent signers see only releases. We also rely on the transparent pool's rules (Tr), independent seeds, screens and users who read them, the family of types, the depth $\delta$ of undos, archives, wallets that validate, and the absence of faults and timing leaks. The options add $`\mathsf{cor}_S`$ and Assumption (tables) in S6, and (V), of box (c), in S9.

### From the ledger's terms to one key

**Forgery ($\mathsf{euf}$).** The signer signs an injective encoding of $(pid,m)$, so a new $m$ is a new message. Sign is deterministic, so the forger answers repeated requests from a table. The relation computes the signer's hash, so $\mathsf{euf}$ is for the scheme with that hash as a fixed function. Proofs that model it as a random oracle, such as that of [Devevey et al.](https://eprint.iacr.org/2023/245), support the assumption but do not bound the term. [Barbosa et al.](https://eprint.iacr.org/2024/910) give a machine-checked bound on $\mathsf{euf}$ for SPHINCS+ in their Theorem 4.

**Delivery ($\mathsf{del}$).** A malicious host would like to pick randomness on which decapsulation fails. But Approve recomputes the randomness of Enc as $G(ec,ek,\text{plaintext})$, with $ec$ from the request, so the host can only search. Fix all keys. A query on key $u$ gives a failure with some probability $`\mathsf{cor}_u`$, whatever the plaintext, and $`\mathsf{cor}_u`$ has mean $\mathsf{cor}$. So $`\mathsf{del}\le T\,\mathsf{cor}`$, as in Theorem 3.1 of [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604).

For the prototype's ML-KEM-768, FIPS 203 gives the rate $2^{-164.8}$, which is a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)). At $T=2^{112}$ that makes $\mathsf{del}$ at most $2^{-52.8}$, for each of the $UJ$ keys.

**Hiding entries ($\mathsf{spr}$).** Theorem B replaces entries by *samples* from a simulator $\mathsf{S}$. Wallets run $\mathsf{S}$ for their fillers, so we fix it, as in the prototype: encapsulate to a fresh key, discard the key, and append a uniform DEM part. This is the KEM simulator in Theorem 2.13 of [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086). Uniform bytes would give fillers away, since ML-KEM's ciphertexts are not uniform (their Section 2.4).

Order the pairs (key $u$, its $`i`$th entry), and replace one entry at a time. Whether $dk_u$ is disclosed is fixed at the first move that names its account, and so before any entry for $u$ is made, outside the halt Blind. If it is disclosed, the two hybrids agree. Otherwise the reduction plants its challenge key at $u$. It makes the other honest entries itself, reads those for $u$ from a table, and sends other trials to its decryption oracle. So $`\mathsf{spr}\le UJN\,\mathsf{spr}_1`$, where $`\mathsf{spr}_1`$, the advantage for one key and one entry, is bounded in Theorem S8.1.

**Refusing samples ($\mathsf{sp}$).** A sample should not decrypt under anyone's key. Fix the keys, the KEM part and the length. By tidiness a uniform DEM part passes with probability at most $\mathsf{sp}=2^{-t_D}$, for each sample and key. Correctness also gives what hop (1) needs. There the KEM's key is independent of a fresh $rcm$, and under a fixed key the DEM part is injective in it, so it equals a given string with probability at most $2^{-256}$.

**Keys not shown.** Nobody should be able to pay an address before it is *shown*, that is, before the leak $L$ gives its symbol. So the privacy game halts at a *blind* hit, of which there are two kinds. In a blind credit, Dec credits $u$ in a block posted before $u$ was shown, on an entry that no honest plan made for $u$. In the other kind, an intent that passes Plan holds the $pk$ of an address not yet shown. This halt costs at most $`5T/W^{*}+T2^{-256}`$.

*Proof.* The finder runs the last game, which takes time $T$. Up to the first halt its views are those of the ideal world, which reads the 32 random bytes that give $ak$ only once the address is shown. So if a blind credit is the first halt, its block is independent of these bytes. They are $bl$, or the $`s^{*}`$ that hop (5) plants under the tag pl. Fix all else, and let $P$ be the probability, over these bytes, that a given trial credits. At the first blind credit, redraw the bytes until the trial credits again. This takes $1/P$ draws on average and is needed with probability at most $P$, so it costs one draw of four hash calls per trial, and time $5T$ in all. The new bytes equal the old with probability $2^{-256}/P$. Otherwise two calls under pl, ak, pk, ow or cm collide. For an intent the argument is the same, with two calls per draw. ∎

An address can also be shown through other disclosures, so this does not say that nobody pays it before the moves Show or View hand it out. S17 of [the supplement on memos](../quantum-proofs/quantum-ledger-reductions-memos.md) sketches that stronger property for a changed memo, under further conditions and with two exceptions.

**Keyed hashing ($\mathsf{prf}$).** Each keyed call, salted leaf and first digest is $h$ on a string that starts with its key. The fill, $pid$, number and tag count as message, and long output counts as data. For the 64-byte key $ow$, the reduction draws the second half itself. The simulator knows the opened columns before it draws their salts, so only unopened salts are challenge keys. A digest's key is never one, though its shadow in Theorem B's proof is. With at most $T$ keys, calls and blocks, and a sponge of capacity 512, we follow Theorems 2 and 4 of Daemen et al. and assume

```math
\mathsf{prf}\le 1.5\,T^22^{-256}+T^22^{-511}.
```

### Composing the KEM and the DEM

It remains to bound $`\mathsf{spr}_1`$. This is the KEM/DEM hybrid that [Xagawa](https://eprint.iacr.org/2021/1323) gives for both explicit and implicit rejection. We state it in the form that the ledger's games use, with one shared oracle and reductions that never rewind. Letters are local.

**Schemes.** An oracle $O$, possibly empty, is a function drawn once, before all else, and probabilities include it. Every algorithm below may call it. Adversaries may be quantum and call it in superposition, but all other queries are classical.

- A KEM is $(\mathsf{Gen},\mathsf{Encaps},\mathsf{Decaps})$ with a finite key set $\mathcal{K}$, where $`\mathsf{Decaps}(dk,c)\in\mathcal{K}\cup\{\bot\}`$ is deterministic.
- A DEM is $(\mathsf{E},\mathsf{D})$ with keys in $\mathcal{K}$, where $\mathsf{D}$ is deterministic and $\mathsf{D}(\bot,d)=\bot$. For each message length $\ell$ it has a finite set $`C_{\ell}`$, with an exact uniform sampler.
- The composed scheme has the KEM's keys. $\mathsf{Enc}(ek,\mu)$ draws $(c,K)\gets\mathsf{Encaps}(ek)$ and outputs $(c,\mathsf{E}(K,\mu))$, and $\mathsf{Dec}(dk,(c,d))=\mathsf{D}(\mathsf{Decaps}(dk,c),d)$.
- One simulator $\mathsf{S}$ is fixed throughout. It is classical, reads no key, and outputs a KEM ciphertext from fresh randomness.
- Let $(ek,dk)\gets\mathsf{Gen}$. The correctness error is $\delta=\Pr[\mathsf{Decaps}(dk,c)\ne K]$ for $(c,K)\gets\mathsf{Encaps}(ek)$. The *sparseness* is $\epsilon=\Pr[\mathsf{Decaps}(dk,c)\ne\bot]$ for $c\gets\mathsf{S}$.

**Games.** In a game with two worlds, the advantage is the absolute difference between their probabilities of output 1. A barred query is answered $\bot$. The games of the KEM and of the composed scheme start with $(ek,dk)\gets\mathsf{Gen}$.

- $`\mathsf{spr}_{\mathrm{KEM}}`$ (strong pseudorandomness, SPR-CCA). The adversary gets $`(ek,c^{*},K^{*})`$, and $\mathsf{Decaps}(dk,\cdot)$ with $`c^{*}`$ barred. In world 0, $`(c^{*},K^{*})\gets\mathsf{Encaps}(ek)`$. In world 1, $`c^{*}\gets\mathsf{S}`$ and $`K^{*}`$ is uniform in $\mathcal{K}$.
- $\mathsf{ssmt}$ (strong smoothness, SSMT-CCA). The interface is the same, with $`c^{*}\gets\mathsf{S}`$. In world 0, $`K^{*}`$ is uniform, and in world 1 it is $`\mathsf{Decaps}(dk,c^{*})`$.
- $\mathsf{pr}$ (the DEM's pseudorandomness, PR-CCA). For a uniform $K$, the adversary has $\mathsf{D}(K,\cdot)$, but no oracle for $\mathsf{E}$, since a key encrypts only once. It names $\mu$ and gets $`d^{*}`$, which is barred from then on. In world 0, $`d^{*}\gets\mathsf{E}(K,\mu)`$, and in world 1 it is uniform in $`C_{|\mu|}`$.
- $\mathsf{int}$ (the DEM's integrity, INT-CTXT). For a uniform $K$, the adversary has $\mathsf{E}(K,\cdot)$ and $\mathsf{D}(K,\cdot)$. The advantage is the probability that it asks $\mathsf{D}$ a string $d$, not output by $\mathsf{E}$ before, with $\mathsf{D}(K,d)\ne\bot$.
- $`\mathsf{spr}_1`$, for the composed scheme. In the first phase the adversary gets $ek$ and $\mathsf{Dec}(dk,\cdot)$, and names $\mu$. In the second it gets $`(c^{*},d^{*})`$, and $\mathsf{Dec}(dk,\cdot)$ with that pair barred. In world 0, $`(c^{*},d^{*})\gets\mathsf{Enc}(ek,\mu)`$. In world 1, $`c^{*}\gets\mathsf{S}`$ and $`d^{*}`$ is uniform in $`C_{|\mu|}`$.

**Theorem S8.1 (KEM and DEM).** For every $A$ that plays $`\mathsf{spr}_1`$, there are $B_1,\ldots,B_4$ with

```math
\text{(a)}\quad\mathsf{spr}_1(A)\le\delta+\mathsf{spr}_{\mathrm{KEM}}(B_1)+\mathsf{pr}(B_2)+\mathsf{ssmt}(B_3),
```

```math
\text{(b)}\quad\mathsf{spr}_1(A)\le\delta+\mathsf{spr}_{\mathrm{KEM}}(B_1)+\mathsf{pr}(B_2)+\mathsf{int}(B_4)+\epsilon.
```

Each $B_i$ runs $A$ once, without rewinding or measuring it, and passes on its calls to $O$ unchanged. It adds only classical work: at most one run each of $\mathsf{Gen}$, $\mathsf{S}$, $\mathsf{E}$ and the sampler of $`C_{|\mu|}`$, and one of $\mathsf{Dec}$ per query. It calls its challenger at most once for each call of $A$ to its own, and at the same moment.

Both bounds hold for every KEM, but (a) suits implicit rejection and (b) explicit rejection.

*Proof.* Let $s_i$ be the probability that $A$ outputs 1 in game $G_i$. In all games the pair $`(c^{*},d^{*})`$ is barred in the second phase, and a query $(c,d)$ with $`c\ne c^{*}`$ is answered by $\mathsf{Dec}(dk,(c,d))$. Call a query *special* if it has the form $`(c^{*},d)`$ and is not barred.

$G_1$ is world 0, except that $`(c^{*},K^{*})\gets\mathsf{Encaps}(ek)`$ is drawn before $A$ starts. Once $\mu$ is named, $`d^{*}\gets\mathsf{E}(K^{*},\mu)`$. The early draw reads only $ek$, $O$ and fresh randomness, so it changes nothing.

$G_2$ answers a special query by $`\mathsf{D}(K^{*},d)`$. The games agree if $`\mathsf{Decaps}(dk,c^{*})=K^{*}`$, an event that is settled before $A$ starts. So $|s_1-s_2|\le\delta$.

$G_3$ draws $`c^{*}\gets\mathsf{S}`$ and a uniform $`K^{*}`$, before $A$ starts. Given $`(ek,c^{*},K^{*})`$, the reduction $B_1$ runs $A$ on $ek$. It computes $`d^{*}`$ and the answers to special queries from $`K^{*}`$, gets the key for every other $c$ from its oracle, and outputs $A$'s bit. Its two worlds are $G_2$ and $G_3$, so $`|s_2-s_3|=\mathsf{spr}_{\mathrm{KEM}}(B_1)`$.

$G_4$ draws $`d^{*}`$ uniformly from $`C_{|\mu|}`$. The reduction $B_2$ draws $(ek,dk)$ and $`c^{*}\gets\mathsf{S}`$ itself, and sends the $d$ of each special query to its oracle; in the second phase that $d$ differs from $`d^{*}`$. It names $A$'s $\mu$, hands over $`(c^{*},d^{*})`$ and outputs $A$'s bit. With the challenger's key as $`K^{*}`$, its two worlds are $G_3$ and $G_4$, so $|s_3-s_4|=\mathsf{pr}(B_2)$.

$G_5$ answers a special query by $`\mathsf{Dec}(dk,(c^{*},d))`$. Now $`K^{*}`$ is unused and the first phase does not read $`c^{*}`$, so $`c^{*}`$ can be drawn after $\mu$ is named. This is world 1, and it remains to bound $|s_4-s_5|$.

(a) The reduction $B_3$ acts as $B_1$, but draws $`d^{*}`$ uniformly from $`C_{|\mu|}`$. With a uniform $`K^{*}`$ this is $G_4$. With $`K^{*}=\mathsf{Decaps}(dk,c^{*})`$, which may be $\bot$, it is $G_5$. So $|s_4-s_5|=\mathsf{ssmt}(B_3)$.

(b) Let $s'$ be the probability of output 1 when every special query is answered $\bot$. This game agrees with $G_4$ until a special query has $`\mathsf{D}(K^{*},d)\ne\bot`$. The reduction $B_4$ runs $G_4$, sending the $d$ of each special query to its oracle $\mathsf{D}(K,\cdot)$; the game uses $`K^{*}`$ nowhere else. It never calls $\mathsf{E}$, so it wins exactly on that event, and $|s_4-s'|\le\mathsf{int}(B_4)$. The new game agrees with $G_5$ if $`\mathsf{Decaps}(dk,c^{*})=\bot`$, which is settled before $A$ starts, so $|s'-s_5|\le\epsilon$.

The triangle inequality gives both bounds, and the claims about the $B_i$ can be read off their descriptions. ∎

In the ledger, this $\mathsf{S}$ is the KEM part of the fillers' simulator, $\delta$ is $\mathsf{cor}$, and $`C_{\ell}`$ is the set of all strings of $\ell+t_D$ bits. The terms $`\mathsf{spr}_{\mathrm{KEM}}`$ and $\mathsf{ssmt}$ are assumptions on the KEM, of the kind that [Maram and Xagawa](https://eprint.iacr.org/2022/1696) study for Kyber, and [Bao and Pan](https://eprint.iacr.org/2026/396) for X-Wing. The prototype's DEM is ChaCha20-Poly1305 on 64 bytes. Its nonce is fixed, so a key must encrypt only one message. That holds for $B_2$, which gets one string, and for $B_4$, which never calls $\mathsf{E}$. For these two, with ChaCha20 as a PRF, $\mathsf{pr}$ and $\mathsf{int}$ come down to forging a tag. [Bernstein](https://doi.org/10.1007/11502760_3)'s bound for Poly1305 puts that at $8\cdot 5/2^{106}$, or $2^{-100.7}$, for each try on a message of five blocks.

If $A$ is classical while it calls its challenger, and then runs a quantum program once, the same is true of each $B_i$. So the theorem also bounds the term $`\mathsf{spr}^{*}`$ in [our theorem on privacy against attackers who turn quantum later](../quantum-proofs/quantum-ledger-privacy.md).

## S9. Light wallets

Theorem B is about wallets that validate the whole chain. A wallet that trusts the miners instead can skip the stubs and block proofs, but it must still try every memo entry, because that is how it finds its notes. At one payment per second it reads 125 MB per day instead of 443. At twelve per second the entries dominate, and it saves only about 30%. For other approaches, see [channel memos on the flat ledger](flat-ledger-memos.md) and [proving a note unspent over pruned epochs](../sets/pruned-epoch-nonspend.md).

### Column wallets

Let headers be chained under $h$ and hold the branch, a time and the roots, as in Section 3. Let each hash its block as four tagged *columns*, in the order of the block's versions, to digests of at least 254 bits: the filed names; the commitments; each payment's $n$, $a$, $m$, fee and memo; and the rest. A *column wallet* fetches only the headers and the first three columns, which are all that Scan, Plan and Release read. It follows four rules.

- *Sync* is one move of the environment, which names the wallet's accounts, and no other move makes a request. The wallet fetches these data up to a tip, and the other moves run on the last tip taken. It starts from block 0 if it is restored, and a Sync that names a new account counts as a restore. It refuses tips that lag its clock. On any other tip, the move fails only if a digest or a root that the wallet computes differs from the header's. The move is atomic: if it fails, the wallet keeps its earlier state and the tip counts as refused.
- It buffers names as validators do, and keeps the note tree's frontiers $\Lambda+\delta$ blocks deep. An undo below its greatest height less $\delta$ forces a restore.
- Block by block, Sync runs Scan and updates the paths of credited notes, and it makes their reads as each epoch closes. It caches credits and the buffer by header hash, paths by the root $rt$, and reads by the root $R_f$. For a live note it keeps every read and the paths under the last $\Lambda+\delta$ roots, and for a spent note it keeps them $\delta$ blocks longer.
- Plan tests an intent's validity from the branch and the intent alone (item 16). The wallet takes $m$ to be mined exactly when it has credited a change output under $m$, so it stores no other $m$.

In place of validation we make one assumption about miners and servers, for which the bounds have no term.

**(V)** Each header that a wallet takes belongs to a valid block that was posted whole beforehand.

**Corollary S9 (column wallets; a sketch).** Assume (V), let $T$ count the wallets' work, and add $T/W'$ to the bounds, for collisions among the digests of headers and columns, which are found in one run. Then Theorem A holds for column wallets, where Lost and Frz are read for a wallet whose last sync took the game's tip, and Frz concerns inputs that Scan credits there. Theorem B holds if the leak $L$ gains each client's log of syncs: the clock, the tip, whether the sync began at block 0, and whether the tip was taken, refused or forced a restore. Clones, restores, new accounts and reorganizations add to this log.

*Proof sketch.* In Sup, Dbl, Dev and Thf the adversary already plays all hosts. Outside a collision, the bytes that a wallet accepts are those of a posted valid tip, which is where a validating wallet runs its moves. By the second and third rules it holds the names, paths and reads that these moves need. Outside Lost, a mined $m$ has its change credited. For privacy, the wallet's requests and the outcome of each sync are functions of its log and the bytes served.

The corollary is about syncs, and says nothing of a wallet's pace, its storage, its uploads or its lookups in the transparent pool. The wallet's answers are true only of the tip that it was served. To reach the current tip it needs an archive that serves the three columns up to it, from block 0 after a restore, and a time in the header that its clock accepts. A stale tip or a valid fork can hide a spend and so lead the user to pay twice. A server that staggers the tips it serves can recognize a client by its anchors, and a fixed grid of anchors still leaves it one bit. Only (V) stops a miner and a server from faking receipts and spends, though the bound on theft does not depend on it.

### What it reads

[We compute](../../code/systems/flat-ledger-theorems-details/sizing/wallet_reads.py) the table for class 2, with the prototype's ML-KEM-768 entries of 1,168 bytes, an assumed header size, and the block proofs of S2.

| MB per day | 1 payment per second | 12 per second |
| --- | --- | --- |
| Headers | 2 | 2 |
| Names | 5.5 | 67 |
| Commitments | 9.8 | 120 |
| $a$, $m$, fee and the change's part of the memo | 6.8 | 83 |
| Memo entries | 101 | 1,220 |
| **Column wallet** | **125** | **1,500** |
| The same with ML-KEM-512; with ML-KEM-1024 | 97; 167 | 1,160; 2,000 |
| **Validating wallet** | **443** | **2,180** |
| The same with ML-KEM-512; with ML-KEM-1024 | 416; 485 | 1,840; 2,680 |

With the seven-round proofs and polynomial multipliers, the validating wallet's 443 and 2,180 fall to 281 and 2,040. A column wallet buffers 0.18 GB of names at the lower rate and 2.2 GB at the higher. Payments of class 4 multiply its stream by about 2.8. A flood that fills every block's room with payments of class 16 sends it 22 GB per day, and swells the buffer to 19.6 GB.

Joining is the hard part. A restored or new wallet reads the headers and its three columns from block 0. In year 10 they come to 0.46 TB at the lower rate and 5.5 TB at the higher, or 0.36 to 0.61 and 4.2 to 7.3 TB across the three sets of ML-KEM.
