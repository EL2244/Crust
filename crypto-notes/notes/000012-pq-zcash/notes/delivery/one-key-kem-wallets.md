# Three wallets that issue fresh addresses without a counter

A Zcash user can give every payer a different address, and a wallet restored from its seed still finds the payments to all of them. With ML-KEM this is harder. Addresses that share a key are visibly linked, and a wallet with a key for each address has to know which keys to try. It can number its addresses, but then it has a counter to keep right through every restore and on every copy.

The way out is to draw each address's *index* at random, and have the payer carry it back. The wallet derives the address from the index and its own secret, so it can forget an address as soon as it has issued it. What remains is to put the index on chain in a form that the payee recognizes cheaply and that means nothing to outsiders.

We compare ways of doing this in three wallets for [the recursive design](../systems/recursive-design.md), a shielded ledger on hash-based proofs that anyone can merge. Each wallet learns of a payment from its *memo*, the encrypted message that goes on chain with it. [Chapter 9](../../09-delivery.md) has the background.

- The *scanning wallet* relies on no files and tries to decrypt every payment. The design gives it eight ML-KEM keys per account. We replace them with one key of [our diversified KEM](diversified-kem.md), whose ciphertexts carry the index. Payments and addresses keep their sizes, but the scan gets slower.
- The *light wallet* relies on no files either, but it reads only a list of short tags and fetches its own payments privately. A first payment to it already carries a masked index.
- The *channel wallet* keeps state for each payer, and numbers its addresses. We put a random index in the clear, beside a four-byte check under the payee's key. That removes the address counter, for a few more megabytes of reading per day.

So only the scanning wallet needs a new KEM. But none of the three has short payments, small reads and harmless address reuse all at once.

| | Scanning, with one key | Light | Channel, with random indices |
| --- | --- | --- | --- |
| Needed to find funds | the seed | the seed and the wallet's type; its date of creation shortens a restore | channel state, backed up on chain |
| Address, bytes | 1,664 | 2,385 | 1,616, looked up by a 32-byte handle |
| A payer's first payment, bytes | 2,272 | 2,144 | 2,464 |
| Later payments, bytes | 2,272 | 480 | 896 |
| Reads, MB per day | 1,965 | 25 | 21–56 |
| Recognizing payments, core-seconds per day | 118, or 802 with a trial per account | 0.2–2.5, for 30 payers | 0.2 |
| Bound on an accidental link among $D$ addresses | $`D^2\,2^{-120}`$ | $`D^2\,2^{-54}`$ | $`D^2\,2^{-96}`$ |
| Whoever holds an address can spot | no payments to it | first payments to it | first payments to it |
| Two payers who use one address are linked | no | with probability 1/32 | always |

A payment here has two inputs, a payee and change, and is counted with its memo but without its proof. ML-KEM means ML-KEM-1024. Daily figures are for a chain with ten payments per second, a fifth of them first payments, and [we compute](../../code/delivery/one-key-kem-wallets/costs.py) the times from those for one entry, tag or hash. Reads include block headers and the padding of private lookups, and [the page on daily reads](../systems/daily-reads.md) gives each wallet's conditions. The channel wallet reads 21 MB with 12 notes, and 56 MB once a year's unspent change from fees has piled up.

Our arguments cover classical attackers. The scanning wallet's last two answers rest on a proof sketch for the memo alone, which covers an account until it first spends or delegates a proof. The three wallets also do not mix. Each has its own memo *format*, which shows on chain and so splits the anonymity set, and wallets of different kinds cannot make shielded payments to each other.

## The scanning wallet: one key per account

In the diversified KEM, every address is a fresh batch of LWE samples $\mathbf{b}$ under the account's one secret. The payer encrypts a random seed $\mu$ and attaches the index $j$, masked by a hash of $\mu$. LWE decryption never uses the public matrix, so the wallet can *decode* $\mu$ and $j$ before it knows which address was paid. It then derives that address (the algorithm Addr), encrypts again (Enc) and compares. The ciphertext is *valid* if the two agree. One such *trial* covers any number of addresses, as with the diversified addresses of Sapling and Orchard.

Each address shows four more ring samples, so we assume that Module-LWE is hard with any number of samples under one secret. The [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms make use of many samples, as [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046) describe, and as a precaution we also sketch [a variant that needs only eight](#a-variant-on-eight-samples), on ML-DSA-87's instance. The secret also lasts as long as the account, while strangers choose what it decrypts. Trials must therefore run in constant time, as Section 5 of [the KEM's page](diversified-kem.md) explains.

### The one-key memo

We start from the *eight-key memo* in Appendix A of [the design's specification](../systems/recursive-design-specification.md), and change only what touches the KEM. A word is 32 bytes, $H$ is the ledger's hash, and $F_k$ is $H$ under a secret word $k$. Every use is domain-separated. An account's *view root* $\mathsf{vr}$ gives it three more keys: $\mathsf{ik}$ for incoming payments, $\mathsf{ovk}$ for outgoing ones and $\mathsf{chg}$ for change.

**Format.** A memo begins with the word $\mathsf{par}=\langle 3,49,2,49\rangle$, which also enters every key derivation. It holds the format's number, or *memo version*, then the lengths in words of the KEM's public key, the payer's text and the ciphertext. It does not name the KEM's parameters, so each number must stand for exactly one KEM. Parties who used different ones under one number would create notes that the payee cannot find.

**Addresses.** The word $`\mathsf{sd}=F_{\mathsf{ik}}(3)`$ seeds the KEM's secret and errors. An index $j$ is 120 random bits and a byte that names the format. Its *address word* $`g=F_{\mathsf{ik}}(4,j)`$ seeds the public matrix, together with $j$. The address is $(j,\mathsf{pk},\tau,g,\mathbf{b})$, where $`\mathsf{pk}=\mathsf{pk}_j`$ is the key that will own the note and $`\tau=F_{\mathsf{ik}}(11,j,\mathsf{pk})`$ authenticates it. Users compare its *fingerprint* $\mathsf{fp}$:

```math
\mathsf{hr}=H(H(g,\mathbf{b}),\mathsf{pk},\tau),\qquad\mathsf{fp}=H(\mathsf{par},j,\mathsf{pk},\mathsf{hr}).
```

**Entries.** A payment is a *bundle* of $`n<2^{12}`$ *actions*, each a spend or an output, in $c$ groups of four. Each group publishes a *descriptor*, a hash that does not repeat on a chain. The last of these, $`A_{c-1}`$, gives the KEM's associated data $`\mathsf{ad}=H(A_{c-1})`$. For a note with commitment $\mathsf{cm}$ at position $\pi$ among the actions, the payer computes

```math
\mu=F_{\mathsf{ovk}}(\mathsf{ad},\mathsf{fp},\mathsf{cm},\pi)\bmod 2^{247},\qquad(\mathsf{ct},x)=\mathsf{Enc}((j,g,\mathbf{b}),\mathsf{ad};\mu),
```

```math
h=H(\mathsf{ct}),\qquad K=G(\mu,\mathsf{ad},j),\qquad k=H(K,H(g),h).
```

Here $x$ is the masked index and $G$ is one of the KEM's hashes. The note's *entry* in the memo has 57 words.

| Words | Content | Purpose |
| --- | --- | --- |
| 0 | $x$, and $\pi\oplus F_k(0)$, in 128 bits each | finds the address and the note |
| 1 | $r\oplus F_k(6,\mathsf{cm})$ | gives the payee a random word $r$ |
| 2 | $`k\oplus F_{\mathsf{ovk}}(h)`$ | lets the payer reread the entry |
| 3 | $\mathsf{pk}\oplus F_k(7,\mathsf{cm})$ | names the note's owner |
| 4 | $`\mathsf{hr}\oplus F_{\mathsf{ovk}}(h,\mathsf{cm})`$ | lets the payer recover the fingerprint |
| 5–7 | value, $j$, $\pi$ and text, masked by $F_r(h)$ | describes the payment |
| 8–56 | $\mathsf{ct}$ | carries $\mu$ |

As in the eight-key memo, the note's commitment randomness is derived from $r$, $\mathsf{fp}$, the value, the text and $\mathsf{hr}$. A *full trial* accepts an entry if the ciphertext is valid, $j$ has the format's byte, the unmasked fields pass that memo's tests, $`\mathsf{pk}=\mathsf{pk}_j`$, and the note recomputes to the commitment at position $\pi$.

A memo has one entry per group, and a *filler* of 57 uniform words takes the place of each missing payee. Extra change goes to an *own payee*, a one-time address for which $`F_{\mathsf{chg}}`$ supplies a throwaway $\mathsf{ik}$, the word $\tau$, and an index outside the range of issued ones.

### Eight accounts, one re-encryption

A wallet has eight accounts, with different keys $\mathsf{ik}$, and with no files it must scan for them all. Most of a trial's cost is in Addr and Enc. We would like to run those once per entry, for the right account, as [the eight-key memo's reader](trial-decapsulation.md) does.

This is why $k$ is derived as it is. The KEM's own shared key hashes $\mathbf{b}$, which takes Addr to compute. Our $k$ hashes only $g$, which costs one hash and still differs between accounts, even if two of them decode the same $\mu$. So every account can cheaply unmask the position. The payee sees a small number, and the others see 128 random bits, which in a bundle of four actions name a position with probability $2^{-126}$. This shortcut, the *shared trial*, has two stages:

1. For every account, decode $(\mu,j)$ and compute $g$, $k$ and $\pi$. The account *passes* if $j$ has the format's byte and $`\pi<n`$.
2. Select the first account that passes, or a fixed one if none does. Finish the full trial for that account alone.

The selection uses bit masks. Whether an account passes, and whether a ciphertext is valid, must not affect any branch, log or running time.

The danger is an entry that is valid for one account and also passes for an earlier one, so that the wallet selects wrongly and misses a payment. A malicious payer writes the masked position, and can always make one account pass. To make two pass, it needs their masks to agree in the top 116 bits. The first stage can also run the *owner test*, which unmasks word 3 with the commitment at position $\pi$ and asks for $`\mathsf{pk}=\mathsf{pk}_j`$. This costs no bytes, but it needs $\mathsf{vr}$ and six more hashes per account.

**Lemma 1 (shared trial).** Let *Twin* be the event that some entry's ciphertext is valid for one key $\mathsf{ik}$, and both this key and a different one pass.

- (a) However the account is selected, the shared trial accepts nothing that full trials would refuse. If it selects a passing account whenever there is one, it accepts everything that they would accept, unless Twin occurs.
- (b) Model as random oracles the KEM's hashes and the four uses of $H$ that give the memo's derived keys, $H(g)$, $h$, and $k$ with its masks. (No circuit computes these.) For any keys, and for $Q$ queries including those of the trials,

```math
\Pr[\mathrm{Twin}]\le Q\,2^{-116}+Q^2\,2^{-251}+\text{tiny},
```

where *tiny* means below $2^{-800}$.

- (c) In the same model, let the accounts' view roots and the account keys under each $`\mathsf{pk}_j`$ be fixed before any query, with different view roots, and let passing include the owner test. Then two accounts pass on one entry, valid or not, with probability at most $`3Q^2\,2^{-256}`$, where $Q$ also counts the derivation of each $\mathsf{ik}$.
- (d) In the same model, take any game in which wallets scan entries and the adversary sees no more of a scan than what it accepted. Replacing full trials by the shared trial changes the probability of any output by at most the bound in (b), where $Q$ counts the queries of all parties. With the owner test and keys as in (c), the bound in (c) serves too.

*Proof.* (a) The shared trial is the full trial of the selected account, and a full trial accepts only if the ciphertext is valid and the account passes. So a payment is missed only when a different passing account is selected.

(b) An account's mask for the position is a function $P(y)$ of $y=(\mu,\mathsf{ad},j,g,\mathsf{ct})$. By Lemma 1 of [the KEM's page](diversified-kem.md) (the event Inj), except with tiny probability, at most one point gives the first component of $\mathsf{ct}$. So whatever keys are chosen, and whenever, $\mathsf{ct}$ can be valid only with the $y$ of that point. Call it $\phi(\mathsf{ct})$. It depends only on the KEM's oracles $X$, $G_c$ and $T$, which play no part in $P$. Let the game compute $P(\phi(\mathsf{ct}))$ as soon as $\mathsf{ct}$ is first hashed. This takes four more queries each time, so there are at most $5Q$ in all.

Except with probability $`25Q^2\,2^{-256}`$, no new output of $G$ or $H$ equals an earlier output, or the $h$ or $k$ in an earlier input. Then different keys have different words $g$, so the second key in Twin has $y\ne\phi(\mathsf{ct})$. The mask of any such $y$ is uniform, and is drawn after that of $\phi(\mathsf{ct})$. Both keys unmask the same field to a number below $2^{12}$, so $`P(y)\oplus P(\phi(\mathsf{ct}))<2^{12}`$. This has probability $2^{-116}$ for each of at most $Q$ masks.

(c) Let the game derive each $\mathsf{ik}$ first. Call it a *guess* if a new output of $G$ or of one of the four uses equals an earlier output, or one of the words in the places of $g$, $K$, $H(g)$ or $k$ in an earlier input. An input has at most two such words, so a guess has probability at most $`\frac{3}{2}Q^2\,2^{-256}`$. Without one, a word $k$ that a trial computes was output before any mask under it was read. It was output at a single input $(K,H(g),h)$, whose first two words were output before it, at single inputs $(\mu,\mathsf{ad},j)$ and $g$. And $g$ was output before that, at a single pair $(\mathsf{ik},j)$. So the account and the index, and with them $`\mathsf{pk}_j`$, are fixed once $k$ is, since $`\mathsf{pk}_j`$ is computed by other uses of $H$ from words fixed in advance. Two accounts have different words $g$, and so different keys $k$ and $k'$. If both pass, they unmask the same word 3, so $`F_k(7,\mathsf{cm})\oplus F_{k'}(7,\mathsf{cm}')=\mathsf{pk}_j\oplus\mathsf{pk}'_{j'}`$. The right side is fixed before the later of the two masks is read, so each of fewer than $Q^2/2$ pairs of masks meets it with probability $2^{-256}$.

(d) Run the game with full trials, which make every query of the first stage. By (a), the game with the shared trial shows the adversary the same until Twin occurs. No circuit, signer or validator computes the four uses, so the rest of the game, real proofs included, is one algorithm that queries the oracles, and (b) or (c) bounds the event. ∎

At $Q=2^{64}$ the bound in (b) is about $2^{-52}$, against $2^{-60}$ for the eight-key memo. There the format byte is masked under $k$ too, and adds eight bits to the test. Grover search would exhaust the 116 bits at about $2^{58}$ quantum queries. The bound in (c) is about $2^{-126}$, and it covers honest single accounts, whose keys can be drawn in advance, but not keys that a member of a shared account can choose.

With the owner test, a wallet could also fall back on full trials whenever two accounts pass. It then misses nothing. It departs from the rule on constant time, but its running time shows something only in the event that (c) bounds.

### Funds, privacy and cost

Until Twin occurs the shared trial behaves like full trials, so every guarantee about funds carries over with the words "unless Twin". Even a full trial misses a payment if decryption fails. Theorem 5(c) of [the KEM's page](diversified-kem.md) bounds this against attackers who search for failures, and it carries over to the memo's way of deriving keys.

**Lemma 2 (delivery).** Model the KEM's hashes and the derivations of $\mathsf{sd}$ and $g$ as random oracles, and let $\delta=2^{-255}$ be the KEM's failure bound. Consider the event that an account refuses an output of Enc for one of its addresses, or decodes another $(\mu,j)$. Let $Q$ count all queries, honest ones and those of a final Addr and Enc included. For $n_W$ accounts whose keys $\mathsf{ik}$ the attacker learns, and whose indices it picks, the probability is at most $`n_W(Q^2\delta/2+3Q\,2^{-256})`$. If it picks the keys too, the probability is at most $`(Q+1)^3\delta/6+3Q^2\,2^{-256}`$.

*Proof.* Number the distinct keys $\mathsf{ik}$ by account, or in order of first use, and draw $\mathsf{sd}$ at that first use. Unless $\mathsf{sd}$ equals an earlier $\mathsf{sd}$, or a key in an earlier query to $S$ or $E$, the values of $S$ and $E$ under it are unread. Each query gives at most one such word, so this costs $`Q\,2^{-256}`$ for each key. From there on $\mathsf{sd}$ plays the part of the KEM's viewing key in $S$ and $E$, and the query for $g$ that of $F$. The array in the proof of Theorem 5(c) applies as it stands. ∎

For eight accounts and $2^{64}$ queries, the bounds are about $2^{-125}$ and $2^{-65}$. The second covers a member of a shared account. They stay below 1 up to $2^{126.4}$ and $2^{85.8}$ queries.

For privacy, Theorem 4 in the appendix sketches how to simulate memos and addresses without the keys. It would follow that nobody can tell which addresses belong together, as long as the accounts only receive and no wallet reveals that it accepted a payment. The privacy of spends lies outside that argument. So does what a note's commitment and the payer's proof show of the payee, since the real and the simulated game both make them from the real $\mathsf{pk}$. Theorem 4 therefore gives only the memo's part of the scanning wallet's last two answers in the first table. The rest needs a composition with the ledger's own privacy, which for the eight-key memo is Conjecture MJ in Appendix G of [the specification](../systems/recursive-design-specification.md). By Lemma 1(d), the shared trial adds its bound on Twin to each game.

The main price is time. [Our program for the memo](../../code/delivery/one-key-kem-wallets/README.md) reads an entry either way, and [takes](../../code/delivery/one-key-kem-wallets/timing.out) the times below with AVX2, one entry at a time. [The eight-key reader](trial-decapsulation.md) works on batches of entries.

| For eight accounts | Eight-key memo, shared trial | One-key memo, shared trial | One-key memo, full trials |
| --- | --- | --- | --- |
| One entry, µs | 27 | 137 | 928 |
| A day at ten payments per second, core-seconds | 23 | 118 | 802 |
| A year at one payment per second (72 GB), core-hours | 0.2 | 1.2 | 8.1 |

The shared trial takes 89 µs with AVX-512 and 243 µs with SSE4, and the owner test adds 1 to 2%. In twelve builds, [taint tracking](../../bench/ct/README.md) finds no branch or address in the readers that depends on the keys or the entry, except masked loads in one AVX-512 build, which we assume to read their operand in full.

The *device*, which holds the seed and approves payments, must also run the KEM, because it does not trust its *host* computer to write the memo. On [an emulated Cortex-M4](../../code/delivery/diversified-kem/device.out) the KEM takes 12.7 million cycles for each payee, with samplers that do fixed work. A device without a cache can afford secret-indexed table reads, which bring this down to 6.8 million. Showing an address takes 10.6 million. The KEM's code needs 14 kB of RAM and 45 kB of flash.

**Lean.** [The Lean development](../../lean/delivery/one-key-kem-wallets) treats the KEM as abstract. It checks Lemma 1(a) for a bundle and for a chain (`scanF_eq`, `foundHOneKey_eq`), and that finishing the trial for every account that passes misses nothing (`gated_eq`). It also checks the last step in the proof of (b), that in Twin the masks of two keys agree in their top 116 bits (`PD.twin_masks`). Its one worked instance uses a toy KEM.

The design's theorems on funds also cover this memo under full trials. An approved and mined payment is found unless its decryption fails (`whole_paid`), and a request that passes the device's checks is displayed for approval (`press_live`). An unspent note found from the seed alone can be swept back into its account (`whole_seed`): the device approves the plan, its statements have witnesses, and a validator accepts it once the proof verifies and the transparent pool's rules pass. All three take the word $\mathsf{par}$ to name one format, and the first takes the approved fingerprints to be those of issued addresses and the reader to know every format that the device writes. The first and the last assume that every accepted proof has a witness and that no transparent coin or mint is used twice, and the last sets limits on a note's age and a payment's size. They hold up to a collision, or a value of zero or all ones, among the hash calls that they list.

With ideal proofs and signatures and the specification's other hypotheses, and given that $\mathbf{b}$ has 48 words, the wallet meets the same six of the nine wallet games in Appendix B of [the specification](../systems/recursive-design-specification.md) as it does with eight keys (`games_oneKey`). As there, the hashes of the two pools are the real ones, while the KEM and the hashes of headers and of the host are parameters; a game holds unless a listed call shows a collision, a failed decryption or a similar fault. The premises hold for BLAKE3 and a stand-in for the KEM that never fails to decrypt (`run_oneKey`). The list of calls is tested in the specification on plays with eight keys; no play uses this memo. The other three games concern liveness and leakage, and the eight-key wallet loses two of them and meets the third by assumption. The same is expected of this wallet.

### A variant on eight samples

The wallet can rest on the instance of Module-LWE that protects an ML-DSA-87 key, however many addresses it issues. Each row of an address gets an error of the shape $`\rho\mathbf{e}_0-\varepsilon\mathbf{s}+e'`$, as if it were a noisy combination of the rows of one public key, and a reduction can then make all addresses from that key. The [*eight-sample set*](lwe-diversified-addresses.md) D87 is built in this way, and Lemmas 10 to 15 below are from its page. A sender shows eight samples of a one-time secret, so one assumption covers addresses and ciphertexts alike.

**Assumption M.** Let $`R_q=\mathbb{Z}_q[\zeta]/(\zeta^{256}+1)`$ with $q=8380417$. For uniform $Y\in R_q^{7\times 8}$, and $\mathbf{r},\mathbf{e}$ with coefficients uniform on $`\{-2,\ldots,2\}`$, it is hard to tell $(Y,\mathbf{r}Y+\mathbf{e})$ from uniform. We write $\mathrm{Adv}^M$ for the advantage.

This is ML-DSA-87's key instance (FIPS 204) with the whole vector given, where a standard public key shows only its high bits. Its block size is 863. Theorem 7 of the KEM's page applies the same idea at the original parameters, for no extra bytes, but starts from an instance with block size 350.

We put the distributions, samplers, rounding and decoder of D87 (Section B of its page) into the KEM, and bind its oracles to a hash of the new parameters. The vectors $\mathbf{b}$, $\mathbf{u}$ and $v$ keep 11, 10 and 4 bits per coefficient. Every trial now computes an error from the key, at an index that a sender chose, so the rules on constant time cover that step too. The *eight-sample memo* has $\mathsf{par}=\langle 10,78,2,74\rangle$ and entries of 82 words, at most 399 to a memo. A chain uses either this memo or the one-key memo, from genesis. The times are from the pages of the KEM and of the set. [We compute](../../code/delivery/one-key-kem-wallets/costs.out) the sizes, and evaluate the bounds with all counts at $N=2^{64}$, $\nu=8$, $m=1$ and $Q_T=N^2$.

| | One-key memo | Eight-sample memo |
|-|-|-|
| Payment, bytes | 2,272 | 3,072 |
| Address, bytes | 1,664 | 2,592 |
| Reads, MB per day | 1,965 | 2,656 |
| One trial of the KEM with AVX2, ms | 0.115 | 0.41 |
| Factor on the lattice advantage | $2^{65}$, with many samples | $2^{128}$ |
| Other terms at $Q=0$, fixed or adaptive owners | $2^{-124}$ or $2^{-63}$ | $2^{-63}$ or $2^{-35}$ |
| Failed delivery at $Q=2^{64}$, eight known keys or chosen keys | $2^{-125}$ or $2^{-65}$ | $2^{-97}$ or $2^{-37}$ |

The counts are those of Section 1 of the KEM's page. Errors are now made from the key, so the proofs set aside *bad keys*, of probability at most $\mathsf{bk}=2^{-128.2}$ (Lemma 13). Apart from them, and with exact sampling, decryption fails with mean probability at most $\delta=2^{-227}$, which [we compute](../../code/delivery/lwe-diversified-addresses/failure_eight_sample.out) from Lemma 15. The sampler's error is $2^{-170}$ for each address.

**Theorem B (eight samples; sketch).** Let the hashes be random oracles, queried classically. Let $n_W,D,n_C\le N\le 2^{64}$ and $Q,Q_T\le 2^{128}$. Then the KEM's Theorem 3 and Corollary 4 hold on D87 with

```math
\begin{aligned}\Lambda_{87}={}&(30.2D+n_W+Dn_1)\,\mathrm{Adv}^M+(Q_1+n_C)D^{*}\delta+2n_W\mathsf{bk}+2^{-135.6}D+2^{-116}\sqrt{N}\\&+(Q+n_C)\,m\,2^{-247}+\big((Q+n_W)n_W+Q_T+2(Q_1+D)\nu\big)2^{-256}+\text{tiny}\end{aligned}
```

for $\Lambda$, by reductions that take an estimated $2^{36}$ more operations, and its Theorem 5(a) and (b) hold unchanged. The three bounds of Theorem 5(c) become $`\Lambda_{87}`$ without its first term, $n_W(\mathsf{bk}+Q^2\delta/2+Q2^{-255})+Q2^{-170}$, and $(Q+1)^3\delta/6+Q(\mathsf{bk}+2^{-170})+Q^22^{-255}$. Of our own results, Lemma 1 holds unchanged for the eight-sample memo, Lemma 2 with these bounds and its own extra term, and Theorem 4 with $`\Lambda_{87}`$ and $m\le 399$.

*Proof sketch.* We follow Appendix A of the KEM's page. D87 reads its uniform values from 512-bit *blocks* without rejection, which raises the probability of an event on up to 1,010 blocks by a factor of at most $1+2^{-110}$ (Lemma 12). In its *ideal distributions* the values are uniform and the Gaussians exact.

*One point.* Two sender secrets differ by some $\mathbf{f}\ne 0$ with coefficients in $[-4,4]$, and give the same $\mathbf{u}$ only if $\mathbf{f}A$ is small. By the proof of Lemma 14 this has probability below $2^{-11956}$ over $A$. There are fewer than $2^{5681}$ differences and $2^{385}$ matrices, and no $\mathbf{r}$ has probability above $2^{-4160}$. So the KEM's Lemma 1 holds with room to spare, and with it Theorem 5(a) and (b) and our Lemma 1.

*The KEM's Theorem 3.* Steps 1 and 2 are unchanged. After the overwriting of step 3, give the values of $S,E,X$ for wallets and issued addresses their ideal distributions, at a cost of $2^{-139.6}D+2^{-85.5}$ (Lemma 12), and only then draw ahead for the $`D^{*}`$ slots. Step 4 adds $n_W\mathsf{bk}$ and uses Lemma 15. Its computed bound is $2^{-227.4}$, which leaves room for the biased blocks. Step 5 is Theorem 3 of the set's page, at a cost of $(30.2D+n_W)\mathrm{Adv}^M+n_W\mathsf{bk}+2^{-135.7}D$. By Lemma 10 it leaves the matrix $Y$ that senders use uniform and independent of $\mathbf{b}$. Step 6 gives the challenges ideal randomness, at $2^{-88}$. Step 7 orders the hybrids by address and then by use, and plants the $Y$ of Assumption M by drawing $\mathbf{b}$ and solving for the address's dither, at $Dn_1\mathrm{Adv}^M$. Step 8 returns $X$ to uniform bytes, at $2^{-85.5}$. The three terms for blocks are given at $N=2^{64}$. They sum to less than $2^{-84}$ and grow as $\sqrt{N}$.

*Senders who know the keys* can read the strings of $E$, so we couple each call of the sampler with an exact one when it is first read, at $2^{-170}$ each. Lemma 15 holds for either form of $e'$. The KEM's count then applies to good keys, and each wallet or chosen key adds $\mathsf{bk}$. Our Theorem 4 uses only the KEM's game, with the remark after its Theorem 3, and the bounds on $\mathbf{u}$. ∎

At the counts of the table, the lattice term gives out first. The rough model in Section 4 of the KEM's page takes an advantage to be running time divided by the core-SVP cost, here $2^{252}$. With one step for each of the $Q_T=2^{128}$ calls to Dec, the first term of $`\Lambda_{87}`$ [starts](../../code/delivery/one-key-kem-wallets/costs.out) near $2^{4}$, so the bound is vacuous there, while the one-key memo's lattice terms start near $2^{-44}$. At counts of $2^{40}$, with $Q_T=2^{80}$, the term starts near $2^{-92}$. At the table's counts but without challenges, it starts near $2^{-55}$.

A bound for quantum queries, like the KEM's Theorem 6, is an open problem for this set.

## The light wallet: standard ML-KEM is enough

[The light wallet](../wallets/seed-chain-payment-recovery.md) gives each address its own ML-KEM key and a random 56-bit index. The address also holds 32 short random *labels*, each with a key and a masked copy of the index. A first payment shows one label, its masked index and a tag under its key. From the label and $\mathsf{ik}$ the payee recomputes that key and mask, so it learns which ML-KEM key to use before it decrypts anything. The payment opens a *channel* with a shared key, and later payments carry a tag under that key in place of a ciphertext.

The labels are why reuse shows. Two payers of one address pick the same label with probability 1/32, and among seven payers a repeat is about as likely as not.

This wallet asks the most of the ledger. An approval must [bind a prefix of the chain and its transactions](../wallets/paying-once.md), which adds 133 hash calls per group to a circuit that has 290, apart from its much larger check for past spends. Every approval in the account's life must pass the wallet's checks. Its private reads assume key-dependent Ring-LWE, and someone has to prove its list of tags correct.

The table's 25 MB per day are for reads checked by two servers, as in the channel wallet. With the one-server read in Section 6 of the wallet's page, a day takes 15 MB. If nobody proves the list, checking it takes 290 MB more.

Its page proves, under its assumptions, that payments are found. It also proves, with a classical random oracle and an anonymous KEM, that the memos of wallets with honest hosts add little to what the ledger shows, as long as few first payments, counted over all addresses, go to an address that was sent one before, by another payer or by the same wallet, and far fewer than $2^{24}$ pairs of payments, counted over all accounts and the whole run, come from one account within about an hour. The bound is vacuous by nine payers of one address, or 32 addresses with two payers each. Privacy of the changed ledger is open. But copies of a wallet may pay one debt twice, a second payment to an address waits 11–18 blocks, a restore reads 5 GB per year of the wallet's age, and junk payments can raise its work without bound.

**Would the diversified KEM help?** Not while the labels stay, since they already name the key. We could drop them, and let a first payment carry $(\mathsf{ct},x)$ as in the one-key memo. Its $\mathsf{ad}$ would hash its own group's descriptor, its seed would be $`\mu=F_{\mathsf{ovk}}(\mathsf{ad},\mathsf{fp},\psi)`$ for the note's nonce $\psi$, and the channel key would be $H(G(\mu,\mathsf{ad},j),g,h)$. We conjecture that Theorems 1, 2 and 4 of the light wallet's page carry over: unless decryption fails the payee recovers that key, and the rest of their arguments use no label. This should hide reuse. But the wallet would have to download and try every first payment, whose ciphertexts alone come to 274 MB per day, and it would no longer be light.

**A light account must refuse co-funding.** Before it approves a later payment, the device wants evidence that the payee has the channel key. It asks for a mined transaction that holds both a payment on the channel and one of the account's own *nullifiers*, the marks that its spends leave. It infers that a device of the account checked that payment. Our rules for [bundles funded by several accounts](../wallets/co-funded-bundles.md) would spoil this inference, since there a device does not see every output. A malicious host could put the account's nullifier beside an unchecked payment, and present that as evidence. Later payments would then be approved and mined, but never found.

The account's key does not record the wallet's type, so the name under which an account is enrolled must include it, from genesis. Devices then refuse co-funding and other memo formats for a light account, and refuse light memos and addresses for any other. The user checks the type. This enforces the light wallet's hypothesis H1.

## The channel wallet: a tag that names its own address

The channel wallet, in Appendix A of [the specification](../systems/recursive-design-specification.md), also gives each address its own ML-KEM key $\mathsf{ek}$. A first payment opens a channel with a ciphertext and the *first tag* $`\mathsf{tag}_0=H(\mathsf{ek})`$, and later payments carry tags derived from the channel key and a counter. Servers publish eight bytes of every first tag, in a list that all wallets download. A wallet that sees one of its own fetches the payment by a private read.

To recognize its tags, the wallet must be able to enumerate its addresses. So it numbers them, up to $2^{20}$, and records the counter in *posts*, encrypted backups on chain. It may run only 64 addresses ahead of its last post. An account without funds cannot post, and two copies of a wallet issue the same addresses.

With the diversified KEM, the wallet could avoid the enumeration by trying every first payment, again at 274 MB per day. Instead we keep ML-KEM and let the tag say which address to derive. The device draws a 96-bit index $a$ by applying $`F_{\mathsf{ik}}`$ to a random value from the host, and derives the address from $a$ as before. With $\eta$ the first eight bytes of $H(\mathsf{ek})$, and hashes truncated as shown, the first tag becomes

```math
\mathsf{tag}_0=\underbrace{a}_{12\text{ bytes}}\ \Vert\ \underbrace{F_{\mathsf{ik}}(a,\eta)}_{\text{the check, }4\text{ bytes}}\ \Vert\ \underbrace{H(\mathsf{ek})}_{16\text{ bytes}}.
```

The wallet's rules change as follows.

1. The address and its fingerprint gain the tag's first 16 bytes. The payer's device computes the other 16 from $\mathsf{ek}$.
2. The list shows the first 24 bytes, which are $a$, the check and $\eta$. It does so for every entry with a ciphertext, even if the tag has appeared before.
3. The wallet tests the check on each listed tag, at one hash per account. For each index that passes it derives $\mathsf{ek}$, once per sync, and asks for the payment only if $\eta$ matches too. It pads the number of derivations and runs them on a fixed schedule.
4. If the server proves that the whole tag is absent, the wallet drops it for that sync and that epoch of the chain, and does not count this as a failure.
5. Posts record each channel's index, hold no address counter, and are made only at random times. A full scan recognizes tags by the same check.

The check covers $\eta$ to stop a cheap flood. A malicious shop that knows a victim's address could copy its index and check into the shop's own addresses, so that every new customer sets off the victim's wallet at no cost to the shop. But the customer's device hashes the shop's $\mathsf{ek}$, and the check fails. Finding another key with the same $\eta$ takes about $2^{64}$ tries, divided by the number of targets, or the square root of that in quantum queries, just as for the eight listed bytes of the old tag.

**Proposition 3 (random first tags).**

- (a) Let a payer's device approve a first payment to a fingerprint that the payee's device showed, and let it be mined. If the servers' tables are correct, the padding suffices and no hashes collide, then the payee's wallet asks for that payment, knowing only $\mathsf{ik}$.
- (b) Let honest hosts supply fresh randomness for $D$ addresses, at most $D_1$ per account, on any number of copies. To an attacker without the accounts' keys, the addresses, each with its first tag, look independent, up to PRF advantages and $`DD_1\,2^{-96}`$. With hashes as random oracles, a first tag looks uniform to such an attacker who does not hold its address.
- (c) A tag made without an account's $\mathsf{ik}$, on a pair $(a,\eta)$ that belongs to none of its addresses and to no tag that it has tested, passes its check with probability $2^{-32}$, up to a PRF advantage.

*Proof.* (a) The fingerprint fixes the address, from which the payer's device rebuilt the tag and the ciphertext. The device also checks that a bundle's tags are distinct, so the entry has its own row in the tables and is listed. The payee recomputes the same check and the same $H(\mathsf{ek})$.

(b) Replace $`F_{\mathsf{vr}}`$ and then $`F_{\mathsf{ik}}`$ by random functions. Indices are now uniform, and two in one account agree with probability at most $`DD_1\,2^{-96}`$. Otherwise the checks, the seeds of the ML-KEM keys and the secrets behind each $\mathsf{pk}$ are values at distinct points. In particular the first 16 bytes of a tag are uniform. The rest is a hash of a key that the attacker has not seen, as in the old tag.

(c) The check is a PRF value at a new point. ∎

Part (a) stops at the request. To prove that the wallet goes on to read and credit the payment is an open problem, as it is with numbered addresses. By (c), chance alone makes a wallet with eight accounts derive about 0.12 needless keys per year. A repeated index gives two payers the same address, which links them but loses no funds. Whoever keeps the registry that maps handles to addresses holds every address in it, and can spot the first payments to each, unless its rows are indexed and masked by hashes of the handle, as in [the recursive wallet](../wallets/stateful-light-wallet.md).

The price is 16 more bytes per first payment in the list, or 2.8 MB per day. That takes the wallet's daily reads from 18–53 MB to 21–56, and a year's catching up from 2.0 GB to 3.0. The cost grows linearly with traffic, and short of a full scan the list is now the only way to find every first payment, since a wallet cannot look up tags that it has forgotten. So this is a step away from [finding payments without a scan](../../goals.md#r28).

One rule is still open. If more tags pass than the padding allows, the sync stalls, and posts and payments stall with it. Anyone who knows enough of a wallet's tags can cause this by paying to put copies on chain, and a holder of $\mathsf{ik}$ can make new ones without limit. [Qian et al.](https://eprint.iacr.org/2026/2037) study related questions for Bitcoin's silent payments: what many addresses cost a scanner, and how much work a payer can force on it.

The new tag needs a format number of its own, used by all channel wallets from genesis, because a later switch would strand numbered addresses. It removes only the address counter. The wallet keeps a counter for each channel, and a post has room for at most 8,191 of them. It also still reacts to its own tags by fetching them, and is still exposed to lying servers.

## Appendix. Simulating the one-key memo

For the eight-key memo, privacy is Theorem MS in Appendix G of [the specification](../systems/recursive-design-specification.md). In ten hops it replaces the wallets' memos by those of a simulator, which knows only a stated leak. Three of the hops deal with ML-KEM. The game in Theorem 3 of [the KEM's page](diversified-kem.md) does their work in one step, by making addresses, ciphertexts and shared keys uniform all at once. It also relieves the simulator of tracking which addresses share a key, and that is what makes them unlinkable.

**The game.** We take the game of Theorem MS, where its terms are defined exactly. The adversary declares what it will be shown of each key, address and payment as that is made.

- A key is *open* if it is shown or derived from open keys, and *closed* otherwise. A *plan*, a payment laid out for approval, is closed if its randomness is hidden.
- A pair $(j,\mathsf{pk})$ is *held* if, roughly, the adversary knows that address.
- An entry is *open* if the adversary can derive its key or wrote its address. Otherwise it is *told* if the adversary knows $r$, and *shut* if not. The ciphertexts of told and shut entries, and of fillers in closed plans, are *made*.
- The game ends at *Stray*, the event that an honest plan's descriptor or output commitment appears on chain in another transaction.

Here the chain uses only the one-key memo, and wallets run full trials. An entry's randomness is the KEM's 247-bit seed $\mu$, and by its ciphertext we mean the KEM's whole output $(\mathsf{ct},x)$. Any string of the right length is accepted as a public key. The KEM's comparison replaces both ML-KEM's test of validity and the test that an index belongs to a key, and the assumptions on ML-KEM are dropped. A throwaway $\mathsf{ik}$ is closed if $\mathsf{chg}$ is. Since $\mathsf{ad}$ depends on $`A_{c-1}`$, the leak also gives that word for each plan with an open entry.

**The simulator** changes under each closed $\mathsf{ik}$, where it now has no KEM keys. Call an address's *name* $(j,g)$ held if some pair $(j,\mathsf{pk})$ on it is. Each held name gets uniform $(g,\mathbf{b})$, and made ciphertexts are uniform. Any other ciphertext is read as in the KEM's Ideal game: the simulator searches the log of oracle queries for a seed that encrypts to it under a held name, and refuses it unless it names a held pair. This log, which includes the simulator's own queries, is a further input.

**The counts.** Let $q$ count all oracle queries, honest ones too, $n_C$ the entries and fillers, and $n_W$ the closed keys $\mathsf{ik}$, throwaway ones too. From Theorem MS we take the multi-user PRF advantage $`\mu^{*}`$, the number $R$ of trials (now with one key per account), $p=2^{-256}$ and $`u=4\,\mathrm{PRF}+p`$. All counts are at most $2^{64}$, apart from $q$, which may reach $2^{128}$. Let $\Lambda$ be the bound in the KEM's Theorem 3, with $Q=Q_1=q$, $Q_T=R$ and no context word $w$. In $\Lambda$, and in the term beside it in hop 3′ below, $q$ may leave out the queries made inside calls to the KEM's game. At most $m=574$ ciphertexts under closed keys $\mathsf{ovk}$ share one $\mathsf{ad}$. Such an account has an honest host, hop 1 makes the last descriptor of each of its plans new, and a memo has at most $2^{15}$ words. At most $\nu=8$ addresses share an index, except with probability $2^{-400}$.

**Theorem 4 (memo simulation with one key; sketch).** Let the adversary be classical and the KEM's hashes be random oracles. Then the bound of Theorem MS holds for the one-key memo, with three changes:

- it has one more term $`\mu^{*}`$;
- in hop 1, the term in $\varepsilon_s$, for repeated ciphertexts, becomes $`(q+n_C)\,m\,2^{-247}+(n_C+R)^2p+\text{tiny}`$;
- hops 3 to 5 become one hop 3′, with the term $`\Lambda+((q+n_W)n_W+R)\,p+2^{-400}`$.

*Proof sketch.* We follow the hops of Theorem MS.

*Hop 1* replaces the key derivations by random functions, so that $\mathsf{sd}$, $g$, $\tau$, $j$ and $\mu$ are uniform at each input. Except with the stated probability, distinct inputs under a closed $\mathsf{ovk}$ give distinct pairs $(\mu,\mathsf{ad})$ that have not been queried. Encryption then has fresh randomness, and by the KEM's Lemma 1 each $h$ is new, even under a malicious address. *Hop 2*, which handles what the payer rereads, uses nothing of the KEM but $h$.

*Hop 3′* plays the KEM's game. The remark after its Theorem 3 admits our variant, in which $\mathsf{sd}$ is as hard to guess as the KEM's own key and the shared key is $G(\mu,\mathsf{ad},j)$. The reduction calls New for each account or own payee, Issue for each new index, and Dec for each trial. It calls Chal when a shut or told entry is first built, and reuses the answer when the entry is rebuilt or approved. It encrypts open entries itself. It refuses indices that were never issued, which the real wallet accepts only in the events bounded by steps 1 and 2 of that theorem's proof; this is the term beside $\Lambda$.

In the Ideal game a made ciphertext is uniform. Its first component has 11,264 bits, and Enc can give that component fewer than $2^{1152}$ values, so it is a possible output with probability below $2^{1152-11264}$. It is therefore refused, except by its payee and beside its own $\mathsf{ad}$.

*Hop 6.* Now $K$ is uniform, and so are $k$, the masked position and words 1 and 3. The masked index $x$ already is. A made ciphertext beside another commitment unmasks a fresh $r$, and is refused.

*Hop 7* refuses every other ciphertext, valid or not, that names a pair which is not held, at a cost of $u$ per trial. So nothing reads $(g,\mathbf{b})$ at names that are not held. *Hops 8 to 10* do not touch the KEM, and their reductions keep the log of queries.

Keys are replaced in the order $\mathsf{vr}$; then $\mathsf{ik}$, $\mathsf{ovk}$ and $\mathsf{chg}$; then the own payees' keys (the extra $`\mu^{*}`$) and $\mu$; then $K$, $k$, $r$, $\tau$ and $\mathsf{hr}$. The seed $\mu$ depends on $\mathsf{hr}$ through $\mathsf{fp}$, but only as the input of a function that is already random, so there is no cycle. ∎

**Unlinkable addresses.** Take accounts with closed $\mathsf{ik}$ and $\mathsf{ovk}$ that make no plans, and of which the adversary is shown only addresses and fingerprints, with distinct indices. Let it learn whether an *address* was credited, but not which wallet was, since that would show the owner. The simulator uses an address's owner only to say who is credited. So until Stray, two assignments of the addresses to these accounts differ by at most twice the bound, at counts that cover both, plus PRF advantages for the secrets behind each $\mathsf{pk}$.

Addresses can still be linked by a holder of $\mathsf{ik}$, by whoever proves a spend's authorization, through two inputs of one bundle, and through a wallet's reactions and timing. A malicious address can mark the entries that pay it.

**The size of the bound.** With $2^{64}$ keys, addresses and entries, and each address's owner chosen adaptively, the statistical terms of $\Lambda$ are about $2^{-63}$, plus $2^{-127}$ per query. Its lattice terms lose factors that grow with the counts, in which own payees are included. Hops 2 and 6 to 8 keep their terms in $R$ from Theorem MS. The largest statistical one, $`R\,2^{-120}`$ in hop 8, is $2^{-56}$ at $2^{64}$ trials, which $2^{32}$ keys reach by trying $2^{32}$ entries each. Hop 1 also keeps its terms for repeated indices. These grow with payments as well as issued addresses, since every plan draws an index for its change and another for each own payee. For $D$ indices of all kinds, at most $D_1$ per account, the statistical part is at most $`DD_1\,2^{-120}`$. For a single account, this is $2^{-40}$ at $2^{40}$ indices and vacuous from $2^{60}$.

**Co-funding** is not covered here, and Theorem S of [its own page](../wallets/co-funded-bundles.md) is for the eight-key memo. With the one-key memo every party must add randomness to the last descriptor, even if there are only two, since a repeated $\mathsf{ad}$ would break the bound on $m$.
