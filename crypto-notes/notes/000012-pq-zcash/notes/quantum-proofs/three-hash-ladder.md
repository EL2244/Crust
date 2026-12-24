# A ladder of three hashes keeps each proof's oracle out of its circuit

A hash-based payment proof uses hashing in two roles. Its circuit evaluates a hash, to open commitments and climb the note tree. Its own Merkle trees and challenges also come from a hash, which the security proof treats as a random oracle. When one function plays both roles the model is awkward, because a random oracle has no circuit. What does it cost to give each role its own function?

We try this on [the sealed-cell design](../systems/sealed-cell-design.md), one of our experimental ledgers, with separate proofs for value and spend authority. It is our *base*, and it uses BLAKE3 in both roles. There a wallet makes a *value proof* for each *cell* of two inputs and two outputs, and an *authority proof* that checks the transaction's signatures. Above these we put a single block proof that verifies them all. That gives three roles, and we arrange three hashes as a ladder:

| Hash | Its job | The circuits that evaluate it |
|-|-|-|
| $G$ = SHA-256 | Oracle of the block proof | None |
| $O$ = BLAKE3 | Oracle of the wallet proofs | The block proof's |
| $h$ = SHAKE256 | Notes, nullifiers and signature checks | The wallet proofs' |

Consider a validator that checks each wallet proof itself. A reduction can now replace all of BLAKE3 by a random function, and honest provers still work, since their circuits never mention it. From the queries, the reduction reads a witness for every accepted proof. If value was created, those witnesses yield a SHAKE256 collision. So supply integrity follows from one random oracle and collision resistance, against quantum attackers too, provided that the proof system's rounds are sound and its circuits correct. In the quantum case the reduction runs on quantum RAM.

In [our prototype](../../code/quantum-proofs/three-hash-ladder/), the value proof grows from 43 kB to 48 kB, and takes 45 ms to prove, against 34. The gain is smaller once validators rely on the block proof. Its circuit evaluates BLAKE3, so the argument then takes two steps in two different models.

## 0. Results

The two lower rungs are *hash form K* of [the standard-parts design](../systems/standard-parts-design.md), K for Keccak, and we keep that name. **PK** is the base's value proof P moved to SHAKE256, and **AK** is an authority proof that checks $r\le16$ ML-DSA-87 signatures.

For validators that check every wallet proof, Theorem 2 gives supply integrity at 127.3 classical and 65.5 quantum bits, and Theorem 4 reduces spend authority, for accounts without transparent keys, to the unforgeability of ML-DSA. Bits on this page are $\log_2$ of the number of queries at which a bound reaches 1, in the oracle model. They take a round error of $2^{-132}$, which bounds the chance that one try at any round's challenge lets a false claim through. For the formats below that error rests on our own analysis of [a seeded test](../short-proofs/seeded-polynomial-pin.md), and PK reaches it without that test at 55.5 kB (Section 3). Theorem 3 shows that PK is zero knowledge, by programming the oracle. Corollary 5 treats the block proof, and Lemma 6 shows that, with only three hashes, the signature scheme decides the ladder's bottom rung.

These are the [sizes](../../code/quantum-proofs/three-hash-ladder/sizes.out) and median [times](../../code/quantum-proofs/three-hash-ladder/proof_times.out) of the prototype, on one core of a Xeon 8375C. The verifier's BLAKE3 compressions matter because the block proof must repeat them in its circuit. Keys of class F are those of FIPS 204, each with its own matrix. Keys of class S depart from the standard by sharing one matrix seed.

| Proof | Size (kB) | Verifier's compressions | Proving time |
|-|-:|-:|-:|
| P, the base's value proof | 42.9 | 1,093 | 34 ms |
| PK | 47.7 | 1,223 | 45 ms |
| AK, class F, $r=2$ | 79.2 | 1,846 | 0.46 s |
| AK, class F, $r=4$ | 93.5 | 2,168 | 0.80 s |
| AK, class S, $r=2$ | 63.7 | 1,527 | 0.21 s |
| AK, class S, $r=4$ | 71.8 | 1,711 | 0.32 s |

The block proof of Corollary 5 [takes](../../code/quantum-proofs/three-hash-ladder/seal_times.out) all of these. For 512 payments it has 160 kB and costs 15 ms per payment with PK alone, which is about 1% more bytes and 9% more work than with P. With PK and one of the four formats of AK it has 179 to 184 kB, and costs 39 to 49 ms per payment.

## 1. The construction

We give the changes to the base's specification, its Appendix A, and keep its names. Transaction layout, the KEM and the nullifier trie stay as they are. Words have 64 bits.

### The proof system

We keep the base's interactive oracle proof (IOP), which works over binary fields. The prover lays out its computation as a table, encodes each row with a Reed–Solomon code, and commits to the result with a Merkle tree. A *format* is a circuit together with the parameters of its proof.

The leaves of that first tree will matter. A leaf holds a vector $u$, made of one word from each encoded row (the *row entries*) and three words from an encoded random mask (the *mask entry*). It is hashed as

```math
s\ \Vert\ (u+T's)\ \Vert\ \text{index},
```

where $s$ is a fresh salt of eight words and $T'$ is a random Hankel matrix, sent in the first message. Every leaf of a proof fits in one BLAKE3 chunk of 128 words, so it is absorbed in a single chain of compressions, eight words at a time. We call the chaining values between them *links*.

### Five rules

**L1 (the ladder).** No wallet circuit contains a round of $O$ or $G$, and the block proof's circuit contains no round of $G$.

**L2 (other oracles).** The base's key derivations and mask expansions (its functions H2, F and Ex, its own G, which is not our $G$, and the constants $\alpha$ of its commitment) move from Keccak to personalized BLAKE2b-512. Its privacy proof and its Theorem M(c, d) treat them as oracles that no circuit evaluates, and our circuits evaluate Keccak. So the whole design runs four hashes, three of them on the ladder.

**L3 (formats).** There are finitely many formats. Their BLAKE3 keys are derived from a tag and the circuit digest, and set-up refuses a table of formats in which two keys are equal. The matrix seed $\rho_0$ of class S is the 32-byte BLAKE3 digest of a fixed tag. It is derived first, since the circuits of that class depend on it.

**L4 (leaves).** The number $w=(\text{rows}+11)\bmod 8$ is positive. The last block of a leaf then holds $w$ words of $u+T's$ beside the index, which makes it hard to guess.

**L5 (outputs).** Every value that the verifier reads from $O$, whether a digest, challenge, index, seed or derived key, is cut from the first 32 bytes of one call's output. Further words come from further values of BLAKE3's output counter.

BLAKE3 offers 64 bytes per counter value, but the model of Section 2 gives each call one 32-byte value, and L5 keeps the verifier inside that model. Calls that expand a prover's secret seed are exempt. The rule [adds](../../code/quantum-proofs/three-hash-ladder/sizes.out) 12 compressions to PK's verifier, and 15 to 41 to AK's.

### The relations

Wherever a relation of the base calls BLAKE3 under the key named $g$, ours calls $H_g$. This pads its input $x$ with zeros to 128 bytes, appends a 7-byte tag that encodes the network, $g$ and the length of $x$, and returns 32 bytes of SHAKE256. That takes one Keccak-f[1600] permutation. A longer input is padded with zeros so that its tag, too, closes a block of the sponge. The commitment $`\mathrm{Com}_g`$ is the base's, built on $H_g$.

A nullifier commits to its note's leaf $\mathrm{lam}$ (the base's $\lambda$) in the note tree, under a mask derived from three secrets:

```math
\mathrm{nf}=\mathrm{Com}_{\mathrm{nf}}\big(\mathrm{lam};\ f_0(\mathrm{nk}';\mathrm{lam})\oplus f_1(\mathrm{rcm}';\mathrm{lam})\oplus f_2(\mathrm{bl}';\mathrm{lam})\big).
```

The secrets come from the nullifier key, the note's randomness and the address's blinding value. The function $f_j(\mathrm{ka};\mathrm{lam})$ is $`H_{(\mathrm{kn},j)}(\mathrm{ka}\Vert\mathrm{lam})`$, read to 96 bytes.

Four digests fit in one permutation, so the note tree becomes 4-ary, with 24 levels. The digest $d$ of a cell's public values hashes 33 words in two permutations, with the bits that mark a transaction's first and last cell in its tag.

PK proves the base's relation P on these functions. Its public input is $d$ and the circuit's identifier, without the base's statement hash St. It takes 82 permutations, 48 of them for the two paths in the note tree.

AK is the relation in Section 1 of [the flat authority proof](../signing/flat-authority-proof.md), on $H_g$, with [the check of a standard ML-DSA signature](../keys/stock-signer-authorization.md). Both proofs open each cell's commitment $\mathrm{rk}$ to its spending policies, and AK shows that the policies are met. Its public digest is called $b$. Extra subprotocols of the IOP, the [bit](../keys/stock-signer-authorization.md) and [product](../signing/product-lane-signature-proof.md) *lanes*, handle ML-DSA's arithmetic. Neither PK nor AK has the trapdoor branch that the base's simulator uses (Section 2).

### Keccak in the table

The table is made of identical blocks of $2^{14}$ bits, each of which holds one BLAKE3 compression in the base. Ours holds six Keccak rounds in 184 words: seven states $a^0,\ldots,a^6$, a control word and an adder. A round is affine in the bits except for its $\chi$ step. With $\beta=\pi\rho\theta(a^i)$ and round constant $`\mathrm{rc}_i`$, each bit of the next state takes one constraint,

```math
\beta_{x+1}\,\beta_{x+2}=a^{i+1}_x+\beta_x+\beta_{x+2}+\mathrm{rc}_i.
```

The control word holds seven bits for each round, and $`\mathrm{rc}_i`$ puts bit $k$ of them at bit $2^k-1$ of the first lane, where Keccak's constants have their nonzero bits. The base's *wiring* constraints are equations between words, read as elements of $\mathrm{GF}(2^{64})$ or, three at a time, of its cubic extension. A constant enters them as a multiple of the public word 1. We use three kinds.

- *Permutation.* Four blocks in a row have their control words fixed to the constants of rounds 0–5, 6–11, 12–17 and 18–23. The state $a^0$ of each block after the first equals $a^6$ of the one before.
- *Sponge.* Let $s$ be the output of the previous permutation, or zero for the first. The eight capacity words of the input equal those of $s$. The other 17 are those of $s$ plus the message words, then zeros, and in the last word of the last permutation the tag and the padding byte.
- *Selection.* A level of the note tree hashes four children $m_0,\ldots,m_3$. Words $b_0,b_1,c$ satisfy $b_i^2=b_i$ and $c=b_0b_1$. With the weights $1+b_0+b_1+c$, $b_0+c$, $b_1+c$ and $c$, the weighted sum of the children equals the current value. This takes two dot products, one for the first three words and one for the fourth.

**Lemma 0 (the Keccak block).** In a table that satisfies these constraints, four wired blocks compute Keccak-f[1600], a wired sponge computes $H_g$, and a level's current value is the child $`m_{b_0+2b_1}`$. The IOP keeps its round errors, honest-verifier zero knowledge and witness indistinguishability.

*Proof.* Since $(\neg v)v'=v'+vv'$, the constraint on bits is $\chi$ followed by $\iota$, with the constant that the control word names. So each block applies its six rounds, and the links compose the 24 in order. By induction over the permutations, the inputs are those of SHAKE256 on the padded message with its tag. In a field, $b^2=b$ forces $b\in\{0,1\}$, and then exactly the weight with index $b_0+2b_1$ is 1.

The base's soundness formula and its lemma on 8-round hiding (its Sections B.13 and C.2) hold for any block matrices over $`\mathbb{F}_2`$ and any wiring of the base's form. Our constraints on bits have that homogeneous form, and all constants are in the wiring. ∎

## 2. Security

### The model

The oracle $O$ is BLAKE3's compression function, taken as one random function of the chaining value, block, counter, length and flags. The proofs call BLAKE3 under public keys and counters, and [we assume that such calls act as a random oracle](../systems/hash-modes.md). Calls with the ROOT flag that differ only in the counter count as one input. Its value is the list of their 32-byte outputs, and its *digest* is the first. The calls that derive $\rho_0$ and the keys are made first, and all other values are independent of them. Only the figures for provers with a seed use more: for calls under a prover's secret seed we take all 64 bytes as uniform.

A run has at most $T$ quantum queries and $C$ classical ones, as in Section E of [the proof for many blocks](../recursion/flat-block-seal.md). Honest parties' work counts in $C$. Put $U=T+C$ and $p=2^{-256}$. Fix a set $\mathcal{F}$ of formats, and let $\nu\ge16$ bound the compressions in the trees and transcript of each. We take $2^{21}$ for PK alone, and $2^{24}$ for PK with the formats of AK in Section 0, since their trees have [at most $2^{20.8}$ and $2^{23.1}$](../../code/quantum-proofs/three-hash-ladder/sizes.out).

The soundness theorems use two hypotheses.

- **RBR (round-by-round knowledge soundness).** A challenge may have to pass a *grinding test*, a small proof of work. In each round of the IOP, a challenge passes that test and is *bad* with probability at most $\varepsilon$. From an accepted transcript with no bad challenge, an efficient extractor computes a table that satisfies the constraints. We take $\varepsilon=2^{-132}$, for which Section 3 gives the basis.
- **FC (correct circuits).** A witness of the stated relation can be read efficiently from such a table. Lemma 0 covers the hashes and the note tree. For the rest, [the prototype's tests](../../code/quantum-proofs/three-hash-ladder/README.md#tests) plant faults in each kind of wire and offer false cells, quorums, keys and signatures.

### Extraction

**Theorem 1 (knowledge soundness).** Assume L1, L3 and L5, and RBR and FC for the formats in $\mathcal{F}$. Put $e=\varepsilon+\nu p$. One measurement at the end of a run gives a witness for every accepted triple of a format in $\mathcal{F}$, a statement and a proof, except with probability

```math
E(0,C)=C\varepsilon+2C^2p+Cp
```

if $T=0$, and otherwise

```math
E(T,C)=\tfrac89(1+Up)^2U^3p+\Big(T\sqrt{2e+4e^2+3U\nu p}+\sqrt{Ce}+C\sqrt{2U\nu p}\Big)^2.
```

*Proof.* We follow Theorem 2 of [the proof for many blocks](../recursion/flat-block-seal.md). Its extractor keeps the oracle as a database of entries, using [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle to record quantum queries. It measures the database, and rebuilds each transcript by walking from digests back to their inputs. There, every input has a tag that gives its position in the proof. A single compression has no such tag, and one entry may serve at many positions, so we need a new walk.

An input has three 32-byte *slots*: the chaining value and the two halves of the block. Transcript states and roots are aligned, so a digest that is hashed fills one slot. The walk from a challenge's input $z$ looks up each digest that it meets. It takes the entry with that digest if it is unique and has the flags, length and counter that the position requires.

The walk first follows chaining values back to the call flagged CHUNK_START, whose key names the format and step. A chunk has at most 16 blocks, and the walk stops there if it has found no key of a format in $\mathcal{F}$. Otherwise it visits the earlier transcript state, the roots, BLAKE3's parent calls, the tree nodes under the key for their height, and the leaf chains, each of which must end in its own index. It decodes these leaves with $T'$, and reads all other leaves as zero.

Let $\mathrm{CL}$ be the event that two entries share a digest. Let $g_z$ be the event that the walk from $z$ gives a complete transcript up to $z$, and that the challenge there passes the grinding test and is bad. A new entry $(x,y)$ changes a walk only if the digest of $y$ is among the at most $\nu$ that the walk looks up. This gives three facts.

- (i) The event $g_x$ holds for at most a fraction $e$ of the values $y$.
- (ii) For $z\ne x$, the new entry changes $g_z$ for at most a fraction $\nu p$ of them.
- (iii) It changes neither $\mathrm{CL}$ nor any walk if it avoids four digests for each old entry (that entry's own, and its slots) and the three slots of $x$.

Classically, by (iii), query number $i$ causes $\mathrm{CL}$ or some $g_z$ with probability at most $\varepsilon+(4i-1)p$, and these sum to $E(0,C)$. The cited quantum proof, through its Lemmas 7 and 8, uses only these facts. Its collision term is unchanged, and its term for bad challenges takes $e$ for $\varepsilon$ and $\nu p$ for $p$. Outside $\mathrm{CL}$ and every $g_z$, the walk agrees with the verifier's own queries and no challenge is bad, so RBR and FC give a witness. ∎

The factor $\nu$ is costly when classical queries are many: with even one quantum query, the bound is vacuous from $C=2^{78}$, or $2^{77}$ at $\nu=2^{24}$. Fact (iii) supplies the set of outputs that Lemma H of [the block proof's theorems](../systems/seal-oracle-steps.md) must avoid, with density $q=(4U+3)p$. That lemma moves the limit to $2^{125}$.

Against classical attackers, the argument also holds with the cipher inside the compression function taken as ideal. Walks read only inputs whose IV, counter, length and flags take at most $2^{18}$ values. These fields fill 256 bits, so an inverse query lands on such an input with probability about $2^{-238}$. The quantum analogue is open.

### Supply integrity

An adversary *breaks supply integrity* if it shows a valid chain with openings of distinct unspent leaves of the note tree worth more than the pool, or of one leaf with two nullifiers, or of two leaves with one. This is the event S′ of the base's Section B.2.

**Theorem 2 (supply integrity).** Assume the hypotheses of Theorem 1 for the set that holds PK alone. Let an adversary play every party and hold every seed. On a chain whose value proofs a validator has checked, it breaks supply integrity with probability at most

```math
E(T,C+1)+\mathrm{Col}.
```

Here $\mathrm{Col}$ is the probability that a reduction, which runs the adversary once, outputs two strings with the same 32-byte SHAKE256 value.

*Proof.* Delete the authority proof, the signed block hashes, scripts and proof of work from the validity rules. This only helps the adversary, and nothing that remains needs BLAKE3's code. Evaluating $h$ or BLAKE2b takes no query.

The nullifier trie, which excludes repeated nullifiers, still uses BLAKE3 outside any circuit, so its calls are entries of the database. It fails only on a collision, which is in $\mathrm{CL}$, or on a zero digest. We add that case to $\mathrm{CL}$ by treating zero as the digest of one more entry, at the cost of one more query.

Theorem 1 now gives a witness for every value proof. The witness and the validator both hash the cell's public values to $d$, so they agree on them or give a collision. Tags are part of the input, so a collision of any $H_g$ is one of SHAKE256. The base's Lemma N, by which the note tree's leaves and their nullifiers determine each other, holds because the mask is still a function of the three secrets and $\mathrm{lam}$. Its Lemma L and Theorem S, which add up the values, apply unchanged at a fixed depth of the note tree. ∎

The theorem holds whatever hash the authority proof's circuit uses.

For figures we take a chain of 50 years at 1, 100 or 50,000 transactions per second, which has about $n=2^{31}$, $2^{37}$ or $2^{46}$ cells, and we count $2^{24}$ honest queries per cell, enough for PK, one AK and their grinding. In the classical column we value $\mathrm{Col}$ by the birthday bound, and give the adversary as many calls of SHAKE256 as queries. Beyond the adversary's own calls, the reduction hashes each extracted witness and each cell's public values once. That is 84 permutations a cell, or at most $2^{52.4}$ in all, which moves no figure. [A short script](../../code/quantum-proofs/three-hash-ladder/bits.py) evaluates the bounds on this page.

| The bound reaches | Classical queries | Quantum queries |
|-|-:|-:|
| $1$ | $2^{127.3}$ | $2^{65.5}$ |
| $1/2$ | $2^{126.8}$ | $2^{65.0}$ |
| $2^{-20}$ | $2^{112.0}$ | $2^{55.5}$ |

The load moves only the last quantum entry, to $2^{55.1}$ at the highest load. It does limit how small the quantum bound can be: honest work alone makes it $2^{-69}$, $2^{-51}$ and $2^{-24}$ at the three loads. Both effects come from the term $C\sqrt{2U\nu p}$ of $E$. Lemma H, applied as above, gives $2^{-73}$, $2^{-67}$ and $2^{-58}$ instead, and keeps all three quantum entries at every load.

The quantum column counts queries in $E$, and is set by the round error. Generic quantum collision search needs about $2^{85}$, which is 20 bits more. But the reduction must also simulate $O$. With quantum RAM, Lemma 6 of [the quantum tower theorem](tower-quantum-theorem.md) does so within a distance of $2^{-10}$, in $2^{22.2}$ to $2^{22.7}$ gates per query, against the $2^{15}$ that it charges for a real compression. Counted in gates, simulating the $2^{70}$ queries of the highest load then costs as much as $2^{78}$ compressions, which leaves 7 of the 20 bits. The distance is added to the bound, so the last row of the table needs a finer simulation. In that lemma's notation, taking $r=3\mu+68$ and $B!\ge2^{2\mu+67}$ puts it below $2^{-30}$, at about $2^{23}$ gates per query. For our inputs of 896 bits, its table has $2^{82}$ qubits for $2^{66}$ queries and $2^{87}$ at the highest load.

So the value of $\mathrm{Col}$ depends on what we count. Counted by calls of SHAKE256, it is of order $T^3p$, or $2^{-89.5}$ at $T=2^{55.5}$. Taken at the size $2^{78}$ of the highest load, it is of order $2^{-22}$, close to the last row's $2^{-20}$.

Without quantum RAM, the lemma's simulation costs as much as $2^{-1.7}U^2$ compressions. The collision search of [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847) needs no quantum RAM and takes time about $2^{102}$. The simulation passes that at $U=2^{52}$, which is below the honest work at all three loads. So without quantum RAM this reduction says nothing about SHAKE256's code.

### Zero knowledge

The base keeps BLAKE3 concrete in its privacy proof, so it uses the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): its relations accept a preimage of zero in place of a witness. Nobody generates this *simulation trapdoor*, since the target is a public constant, but whoever found one could forge proofs.

Our simulator can program $O$ instead. [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) get zero knowledge for salted Merkle trees in this way, with a whole hash as the oracle, by programming the challenges (their Lemma 7.5). Ours leaves the challenges alone and programs leaves, each a chain of compressions. It sends a tree of random digests, waits to see which leaves are opened, and only then writes those leaves into the oracle.

The IOP's masked messages end with two values $(e_0,e_2)$ and a challenge $\lambda$. The rest of the proof tests a vector $`\mathbf{f}_1`$, a random combination of the table's rows and the mask. Challenges are *good* if they let the masks work, and otherwise the prover starts a new attempt. At fixed good challenges, the messages up to $e_2$ other than $e_0$, the vector $`\mathbf{f}_1`$ and the opened row entries are jointly uniform. They determine the opened mask entries, and also

```math
e_0=\langle\mathbf{f}_1,\Omega_1\rangle+\lambda\theta+\lambda^2e_2.\tag{1}
```

Here $\Omega_1$ is a public function of the challenges up to $\lambda$, and is nonzero at a fixed position $`p^*`$. The value $\theta$ is a public function of the statement and the transcript before $e_0$. All this is Theorem 3 of [the hiding IOP](../zero-knowledge/hiding-binary-iop.md), carried to our variant by the base's lemma on 8-round hiding.

**Theorem 3 (zero knowledge of PK).** Assume L1, L4 and L5. Let provers use true randomness in $n_A$ attempts. Let the first tree have $N$ leaves of $k$ blocks, with $2\le k\le16$, and put $p_w=p(2^{-64w}+p^2)$. The distinguisher queries $O$ and chooses digests $d$ with valid witnesses, each after seeing the earlier proofs. There is a simulator that programs $O$ and runs on any digest $d$. When it replaces the honest provers, the distinguishing advantage is at most

```math
\tfrac32\,n_AN\Big(\sqrt{Up_w}+kp\sqrt{2U}\Big)+2U\sqrt{n_Ap_w+2kn_ANp^2}+n_A^2Np_w+(n_ANkp)^2.
```

*Proof.* The simulator draws $T'$, the leaf digests and the messages up to $e_2$ uniformly. It draws $`\mathbf{f}_1`$ uniformly except at $`p^*`$, where it solves (1). For each opened leaf it draws the row entries, salt and links, solves for the mask entry, and writes that chain into $O$. We reach it from the real prover in three steps.

First we reprogram the leaf chains with fresh outputs, one layer at a time. In game $j$, the first $j$ calls of every chain get fresh uniform outputs, which are written over $O$. Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) bounds the cost of reprogramming at an input drawn together with side information. To pass from game $j-1$ to game $j$, a reduction keeps the writes of the first $j-1$ layers in a table of its own, which overrides the theorem's oracle. For each chain it lets the theorem's sampler draw the salt and the first $j-1$ links along with input number $j$. It then enters the earlier calls in its table, and queries the oracle for the rest of the chain. So the link inside input number $j$ is fresh when that input is drawn. A chain's first input holds the 512-bit salt. A later input holds a uniform link and eight words of $u+T's$, or $w$ words if it is the last. On average over $T'$, the likeliest value of $w$ such words has probability at most $2^{-64w}+p^2$. So a last input is guessed with probability at most $p_w$ on average, and any other with at most $2p^2$. The matrices $T'$ are independent of $O$, so we fix them first, apply the theorem to each write with its own probability, and average by Jensen's inequality. This gives the first term.

Next we write a chain only when its leaf is opened, and so never for the other leaves. The digests are now independent and uniform, so nothing reads the salt or links of a leaf before it is opened. A query can match a last input only at the index that it contains, so it hits an input whose write is withheld at that time with probability at most $n_Ap_w+2kn_ANp^2$, on average over the matrices $T'$. The two oracles differ only at those inputs, so each of the $U$ queries moves the state by at most twice the square root of this probability, as in the proof of Lemma 12 of [the standalone wallet proof](../short-proofs/standalone-leaf-proof.md). We fix the matrices first and average by Jensen's inequality, as before. This gives the second term.

Throughout, we halt if two written inputs are equal. Two last inputs must share their index, link and $w$ words, and any other input holds a salt, or a link and eight words. So a halt has probability at most $n_A^2Np_w/2+(n_ANkp)^2/2$. Twice this gives the last two terms.

Last, we replace the messages. By now $T'$ and the leaf digests are independent of the prover's masks. Attempt by attempt, fix them, $O$ and the earlier writes. Each challenge is then a function of earlier messages, counting $`\mathbf{f}_1`$ as the message after $\lambda$ and the opened entries as the last. At fixed good challenges, the prover's view is uniform among those that satisfy (1). So is the simulator's, because $`\Omega_1[p^*]\ne0`$. Lemma 8 of the hiding IOP carries this equality to the induced challenges, with equal probability of a restart. Opened salts and links are uniform and independent on both sides. ∎

PK has $w=2$ and $N\le2^{18}$. At the highest load, with the base's eight attempts allowed for each cell, $n_A=2^{49}$. The bound is then about $2^{-88}$ at $U=2^{73}$, eight times the honest work counted above, and gives 166 quantum bits. The prototype expands its randomness from a seed with $O$. Guessing one of $n_A$ seeds of 32 bytes adds about $Un_Ap$ if all $U$ queries are classical, or $2U\sqrt{n_Ap}$ if they may all be quantum. At $U=2^{73}$ that is $2^{-134}$ or $2^{-29.5}$. This term limits the prototype to 207 classical and 102 quantum bits. With true randomness, witness indistinguishability still holds for any function $O$, within $2^{-94}$, by Theorem 4 of the hiding IOP.

AK's lanes send more messages, and we assume that they hide in the same way. One of them, the value $\tilde s$ of a constant slot in the product lane, is sent unmasked.

**Assumption (view of AK).** AK's formats meet L4 and condition E2 in Section C.8 of [the standard-parts design](../systems/standard-parts-design.md), which fixes how a prover masks, opens and aborts. For any witness and fixed good challenges, the opened indices included:

- the messages up to $e_2$ other than $e_0$ and $\tilde s$, the vector $`\mathbf{f}_1`$ and the opened row entries are jointly uniform;
- $\tilde s$ is a public function of earlier challenges, and (1) holds with $\Omega_1$ and $\theta$ as above;
- the opened mask entries are public functions of $`\mathbf{f}_1`$, the row entries and the challenges;
- each later message or tree, apart from the first tree's opened leaves, is a public function of $`\mathbf{f}_1`$ and the transcript before it.

Lemma V in that design's Section C.2 proves an equivalent statement, with lanes, for its own protocol. We assume that it carries over to AK on the Keccak block.

**Proposition (simulator for AK).** Given this assumption, Theorem 3 holds for AK, with AK's values of $N$, $k$ and $w$. (The formats of Section 0 have $N\le2^{19.6}$, $k=8$ and $w=3$.)

*Proof.* The simulator is that of Theorem 3, except that it computes $\tilde s$ from the challenges. By L1 the relation never calls $O$. The two oracle steps and the halting bound read only the format of a leaf, so they cost the same. In the last step, both views are uniform on the set where $\tilde s$ has its value and (1) holds, and the rest of the proof is the same function of the view on both sides. By E2 an attempt is abandoned on its challenges alone, so Lemma 8 of the hiding IOP applies as before. ∎

### Privacy of the ledger: a sketch

Zero knowledge hides the witness, but the nullifier is public, and its mask now comes from SHAKE256 with a key in front. Circuits evaluate Keccak, so we cannot treat this as an oracle, and we need an assumption.

**Assumption (key-first PRF).** A challenger draws $n_k$ independent uniform 32-byte keys $`\mathrm{ka}_i`$, each with a role $`j_i<3`$ that the adversary names. It answers classical queries $(i,\mathrm{lam})$ either by $`f_{j_i}(\mathrm{ka}_i;\mathrm{lam})`$ or by $n_k$ independent random functions with 96-byte outputs. The adversary, classical or quantum, runs Keccak by its code and may query $O$ and the BLAKE2b oracles. We assume that its advantage $`\mathrm{PRF}_{\mathrm{kf}}`$ is small at the running time of the whole privacy game.

We expect the privacy proof in the base's Appendix C to go through for PK and AK under our two assumptions, with these changes.

- The model takes $O$ and BLAKE2b as oracles and keeps Keccak concrete, in the KEM's games too.
- Step 4, which simulates the proofs, uses Theorem 3 and the proposition in place of the trapdoor.
- Steps 7(iii) and 7(iv) become one hop. By then the hidden $\mathrm{nk}'$, $\mathrm{rcm}'$ and $\mathrm{bl}'$ are in no message and are read only through the $f_j$. The hop makes the mask uniform for each pair of first hidden key and $\mathrm{lam}$, and the commitment then hides as before. So $`\mathrm{PRF}_{\mathrm{kf}}`$, with $n_k$ the number of keys hidden throughout, replaces that step's two PRF terms.
- Block proofs count as the adversary's own work on released wallet proofs. That work uses BLAKE3's code, so it is covered only through the *random-oracle heuristic*, the assumption that what we prove for an oracle holds for the real hash.

This would remove an awkwardness of the base. Its simulator holds the trapdoor as advice, and an attacker with that advice could mint, so its soundness and privacy cannot be stated against one class of attackers (N1 in [the tower theorem](../recursion/tower-theorem.md)). Here they could.

Beside an authority proof whose circuit evaluates BLAKE3, we cannot program $O$, and the trapdoor returns, now as a preimage of zero under $h$. With prover randomness from SHAKE256 it gives zero knowledge for any $O$, provided that a preimage exists. Theorem 2 then gains a term for finding that preimage, and the awkwardness comes back.

### Spend authority

The results of the base's Section B.3 exclude these events for an honest account: theft (A), a loss beyond what its signing device showed (B and G), use of an approval outside its window or chain (H(a, b) and P), a malleated transaction (M(a, b, e)), a burned note (R(a)) and an unapproved disclosure (T).

We need one more hypothesis, **KF**: a satisfied [signature check](../keys/stock-signer-authorization.md) yields a signature that the standard verifier accepts.

**Theorem 4 (spend authority).** Assume KF and the hypotheses of Theorem 1 for PK and AK, with RBR covering the lanes. In class S, assume RBR, FC and KF for every value of $\rho_0$. Let a validator check every wallet proof. For accounts without transparent keys, each event above, under its own hypotheses in the base, has probability at most

```math
E(T,C+1)+\mathrm{Col}+U_k(\mathrm{EUF}+3\,\mathrm{PRF})+\sum_iq_i^2\,p/2.
```

Here $\mathrm{Col}$ is the base's collision term for $h$, BLAKE2b and the header hash. Devices derive $U_k$ keys, counting those that leak later, and key $i$ signs at most $q_i$ times, counting every try. $\mathrm{EUF}$ is the advantage in forging ML-DSA-87 under chosen messages, and $\mathrm{PRF}$ bounds the pseudorandomness terms in Lemma 6 of [the page on hidden standard signatures](../signing/hidden-stock-signatures.md).

*Proof.* Devices never call $O$, so a reduction can simulate $O$ while an outside challenger signs. One measurement gives witnesses for the digests $d_i$ and $b$, and the trie is treated as in Theorem 2. Both witnesses open $`\mathrm{rk}_i`$ to the same policies, or give a collision. By Lemma I′ of [the flat authority proof](../signing/flat-authority-proof.md), AK's witness meets those policies, and by KF it does so with valid signatures. Each signature under an honest key is on an approved message, or is a forgery. Without a forgery the base's proofs apply. Otherwise we guess the key, and the cited Lemma 6 gives the last two terms.

In class F this is the standard's own forgery game. In class S the seed $\rho_0$ is a uniform value of $O$ by L3, derived before anything else and read by each key's derivation. The standard's seed $\rho$ is only pseudorandom, so we argue as in T3(a) of [the page on standard signers](../keys/stock-signer-authorization.md). Once the guessed key's $\xi$ is uniform, the proof of Lemma 6 replaces $\rho'$ and the keyed hash that derives signing randomness by ideal versions, independent of $\rho_0$. The key is then a standard key with that lemma's ideal triple, and the forger sets $\rho_0$ to the seed of its challenge key. This is exact while the challenger's triple is ideal. The two steps, to the ideal triple and back to the real challenger, cost $\mathrm{PRF}$ each, as in class F. Here RBR, FC and KF are assumed for every value of $\rho_0$. These steps run the attacker once and exchange only classical messages with the challenger, so they hold for quantum attackers, with $\mathrm{EUF}$ and $\mathrm{PRF}$ taken against them. ∎

Apart from $\mathrm{EUF}$ and $\mathrm{PRF}$, this gives 127.2 classical and 65.5 quantum bits, if devices sign at most $C$ times in all. With $\nu=2^{24}$, honest work alone makes the quantum $E$ as large as $2^{-21}$ at the highest load, where Lemma H again gives $2^{-58}$. The reductions behind $\mathrm{EUF}$ and $\mathrm{PRF}$ simulate $O$ and extract, so both are taken at the size of that work. Against quantum attackers it includes the $2^{78}$ compressions counted after Theorem 2, and the simulation's distance is added once. Unforgeability is assumed of ML-DSA with its real SHAKE, which the circuit evaluates. In class S the seed is uniform only in the model, so the theorem does not cover precomputation against the one real matrix.

### Under the block proof

The block proof is the *one-layer seal* in Appendix F of [the standard-parts design](../systems/standard-parts-design.md). AK's lanes leave it two more claims about public matrices. Lemma ACC2 in Section F.3 there settles them with a second sumcheck, and Theorem B10 of [the lemmas on sampling and folding](../recursion/sampling-folding-encoding-lemmas.md) covers the extra closing round that larger verifiers need. The following is Theorem 1 of [the block proof's theorems](../systems/seal-oracle-steps.md), applied to the ladder.

**Corollary 5 (block proofs).** Assume that page's hypothesis H1 for PK and AK: the block proof's rounds are sound, and its constraints express the wallet proofs' verifier. Assume also its tagging rules y1 to y5, and let validators refuse a digest $d$ or $b$ that is zero, the value that marks an empty slot. Take its games, which leave out mining and scripts. With SHA-256's compression function as the oracle, a classical attacker causes an event of Theorem 2 or 4 with probability at most $\mathrm{Er}+\mathrm{FLAT}$. Here $\mathrm{Er}$ is the block proof's extraction error, and $\mathrm{FLAT}$ is the probability that a second attacker causes the event when wallet proofs are checked directly, with the real BLAKE3. That attacker runs the first, simulates its oracle and extracts the wallet proofs from its block proofs.

Applying this to the real SHA-256 is one use of the random-oracle heuristic. Bounding $\mathrm{FLAT}$ by Theorems 2 and 4 is a second, for BLAKE3. The terms then add up to about 127 classical bits. The ladder makes this step cleaner, since it replaces a whole function that appears nowhere in a wallet's table. With a single hash, an idle block of the table may hold any compression, including one that is meant to be the oracle's (N4 in [the tower theorem](../recursion/tower-theorem.md)).

But the sum spans two models. The second attacker includes the block provers, who run BLAKE3's code, so we cannot simply redirect its calls to an oracle. To assume that it has a counterpart in the oracle model is about as strong as the conclusion (N2 and N3 there). [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) describe the same tension in signature aggregation, where a hash is both an oracle and a circuit, and avoid it by proving their signatures secure in the standard model. Their rule, that the circuit being proved calls no random oracle, is what L1 asks of the wallet circuits.

### Which ladder?

One might hope to keep BLAKE3 for notes and use Keccak only where ML-DSA demands it, with each wallet proof taking the other hash as its oracle. But the proof of spend authority needs both witnesses at once.

**Lemma 6 (one hash in the circuits).** Suppose that circuits and proof oracles draw on only three hashes, and that each oracle is a whole function. Let a block proof with oracle $G$ verify both wallet proofs in its circuit, and let no circuit evaluate $G$. If both wallet proofs are extracted in one game, then their circuits, including the signature check, evaluate a single hash $h$. A signature that is itself a Fiat–Shamir proof of a preimage of its key needs a fourth hash, if its one-way function is to differ from its oracle.

*Proof.* Let $R$ be the set of hashes whose code a wallet relation depends on. It is not empty, since notes are hashed. An oracle has no code, so in the common game neither wallet proof's oracle is in $R$. The hash $G$ is not in $R$, and is not one of those oracles either, since the block proof's circuit evaluates them. That leaves one hash for $R$. The check of a preimage proof evaluates the signature's oracle, and holds the constraints of its one-way function. It depends on the code of both, so it would put two hashes in $R$. ∎

With three hashes, ML-DSA and SLH-DSA-SHAKE therefore make $h$ Keccak, which leads to hash form K. To pair them with BLAKE3 notes would take a fourth. This does not force the choice, since rule L2 already brings a fourth hash into the design.

[The preimage-proof signature](../signing/one-call-device-signatures.md) is built on BLAKE3, and suits the mirror ladder **B3**: BLAKE3 in wallet circuits, SHAKE256 as their oracle, and SHA-256 on top. The base's notes then stay as they are, though the signature's own proof still uses BLAKE3 in both roles. Rule L2 applies here too, to keep devices away from the proofs' oracle. B3's value proof, which like PK omits St and the trapdoor, [takes](../../code/quantum-proofs/three-hash-ladder/sizes.out) 53.6 kB, 63 ms to prove and 571 permutations to verify. Each input of its oracle ends in a tag for the network, the format and its place in the proof. So the walk and the bound of Theorem 2 of [the proof for many blocks](../recursion/flat-block-seal.md) apply as they stand, with RBR and FC in place of that page's Theorem 1, and with SHAKE256 as an oracle on whole inputs rather than a sponge on an ideal permutation. The term $\mathrm{Col}$ is now the base's collision event for BLAKE3, together with the event of its Section E.4 for the nullifier trie, a collision or a zero digest. With the birthday bound for it, [the script](../../code/quantum-proofs/three-hash-ladder/bits.py) gives supply integrity just under 128 classical bits, and the round error again gives 65.5 quantum bits.

## 3. Limits

**The round error rests on our own Reed–Solomon bound.** The base's formula [gives](../../code/quantum-proofs/three-hash-ladder/rounds.out) 132.0 to 132.4 bits per round for these formats, and the lanes add rounds that the pages on them analyze. Each proof tests its encoded rows in stages, and the last stage relies on Theorem 1 of [the seeded polynomial-multiplier test](../short-proofs/seeded-polynomial-pin.md). For the same stage the Johnson bound gives a weaker guarantee, 39 to 42 bits in the weakest round. The last queries alone would get at most 81 to 85 bits, but the round that draws the seeds holds the figure down. Without the seeded test, the coding steps rest on published theorems. PK then takes 55.5 kB, 1,387 compressions and 49 ms, at 132.4 bits per round.

**One oracle suffices only for validators that see every wallet proof.** For them, [the standalone wallet proof](../short-proofs/standalone-leaf-proof.md) is shorter than PK.

**The ladder is chosen at genesis,** since hash form K changes how notes and nullifiers are hashed, and the base's recursive proofs do not take PK. It also trades one kind of guarantee for another. Soundness gets a cleaner model, while zero knowledge without the trapdoor needs a programmable oracle where the base keeps its hash concrete.
