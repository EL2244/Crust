# A theft bound for twins whose signers answer with proofs

This page continues [the page on twins](proof-cycle-twins.md). That page takes a *cycle* of circuits that verify one another's hash-based proofs, and brings it into the random-oracle model by cutting the hashes out of the circuits. The result, a *twin*, sends a list of those hashes' inputs and outputs with each proof, for the verifier to check against the oracle. Given correct circuits, Theorem 3 there reduces theft in a twin to breaking a hash or forging an ordinary signature.

Here we take [a signer that answers with a proof](../signing/signer-proof-payments.md). The *device* that approves payments has a secret $a$ and a public key $y=G(a)$, where the *key map* $G$ is a hash. It signs with a *key proof*, a small zero-knowledge proof that it knows $a$, which the cycle later verifies. The scheme uses BLAKE3 for the key map, the key proof and the cycle alike.

A *full* twin, which cuts out every use of BLAKE3, says nothing about this signer. It lists the query that hashes $a$, input included, so the first signature gives the key away. But that is the only hash that we must keep off the list, and there are two ways to do it. A *light* twin cuts out just the hashes of the proof systems, and keeps the scheme's keys. A *full°* twin is a full twin in which $G$ is some other hash function. In both, Theorem E bounds theft by a classical attacker, at any depth of merging.

For the real scheme we have to assume extraction and unforgeability. In these twins we derive them, up to terms for collisions and PRFs. We still assume correct device code, correct circuits whose witnesses can be read as steps of the ledger, and that the interactive protocol beneath the key proof is sound and can be simulated. For our format we give the decoder, which takes fewer than $2^{19}$ field products. The result is evidence for the real scheme, and gives it no security level.

## The idea

Alice's secret has 512 bits and her public key has 256. So her key typically has about $2^{256}$ preimages, and if her secret is uniform, no amount of computation can tell from the key which is hers. The scheme derives the secret from a shorter seed, and a PRF term pays for the difference. A thief needs a key proof on a message that she never signed. The twin's extractor finds that proof, however deeply it was merged. The thief had to hash an encoding of the witness to commit to it, so we can decode a preimage of $y$ from the *log* of everyone's oracle queries. If it differs from Alice's secret, we have a collision. If it equals her secret, and her own proofs revealed nothing, the thief has guessed it, which has probability at most $2^{-256}$. [Katz](https://eprint.iacr.org/2009/220) argues from many preimages in this way to build leakage-resilient signatures.

But the log holds Alice's queries too, and from those anyone could decode her secret. So the message goes into every Merkle leaf. Suppose that Alice has signed $f_1$ and the thief's proof is on $f_2$. The decoder ignores every leaf that does not hold $f_2$, so it gives the same answer if we delete Alice's unopened leaves from the log. Delete them, along with the queries that made her randomness, and what remains can be simulated without $a$.

That simulation programs the oracle, and this is where we need a twin. A real circuit computes BLAKE3 for itself, so there is nothing to program. A twin's circuit only lists the hashes, and its verifier asks the programmed oracle.

## 1. The scheme

We keep the terms of the page on twins. The oracle $O$ models BLAKE3. A *cell* is a query with its answer, whose first 256 bits are its *digest*, and $p=2^{-256}$. The log $\mathcal{L}$ lists cells in order of first query. A hash that is cut out of a circuit is a *gate*, and one that is really computed is *code*. The twin's verifier is TV, and an accepted proof *unfolds* if the extractor finds witnesses for it and for everything beneath it. Lists may be bound to proofs in either of that page's two ways, hashed or committed. Letters defined below are local.

### Keys and key proofs

Let $h$ be the ledger's tagged hash, which is code in light twins and $O$ in full° twins. The key map $G$ takes 512 bits to 256 and is code in both. In light twins it is $h$ under a tag of its own.

A device's seed, its *master*, gives *children* by tagged SHA-256, one of which is $\sigma$. Writing $\mathsf{KM}$ for KMAC256, we take $`a=\mathsf{KM}_{\sigma}(0,\mathrm{id})`$. The string id names the chain, the account and $G$, so that no secret is used with two key maps. The public key $y$ occupies a *seat*, a position in the account's tree of keys.

The device signs under a *blinded key* $u=h(\alpha,y)$, where the *blinder* $\alpha=h(\alpha',A_0)$ comes from a word $\alpha'$ in the request to sign and the commitment $A_0$ to the payment's first group (see the ledger below). In light twins, a key proof has the instance $u$ and proves knowledge of $(\alpha,a)$ with $u=h(\alpha,G(a))$. In full° twins the outer hash is an oracle query, so we move it into the instance, as in Construction 6.8 of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646). The instance is then $(u,\alpha,y)$ and the statement is $y=G(a)$. Whoever verifies the key proof also checks $h(\alpha,y)=u$, which in a circuit is one more gate.

The signing algorithm Sign takes $\alpha$, the message $f$, a value $\omega$ from the request to sign, a digest of its own code, and a draw from the device's random generator. It expands its randomness, the *masks*, from the 512-bit key

```math
k=\mathsf{KM}_{\sigma}(1,\mathrm{id},\text{format, all inputs},u).
```

### How a key proof is hashed

Beneath a key proof is an interactive protocol, like that in Section 9 of [the page on key blinding](../keys/hash-key-blinding.md). The prover encodes its masked witness as an array of *columns*, and commits to them by sending the *tops*, the upper nodes of a Merkle tree, in place of one root. Only then do challenges begin. They alternate with the prover's responses, and the last one selects columns to open, 28 of 1,792 in [our format](../../code/keys/hash-key-blinding/row/verify_blake3.py).

Every hash that compiles this protocol is keyed BLAKE3 on 64 bytes. We call these *key cells*. The output block number in the query gives a cell's *kind*, which includes its position: a column's index, a tree node's height and index, or a step's number. So each kind occurs once in a proof. A step's block number also holds a grinding nonce, which is not part of its kind. A cell *names* the earlier digests that we will follow when we read the log.

| Kind | Hash key | Input | Names |
|---|---|---|---|
| $`\mathrm{col}_0`$ at $x$ | $f$ | 4 symbols of column $x$ | nothing |
| $`\mathrm{col}_1`$ at $x$ | the digest of $`\mathrm{col}_0`$ | the other symbols | $`\mathrm{col}_0`$ at $x$ |
| tree node | the state after the instance | two children | both children |
| step $n$ | state $n-1$ | tops or responses | step $n-1$, and those tops |
| squeeze | a step's state | 0 | that step |
| joint step $n$ | joint state $n-1$ | a proof's last state or, later, responses | joint step $n-1$, and that proof's last step |
| mask $i$ | half of $k$ | the other half, and $\omega$ | nothing |

The *steps* form the Fiat–Shamir chain, in which each digest is the next *state*. The first step holds $f$ and $u$, and in full° twins a second holds the rest of the instance. Grinding bits and challenges come from the part of a step's answer outside its digest, and further challenges from its *squeezes* when more bits are needed. A few further cells on constant inputs set up the format, and are queried before anything else.

There are two verifiers. Ver checks one key proof outside any circuit. Chk checks a batch inside a circuit, including the proofs that only fill idle slots. It runs Ver on each, except for three final equations, one on a sum and two on the opened columns. It leaves these to one *joint run*, a further chain of steps that begins by absorbing every proof's last state. The joint run's last challenge is the only one that may use bits of a digest.

The cycle for this signer has 15 circuits, and two of them contain Chk. Chk's hashes are gates, so they appear in those circuits' lists. In light and full° twins a key proof needs no list of its own.

### The ledger

The ledger is that of [the signer's page](../signing/signer-proof-payments.md). A payment has $c$ *groups* of spends and outputs, with commitments $`A_0,\ldots,A_{c-1}`$, and shows one blinded key $u$. Its message is $`f=h(A_0,\mathrm{txid},0,A_{c-1})`$, where 0 is the first group's index and the transaction id txid covers all the groups. TV takes all of these from one transaction. It then demands two things.

- There is a key proof on $(u,f)$. In the mempool TV may check it by Ver, and otherwise a circuit checks it.
- Each group has a *link*, a statement proved in the cycle. It says that $A_j$ opens to an account and to the range $(0,c)$ of all the groups. It also says that $\max(t,1)$ distinct seats of that account have signed, where $t$ is its threshold. A seat with key $y_i$ has signed if a blinded key $h(\alpha_i,y_i)$ either equals $u$ or has a key proof on $f$ that passes Chk.

### Hypotheses

Three hypotheses concern the device's code and the separation of hashes.

- **(P1)** Nothing else reads the master, $\sigma$ or $a$, except to derive the master's other children.
- **(P2)** The masks are the prover's only randomness. Runs of different code differ in an input. Nothing leaves the device until all of a run's queries are made.
- **(P3)** Key cells are keyed calls on 64 bytes, whose block numbers have a prefix that no other call has. So they lie in none of the classes into which the page on twins sorts the cycle's and the ledger's hashes.

Four concern the interactive protocol. A *prefix* is all that precedes a challenge, with the whole array of columns, some of which may be erased. A *view* is the responses, the challenges and the opened columns.

- **(K1)** Each prefix has a set of *bad* challenges, of density at most $\epsilon$. A decoder Dec maps every accepted transcript with no bad challenge and no erased opened column to a witness. It is deterministic, reads only the transcript, and halts on every input within a feasible time $\tau_D$.
- **(K2)** The joint run has bad sets of density at most $\epsilon$ too. Given a proof that fails a final equation, the run rejects unless a challenge is bad for that failure.
- **(K3)** The prover tries grinding nonces upward, and stops at the first that passes or at a fixed cap. It refuses only if a search misses or its challenges fail a public test, which on uniform answers has probability at most $\beta$ in all. A reply is a fixed refusal, or the view with the nonces and digests that Ver reads. On uniform masks, under any rule for choosing challenges from the earlier responses, each view that passes has the same probability as under a sampler that knows only the instance, and answers the challenges round by round.
- **(K4)** The input of a $`\mathrm{col}_0`$ cell is 512 uniform bits before a run, given the witness. If the column is not opened, it stays uniform given the view and the witness.

Our format is sized for $\epsilon=2^{-132}$ by the polynomial-multiplier test, Theorem 1 of [our page on Reed–Solomon multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md). The bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), as we apply it, gives the [weaker guarantee](../../code/keys/hash-key-blinding/bounds/row_coding.py) of about $2^{-73}$ for the same protocol. Lemma E0 below reduces (K1) for this format to the soundness of its sumcheck rounds, which Lean proves for the relation of light twins.

The last two hypotheses adapt (F\*) and (A) of the page on twins, which say that the circuits correctly express the verifier and the ledger's rules.

- **(F\*ᴱ)** Hypothesis (F\*) holds for these 15 circuits, and their constraints express Chk for every $O$. The classes and constants of the page on twins hold for them too, and so do the facts on spare room, whole hashes and chosen keys that [the census](proof-cycle-twins-census.md) finds for its 16 circuits.
- **(Aᴱ)** A fixed program of known size, the *reader*, takes the unfolding of an accepted transaction. For each group it finds the move that pays (the witness for the group's notes, with or without a cache of their history), the link's openings and blinded keys, and the key proofs above with their runs of Chk. Its evaluations of $h$ are ones that the witnesses compute, and count among the ledger's hashes. If those hashes are *clean*, with no collision and no value 0, then what it finds obeys the ledger's rules.

For the moves that pay, Lemma 7 of the page on twins builds such a reader from a hypothesis on the constraints. For links in the real circuits, Lemma 1 of the signer's page derives the rules from a hypothesis (F) of the same kind, up to collisions.

### The decoder

In our format the field has $2^{128}$ elements, and a column holds the values of eight polynomials at one of $n=1{,}792$ points. Seven of them, the *rows* $U_1,\ldots,U_7$, should have degree below $\ell=70$. Five rows hold the witness, 348 words of 64 bits, in 41 coefficients each, which have room for two words apiece. The sixth holds pads for the later messages, and the seventh masks a response. The first challenge gives multipliers $z_i$, polynomials of degree at most $r=4$ that are expanded from five pairs of seeds. The first response $g$ has degree below $\ell+r$, and should equal $U_0+\sum z_iU_i$, where $U_0$ is the eighth polynomial. Sumcheck rounds then reduce the relation to one linear claim about a combination $\sum y_iU_i$ with scalar weights, which the prover sends as a polynomial $Y$ of degree below $\ell$. The verifier tests the claim on $Y$, and tests $g$ and $Y$ at the 28 opened columns, one in each range of 64.

Dec reads the columns, the seeds and $g$.

1. It takes the first $\ell+2r=78$ unerased columns at which $g=U_0+\sum z_iU_i$. Call their points $T$. If there are fewer, it gives up.
2. It finds a nonzero polynomial $D$ of degree at most $r$ such that each $DU_i$ agrees on $T$ with a polynomial $P_i$ of degree below $\ell+r$. This is a homogeneous system of $7r$ parity checks in $r+1$ unknowns. If there is no solution, it gives up.
3. It interpolates the $P_i$ of the five data rows, divides them by $D$ and drops the remainders. It writes the quotients in the format's basis of polynomials, and reads the words from their coefficients.

**Lemma E0 (the decoder).** Suppose that the sumcheck rounds are *sound for fixed rows*: for any seven polynomials of degree below $\ell$ whose words are not a witness, each prefix has a bad set of density at most $2^{-132}$, outside which the final linear claim about these polynomials is false. Then (K1) holds with this Dec and $\epsilon=2^{-132}$. On any input, Dec makes fewer than $2^{19}$ products in the field, after fewer than $2^{13}$ look-ups in the log.

*Proof.* This is Theorem 2 of the page on multipliers, with the direct test of its Section 5.1. Take the threshold $A=83\ge \ell+3r$. Outside a bad set of seeds, of [density](../../code/keys/hash-key-blinding/bounds/row_shapes.py) $2^{-183.6}$, the rows are fractions $P_i/D$ wherever a response agrees with them on $A$ points or more (Theorem 1(b) there). The reading map takes the quotient of $P_i$ by $D$ and keeps its first $\ell$ coordinates. This map is linear and fixes $Y$, which is all that Section 5 there uses. So if $g$ agrees with the unerased columns on $A$ points, we take the bad sets of the sumcheck rounds for the polynomials that this map gives, unless their words are a witness. In all other cases these rounds have no bad challenge.

For the last challenge, consider the choices of columns that are unerased and pass both tests. If at most $A-1$ columns do, call all these choices bad. With 8 grinding bits they have density at most $2^{-8}(82/1792)^{28}<2^{-132.5}$. Otherwise $g$ agrees with the rows on $A$ points, so the fractions exist. The polynomial $DY-\sum y_iP_i$ has degree below $\ell+r$ and vanishes at $A$ points, so $Y=\sum y_iP_i/D$, and the claim that the verifier tested on $Y$ holds of the quotients. With no bad challenge, their words are then a witness.

It remains to see that Dec finds these fractions from 78 points. The true $D$ solves the system on $T$. If $\bar{D}$ and $\bar{P}_i$ are any solution, then $D\bar{P}_i-\bar{D}P_i$ has degree below $\ell+2r$ and vanishes on $T$, so $\bar{P}_i/\bar{D}=P_i/D$.

Step 1 takes at most 187 products for each column, or 335,104 in all. The other steps take a few times $78^2$ for the interpolation weights and $78\cdot 74$ for each row, under 60,000 in all. The look-ups are 86 steps, $28\cdot 63$ tree nodes and two cells for each column. ∎

[A program](../../code/recursion/proof-cycle-twins-signers/README.md) runs Dec on logs of real hash calls in this format. It recovers the witness when all but 83 columns are missing, hold another message or are random, and when the rows are proper fractions under planted seeds. It never takes more than 385,427 products.

[Lean](../../lean/recursion/proof-cycle-twins-signers/) proves the lemma's hypothesis for this format with the constants of a test chain (`format_arrays`), from Lean's three standard axioms, with its tests of the parameters and the word program evaluated in the kernel. It also proves a joint form of (K1) and (K2), for a key proof with its share of the joint run and a decoder defined by choice (`format_safe`). For (K3), [`Dev.law`](../../lean/signing/signer-proof-payments/SignerRow/RowSigner.lean) gives the sampler. Lean's formulation of (K2) and (K3) differs from ours, and the full° twin has another relation, so Theorem E keeps (K1) to (K4) as hypotheses.

## 2. Reading and simulating key proofs

So that a challenge is drawn all at once, let a helper query each step's squeezes right after the step. Let $Q'$ bound the other key cells in $\mathcal{L}$, from all parties, verifiers included. As on the page on twins, $Q$ bounds the cells in classes and the runs of TV. Our games halt when either bound is reached. They count a fixed number for the private cells of each run of Sign, so that the halt depends on no secret.

The *reading* of a step is the prefix that we recover from the log by following names, back to the first step and down to the columns. If several cells match a name, we take the least in a fixed order. A column is erased if we do not reach its $`\mathrm{col}_0`$, or if that cell holds a message other than the first step's. If a step is missing, the reading is undefined. The reading of a joint step includes the responses, challenges and columns of every proof in the batch.

A new key cell can be unlucky in two ways. Its digest may equal a value of its kind that an older cell already holds, as a digest, a name or a hash key. Or its reading may be defined and its challenge bad. Call either event *Hit*. Nothing names a squeeze, so we do not count its answer as a digest.

**Lemma E1 (read-out).** Assume (P3), (K1) and (K2). Hit has probability at most

```math
D'=Q'\epsilon+2Q'^2p.
```

Without Hit, every key proof that passes Ver or Chk on logged cells decodes to a witness.

*Proof.* An older cell holds at most three values of any one kind, its digest and two names. The helper's squeezes add no new value. So the first case of Hit costs less than $2Q'^2p$. Until it occurs, no new digest changes an older step's reading, and a new step's squeezes are new too. So each challenge is uniform given its reading, and bad with probability at most $\epsilon$.

For a joint step we watch just one failure. The reading fixes the proofs of the batch and their opened columns, and we take the bad set of (K2) for the first final equation that fails. Each query thus has one bad set, and the size of the batch costs nothing.

Without Hit each name has at most one match, so the reading agrees with what the verifier read, and no challenge in it is bad. By (K2), a proof that passes Chk then passes Ver. By (K1) it decodes. ∎

Next we remove a signer's secret. A *run* is Sign on a new input, since a repeated input just gets the same reply again, from the signer and from our simulator. Let $`\mathcal{L}_i`$ be the log without the masks and the unopened columns of the runs of key $i$, with each run's cells in a fixed order. The simulator Sim makes a key proof from the instance and $f$ alone. It draws the digests of all the $`\mathrm{col}_1`$ cells at random, queries the tree nodes and steps, searching for nonces as the prover does, and takes its responses and opened columns from the sampler of (K3). For each opened column it queries $`\mathrm{col}_0`$, and programs $`\mathrm{col}_1`$ to have the digest that it drew.

**Lemma E2 (simulation).** Assume (P2), (P3), (K3) and (K4). Let key $i$ make $q$ runs on true instances, each with a fresh uniform $k$. For every value of the key's secret $a_i$, replacing these runs by Sim changes the joint distribution of $`\mathcal{L}_i`$ and of all that the other parties see by at most $q(\beta+5Q'p)$.

*Proof.* Fix $a_i$, and sample $O$ lazily. By (P2) we may treat a run as one indivisible action. We count the cost for each run, up to the first refusal.

(1) Answer the run's mask queries from a private table. Nothing else then depends on $k$. A mask cell holds all of $k$, so any other query is one of the run's masks with probability at most $2^{-512}$.

(2) The masks are now uniform. Answer the column queries privately too, and copy the opened ones into $O$ when the proof is released. Any other query, made earlier or to a column that stays unopened, aims at one position $x$. By (K4) it matches $`\mathrm{col}_0`$ with probability at most $2^{-512}$. It matches $`\mathrm{col}_1`$, whose hash key is a digest that nobody else has seen, with probability at most $p$.

(3) The columns' digests are now independent of the masks. So the remaining hashing is just a rule for choosing challenges, and by (K3) we may replace the prover by the sampler, unless it refuses. In Sim's run, every tree node, every squeeze and every step after the instance takes a fresh digest as input. An older cell, with the helper's queries on it, anticipates at most two values of such digests. Each value concerns a single cell of the run, since a cell shows its kind and each kind occurs once in a proof. The tries of a nonce search share a kind, but only the try that passes feeds later steps and gives challenges. Its grinding bits lie in its own answer, outside the digest, so its digest is uniform given that it passes. So the challenges and grinding bits are uniform except with probability $2Q'p$, and then a search misses or the test fails with probability at most $\beta$.

These costs sum to less than $\beta+5Q'p$. The cycle's provers and TV learn about $O$ only by querying it, so we have counted them with the attacker. ∎

**Lemma E3 (many preimages).** For any $G$ and uniform $a$, a guess made from $G(a)$ equals $a$ with probability at most $`\vert\mathrm{image}\,G\vert\cdot 2^{-512}\le p`$.

*Proof.* Fix the guesser's randomness. For each value of $G$ it makes one guess, which is right for at most one of the $2^{512}$ secrets. ∎

## 3. Theft

We take the game of Section 7 of the page on twins. A challenger runs the validators and the devices, and an attacker with bounded time plays everyone else. There are $N_0$ independent uniform masters, each with at most $N/N_0$ keys under distinct strings id, numbered in order of creation. Each key makes at most $q$ runs of Sign, refused ones included, and $N_1=Nq$. The attacker sees all the twin's lists, holds every child of a master except $\sigma$, chooses the requests and every input of Sign, and may corrupt keys and masters. Corrupting a key reveals $a$ and every $k$ under its id, but not $\sigma$. Corrupting a master corrupts all its keys. A nonempty seat counts as corrupt unless an uncorrupted key enrolled there, so one that holds a copy of a key enrolled elsewhere is corrupt.

A device is asked to approve a range of groups. It rebuilds each of them, with that range and on its own account, and displays them. It computes the transaction id with these groups in place, and signs the message $f$ for the range's first group and index. All devices use one format of key proof.

*Theft* is failure (e) of that game, in a block or in the mempool: a note that the attacker names, with its account's keys, is spent, although fewer than $\max(t,1)$ seats are corrupt or displayed the spend. Here a display counts even if it showed a false value for the note.

Three terms of the bound belong to a *machine* that runs the attacker, the devices, the validators, up to $Q$ extractions, the reader and Dec. The circuits' shapes are unchanged, so an extraction takes as long as on the page on twins, fewer than $2^{44}$ products and quotients of words. The machine may therefore need $2^{44}Q$ of these beyond the parties' own time, and memory for the log.

- $`P_{\mathrm{B}}`$ is the probability that the machine finds a collision or a preimage of 0 among the ledger's hashes on real BLAKE3. These include the evaluations of $h$ in decoded witnesses and those of the devices, for messages, transaction ids, group commitments and blinded keys. In full° twins all these hashes, and the check $h(\alpha,y)=u$, are cells of the class app. There B1 and B4 pay for them, and $`P_{\mathrm{B}}=0`$.
- $P_G$ is the probability that it finds a collision of $G$ or of code digests.
- $\mathsf{prf}$ bounds its PRF advantage against tagged SHA-256 under a master, and against KMAC256 under $\sigma$.

**Theorem E (theft).** Assume (R1) to (R3) of the page on twins, on the soundness of the cycle's own proofs. Assume (P1) to (P3), (K1) to (K4), (F\*ᴱ) and (Aᴱ). In light and full° twins, theft has probability at most

```math
\kappa(Q)+D'+P_{\mathrm{B}}+P_G+2N_0\,\mathsf{prf}+N_1(\beta+5Q'p)+Np.
```

Here $\kappa(Q)$ is the twin's extraction error, which bounds its four unlucky events, B1 to B4. The terms come in the order of the argument: we extract, decode, exclude collisions, make the secrets uniform, simulate, and leave the thief a guess.

Other terms can give out well before $\kappa(Q)$ reaches 1/2. If each of the machine's products counts as a hash call, then near $Q=2^{84}$ the bound on its time reaches the $2^{128}$ at which 256-bit hashes collide, and from there $`P_{\mathrm{B}}`$ and $P_G$ can lose their meaning. And $Q'$ counts the devices' own cells, more than $2^{12}$ for each run, so $D'$ grows even if the attacker makes no query. At $\epsilon=2^{-73}$ it passes 1 before a single key has made the $2^{64}$ runs that [we ask](../../conventions.md) of it. The signer's page has more values, after its Proposition 3.

*Proof.* The machine $\mathcal{M}$ runs the attacker and the real devices on a lazily sampled $O$. It programs nothing, and stops at the first theft. We pay for B1 to B4, for Hit and for collisions in this real run only. On any log $\mathcal{M}$ stops extracting after $Q$ proofs, so its time stays bounded in the later games too.

*(a) Find the forgery.* Without B1 to B4, which we read on the log of all parties, the transaction unfolds, by Theorem 1(b) of the page on twins. Suppose that the ledger's hashes are clean. By (Aᴱ), the note's account lies under some $A_j$, and $\max(t,1)$ of its seats have a passing key proof on $f$ for $h(\alpha_i,y_i)$. None of them is empty, since a key enters the account's tree through a hash, and an empty seat has the leaf 0. As this is a theft, one of them holds an uncorrupted key $i$ that did not display the spend.

Key $i$ never ran Sign on $f$. If it had, it would have rebuilt $A_0$ at index 0, and the link of $A_0$ shows that its range is $(0,c)$. So under this transaction id it would have rebuilt $A_j$ too, and displayed the spend. The reader gives $\mathcal{M}$ the first such key with its key proof, from witnesses whose extractor reads no key cell.

*(b) Decode it.* The verifier's queries on this proof are logged, so without Hit it decodes, by Lemma E1. In light twins we get $(\alpha',a')$ with $h(\alpha',G(a'))=h(\alpha_i,y_i)$. In full° twins we get $a'$, and the same equation holds for the instance's $\alpha'$, by the verifier's check. The hashes are clean, so $G(a')=y_i$. Since $\mathcal{M}$ knows the true secret $a_i$, it has a collision of $G$ unless $a'=a_i$.

*(c) Forget the signer's private cells.* Let $`\mathrm{Dec}_i`$ be Dec reading from $`\mathcal{L}_i`$. Without Hit it agrees with Dec on this proof. Masks are never read. An unopened $`\mathrm{col}_1`$ of key $i$ names only its own $`\mathrm{col}_0`$, which holds another message, so a column that leads to either cell is erased in both readings. We are left with the event that $i$ is uncorrupted, that $\mathcal{M}$ picked $i$, and that $`\mathrm{Dec}_i`$ gives $a_i$. It can be tested from $`\mathcal{L}_i`$, $a_i$ and what the other parties see.

*(d) Simulate.* Fix a master, and stop if it is corrupted. Replace $\sigma$ by a uniform string and then $`\mathsf{KM}_{\sigma}`$ by a random function, at a cost of $`2\,\mathsf{prf}`$ for all its keys together. Now fix one of its keys $i$, and stop if that is corrupted. Lemma E2 replaces its runs by Sim, for each value of $a_i$. Then $a_i$ enters only through $y_i$, and by Lemma E3 the event has probability at most $p$. Sum over keys and masters. ∎

**Proposition E4 (full twins).** In full twins of the scheme, a key's first key proof reveals $a$.

*Proof.* There $G$ is a gate, so the proof's list holds its input. ∎

## 4. Limits and price

The step from a twin to the real scheme is a heuristic. All the limits in Section 9 of the page on twins apply here, and this signer asks more of the heuristic. Above all, the secrecy of $a$ now depends on it, as well as soundness, because an honest party with a secret queries $O$ and hands out proofs.

That page makes five adaptations, (T1) to (T5), to the construction of Chiesa et al., and we stretch them. Even in a light twin, two circuits now query $O$ as part of the ledger's work. There are two more proof formats, the key proof and the joint run, and the key proof's program and format must be fixed before $O$. Key cells use messages and states as hash keys, with block numbers (BLAKE3's counter) above the range of standard calls, and [we assume](../systems/hash-modes.md) that such calls act as a random oracle.

Each twin then makes a compromise of its own. The light twin treats one compression function as an oracle in the key cells and as code in $G$. That is (T4), widened to a proved statement that runs the code on the secret. The full° twin does without (T4), but it describes a scheme with other public keys. Like every full twin, it also splits the nullifier's hash between two oracles. KMAC is code in both.

A key proof in our format [has 11.5 kB](../../code/recursion/proof-cycle-twins-signers/key_proof_size.py), and Section 6 of the signer's page gives its cost on a device. A scheme that matched the full° twin could take TurboSHAKE128 for $G$, or one compression of SHA-256. With the latter, columns are wide enough to need a third cell. Keyed by the digest of $`\mathrm{col}_1`$, it becomes the cell that Sim programs, and the bounds of Lemmas E1 and E2 stay the same. The same script estimates about 13.5 kB, both for the twin's statement $y=G(a)$ and for the scheme's, $u=h(\alpha,G(a))$, whose outer hash fits in the halves of the 64-bit words that SHA-256 leaves free. The secret would have only 55 bytes, so the term $Np$ would become $N2^{-184}$.

Theorem E concerns theft alone. That no value is created would need (A) for these circuits. We claim no privacy, and a full° twin shows $\alpha$ and $y$. Nor do we prove assumption (N) of the signer's page, that a new link needs the openings of its group and account. The game leaves out keys that a wallet derives for a single payment. It also leaves out the variant with two key proofs for each group (Section 8 of the page on key blinding), and hardware faults such as a stuck bit or a skipped instruction (the part on faults in its Section 9).
