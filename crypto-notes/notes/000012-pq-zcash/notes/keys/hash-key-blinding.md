# Hash-based key blinding, linked to a hidden policy

In Sapling, Orchard and [Tachyon](../../01-tachyon.md), a spend is signed under a rerandomized key $rk=ak+[\alpha]G$, and a zero-knowledge proof ties $rk$ to a hidden note of the account key $ak$. Key and signature are public, yet two spends from one account look unrelated. The signature sits beside the proof, and in Tachyon neither reads the other, so a wallet can [sign and prove in either order](../../goals.md#r6). A payment proved ahead of time can leave as soon as its owner approves it.

A hash-based key cannot be shifted like this. We can hide key and signature inside a proof instead, but then that proof has to wait for the signature. Can hashes give us either order back?

They can, if we read $rk$ as a commitment to a key, under which the key's owner can sign. We commit to a hash key by hashing it once more, and sign with a zero-knowledge proof that opens both hashes, following [Bellebaum](https://eprint.iacr.org/2025/1193). A second proof, which never reads the signed message, links two such commitments to a hidden policy of one or two signers out of as many as 16. Once the signers are chosen, it can be made before or after they sign.

We prove the signature unforgeable and unlinkable, for classical attackers in Theorems 1 and 2 and for quantum attackers in Theorem 3 and Corollary 2, modeling one-block SHAKE128 as a random function and assuming collision resistance and pseudorandomness of the other hashes. A signer must never run two programs on the same randomness. Unlinkability also needs two random words in each signing request to stay hidden and, against quantum attackers, one of them to be used in no two different runs.

With the proofs' witnesses in hand, acting for an honest account without satisfying its policy requires a forgery or a collision (Theorem 4). In the same model, if link proofs can be simulated (Section 5), the wallet's proofs reveal nothing about the policy to a classical observer beyond their formats and what versions of a payment share. This needs an honest host that draws fresh randomness and keeps its plans, its exchanges with the signers and the link proofs' witnesses hidden, and no request approved twice (Proposition 3). The core of Theorems 1 and 2 is proved in Lean, for forward calls and for the proof system and hash format used in our measurements.

The signing device sends 15.7 kB, slightly less than the hash-based signature that this replaces. That size relies on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), our test of Reed–Solomon codewords combined with random polynomials, rather than on a published coding bound (Sections 1 and 9). The drawback is that the device must now run a prover, and the proof it outputs is public.

## 1. The idea

A wallet has two parts. The *device* holds a seed and asks the user for approval. The *host* is the untrusted computer that drives it, lays out the payment and makes the large proofs. A transaction's spends and outputs are its *actions*, which we take in *groups* of up to four. Start with a payment of one group, from an account with one key.

The device's secret is a 512-bit string $a$, and its public key is a BLAKE3 hash, $y=F(a)$. To blind the key, the host picks a random $\alpha$ and publishes

```math
v'=\mathrm{cmp}(v;\alpha,y),
```

where $\mathrm{cmp}$ is BLAKE3's compression function and $v$ is a public value that commits to the group. This $v'$ takes the place of $rk$. Two zero-knowledge proofs open it.

- The device makes a *key proof*: "I know $\alpha$ and $a$ with $v'=\mathrm{cmp}(v;\alpha,F(a))$." Its Fiat–Shamir challenges depend on the transaction identifier, or *txid*, which makes it a signature. The statement has only two compressions, few enough for a microcontroller to prove.
- The host makes a *link proof*: "I know $\alpha$ and $y$ with $v'=\mathrm{cmp}(v;\alpha,y)$, and $y$ is the key of the account behind this group." It needs neither the secret nor the txid.

Unless someone finds a collision, both proofs open $v'$ to the same $y$, so the signer holds the account's key. Yet neither proof reads the other. [Chen et al.](https://eprint.iacr.org/2024/650) use such a commitment to join a device's proof to a host's in their hash-based anonymous attestation.

A shared account may need two signatures, and we would like it to look no different. So every group carries two blinded keys, in a chain:

```math
v_0\xrightarrow{\ \alpha_1,\,y_1\ }v_1\xrightarrow{\ \alpha_2,\,y_2\ }v_2.
```

Each arrow is one compression and has its own key proof. For a 2-of-3 account, two devices make them. For a single key, the device makes the first and the host makes the second, under a throwaway key. One link proof covers the whole chain. It shows that the first $t$ keys belong to distinct members of the account, and keeps the threshold $t$ in its witness. Section 7 shows that the policy stays hidden in the ideal model, and assumes this for real hashes.

**What it costs.** Our *baseline* is [a stateless signer of the SPHINCS+ type](../signing/stateless-hash-signer.md), whose signature the host hides in a proof after approval. On an emulated Cortex-M4, our device replies with 15.7 kB, against the baseline's 16.7. It takes 78 million cycles, or 140 million when it computes twice as a guard against faults. The baseline takes 223 million with the same guard. A prover needs more room: 17.4 kB of RAM against 4.5, and 44 kB of flash against 23. For one group the wallet uploads 142.4 kB against 145.2. The gain is in the host's work after approval, which falls from 99 ms to 0.2 ms. Section 9 gives the conditions of these measurements.

**Where it stops.** Theorem 3, Corollary 2 and Section 6 cover quantum attackers on the signature and on theft. The bounds there turn vacuous when honest key proofs are many, and only where validators check the wallets' proofs directly do we give a figure for theft by quantum attackers. The other results are for classical ones. Spend authority rests on the soundness of the proofs, even against the host. The theorems ask three properties of the key proof's interactive protocol, which Section 9 proves for our instance. We size the key proof for an error of $2^{-132}$ per round, by [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). Published coding bounds guarantee about 60 bits fewer for the same protocol, and about 90 fewer for the host's proofs. Resizing just the two key proofs on a published bound would add 13 kB (Section 9).

If validators check the wallets' proofs directly, our bound on *theft*, an unapproved spend, reaches 1 at $2^{127.6}$ hash calls (Theorem 6). That is in the ideal model, with generic collision bounds and without charging the reduction's time in full. In a *tower*, [a fixed stack of hash-based proofs](../recursion/short-proof-tower.md), wallet proofs are verified inside *batch* proofs, and batches inside one *block proof*. Carrying the bound through these three levels takes three uses of the random-oracle heuristic, which together come close to assuming the conclusion. The secrecy of the key rests on one of them too (Section 6).

Last, the witness of every key proof is the long-term secret, so a fault in our signer can publish the whole key. Protecting it is an open problem (Section 9). A malicious device can also write its seed into a key proof, a channel that the baseline closes by hiding the signature (Section 7).

## 2. The model and the proof system

Hashes play two roles here. Those that make keys and commitments stay fixed functions, and we reduce to their collision resistance and pseudorandomness. The one that makes the proofs non-interactive is idealized. Throughout, $p=2^{-256}$, a *word* has 32 bytes, and a *block* of hash input has 64.

### Fixed hashes

Write $`h_{\mathrm{tag}}(x)`$ for BLAKE3-256 of one block that names the tag and the ledger, followed by $x$. The *key map* $`F=h_{\mathrm{key}}`$ takes one block, so it maps 512 bits to 256. Write $h'$ for SHA3-256 under a fixed 64-byte prefix.

Blinding uses the inside of one such hash, $`h_{\mathrm{bl}}`$. BLAKE3 reads up to 16 blocks as a single chunk, and passes a one-word chaining value from each block to the next. For $x$ of at most 14 blocks, let $\mathrm{cv}(x)$ be the chaining value of $`h_{\mathrm{bl}}`$ after $x$. Let $\mathrm{cmp}(v;b)$ be the compression of an inner block $b$, with counter and flags 0, so that $\mathrm{cv}(x\Vert b)=\mathrm{cmp}(\mathrm{cv}(x);b)$.

Three quantities measure these functions against the explicit algorithms, of time $\tau$, that our reductions build.

- $\mathrm{Col}(\tau)$ is the probability of finding a *collision*. This means two inputs with one value under $h'$, under $h$ (within or across tags), or under a digest that names a program. A preimage of 0 counts too.
- $\mathrm{prf}(\tau)$ bounds the advantage in telling KMAC256, under a uniform 256-bit key, from a random function. Where a wallet derives a child with cSHAKE256 on a secret instead, we assume the same bound for that.
- $`\mathrm{prf}_h(\tau)`$ is the same for $h$ with a secret word at a fixed place of its input, under any tags together and with one input length for each tag, and for $`\mathrm{cmp}(\cdot\,;\text{secret word},\cdot)`$. Both key the compression function through its message block. An ideal cipher inside would make that pseudorandom, and we assume that BLAKE3's does.

To evaluate a bound we use either *generic* values, those of a random function, or the designers' *claimed* levels, which we read as success $\tau/2^{128}$ for BLAKE3 and for collisions of SHA3-256, and $\tau/2^{256}$ for KMAC256. On this page a bound's *bits* are $\log_2$ of the budget at which it reaches 1, rounded down, in the ideal model that follows.

### The ideal hash

We use the model of Section 2 of [the tower analysis](../recursion/short-proof-tower.md). A wallet proof is compiled with SHAKE128 on exactly 167 bytes, which is one application of the permutation Keccak-f. The last 7 bytes are a tag, one byte of which gives the kind of call. The *slice* is the set of Keccak-f inputs that arise in this way for the five kinds listed below, a fraction at most $\nu=2^{-264}$ of all states. In the *world* $\mathsf{W}$, a uniform function $f$ from the slice to 1600-bit states answers forward calls on the slice, and a backward call returns the least $f$-preimage if there is one. Everything else, KMAC and SHA3 included, remains ordinary code. A *call* is one classical use of this oracle, and $c$ counts the calls of all parties, honest ones included.

Our arguments take place in the *look-up run*, where $f$ is sampled lazily and a backward call searches only the *record* $Z$, the list of earlier calls with their answers. A backward call misses an unrecorded preimage with probability at most $\nu$, so the look-up run differs from $\mathsf{W}$ by at most $c\nu$.

### The interactive proof

Key proofs come from an interactive oracle proof (IOP). The prover has a statement $u$, a witness $w$ and uniform random *masks*. It first sends an oracle of at most $2^{16}$ *columns* of 128 bytes. Then public challenges alternate with its messages, which are in the clear, and the last challenge names $\ell$ columns to open. A *view* consists of the prover's messages, the challenges and the opened columns.

We need three properties. The first is round-by-round knowledge soundness. The second says that a view shows nothing of the witness. The third says that an unopened column cannot be guessed, so that its hash shows nothing either.

- **(KS)** A *prefix* consists of a statement, an oracle in which columns may be erased, and the messages and challenges so far. Each prefix has a set $\mathrm{Bad}$ of next challenges, of density at most $\varepsilon$ once the grinding below is counted. An extractor maps each accepted transcript with no bad challenge and no erased opened column to a witness. If at most $\ell$ columns are left unerased, only last challenges can be bad.
- **(Z1)** The prover refuses only if the view so far fails a public test. Whatever the messages and the first challenge are, the test fails with probability at most $\beta$ when the later challenges are uniform. There is a *sampler* that, given $u$ alone, draws each prover message from the earlier messages and challenges. Even if the challenges are arbitrary functions of the earlier messages, each view that passes the test has the same probability under prover and sampler. Each 128-byte piece of a sampled message, the opened columns aside, has 128 bits of min-entropy, given all that precedes it.
- **(Z2)** Given the witness, a column takes any one value with probability at most $2^{-512}$. For an unopened column this remains true when a passing view, or a prefix of one, is given as well.

The instance in Section 9 opens 34 of 1,088 columns, and has all three properties with $\varepsilon=2^{-132}$ and $`\beta<2^{-121}`$.

### Compiling it

A *format* is an IOP of fixed sizes, made non-interactive as follows. The columns lie under 4-ary Merkle trees. A hash chain of *steps* starts from a constant that names the format, and absorbs the public words, then the trees' roots, four at a time, and then the prover's messages. A key proof has complete trees, and their number is a multiple of four. Besides its statement, it is bound to two words: the *message* $s$ that it signs, and a *label* $\psi$, which Section 4 will need.

Every input of $f$ is one word, 128 further bytes and the tag. The *digest* of a call is the first word of its answer. A key proof makes these calls.

| Kind | Input | Rest of the tag |
|-|-|-|
| Column | $s$, the column | its index |
| Node | four digests, a zero word | height, index |
| Step, number 0 | the format's constant, $s$, $u$, $\psi$ | 0 |
| Step, number $i$ | the digest of step $i-1$; four roots, or 128 bytes of messages | $i$, a nonce |
| Side | the digest of the last step with roots; zeros | a counter |
| Mask | a 64-byte key, three words | its index |

Every column is hashed together with $s$. This will let the extractor tell a forger's columns from those of honest signatures on other messages.

The first challenge is long, and comes from side calls. Every other challenge comes from the last step of its round, from the 128 bytes of the answer after the digest. That step counts only if certain *grinding* bits, in a further 8 bytes of the answer, vanish. The prover takes the least nonce, below a cap, for which they do, and a failure to find one counts in $\beta$. The verifier accepts any nonce of 32 bits there, and nonce 0 in all other steps. The masks come from at most $2^7$ mask calls, at 128 bytes each. The verifier's calls determine every byte of a proof. [verify_keccak.py](../../code/keys/hash-key-blinding/row/verify_keccak.py) is this verifier for the instance.

The tags do not name the format. The spend and link proofs of Section 4 make the same kinds of call, under constants of their own (Section 9 of [the inner protocols](../short-proofs/tower-inner-protocols.md)). Their columns have several *blocks*. The first block is 160 bytes of data, each later one is the digest of the block before and 128 bytes, and the tag holds the block's number. All formats come from a finite *menu* with distinct constants. These are computed by calls of other kinds, off the slice, so the menu does not depend on $f$.

### Reading the record

To read a transcript out of the record, we give a step its place in a proof at the moment of its call, as Theorem 5 of the inner protocols does. Step 0 is *placed* if its first word is a constant of the menu. Step $i>0$ is placed if its first word is the digest of a placed step $i-1$ that is already in the record, if that step passes its grinding, and if their format has a step with this tag. Otherwise the step stays unplaced for good. A placed step inherits its format, which says which of its words are roots. When the last step with roots is placed, we draw the answers to the side calls on its digest at once, although they enter the record only when someone makes those calls.

All steps form one *class*. The nodes with one tag form a class, and so do the column blocks with one tag. Indices count across all the trees of a proof, and a block's tag holds its column's index, so different nodes and blocks of a proof lie in different classes. A *name* is a word of an input, paired with a class that it should come from as a digest. A placed step names its roots, a node its children, and a later block the block before. A field of a bottom node gives one name for each block number of its column, and a walk follows the one that is last in its format. So an entry has at most one name for each class. The *walk* from a placed step goes back along its chain to step 0, and from the roots down the trees, following each name to its first match in the record. It reads a prefix, in which a column is *erased* if a node or block on the way to it is missing or, in a key proof, if its first word is not the $s$ of step 0.

An older entry *bars* at most one value for the digest of a new call. If the new call is a placed step, an older placed step bars its own digest, and an unplaced step or a side call bars its first word. If the new call is a node or a block, an older entry of the same class bars its own digest, and any other entry bars its name for that class, if it has one. A new call *hits* if its digest is barred. The record is *clean* if no call has hit. It is *bad* if it is not clean, or if some placed step passes its grinding and has a challenge in the set $\mathrm{Bad}$ of its prefix.

We will also read the record with some columns left out. Take a set of runs of honest provers, during each of which no other party makes a call. The *reading without* these runs treats a column entry as missing if it was first written in one of them and not opened there. It ignores the challenges of the steps that were first written in them.

**Lemma 1 (extraction).** Take any formats of the menu whose IOPs meet (KS), apart from its last clause, with one $\varepsilon$, and count only their challenges and proofs.

- (a) In the look-up run, $Z$ ever becomes bad with probability at most $c\varepsilon+c^2p/2$. If $Z$ is not bad and holds the verifier's calls on an accepted proof, then the extractor, run on the walk from the proof's last step, gives a witness.
- (b) The same holds in the reading without a set of runs, if each run's membership is fixed when it starts. Here the accepted proof must have none of its steps with a challenge, and none of its opened columns, among those that the reading ignores or leaves out.

*Proof.* (a) The $j$-th new call hits with probability at most $(j-1)p$. Four facts hold until the first hit.

1. A step has at most one predecessor and a name at most one match, since placed steps have distinct digests, as do the entries of any other class.
2. No walk changes. A new entry matches no name of an older one, and an older step is never placed later. The walk from a new step does not depend on its own answer.
3. Challenges are fresh. A new placed step has a digest that no side call holds and no older placed step has, so the side answers on that digest have not been drawn before. Its challenge is therefore uniform, and bad with probability at most $\varepsilon$.
4. The verifier's chain $x_0,x_1,\ldots$ is placed in order. Suppose that $`x_{i-1}`$ is placed. If $x_i$ were the older of the two, it would be unplaced, or placed after another step with the same digest, and either way $`x_{i-1}`$ would have hit.

So the walks read the verifier's own chain and opened columns, and (KS) applies.

(b) Entries that are left out still bar their values, so the hits are those of (a). Take a step that was not first written in one of the runs. If it is older than a run, its walk never reaches that run's new entries, by fact 2. If it is younger, the run has ended, and what the reading leaves out of it is settled. So the step's walk is again fixed when the step is called. ∎

With a single format and full tags, part (a) coincides with Lemma 4(a) of the tower analysis. Once the distance between the two runs is added in, extraction fails in $\mathsf{W}$, for these formats taken together, with probability no greater than

```math
D=c(\varepsilon+\nu)+c^2p/2.
```

## 3. Signing under a blinded key

### The scheme

A device's *seed* has 256 uniform bits. It is read only by KMAC, to derive children, and one child $\sigma$ is read only as follows. For a key name $\mathrm{id}$, which also names the ledger, the secret key is $`a=\mathrm{KMAC}_{\sigma}(0,\mathrm{id})`$, of 512 bits, and the public key is $y=F(a)$. For a context $x$ of at most 13 blocks and a *blinding word* $\alpha$, the blinded key is

```math
\mathrm{Blind}(x;\alpha,y)=u=(v,v'),\qquad v=\mathrm{cv}(x),\quad v'=\mathrm{cmp}(v;\alpha,y).
```

A signature is a key proof for $v'=\mathrm{cmp}(v;\alpha,F(a))$, with witness $(\alpha,a)$, and the compiled verifier checks it on $(u,s,\psi)$. Our Lean files and code call it a *row*.

The masks are the delicate part. Two different runs on the same masks can give away the witness, much as a repeated nonce does in a Schnorr signature. The signer keeps no state, so it derives its masks from a secret and from everything that could make two runs differ. $\mathrm{Sign}(\sigma,\mathrm{id},d,o;v,\alpha,s,\psi,\omega)$ computes $v'$ and the 512-bit key

```math
\kappa=\mathrm{KMAC}_{\sigma}(1,\mathrm{id},\text{format},d,o,v,v',\alpha,\omega,s,\psi),
```

and makes mask call $i$ on $(\kappa,\omega,o,d,i)$. Three of these inputs are new.

- $\omega$ is a word of the host's request. It will hide the masks even from someone who knows the seed.
- $o$ is a word from the signer's own random generator. The generator is *dead* if $o$ is constant, and *live* otherwise. We allow both.
- $d$ names the signer's program, since two programs could use the same masks differently. We require that runs with equal $(d,o)$ execute equal code, and that all programs meet (Z1) and (Z2) with one test and one sampler.

$\mathrm{Sign}$ refuses with probability about $\beta$, and then always refuses those arguments. No byte leaves the signer until a first pass has made every call of the run.

### Unforgeability

The attacker $\mathcal{A}$ faces $N_0$ seeds, and gets all their children except $\sigma$. It may ask for the public key of any $\mathrm{id}$, and call $\mathrm{Sign}$ on any arguments. It may *leak* a key, which gives it $a$ and every $\kappa$ of that key, or *open* a whole seed. Each seed has at most $N/N_0$ keys, and each key signs at most $m\le c$ times. Since $\mathrm{Sign}$ is a function of its arguments, cloning or resetting a device adds nothing. A key is *intact* if it has not been leaked and its seed has not been opened. $\mathcal{A}$ *forges* if it outputs an intact key $i$, a triple $(x,\alpha,s)$, and a key proof that is accepted on $\mathrm{Blind}(x;\alpha,y_i)$ and $s$, although $i$ never signed $s$.

The usual argument simulates every signature and then extracts from the forgery. We use another known argument, which goes the other way (Section 10). We extract in the real game, where we hold all the keys. The extracted witness either differs from the real one, which gives a collision, or contains the true secret. Only then do we simulate, and only that one key's signatures, to show that $\mathcal{A}$ could not have known which of the many preimages of $y$ was the true one. The first of three lemmas turns a collision of chaining values into a collision of BLAKE3 itself.

**Lemma 2 (chaining values).** If $x\ne x'$ and $\mathrm{cv}(x)=\mathrm{cv}(x')$, then $`h_{\mathrm{bl}}(x\Vert 0)=h_{\mathrm{bl}}(x'\Vert 0)`$, where $0$ is the zero block.

*Proof.* Both inputs fit in one chunk. There the last compression reads only the chaining value, the block, counter 0, length 64 and fixed flags. ∎

**Lemma 3 (guessing the secret).** For any $F$ from 512 bits to 256 and a uniform $a$, a list of $j$ guesses computed from $F(a)$ contains $a$ with probability at most $jp$.

*Proof.* Each of at most $2^{256}$ images has $j$ guesses, among $2^{512}$ values. ∎

The third lemma is zero knowledge. The simulator $\mathrm{Sim}(u,s,\psi)$ draws all column digests at random, makes the calls for nodes, steps and the first challenge, and takes the prover's messages from the sampler. At the end it writes the $\ell$ opened columns into $f$, under the digests that it drew for them. It reproduces not only the proofs, but also the part of the record that the extractor will read.

**Lemma 4 (simulation).** Consider $m\le c$ runs of a prover that meets (Z1) and (Z2), on true statements. Suppose that each mask input holds a field of $e$ uniform bits that reaches nothing but such inputs. Fields are drawn independently, and two runs on the same draw have equal arguments or differ in the rest of their mask inputs. (The field is $\kappa$, one per run, or $\omega$, which runs may share and which also enters them through $\kappa$.) Let $Z^{-}$ be $Z$ without the mask entries and unopened columns of these runs. Then, in the look-up run, replacing the runs by $\mathrm{Sim}$ changes the joint distribution of the witnesses, $\mathcal{A}$'s view, all digests and $Z^{-}$ by at most

```math
z=m(\beta+c2^{-383}+2c2^{-e}).
```

This includes the probability that some other call meets a column of a run before it is opened, or one that is never opened.

*Proof.* Fix the witnesses. Here $\mathcal{A}$ stands for all other parties. It is idle during a run, and a repeated request returns stored bytes. We stop the game at the first failed test, and proceed in three steps.

1. Answer the mask calls from a private table. Everything else is then independent of the secret field, and of the 576 unused bits of each answer. So another call, or a run on another draw, meets a run's mask inputs with probability at most $2^{-e}$, and a backward call meets one of their answers with probability at most $2^{-569}$.
2. The masks are now true randomness. Answer the column calls from a private table too, and copy the opened entries to $Z$ at the end of the run. A call's tag names one column index, so by (Z2) the call meets a run's column with probability at most $2^{-512}$ before the run, and an unopened one with at most $2^{-512}$ after it. A backward call must guess the 1,344 bits of the answer that lie outside the digest.
3. The column digests are now uniform and independent of the masks. Nodes, nonces and challenges are functions of $f$, the digests and earlier prover messages, so by (Z1) prover and $\mathrm{Sim}$ agree on passing views. We may therefore bound failed tests in $\mathrm{Sim}$'s run. There each node and each step with roots holds four fresh digests, and each later step holds a fresh digest and 128 fresh bits. An older call can meet only an input with its own tag, nonce aside, and does so with probability at most $2^{-384}$. Otherwise all challenges after the first are uniform, and the run fails with probability at most $\beta$. Step 0 and the side calls need not be fresh, since (Z1) holds for any first challenge.

Summing over calls and runs gives $z$. ∎

**Theorem 1 (unforgeability).** Let the IOP meet (KS), (Z1) and (Z2), and let seeds and programs be used as above. Then $\mathcal{A}$ forges in $\mathsf{W}$ with probability at most

```math
D+\mathrm{Col}(\tau)+2N_0\,\mathrm{prf}(\tau)+Nm(\beta+c2^{-382})+Np,
```

where $\tau$ is the time of $\mathcal{A}$, all signers, the table of $f$ and one extraction.

*Proof.* A collision finder $\mathcal{B}$ draws the seeds, and runs $\mathcal{A}$, the real signers and the final verifier in the look-up run. Except with probability $D$, Lemma 1 turns a forgery into $(\alpha',a')$ with $v'=\mathrm{cmp}(\mathrm{cv}(x);\alpha',F(a'))$. If $F(a')\ne y_i$, Lemma 2 gives $\mathcal{B}$ a collision. If $F(a')=y_i$ but $a'\ne a_i$, then $(a',a_i)$ is one. So suppose that $a'=a_i$.

Let $`\mathrm{Ext}_i`$ be the extractor run on $Z^{-}$, taken for the runs of key $i$. On a clean record it agrees with the extractor on $Z$. No walk reads a mask entry, and steps are placed alike in both records. A column of key $i$ holds a message other than $s$ and is the only match of its name, so it is erased whether or not it is present. What remains to bound is the event $S_i$ that the forgery names key $i$, which is intact, and $`\mathrm{Ext}_i`$ outputs $a_i$.

This event can be recognized in time $\tau$. Fix a seed, and stop if it is opened. Replace first its children and then $`\mathrm{KMAC}_{\sigma}`$ by random functions, at a cost of $`2\,\mathrm{prf}`$ for all its keys together, since the distinguisher tests whether $S_i$ holds for any of them. Now fix one of its keys $i$, by order of appearance, and stop if that key is leaked. Its $\kappa$ are uniform, so Lemma 4 applies with $e=512$. After that, $a_i$ is read only through $y_i$, and Lemma 3 bounds $S_i$ by $p$. Sum over keys and seeds. ∎

$D$ and $\mathrm{Col}$, the terms that hit 1 at roughly $2^{128}$ work, are not multiplied by the number of keys, although the signers' own work is included in $c$ and $\tau$. Even when $2^{30}$ keys each sign $2^{64}$ times, $`Nm\beta<2^{-27}`$ holds. This bound and the others in Sections 3 to 5 and 7 are evaluated by [figures.py](../../code/keys/hash-key-blinding/bounds/figures.py).

A signer in software cannot name its own code, but fresh randomness can stand in for $d$. Suppose that the game draws each $o$ or, for a host's own keys, a word that is hashed into each $\omega$, and that no key proof is made twice from the same drawn word. Barring a collision no arguments then repeat, so the code may change from one signature to the next, at a further cost of $Nm^2p$. Restoring a memory snapshot repeats the word and breaks this hypothesis. With a dead generator and a false $d$ together, our signer gives its key away (Section 9).

Section 4 needs strong unforgeability, where a new proof on an old message also counts. Now $s$ no longer separates the forger's columns from the signer's. So we ask that extraction succeed with the unopened columns of any one signer of $s$ left out, and pay for each such signer.

**Corollary 1 (strong unforgeability).** Let at most $\Lambda$ keys run $\mathrm{Sign}$ on any one message $s$. Count as a win any accepted key proof on $\mathrm{Blind}(x;\alpha,y_i)$, with $i$ intact, that $i$ did not return on these $u,s,\psi$. Then the bound of Theorem 1 grows by $\Lambda c\varepsilon$.

*Proof.* Rank the signers of a message by their first runs on it, refused or not, so that a run's rank is known when it starts. For $j\le\Lambda$, let *reading* $j$ be the reading without the runs of rank $j$. The hits are the same in all readings, so Lemma 1 holds for $Z$ and the $\Lambda$ readings together with $(\Lambda+1)\varepsilon$ in place of $\varepsilon$.

If $i$ never signed $s$, argue as in Theorem 1. Otherwise let $i$ be its $j$-th signer, and suppose that no other call meets a column of $i$ before it is opened, or one that is never opened. On steps with this $s$, reading $j$ is then the walk in $Z^{-}$, since columns under other messages are erased in both. If the proof's last step was first written in a run of $i$, a clean record gives that run's bytes. A refused run opens no column, so this run was released, and there is no win. If not, any step that the proof shares with a run left out of reading $j$ has this $s$ in its step 0, so the run is one of $i$. If such a step has a challenge, it comes after all the roots and sees only that run's tree. In the finished reading at most $\ell$ of its columns are unerased, and it is not a last step, so by the last clause of (KS) its challenge is not bad. By our supposition the verifier calls no column that is left out, so $`\mathrm{Ext}_i`$ gives a witness. Finish as before, adding the excluded event to $S_i$. Lemma 4 has already counted it. ∎

The cap matters: with $\Lambda=N=2^{30}$ the bound gives only 101.9 bits.

Theorem 1 asks for a message that the key never signed, under any blinding. The games of [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) (Definition 2) and [Eaton, Lepoint and Wood](https://eprint.iacr.org/2023/380) (Figure 3) also count an old message under a new blinding. Corollary 1 covers that case: the proof is new for its $u,s,\psi$, or else two blinding words give one $v'$, which is a collision by Lemma 2. Those games have one key, so $\Lambda=1$ and the bound keeps 127.6 bits. Corollary 1 is classical. For quantum attackers, let signer and verifier compute $s$ as $h'(u,\text{message})$. Then a message that is new for its $(v,\alpha)$ gives a new $s$ or a collision, which the collision finder can output, so the bounds of Theorems 1 and 3 cover this case too.

### Unlinkability

In this game $\mathcal{A}$ picks all the seeds. It names $N_2$ pairs of a key and a word $v$, and for each the game draws $\alpha$ and shows $v'$. For each new $(s,\psi)$ under one of these blinded keys the game draws $\omega$. $\mathcal{A}$ names $d$ and $o$ and sees the key proofs, $N_1$ in all. A simulator sees only which blinded key is meant, the words $v,s,\psi$, and which requests repeat. It may write into $f$.

**Theorem 2 (unlinkability).** Under (Z1) and (Z2), with programs used as above, the views of $\mathcal{A}$ in the game in $\mathsf{W}$ and in its simulation differ by at most $`2c\nu+N_2\,\mathrm{prf}_h(\tau)+N_1(\beta+3cp)`$, where $\tau$ is the time of $\mathcal{A}$, the simulator and the table of $f$.

*Proof.* The word $\omega$ enters only mask inputs, directly and through $\kappa$, so Lemma 4 applies with $e=256$. After that only $v'$ reads $\alpha$. Replace $v'$ by a uniform word, one blinded key at a time. ∎

So an attacker tells the key proofs of any two keys apart, for any such programs and any messages, with at most twice this advantage. With $N_1=N_2=2^{40}$, $c=2^{128}$, $\beta=2^{-121}$ and the generic $`\mathrm{prf}_h`$, that is about $2^{-80}$. The guarantee is computational, but the only secrets that it needs are $\alpha$ and $\omega$, so it holds against someone who later obtains every seed.

At BLAKE3's claimed level, $`\mathrm{prf}_h=\tau/2^{128}`$, the figure reaches 1 at about $\tau=2^{87}$. This $\tau$ includes the simulator, which makes about $2^{11}$ calls per key proof of our instance. So the figure is $2^{-36}$ even for an idle attacker, and it is vacuous from about $N_1=N_2=2^{58}$. For a single target, as in the game of Eaton, Lepoint and Wood (their Figure 2), a reduction that holds the seeds makes the other blinded keys and their key proofs itself. Then $N_2=1$, and the figure reaches 1 at about $\tau=2^{127}$. Theorem 2 does not cover the game of Balumuri, Eaton and Lamontagne (their Definition 3), in which the attacker names the blinding and the key is hidden.

### Why the secret has 512 bits

Theorem 1 never assumes that $F$ is one-way. A collision-resistant function that compresses enough is one-way already, as [Rogaway and Shrimpton](https://eprint.iacr.org/2004/035) show in their Theorem 7, and Lemma 3 is the counting step of that argument. Secrecy thereby moves into KMAC256, which claims 256 bits, and for $N=2^{30}$ keys the last term $Np$ is only $2^{-226}$.

A 32-byte secret would cost the device just as much. But a reduction to one-wayness that guesses the attacked key would end in $N\tau/2^{128}$ at BLAKE3's claimed level, which leaves about 98 bits. [Bernstein and Hülsing](https://eprint.iacr.org/2019/492) avoid the guess in their Theorem 38, by a tight reduction to multi-target forms of second-preimage and decisional second-preimage resistance.

At generic values the long secret gains just one thing, a margin against leakage. Let $\mathcal{A}$ also learn $\Delta$ bits of each $a_i$, through efficient functions of $a_i$ and its view that make no call. Guessing these bits in Lemma 3 multiplies the last term by $2^{\Delta}$. A leak of 200 bits from each of $2^{30}$ keys raises it only to $2^{-26}$, whereas against $2^{128}$ guesses a 32-byte secret has just 98 bits to spare. The child $\sigma$ has no such margin.

The counting is easy to spoil. One secret must meet $F$ under only one naming block, since two images would show 512 bits. If other derivations read the seed too, every hash that reads it must be modeled as an oracle. And Theorem 1 does not cover one key used under two oracles, or with two ways of computing the message.

### Quantum attackers

Now let $\mathcal{A}$ make $q$ quantum *queries* beside the $c$ classical calls, where both bounds hold on every branch of a run. Zhandry's [compressed oracle](https://eprint.iacr.org/2018/276) keeps a record for such queries, in superposition. We use it as in Sections 2 and 3 of [the tower analysis](../recursion/short-proof-tower.md). The record $Z$ consists of the history $H$ of calls and a database $\mathcal{D}$ of at most $q$ entries in superposition. A call at a point in neither returns a fresh value, and in the look-up run a backward step searches $Z$.

Such a record has no order in time, so we cannot place steps as they arrive. We read all of it as the key proofs' format instead. Each step number is a class, step $i>0$ names step $i-1$ and any roots, and a walk has a prefix only if it ends in a step 0 with the format's constant. A step that fails its grinding has no digest. This is a *layout* in the sense of that page, and *clean* now means that no class repeats a digest. Order the slice with the side calls last. We take four facts from Lemmas Q, 2, 4(b) and 5 there.

- Fix the answers to all side calls first, as a table. For all but a fraction $2^{-128}$ of tables, this raises $\varepsilon$ only to $\varepsilon^{+}=(1+2^{-18})\varepsilon$. The lemma needs $\varepsilon\ge 2^{-210}$ and prefixes of at most $2^{218}\varepsilon$ bits. Ours have under $2^{27}$ bits, so $\varepsilon\ge 2^{-190}$ is enough.
- Let $R_1$ be the look-up run with that table as fixed code, and $R_2$ the look-up run on the whole slice. Then $R_1$ is within $\delta_0/2$ of the real run and of $R_2$, where $\delta_0=2\sqrt{32\nu}\,\min(q+c,\,q+\sqrt{(q+1)c})$.
- For a good table, the record measured at the end of $R_1$ is bad with probability at most $\Phi^2$, where we round up to $\Phi=\delta_0+\delta_1+(1+2\delta_0+2\delta_1+2\sqrt{\pi})(2q+\sqrt{c})\sqrt{\varepsilon^{+}}$, with $\pi=(q+c)p$ and $\delta_1=4q\sqrt{\pi}+4.3\sqrt{(q+1)c\pi}$.
- A machine with quantum RAM can keep the record of $R_2$ in hash tables that fail with probability at most $\varepsilon'$ per step, which larger tables make smaller. For $q+c\le 2^{200}$ it stays within $\delta_3=6(q+c)(\sqrt{\varepsilon'}+2^{-700})+2^{-(q+c)/16}$ of $R_2$, its last reading included.

**Theorem 3 (quantum unforgeability).** In the setting of Theorem 1, let $\varepsilon\ge 2^{-190}$ and $q+c\le 2^{200}$, and let a signer's run have at most $2^7$ *layers*, or sets of calls whose inputs, nonces aside, are fixed together. Take $\mathrm{Col}$ and $\mathrm{prf}$ against machines with quantum RAM, at the time $\tau$ of $\mathcal{A}$, all signers, one step of the hash tables for each query and call, and one extraction. Then the probability of a forgery satisfies

```math
\sqrt{P_{\mathrm{forge}}}\le\delta_0+\delta_3+\sqrt{\Phi^2+2^{-128}+\mathrm{Col}+2N_0\,\mathrm{prf}+N(z'+\delta_3+\sqrt{p})^2},
```

where $z'=\sqrt{m\beta+mc2^{-382}}+2^8m\sqrt{q2^{-384}}+4q\sqrt{m2^{-510}}$.

*Proof.* Verify the forgery by calls, and measure $Z$ once at the end. Let $\mathrm{Ext}^{*}$ be the extractor run on $Z$ without its mask entries and without the columns whose first word is not the forgery's $s$. On a clean record it agrees with the extractor on $Z$. Let $S_i$ be the event that the forgery names key $i$, which is intact and never signed $s$, and that $\mathrm{Ext}^{*}$ outputs $a_i$.

*Down to one key.* Pass to $R_1$, at a cost of $\delta_0/2$. There a forgery needs a bad table or record, a collision or some $S_i$, as in Theorem 1. The first has probability at most $\Phi^2+2^{-128}$. For the rest, pass to $R_2$ and then to the machine with tables, at $\delta_0/2+\delta_3$. Since $\sqrt{x^2+(\mathsf{d}+y)^2}\le\mathsf{d}+\sqrt{x^2+y^2}$, this cost moves outside the root. The machine finds the collision, and recognizes the $S_i$, so we replace the PRFs of one seed there, as in Theorem 1. Fix a key $i$ and return to $R_2$, at $\delta_3$. Stop if $i$ is leaked, answer repeated requests to it with stored bytes, and halt at its first refusal. Each remaining run of $i$ now starts from a fresh uniform $\kappa$. It is enough to show that "$S_i$ or a refusal" has amplitude at most $z'+\sqrt{p}$.

We change the runs of $i$ in four stages of hops, like those in the proof of Theorem 2 of the tower analysis. An *overlay* is a list of entries in the history, which every step and the last reading use in place of whatever lies beneath. Each hop has the form $\sqrt{P}\le\mathsf{d}+\sqrt{P'+\mathsf{h}}$. We stop both runs by one rule on the history, which fires with probability at most $\mathsf{h}$ in the new run, and $\mathsf{d}$ sums the errors of single steps, taken on the new run. $\mathcal{A}$ is idle while $i$ signs.

1. *Fresh masks and columns.* Let the mask calls, and then the column calls, write fresh values to the overlay, and stop if $H$ or the overlay holds one of their points. Where $\mathcal{D}$ holds none, the real calls give fresh values too. An older entry can equal only the call with its tag. It does so with probability at most $2^{-512}$, by the fresh $\kappa$ or by (Z2), since the masks are independent of all older entries. So $\mathcal{D}$ meets a layer with weight at most $q2^{-512}$, and the layer's error is at most twice the root of that.
2. *Drop what is never shown.* At the end of a run delete its mask entries from the overlay, and in a second hop its unopened columns. Keep the deleted entries aside, unread, and stop at a call that meets one, forward or backward. A forward step names one index, and given all that the new run reads, it meets a given run's deleted entry there with probability at most $2^{-512}$. In the first drop this is because nothing else reads $\kappa$. In the second it is (Z2), since the view passed and the masks are now read only through it. A backward step must guess 576 or 1,344 unread bits, for one of at most $2^7$ or $2^{16}$ entries. So each drop has $\mathsf{d}=2q\sqrt{m2^{-510}}$ and $\mathsf{h}=cm2^{-510}$. $\mathrm{Ext}^{*}$ reads no deleted entry, because $i$ never signed $s$.
3. *Simulate.* The values of all columns are now uniform and independent of the masks, and the challenges depend on the masks only through earlier messages. By (Z1), $\mathrm{Sim}$ gives each passing view, and hence a refusal, the same probability, and it writes the opened columns to the overlay. A failed search for a nonce depends only on the answers. This hop is exact.
4. *Fresh challenges.* Let the nodes and the steps after step 0 write fresh values to the overlay too, treating all nonces of a step as one layer. A node or a step with roots holds four fresh digests, and a later step holds a fresh digest and 128 fresh bits. So an older entry meets the layer with its tag with probability at most $2^{-384}$, and we argue as in hop 1.

Hops 1 and 4 have at most $2^7$ layers in each run, which gives $\mathsf{d}=2^8m\sqrt{q2^{-384}}$. An entry of the history can meet only the layer with its tag, so the terms $\mathsf{h}$ of all hops sum to less than $mc2^{-382}$. In the last run all challenges after the first are uniform, so a refusal has probability at most $m\beta$. And $a_i$ is read only through $y_i$, so $S_i$ has probability at most $p$ by Lemma 3. ∎

The bound limits the honest load, because the signers' calls count in $c$ and the collision finder has to run them all. At $N=2^{30}$ and $m=q=2^{64}$ the term $Nz^{\prime 2}$ is only $2^{-27}$, but those $2^{94}$ key proofs push $\Phi$ above 1, and the bound is vacuous. Section 6 evaluates it at loads where it is not.

These hops also yield unlinkability, on condition that no hidden word is used for two different runs.

**Corollary 2 (quantum unlinkability).** In the game of Theorem 2, let each $\omega$ serve one choice of $d$ and $o$, let $q+c\le 2^{200}$, and let runs have at most $2^7$ layers. Take $`\mathrm{prf}_h`$ against machines with quantum RAM, at the time $\tau$ of $\mathcal{A}$, the simulator and the hash tables. Let an event in $\mathcal{A}$'s view have probability $P$ in the game and $P'$ in its simulation. Then $`\sqrt{P}\le\mathsf{d}_0+\sqrt{P'+\mathsf{h}_0}`$, and likewise with $P$ and $P'$ swapped, where

```math
\mathsf{d}_0=2\delta_0+2\delta_3+2N_1\sqrt{qp}+2^8N_1\sqrt{q2^{-384}}+4q\sqrt{N_1p},\qquad \mathsf{h}_0=N_2\,\mathrm{prf}_h+N_1(\beta+4cp).
```

*Proof.* Pass both games to their look-up runs on the whole slice, at $\delta_0$ each, which an overlay does not change. Halt both at the first refusal. Hops 1 to 3 hold in both directions, for all $N_1$ runs together, with $\omega$ in place of $\kappa$. The mask layer now costs $\mathsf{d}=2N_1\sqrt{qp}$ and $\mathsf{h}=N_1cp$, and the first drop $\mathsf{d}=2q\sqrt{2N_1p}$ and $\mathsf{h}=2N_1cp$. The second drop adds less than $q\sqrt{N_1p}$ to $\mathsf{d}$. Hop 4 bounds the refusals beside $\mathrm{Sim}$, and with the column layer it gives the term in $2^{-384}$. The remaining parts of $\mathsf{h}$ sum to less than $N_1(\beta+cp)$. After hop 3 only $v'$ reads $\alpha$, and we replace it on the machine with tables, at $\delta_3$ each way. ∎

Taking $q=c=2^{64}$, $N_1=N_2=2^{40}$ and $\varepsilon'=2^{-230}$ yields $`\mathsf{d}_0<2^{-41}`$. Provided that $\mathcal{A}$ does little other than its queries, the tables increase $\tau$ to roughly the cost of $2^{69}$ BLAKE3 calls. Setting $`\mathrm{prf}_h=2\tau/2^{128}`$, a cautious quantum level, makes the term $`\mathsf{h}_0`$ roughly $2^{-18}$. The two probabilities differ by at most $`\mathsf{h}_0+2\mathsf{d}_0`$. The level is assumed against machines that hold the tables, which here take up to $2^{95}$ qubits of quantum RAM. At that level, with tables sized to the queries, $`\mathsf{h}_0`$ reaches 1 near $q=2^{82}$, or with an idle attacker near $N_1=N_2=2^{56}$, since $\tau$ includes the simulator.

The corollary draws $\alpha$ and $\omega$, while the host of Section 4 derives them from the secrets of its plans. Under the conditions of Proposition 3, first make the derived words uniform on the machine with tables. This adds $2\delta_3$ to $`\mathsf{d}_0`$. It adds $`3\,\mathrm{prf}_h`$ per plan and $N_1^2p$ to $`\mathsf{h}_0`$, which becomes roughly $2^{-16}$ for $2^{40}$ plans. This covers the blinded keys and key proofs alone. Link proofs also read $\alpha$, and we simulate them only against classical attackers.

## 4. Linking the keys to a policy

A key proof shows that somebody holds the key inside $v'$. The link proof must show that it is the right key. So we first need to say how the ledger records who owns what.

### Groups and accounts

We borrow our groups from [the specification](../systems/recursive-design-specification.md) of the recursive design, a ledger that checks sums and signatures inside hash-based proofs that anyone can merge. The bounds below are for a ledger that authorizes groups by key proofs and link proofs only. A transaction has groups $j=0,\ldots,J-1$, with $J\le 2^{10}$, and each publishes one *group word*

```math
A_j=h(h(\gamma,k_1,\ldots,k_4),\rho),\qquad k_i=h(K,b_i),\qquad\gamma=h(\zeta,\mathit{lo},\mathit{hi}),
```

with each $h$ under its own tag. From the inside out:

- $K=h(t,\mathit{rt},\eta)$ is an *account*. It commits to a threshold $t$ and to the root $\mathit{rt}$ of a depth-4 tree, whose 16 positions are its *seats*. A member's seat holds the leaf $h(\tilde{y},y)$, and an empty seat holds 0. Here $y$ is the member's public key from Section 3, which the specification calls the token key tk. The word $\tilde{y}$ is the member's signature key in the specification, and enters only the leaf. As $K$ never changes, $y$ must be fixed when the account is made.
- $k_i$ is the *address word* in slot $i$ of the group, a commitment to the account.
- $[\mathit{lo},\mathit{hi})$ is a hidden *range* of consecutive groups, which one account approves together.
- $\rho$ commits to the actions. The random words $b_i$, $\eta$ and $\zeta$ make the other commitments hiding, with one $\zeta$ per group.

The txid is a value of $h$. It hashes all the $A_j$, the memo, the payouts (public outputs) and the expiry. It covers neither the fee nor the *anchor*, the state of the chain against which notes are proved. Instead the last group's $\rho$ binds a change value and a fee cap, and anyone who holds that group's spend witness can set the fee below the cap. The fee comes out of that change value.

That witness belongs to the group's third kind of proof, its *spend proof*, which checks the actions. It opens $\rho$ in $A_j$ and $`A_{j-1}`$, and reads neither the txid nor $K$. Its relation is the action statement of [the recursive design](../systems/recursive-design.md) (V in §10 of the specification, with no virtual action), whose $D_j$, $`\mathsf{ak}_i`$ and second argument of $D_j$ are our $A_j$, $k_i$ and $\rho$. We use three of its conditions.

1. $A_j=h(h(\gamma,k_1,\ldots,k_4),\rho)$ is computed from the witness, with $\gamma$ and the $k_i$ left unopened.
2. Slot $i$ shows two words, both 0 if it is unused. For an output they are a value of $`h_{\mathrm{cm}}`$ and a value of $`h_{\mathrm{pad}}`$. For a spend they are *nullifiers*, the values that mark a note as spent: $`h_{\mathrm{nf}}(h_{\mathrm{mk}}(\mathit{nk},k_i,\mathit{rcm},\psi'),e')`$ at two *epochs* $e'$, or periods of the chain, on the $k_i$ of that slot. The words $\mathit{nk},\mathit{rcm},\psi'$ are the note's $\mathsf{nk},\mathsf{rcm},\psi$ in the recursive design.
3. The group's *change word*, which commits to any change, is 0 or a value of $`h_{\mathrm{cm}}`$.

A transaction *shows* a nullifier if it appears in a slot or a change word. Since a nullifier hashes its note's address word, a group cannot spend a note without committing to that note's account.

**Lemma 5 (a spend names its account).** Take a witness of the spend relation for group $j$, and a note with address word $k$ and known words $\mathit{nk},\mathit{rcm},\psi'$. If the group shows a nullifier of the note, at any epoch, then $k=k_i$ for some $i$, or the witness and the note give a collision. So if $k=h(K,b)$ with $b$ known, every opening of $A_j$ on one account has this $K$, or gives a collision.

*Proof.* The nullifier is a value of $`h_{\mathrm{nf}}`$. If the word shown is 0, or is computed under another tag, we hold a preimage of 0 or a collision across tags. Otherwise it is a nullifier of some slot $i$. Then the two calls of $`h_{\mathrm{nf}}`$ have equal inputs or collide, and so do the two calls of $`h_{\mathrm{mk}}`$, as in Lemma 2(b) of [the ledger from hashes and signatures](../systems/hash-signature-ledger.md). Likewise two openings of $A_j$ agree in $k_i$, and two openings of $k_i$ agree in $K$, or they collide. ∎

Theorem 6 takes the witness from an accepted spend proof by Lemma 1.

### Authorizing a group

Each group has $r=2$ blinded keys. Their chain starts from the group word, its index and its predecessor, with indices taken cyclically. Validators compute the two blocks $x_j$, the start $v_0$ of the chain and the group's message $s_j$ as

```math
x_j=(A_j,0)\Vert(j,A_{j-1}),\qquad v_0=\mathrm{cv}(x_j),\qquad s_j=h'(v_0,\mathrm{txid}).
```

Group $j$ is *authorized* by words $v_1,\ldots,v_r$, a label $\psi$, a key proof on $`((v_{n-1},v_n),s_j,\psi)`$ for each $n\le r$, and a zero-knowledge link proof. The statement of the link proof is $v_r$ alone, and its relation $L$ has three conditions, which take [34 compressions](../../code/keys/hash-key-blinding/circuits/images.out) in all.

- **(L0)** $v_r=\mathrm{cv}((A,\mu)\Vert(j,A')\Vert(\alpha_1,y_1)\Vert\cdots\Vert(\alpha_r,y_r))$, where every input is part of the witness.
- **(L1)** $A$ opens as a group word with all its address words on one account $K$, and with $`\mathit{lo}\le j<\mathit{hi}<2^{16}`$. The account $K$ opens, with $t\le r$.
- **(L2)** If $j=\mathit{lo}$, then for each $n\le\max(t,1)$ a leaf $`h(\tilde{y}_n,y_n)`$ has a path to $\mathit{rt}$, and these leaves lie at strictly increasing seats. Otherwise $A'$ opens on the same $K$, $\mathit{lo}$ and $\mathit{hi}$.

So members sign only the first group of a range, and each later group leans on the one before it. The key proofs carry the public $v_0$ to $v_r$, which barring a collision forces $A=A_j$, $`A'=A_{j-1}`$ and $\mu=0$. Section 5 finds a use for $\mu$.

Key proofs with $j=\mathit{lo}$ and $n\le t$ are *real*. The host signs the others, the *dummies*, under throwaway keys, so that all groups have one shape. For a range with no spend it uses a throwaway account with $t=1$.

The spend proof, the link proof and $\mathrm{Sign}$ read no output of each other, and the first two read no txid. Once the groups and signers are fixed, the host can therefore make its proofs before, during or after the signing, and its dummies as soon as it knows the txid. This is the either order that we were after.

### What the device checks

A device stores only its seed. It *enrolls* an account $K$ by recomputing it from the list of members. It checks that $1\le t\le\min(r,\text{members})$, that the members' leaves are nonzero, and that their keys $y$ are distinct and include its own. It returns a MAC on the account and its own key, for later requests to carry. Unless a MAC is forged, that key signs only for accounts that it has enrolled, a fact that we need just for Lemma 6.

A request to sign holds the actions of one range with their $\zeta$ and $b_i$, the other group words, the memo, the payouts, the expiry and $`\alpha,\omega,\psi,v_{n-1}`$. The device displays the actions to the user and rebuilds $`A_{\mathit{lo}},\ldots,A_{\mathit{hi}-1}`$ on $K$, with $\mathit{hi}\le J$. It puts these words at their places among the others, and itself computes the txid and then $`s_{\mathit{lo}}`$. It refuses a range whose inputs exceed its outputs. If the range holds the last group, the payouts and the change value, which includes the fee, count as outputs, and are displayed with the fee cap. For a shared account it signs only if everything is displayed. On approval the device makes one key proof, and for the analysis we *log* $(K,\mathrm{txid},\mathit{lo},\mathit{hi})$ for its key. A device's keys sign by this rule only.

The host is not trusted. So in this paragraph and in Theorems 4 and 6, an intact key is an intact key of a device, and the host's own keys count as leaked. An account is *honest* if an intact key enrolled it. A seat *holds* the key $y$ if its leaf is $h(\tilde{y},y)$ in the list from which the account was enrolled, and it is *corrupt* if it holds a key that is not intact. We say that $\mathrm{Met}(K,\mathrm{txid},\mathit{lo},\mathit{hi})$ holds if $t$ seats are each corrupt or hold a key with this log entry. In words, the policy was met, counting the corrupt members as having approved.

The next theorem takes the witness of each proof as given, and involves no probability. Under aggregation the chain is checked inside a batch, which exposes only $s_j$. So the theorem takes the chain's words and the txid as claimed values, $`v'_n`$ and $\chi$.

**Theorem 4 (the link).** Let each group $j$ of a transaction have words $`v'_0,\ldots,v'_r,\chi`$ with $`s_j=h'(v'_0,\chi)`$, a witness of $L$ on $`v'_r`$, and witnesses $`(\alpha'_n,a_n)`$ of its key proofs on $`(v'_{n-1},v'_n)`$ and $s_j$. Then, barring a collision, each group has its address words on one account $K$ and lies in its range $[\mathit{lo},\mathit{hi})$. If $K$ is honest, then $\mathrm{Met}(K,\mathrm{txid},\mathit{lo},\mathit{hi})$ holds, or some $a_n$ of group $\mathit{lo}$ is the secret of an intact key that never signed $`s_{\mathit{lo}}`$.

*Proof.* Each step holds unless it exhibits a collision. Validators computed $s_j$, so $`v'_0=\mathrm{cv}(x_j)`$ and $\chi=\mathrm{txid}$. The key proofs extend this to $`v'_r=\mathrm{cv}(x_j\Vert(\alpha'_1,F(a_1))\Vert\cdots)`$. Condition (L0) is a second chain to $`v'_r`$, so by Lemma 2 the two have the same blocks: $L$ opens the true $A_j$, $j$ and $`A_{j-1}`$, and $y_n=F(a_n)$.

If $j>\mathit{lo}$, then (L2) opens $`A_{j-1}`$ on the same $K$ and range, and group $j-1$'s own witness must open it alike. So we can descend to group $\mathit{lo}$. There an honest $K$ opens to its true $t$ and $\mathit{rt}$, and $t$ paths end at the leaves of distinct seats. If $\mathrm{Met}$ fails, one of these seats holds an intact key $i$ without the log entry, and $a_n=a_i$ for that $n$. Had $i$ signed $`s_{\mathit{lo}}`$, it would have computed it from this txid, $\mathit{lo}$ and $`A_{\mathit{lo}}`$. It rebuilt $`A_{\mathit{lo}}`$ from an account and a value of $\mathit{hi}$, both of which $`A_{\mathit{lo}}`$ fixes. So it would have the log entry. ∎

The second alternative is what the proof of Theorem 1 bounds, and Theorem 6 puts the two together.

Barring a collision, a log entry means that groups $\mathit{lo}$ to $\mathit{hi}-1$ of that txid are the ones that the user saw. For the value displayed to be the value that the account loses, no other note may have the nullifier of a displayed note. That rests on the tower's fourth level, a *history proof* that a note has stayed unspent (Sections 1 and 5 of [the tower analysis](../recursion/short-proof-tower.md)), and on a fourth use of the random-oracle heuristic. It lies outside the bounds on this page.

### Sending a payment twice

A host first makes a *plan*, which fixes the groups but not the txid. It may then release several *versions*, or authorized transactions made from that plan. A version that changes only the fee or the anchor reuses every key proof. But the same txid may also be signed again, as when the device answers one request twice, and then a dummy can give itself away. If the device's key proof changes while the stored dummy stays the same, an observer of both versions can infer that the group's two key proofs have different makers. We would like two versions to share all of a group's key proofs or none.

So the host derives its randomness with some care. For each plan it hashes a viewing secret and a fresh word to a key, which is secret as long as one of the two is. From that key it derives a *plan secret* $\theta$, each group's $\zeta$ and the $b_i$ of slots that spend nothing, and then it erases the key. No device or prover gets $\theta$. Let $Q$ list the signers' seats in all the plan's ranges, and for each group put $Y=(\text{format},v_0,Q)$, where $Q$ enters as one word, its hash. The blinding word $\alpha_n$ is $h(\theta,Y,n)$, and so, under another tag, is a dummy's $\sigma$, its *dummy seed*. A throwaway account is keyed from $\theta$, the format and $\mathit{lo}$.

Once the txid is known, the host opens a *session* over all its ranges, for one format and one $Q$. It draws a word $\varphi$ and puts

```math
\omega=h(\theta,Y,n,s_j,\varphi),\qquad\psi=h(\theta,Y,s_j,\varphi).
```

It makes all its own key proofs, with $o$ empty, sends the requests, and keeps the key proofs and $\psi$. The label is what holds a session together: a group's key proofs must all verify under one $\psi$, so one group cannot mix those of two sessions. A session reloaded from disk signs and sends nothing. For a missing key proof it accepts a device's reply that verifies on the right statement and uses the least nonces.

There is also a *repeatable* mode, in which a device answers the same request with the same bytes. There $o$ is empty, $\varphi$ also hashes the signers' $d$, and a device refuses a request that names a $d$ other than its own.

**Lemma 6 (all or none).** Let each real key proof be approved once for each $\psi$, or let the mode be repeatable and the requests unaltered. Let the host be honest, with each $\varphi$ fresh and each plan's key and $\theta$ hidden. Let all signers, the host's keys among them, stay intact and use programs as in Section 3, and let each key of a device sign only for accounts that it has enrolled. Take two versions on the host's own words $v_n$. Except with the probability of Corollary 1, plus $`3\,\mathrm{prf}_h`$ per plan, they share in each group all key proofs or none. If each version comes from a single session, the same holds across groups. The $v_n$ of a group change exactly if its $Y$ does. In Corollary 1, the host's keys count in $N$ and $N_0$, and $\Lambda$ is the largest number of members and host's keys that belong to any one group.

*Proof.* Make the seeds of the host's keys uniform, in three PRF steps per plan. Barring a collision, a message fixes its group word and so its account, which only members can enroll. So only the members and the host's keys for that group sign it, and the reduction stops with a collision at the first other signer. By Corollary 1, each key proof is then one that its signer returned on its $u,s,\psi$. Different sessions differ in $\varphi$, and so in every $\psi$. A session has one txid, one format and one $Q$, which fix the statement, message and label of each of its key proofs, and each has one reply, or one request that is always answered alike. Two versions that share a key proof share its $\psi$, and hence its session. Last, $Y$ fixes every $\alpha_n$ and $y_n$ of the group, and so every $v_n$. Another $Y$ gives another $\alpha_n$, and then by Lemma 2 another $v_n$, barring a collision. ∎

A range has at most $\binom{16}{2}=120$ choices of signers, and each brings at most two dummy keys to a group. So a plan with one range and one format has $\Lambda\le 16+2\cdot 120=256$. At $\Lambda=2^9$ and generic values the bound keeps 122.9 bits. A plan with several ranges can have more, since $Y$ holds the signers of all of them: two ranges allow $\Lambda\le 16+2\cdot 120^2$, which leaves 117.1 bits. At $`\mathrm{prf}_h=\tau/2^{128}`$ the PRF steps dominate, and $2^{40}$ plans leave 86 bits.

The lemma asks for single approvals or a repeatable device, because something has to give.

**Proposition 1 (what a host cannot have).** For a group with one real key proof and one dummy, no host has all three of these properties.

1. Dummies are fixed before the device replies.
2. A request that reaches the device twice may return different bytes.
3. Copies of a session accept replies, and share all their key proofs or none.

*Proof.* Copy the session after the request has left. If both copies receive the same reply, their dummies must be equal. If each receives its own, with different bytes, their dummies must differ. But the dummies are fixed before any reply arrives, by a state that is the same in both cases. ∎

Each way out has its price.

- Repeatable mode gives up the second property. Requests must wait until the host knows the signers' programs. And an attacker who faults our signer can obtain the correct run to compare with, as in the differential fault attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355).
- A live $o$, which remote software signers need, gives up the third. Suppose that one request is approved twice, after a rollback or because the host's generator is dead, and that both versions are released. They show $\mathit{lo}$, that a device signed, and often $t$. A host whose reloaded sessions accept no reply avoids this for rollbacks of its disk, at the cost of $t$ approvals per restart.
- *Late* dummies, which are derived from the reply, give up the first. They are an option for $t=1$ and fail when there are two replies. They also need $\theta$ when the transaction is assembled. The spend and link proofs can still come first, but the dummies now wait for approval, so we claim either order only for dummies made in advance.

No mode helps against a fault that holds one mask bit of our signer fixed, which can leak one equation on the witness in every run.

## 5. Moving proofs to another transaction

Spend and link proofs read no txid, so only the key proofs hold a group to its transaction. Suppose that a spend key has leaked. Can its holder take a group from the mempool, keep its spend proof, and sign it into a transaction with other payouts?

To keep the link proof too, the attacker must make new key proofs on the same chain, and so needs every blinding word of that chain. To make a new link proof it must open $A_j$, and so needs $\zeta$. The key gives neither. Here the second key proof serves even a single-key account: if the device's key proof spills its whole witness $(\alpha_1,a)$, the dummy's $\alpha_2$ is still hidden.

### What we need of link proofs

The witnesses of honest link proofs contain these secrets; we must simulate those proofs while extracting from the attacker's. A link proof, recall, has $v_r$ as its statement. Its format must have two properties in the look-up run, where the parties make $c$ calls between them and there are $m_L\le c$ honest link proofs, each taking its randomness from a fresh word reserved for it.

- **(a)** There is a simulator that gets only statements, and whose reads and writes of $f$ count as calls. Let it replace these proofs, on true statements. Then the joint distribution of all other parties' views, the final verifier's included, changes by at most $z_L$.
- **(b)** Let this simulator run on any statements, true or false. Except with probability $D_L$, an extractor gives a witness for every accepted key proof, and for every link proof that is accepted on a statement never simulated. This holds in the reading without any set of runs of key proofs, in the sense of Lemma 1(b).

The time $\tau$ of our reductions counts this simulator and extractor. Both properties hold if link proofs are compiled like key proofs.

**Lemma 7 (link format).** Let link proofs be a format of the menu, compiled like key proofs under a constant of its own and with columns of one block, on an IOP for $L$ that meets (KS), (Z1) and (Z2) within the sizes of Section 2, with $s=v_r$, $u=(v_r,0)$ and $\psi=0$. Let key proofs meet (KS) with the same $\varepsilon$. Let every mask input of a run hold, at a fixed place, one fresh uniform word that nothing else reads, and let no byte leave before every call is made. Then (a) and (b) hold for the simulator $\mathrm{Sim}$ of Lemma 4, with $z_L=m_L(\beta+3cp)$ and $D_L=c\varepsilon+c^2p/2$, if each digest that $\mathrm{Sim}$ draws is counted as a call.

*Proof.* Part (a) is Lemma 4 with $e=256$.

In (b), the danger is that a write changes a walk after its challenge was drawn. Let $Z^{+}$ be $Z$ with a *blank* entry for each digest that $\mathrm{Sim}$ draws, entered when it is drawn. A blank has the class of its column and no input, and walks treat it as missing. A write fills a blank. If the point had an older entry, that entry stays in $Z^{+}$ with its old digest. So each entry of $Z^{+}$ gets a fresh uniform digest when it enters, and keeps its class and digest. There are at most $c$ entries. We count hits as in Lemma 1, and bad challenges for these two formats.

Ignore the challenges of the steps that $\mathrm{Sim}$ was the first to call. No other party calls during its run. So until the first hit, a step that is older than the run never reaches its blanks, and a younger step finds them already filled or blank for good. The walk of every other step is thus fixed when it is called, and $Z^{+}$ ever becomes bad with probability at most $c\varepsilon+c^2p/2$.

Now take an accepted key proof, or a link proof that is accepted on a statement never simulated. Its step 0 differs from that of every simulated run, in the constant or in the statement, so on a clean $Z^{+}$ its chain holds none of their steps. The verifier's calls return the digests of entries of $Z^{+}$, which are the only matches of their names. So (KS) applies. Leaving out the columns of further runs changes nothing in this argument. ∎

The tower uses a different link proof: a wallet proof of [the inner protocols](../short-proofs/tower-inner-protocols.md) whose circuit is $L$, with salted columns of several blocks. [The analysis of masked proofs](../zero-knowledge/masked-proof-hiding.md) simulates such proofs by writing one step. In the case of forward calls and a deterministic prover, (a) follows from Theorem 14(a) of that analysis, with $z_L$ its bound at no quantum queries, and the freshness of the words makes its term for collisions vanish. The argument for its Theorem 15 supplies (b), with $D_L=c\varepsilon+c^2p$. A verifier that reads no written point leaves Lemma 1(b) applicable to the unwritten function, with the simulator counted as an extra party. Reading one means that two chains with different first steps have met, which is a collision of digests. With backward calls, (a) depends on Theorem 14(c) of the same analysis.

### One hidden witness is enough

The game *flags* honest groups when they are planned, on fresh words, and makes each link proof on a fresh word too. A group may be linked on several chains, one for each value of $Y$. When a chain is made, the game may declare a position $n$ of it *closed*. It then never gives $\mathcal{A}$ the word $\alpha_n$, the words $\omega$ of any session at that position, the plan with its fresh word, or the sessions, requests and link witnesses of the range. The key proofs made at a closed position are *closed* too.

**Theorem 5 (moving a group).** Assume (a) and (b), let key proofs meet (KS), (Z1) and (Z2), and let programs be used as in Section 3. Let each chain that is ever linked on a flagged group have a closed position. $\mathcal{A}$ gets all devices' seeds, all spend witnesses, the link witnesses of other ranges, everything shown, and the witnesses and randomness of all other key proofs. It wins if a transaction has a flagged $A_j$, at any index, authorized under a message that no closed key proof bears. With $U$ groups and chains and $N_1$ key proofs, it wins in $\mathsf{W}$ with probability at most

```math
c\nu+z_L+D_L+\mathrm{Col}+N_1(\beta+3cp)+U(5\,\mathrm{prf}_h+2^{12}p).
```

*Proof.* Pass to the look-up run and simulate the link proofs of these ranges, which moves the probability of a win by at most $c\nu+z_L$. Keep the key proofs real, and apply (b) in the reading without the closed runs. The winning key proofs bear other messages, so neither they nor the link proof share a step with those runs. They open none of the columns left out, unless some call meets such a column. Otherwise the winning key proofs decode to a chain that starts from $A_j$. If its end is not a simulated statement, the link proof decodes too and opens $A_j$, which yields $\zeta$ or a collision. Otherwise its end is an honest $v_r$, and Lemma 2 yields the closed $\alpha_n$ or a collision. It remains to bound three events, all of which a reduction can recognize: a call meets a closed column, the extractor outputs a flagged $\zeta$, or it outputs a closed $\alpha_n$.

Make the randomness of every plan uniform, in three PRF steps each, the first keyed by the plan's fresh word. Then $\zeta$ is seen only through $\gamma$. The extractor reads only $Z^{-}$, so Lemma 4 simulates the closed key proofs without disturbing it, with the link simulator among the other parties. Its bound covers the first event. After that $\alpha_n$ is seen only through $v_n$. Each of the two words is now just a PRF key. Decoding it would break $`\mathrm{prf}_h`$, since a candidate can be tested on a second input. ∎

So a leak of one key proof's secrets, or of all the keys $a$, moves no such group. With $U=2^{40}$ and $`\mathrm{prf}_h=\tau/2^{128}`$ the bound [gives](../../code/keys/hash-key-blinding/bounds/figures.out) 85 bits.

The protection is narrow. It ties a group to the host's sessions, whether or not they were approved. It gives nothing if the host's generator is dead, or if the program that leaks makes both key proofs, as in a software wallet or in the later groups of a range. And it does not cover new groups on the same notes: once $t$ secrets have leaked, anyone who also holds the account's opening can spend its notes at any later time.

If all of a transaction's key proofs give away their witnesses, then anyone who watches the mempool can sign its groups again, with other payouts or another memo. Setting $\mu=\mathrm{txid}$ in the chain prevents that, but each new txid then costs a link proof per group.

The connection from $L$ to $A_j$ also goes through the key proofs. Another option is to state $L$ on $(v_0,v_r)$. This requires no additional compression, and the link proof then opens $A_j$ on its own. Validators compute $v_0$ in any case, so a simulator as in property (a) can be given it, and Proposition 3 goes through if link proofs meet (a) for the larger statement. Lemma 7 shows (a) only for the statement $v_r$.

### A binding key

Theorem 5 needs requests and link witnesses to stay hidden. When $`t<r`$ every group has a dummy, and we can drop that need by committing to the dummy's key in the group word. Add one compression to $L$: in any group whose key proof $r$ is not real, require $\zeta=h(\zeta',y_r)$. The host derives $\zeta'$ and that dummy's seed from $\theta$, the format and $j$ alone, so that they come before $A_j$. Theorem 5 then pays for one more PRF step, and a plan does not survive a change of format.

**Proposition 2 (binding key).** Let link proofs meet the hypothesis of Lemma 1, and let key proofs be as in Theorem 1. Let $`t<r`$, and let each plan's word and each $\varphi$ be fresh. $\mathcal{A}$ gets all devices' seeds and viewing secrets, and all spend and link witnesses, requests and replies, but neither a plan's fresh word nor $\theta$, and so no dummy seed. It wins if a transaction has one of $U$ planned words $A_j$, authorized under a message that belongs to no session. It wins in $\mathsf{W}$ with probability at most

```math
D+\mathrm{Col}+N_1(\beta+c2^{-382})+U(3\,\mathrm{prf}_h+\mathrm{prf}+2^{11}p).
```

*Proof.* Extract the witnesses by Lemma 1, and follow the chain as in Theorem 4. The witness of $L$ opens $A_j$ to the planned $K$, $t$ and $\zeta$. As $`t<r`$, key proof $r$ is not real at any index, so $y_r$ is the plan's dummy key. Its key proof is on a message that this key never signed, which gives a collision or the event $S_i$. To bound $S_i$, make the plan's randomness uniform, starting from its fresh word. The dummy seed then plays the part of the child $\sigma$ in Theorem 1. ∎

So for $t=1$ only the holder of $\theta$ can make key proof 2. An account with $t=2$ gains nothing, and neither does a host whose prover leaks the dummy's key. A thief who holds spend witnesses and openings can build new groups instead, so the real gain is against a leaked link witness, or a leaked request that holds no viewing key.

Both bounds of this section are for *bare* wallet proofs, which validators check directly.

## 6. Under aggregation

In the tower, a batch proof checks each group's spend proof, and lists its statement. It also checks the link proof, the $r$ key proofs and the hash $s_j=h'(v_0,\mathrm{txid})$, all on shared wires. Of these it lists only $s_j$, in a place reserved for such messages, and the key proofs are then dropped.

Each level has its own hash, and [the tower analysis](../recursion/short-proof-tower.md) idealizes one at a time. The block proof's slice is BLAKE2b under a fixed string. The batch's consists of BLAKE3 compressions with keyed flags and a tagged counter, which we [assume to act as a random oracle](../systems/hash-modes.md). Our fixed hashes stay off it, since $h$ has small counters and $\mathrm{cmp}$ has counter 0.

Theorem 1 of the tower analysis, in its deferred form, removes one level. Call a format *admissible* if it meets (KS) apart from the last clause, if its witnesses decode to lower proofs that pass a fixed check, and if neither its circuit nor that check, the bad sets, the extractor or the decoder depends on the level's oracle. Let a classical game reach the oracle only to digest circuits and statements and to check and make proofs, in admissible formats. Now replace the level by a *box*, which accepts what the attacker declares, but at the end asks for the lower proofs behind those that the game picks. Then each $\mathcal{A}$ yields a straight-line $\mathcal{B}$ against the box, and for any event in the game's view $`P_{\mathcal{A}}\le P_{\mathcal{B}}+D'`$. The block proof has full tags, and its slice has one point per key, which leaves nothing to invert (Lemma 2 there). So there $D'=c\varepsilon+c^2p/2$. The batch's tags are incomplete. Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md) gives it $D'=c(\varepsilon+\nu'+p)+c^2p/2$, with $\nu'=2^{-252}$.

Say that a group *touches* an account if it shows the nullifier of a note that the game lists for the account, or if its group word was planned or rebuilt on it. The game lists a note with its words $\mathit{nk},\mathit{rcm},\psi'$ and $b$. There is a *theft* if a group of an accepted transaction touches an honest account, and no range around that group has $\mathrm{Met}$. Let $`\mathcal{G}_0`$ be the ledger with its honest devices and hosts, $`\mathcal{G}_1`$ the same with a box for block proofs, and $`\mathcal{G}_2`$ with boxes for block and batch proofs. A game picks all the proofs of the accepted chain, and a theft counts only if the lower proofs owed are handed in and pass. For each group, a batch owes a spend proof on the listed statement, words $`v'_0,\ldots,v'_r,\chi`$ with $`h'(v'_0,\chi)`$ equal to the listed $s_j$, a link proof on $`v'_r`$, and for each $n\le r$ a key proof on $`(v'_{n-1},v'_n)`$ with the message $s_j$. Validators compute both listed values from the transaction. In $`\mathcal{G}_2`$ a wallet proof is always checked by its own verifier, whether it reaches a validator bare or is handed to a box.

**Theorem 6 (theft).** In the setting of Sections 3 and 4, let key proofs meet (KS), (Z1) and (Z2), and let spend and link proofs meet the hypothesis of Lemma 1 with the same $\varepsilon$. Let only one link format be in use.

- (a) In $\mathsf{W}$, a theft in $`\mathcal{G}_2`$ has probability at most

```math
D+\mathrm{Col}(\tau)+2N_0\,\mathrm{prf}(\tau)+Nm(\beta+c2^{-382})+2^{11}Np,
```

  where $\tau$ is the time of all parties, the table of $f$ and the extractions for one transaction.
- (b) Let the formats of block and batch proofs be admissible for these checks, and let no device, host or wallet prover make a call on the two upper slices. Let each circuit force the tags and zero bytes of the verifiers that it runs, so that it states their calls exactly. Then for $i=0,1$, in the world where the hash of the top level of $`\mathcal{G}_i`$ is ideal and the others are code, an attacker that causes a theft in $`\mathcal{G}_i`$ with probability $P$ yields one that causes it in $`\mathcal{G}_{i+1}`$ with probability at least $P-D'$.

*Proof.* (a) The boxes of $`\mathcal{G}_2`$ reveal nothing about wallets' witnesses, since honest makers of batches hold no secret and can be counted with the attacker. Our reduction draws the seeds, runs all devices and provers in the look-up run, and shows $\mathcal{A}$ only their bytes. At the end it takes the first transaction with a theft, which the logs and lists identify. The record holds the verifiers' calls on all its proofs. Except with probability $D$, Lemma 1 decodes its spend and link proofs and its key proofs, of which there are at most $2^{11}$.

Take a group $j$ that touches an honest $K$ with no $\mathrm{Met}$. If it shows a nullifier of a listed note, then the spend witness and Lemma 5 put that note's address word under $A_j$. Otherwise the game holds an opening of $A_j$ on $K$. Either way the link's opening of $A_j$ has this $K$, barring a collision. Theorem 4 then leaves a collision, or an intact key $i$ whose secret is extracted from a key proof on a message that $i$ never signed.

The reduction recognizes this event, on a clean record, from the extractions that it has made. So the PRF steps cost what they did in Theorem 1. As there, such a key proof decodes alike on $Z$ and on the $Z^{-}$ of key $i$. The event is therefore contained in $S_i$, that $i$ is intact and $`\mathrm{Ext}_i`$ outputs $a_i$ on one of this transaction's key proofs, which depends only on the view, $Z^{-}$ and $a_i$. Hosts and provers read $y_i$ and never $a_i$, so in Lemma 4 they are among the other parties. Lemma 3 then applies with $2^{11}$ guesses.

(b) A theft is an event in the game's view, since it reads the accepted transactions, the logs and the lists. Devices, hosts and lower verifiers are code in that world, and belong to the game. So the quoted theorem applies to $`\mathcal{G}_0`$, and its form for batches to $`\mathcal{G}_1`$, which together with its box is again a game (Section 5 of the tower analysis). That game hashes a batch's list only inside the batch's own check. ∎

Part (a) handles bare wallet proofs, viewing them as the case where no upper level exists. It has no recourse to the quoted theorem, since that theorem hands $\mathcal{B}$ the honest witnesses. Its simulation of key proofs is limited to a game that checks them without any circuit.

The proof of Theorem 3 carries over to part (a), under its hypotheses, with one format each for spend, link and key proofs. We read the record three times, once as each format. A step then names roots at that format's own places, a bottom node names last blocks only, and the side calls lie in the table, so each reading is a layout. Prefixes of under $2^{34}$ bits need $\varepsilon\ge 2^{-184}$. So $3(\Phi^2+2^{-128})$ replaces $\Phi^2+2^{-128}$. The event $S_i$ runs $\mathrm{Ext}^{*}$ on those key proofs of the transaction whose messages $i$ never signed, so $\sqrt{p}$ becomes $\sqrt{2^{11}p}$. For part (b), the deferred form in the tower analysis has $`\sqrt{P_{\mathcal{A}}}\le\delta_0+\sqrt{P_{\mathcal{B}}+\Phi^2}`$ at the block proof's values, and Theorem 1 of [graded towers](../recursion/graded-proof-towers.md) treats the batch.

### What the heuristics assume

Each of the three steps holds in its own world, where one hash is ideal and the others are code. To reach real hashes we use the random-oracle heuristic once per level, in this form: a machine that wins that level's game under the real hash has a counterpart in that hash's ideal world, with similar success, calls and time. This fails for some circuits (Proposition 1 of the tower analysis), so we grant it only case by case. Here we grant it for theft and for this design's fixed circuits, assuming that they interpret no program and that neither they, whatever the witness, nor their interactive verifiers evaluate a hash on its own level's slice.

For the block proof there is a recipe, provided that no other honest hashing meets its slice. No circuit computes that hash, so an attacker who uses it as a black box can have its calls sent to the oracle. The two lower levels stand beside circuits of their own hash, since wallet proofs compute BLAKE3 and batches compute Keccak. The third use in particular has no generic justification. By then the machine contains $\mathcal{A}$'s batch provers, which run Keccak as a circuit on honest key proofs, and an oracle has no circuit. [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) call this the random oracle paradox, and design their aggregated signatures to avoid it.

The baseline needs the third use too, but only for soundness. Forgery of its signature is then bounded separately, under a further oracle assumption or from properties of fixed functions. The latter give 124.4 bits for one key and 94.4 for any of $2^{30}$ at [the values assumed for it](../signing/stateless-hash-signer.md). Key proofs have no bound from fixed functions, so for them the heuristic also carries the secrecy of $a$. That forging is hard under real SHAKE128, beside batch provers, is an assumption, and Theorem 1 prices it only in $\mathsf{W}$.

In fact, in the classical setting the three uses lie close to the conclusion. The following adapts a sketch from Section 5 of the tower analysis and keeps its idealizations: work is measured in calls to any hash, the reductions and honest provers contribute nothing to it, and honest provers never fail. Txids, group words, anchors, listed notes, requests and approvals are all independent of any circuit's digest and of the bytes of any batch or block proof. Under these conditions, a theft at a lower level can be proved upward into a theft on the real ledger. Suppose that real theft is no easier than the birthday attack below. A malicious host searches for two txids, both its own and for the same groups, that yield the same message $s_j$, each try costing two calls. A single approval of the first then authorizes the second. The attack works equally in every ideal world. Hence each real attacker has an ideal counterpart, and the heuristic requires no more than this. At $2^{129.2}$ calls the attack succeeds with probability 1/2, while the three levels' bounds, with generic collisions, sum to 1/2 at $2^{126.7}$. For fewer than $2^{127}$ calls the birthday bound falls below $c\varepsilon$, and in that range the supposition fails if some attack achieves the round error.

What Theorem 6 adds is a check on the design and its parameters. Each of its worlds replaces one hash but keeps the real bytes and the real verifier, and in each the failure of extraction has an explicit bound. The figures that follow describe those worlds.

### The bound in figures

| Classical bits against theft | Generic collisions | Collisions at $\tau/2^{128}$ |
|-|-|-|
| Bare wallet proofs in $\mathsf{W}$ | 127.6 | 126.7 |
| Three levels, joined by the heuristics | 127.2 | 126.2 |

Every figure in this section comes from [theft.py](../../code/keys/hash-key-blinding/bounds/theft.py). Ignoring smaller terms, the first row solves $c\varepsilon+c^2p/2+\mathrm{Col}=1$ and the second $3c\varepsilon+3c^2p/2+\mathrm{Col}=1$. The term $\mathrm{Col}$ accounts for two hashes. Its generic value, $c^2p$, is measured in evaluations of those hashes, with $c$ permitted for each. Its claimed value, $2\tau/2^{128}$, is measured in time. Our estimate of the slowdown is 1.1 per level, which puts $\tau$ at $1.1c$ or $1.33c$, and the reductions are charged for no time beyond that.

Honest calls count in $c$, so a bound does not fall to zero when the attacker does almost nothing. We call what is left the *idle bound*. One pass of the prover makes [about 3,200 calls](../../code/keys/hash-key-blinding/bounds/instance.py) on average, or $2^{17.7}$ if every nonce reaches its cap. The device repeats some of them, and makes 4,700 in all, or 8,000 in its self-checking form. We allow $2^{13.5}$ per key proof, which leaves room for the verifiers. Over many key proofs the nonces tried stay near their mean, so a run that exceeds this allowance can be halted at a negligible cost. At that count and at generic values, even $2^{94}$ key proofs leave a classical idle bound below $2^{-22}$ over three levels.

For quantum attackers on bare wallet proofs, the bound gives 64.2 bits, from the leading term $3(2q)^2\varepsilon$. Here the attacker has one budget of gates, classical ones included, which we count in Keccak calls. We use the cost model and honest loads of Section 6 of the tower analysis, where quantum RAM is free (here up to $2^{105}$ qubits) and relayed proofs obey caps that no rule enforces. Beside its calls, we allow a key proof $2^{32}$ gates. We price a call at a guessed quarter of its textbook circuit, though the 64.2 is the same at full price. We take $N=N_0=2^{30}$, $\mathrm{Col}=(8/3)\tau^3p$ for each hash and $\mathrm{prf}=2\tau/2^{128}$. The reduction's tables have error $\varepsilon'\le 2^{-200}$, and are sized to allow queries to the ciphers inside the hashes too, although that case lies outside Theorem 3.

The honest load is the limiting factor for this bound. The figure of 64.2 bits holds between $2^{39}$ and $2^{60}$ key proofs; at $2^{60}$ the idle bound, evaluated at a budget of $2^{30}$ calls, is $2^{-14}$. At $2^{65}$ key proofs and beyond, or $2^{67}$ at full price, the bound is vacuous. Across three levels, each reduction has to run the one above it, and with tables of error $2^{-146}$ at the upper levels, the idle bound already passes $2^{-3}$ at $2^{60}$ key proofs. This is too high to be useful, and for that reason we claim no quantum figure for three levels. At the same price and load, the baseline's quantum bound is vacuous even on bare wallet proofs (Appendix B of the tower analysis).

## 7. What is seen, and what waits

The *authorization* of a group is what Section 4 adds to it: the words $v_1,\ldots,v_r$ and $\psi$, the key proofs and the link proof. On bare wallet proofs, in the ideal model and under the conditions of Proposition 3, it shows nothing of the keys, the threshold or the range, beyond the formats of the key proofs and what versions share.

**Proposition 3 (hidden policy).** Let link proofs meet property (a) of Section 5, let key proofs meet (Z1) and (Z2), and let programs be used as in Section 3. $\mathcal{A}$ picks all devices' seeds, the accounts, the actions and the signers. An honest host makes $P$ plans and all link and spend proofs on fresh words, and each key proof is made once for each $\psi$. $\mathcal{A}$ sees every version and every spend witness, but no plan, session, request, reply or link witness. Then the authorizations can be simulated from the group words, the txids, the formats, and the pattern of which versions share a group's $Y$ or a session. With $N_1$ key proofs under $N_2$ blinded keys, the views of $\mathcal{A}$ in the game in $\mathsf{W}$ and in its simulation differ by at most

```math
2c\nu+z_L+(3P+N_2)\,\mathrm{prf}_h+N_1(\beta+3cp)+N_1^2p.
```

*Proof.* Simulate the link proofs, by (a). Make each plan's randomness uniform, in three PRF steps from its fresh word. Unless two values of $\varphi$ agree, there is now one uniform $\alpha_n$ for each $Y$ and $n$, one uniform $\psi$ for each session and message, and one uniform $\omega$ for each key proof. Nothing but the key proofs reads $\alpha_n$ or $\omega$. So real key proofs and dummies alike are those of the game of Theorem 2, whose attacker may know every key. Its simulator needs only the words $v$, $s$ and $\psi$, and it replaces $v_1,\ldots,v_r$ in turn by uniform words. The link simulator is given the new $v_r$. ∎

So an attacker tells two choices of signers apart, under the same formats and pattern, with at most twice this advantage. Here $`\mathrm{prf}_h`$ is taken at the time of $\mathcal{A}$, the host with its provers, the signers, the simulators and the table of $f$. With $z_L$ as in Lemma 7, with $P$, $N_1$, $N_2$ and $m_L$ at $2^{40}$, and with $`\mathrm{prf}_h=\tau/2^{128}`$, twice the bound reaches 1 at about $\tau=2^{85}$.

In the group word itself, the account and the range appear only inside $k_i=h(K,b_i)$ and $\gamma=h(\zeta,\mathit{lo},\mathit{hi})$, and these hashes hide them, for one $`\mathrm{prf}_h`$ apiece, as long as $b_i$ and $\zeta$ are secret. The ledger has separate privacy games for what notes, nullifiers and spend proofs expose, and this result is not composed with them. For real hashes, this hiding is something we assume, because batches prove the very calls that the simulators would program.

Parties closer to the wallet see more. Beyond what the ledger itself leaks, we expect each to learn the following.

| Party | What it learns |
|-|-|
| The chain; a delegated spend prover; someone who later obtains all devices' seeds | Nothing |
| The mempool and batch makers | The words $v_n$ and the key proofs. An old anchor shows early proving. If two formats of key proof are in use, the format marks the device. |
| The same, from two versions of a payment | Changed $v_n$ mark a shared account and the groups of its host. New key proofs mark a lost session. |
| A delegated link prover | The account, $t$, the signers' paths, $\alpha_n$ and $y_n$, the range, and the openings of two groups. It can find the transaction. |
| A member, or anyone who records a request | The signer's rank $n$, and so often the co-signer; $\alpha$ and $\omega$; given $y$ (and $\eta$, if the request lacks it), enough to make a new link proof for a single-key account; a viewing key, if the device checks the payee |
| A holder of replies | Which key proofs are real |
| A holder of the plan, or of the viewing secret if the host's generator is dead | Which key proofs are real, the signers' seats $Q$, and the dummy keys |

A malicious device has a wide channel to the public. Each key proof has 421 symbols, or 6.7 kB, that only the device's masks make random (Lemma 8), and nobody can check how it chose those. That is ample room to pass a 32-byte seed to an accomplice. The baseline has no such channel, because the host's proof hides its signature.

Either order has its limits too. All of a group's proofs wait for its index and its neighbors, and link proofs and requests wait for the choice of signers. After that, changes have these costs.

| Change | Cost |
|-|-|
| A new fee below the cap | The last group's spend proof, and no approval |
| A new anchor | A spend proof per group, and no approval |
| New payouts of the same total, a new expiry or new free words of the memo | $t$ approvals per range and new dummies. No spend or link proof, if nothing was released and the anchor is fresh |
| Other signers | A link proof per group, and up to $2t-1$ approvals |
| A lost request | A new session |
| A lost plan | The whole transaction |

The spend proofs balance the groups against the total of the payouts, so another total takes a new plan. A transaction that is signed again leaves its batch. And as the chain keeps no key proofs, after a reorganization they must come from caches or from new approvals.

## 8. Two variants

Both variants are only outlined here, and the theorems above do not apply to them.

**The group word as the blinded key.** The link proof can be dropped if the $r$ key proofs chain to $A_j$ itself and the policy is checked in the spend proof. One prover then produces all of the proofs ahead of approval and is shown the account, $t$ and the keys, and a different set of signers means drawing up a new plan. We count 105 kB for a group, against 142.4: two key proofs with their words, and a spend proof with 34 more calls ([blocks.out](../../code/keys/hash-key-blinding/host/blocks.out)). Lean has single steps for this variant (`okPF_end`, `stepTP`), on files that pass its check, and does not join them to a ledger. In contrast to (L1), this variant can allow several accounts to pay from one group, but only accounts that have one key apiece, with no key in two of them. A key proof approves the group, not an account. A key found in two accounts would therefore approve a spend from both of them, while its device displays only one of the two. Even so, one leaked key opens the other single-key accounts of its seed, unless the device shows moves between them. Hiding each paying account's key from the other accounts in its group is open.

**Unbounded recursion.** If merging may go to any depth, BLAKE3 does all the hashing. Each key proof is compiled with tagged BLAKE3 calls ([verify_blake3.py](../../code/keys/hash-key-blinding/row/verify_blake3.py)), which we once more take to behave like a random oracle, and it opens $u_n=h(\alpha_n,y_n)$. The word $h(u_1,u_2)$ is kept on chain under the txid, and the link opens it along with $A_j$. That lets anybody verify the key proofs inside a merge. A group occupies 23 kB in the mempool and 32 bytes on chain.

Our conjecture is that Theorems 1 and 2 and Corollary 1 extend to these key proofs if their calls are ideal and not computed inside any circuit. With the actual BLAKE3 the three results have to be assumed. Extraction next to a signer that answers with proofs over the same hash has to be assumed too, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that such extraction fails when paired with certain signers. The case where all the groups belong to one account and the link waits for the txid is worked out on [the page about one signer's proof per payment](../signing/signer-proof-payments.md). On that page, one blinded key with its key proof, 11.6 kB combined, covers an entire transaction, and Proposition 3 there proves bounds of this kind for [a related compiler](../recursion/proof-cycle-twins-signers.md), under an assumption about the format. We have no figure in bits and no quantum claim for this variant.

## 9. The instance

### The interactive proof

Our IOP works over the field of $q'=2^{128}$ elements, which we call *symbols*. The two compressions run side by side, in the low and high halves of 352 words of 64 bits, under 344 AND constraints ([relation.py](../../code/keys/hash-key-blinding/row/relation.py)). Polynomials are written in a basis $X_0=1,X_1,\ldots$ with $X_i$ of degree $i$. The prover commits to eight of them, and a column is their eight values at one of 1,088 points.

- $U_0,\ldots,U_5$ have 76 coefficients each. The low $\ell+1=35$ are uniform. The upper 41, written $U_i^{+}$, make 246 *slots*, numbered from 0 through $U_0^{+},\ldots,U_5^{+}$. Slots 0 to 175 hold the witness, two words to a symbol. Slots 176 and 177 hold uniform *spare* symbols, and slot $245-n$ holds the *pad* $\pi_n$, for $n\le 67$. The pads are uniform, except for eight that the verifier's equations call for: $\pi_{53}=\pi_{51}\pi_{52}$, and for $`i<7`$, $`\pi_{61+i}`$ is $`\pi_{54+i}`$ to the power $2^{2^i}$.
- $G$, with 76 coefficients, and $V$, with 80, are uniform.

Four stages follow the commitment.

1. The first challenge gives multipliers $z_0,\ldots,z_6$, which are themselves polynomials of degree 4, expanded as powers from five pairs of uniform symbols. The prover sends $`g=V+\sum_{i\le 5}z_iU_i+z_6G`$. This is [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). By its Theorem 1(b), if $g$ fits 89 columns, then on those columns the committed values are given by fractions of polynomials with one denominator, of degree at most 4. The multipliers for which this fails have density about $2^{-221}$.
2. Twenty-nine rounds of sumcheck, with one further pair of values among them, reduce the constraints to a linear claim on the slots. Each of the 53 symbols sent is a value fixed by the witness and the challenges, plus a pad of its own among $\pi_7,\ldots,\pi_{52},\pi_{54},\ldots,\pi_{60}$. The verifier keeps track of the weight of every slot in its running value $S$.
3. Three more rounds, whose six symbols carry the pads $\pi_1,\ldots,\pi_6$, fold $U_0,\ldots,U_4$ into $W=\sum_i\mathsf{e}_iU_i$. The claim is now $S=\langle\mathsf{a},W^{+}\rangle+\langle\mathsf{b},U_5^{+}\rangle$, for public vectors $\mathsf{a}$ and $\mathsf{b}$ indexed from 0 to 40, where $\mathsf{b}$ gives $\pi_0$ no weight. The prover sends $n_0=\langle\mathsf{b},G^{+}\rangle$, $n_1=\langle\mathsf{a},G^{+}\rangle+\langle\mathsf{b},W^{+}\rangle$ and $n_3=\langle\mathsf{a},U_5^{+}\rangle$. After a challenge $\lambda$ it sends $R=G+\lambda W+\lambda^2U_5$, and the verifier checks that $\langle\lambda\mathsf{a}+\mathsf{b},R^{+}\rangle=n_0+\lambda n_1+\lambda^2S+\lambda^3n_3$.
4. The prover opens $\ell=34$ columns, one from each stratum of 32, and the verifier checks $g$ and $R$ at each. The columns lie under 68 trees of height 2, whose roots fill 17 steps.

The prover's public test asks that $`\mathsf{a}_{40}`$, $`\mathsf{e}_4`$, $\lambda$ and $`\lambda\mathsf{a}_{12}+\mathsf{b}_{12}`$ be nonzero. Nonces stop at $2^7$ times their mean, and a run has 77 layers. [instance.py](../../code/keys/hash-key-blinding/bounds/instance.py) computes the counts and errors of this section.

For (KS), a prover who fits 88 columns or fewer gets through the openings with probability at most $(88/1088)^{34}$, and 9 bits of grinding push this under $2^{-132}$. Among the 35 field challenges between $g$ and $R$, one has 8 bad values, one has 3, twenty-six have 2 and seven have 1. They receive 7, 6, 5 and 4 grinding bits, in that order. This makes $\varepsilon=2^{-132}$. The extractor uses the columns that $g$ fits and solves one linear system for the fractions (Theorem 2 of the multiplier-test page). In Lean, `key_safe` proves the errors for the instance's verifier and constraints, using an extractor defined by choice. To handle the last clause of (KS), consider an oracle in which fewer than 89 columns are unerased. Declare a challenge bad only if it is the last one and opens no erased column. If the strata contain $j_1,\ldots,j_{34}$ unerased columns, the probability of a bad challenge before grinding is $\prod(j_i/32)\le(88/1088)^{34}$. The extractor is then left with no transcript.

**Lemma 8 (hiding).** The instance meets (Z1), and (Z2) with $2^{-768}$ in place of $2^{-512}$. Counting failed searches for a nonce, it has $`\beta<2^{-121}`$.

*Proof.* *The sampler* draws every symbol of $g$, of stages 2 and 3 and of $R$ uniformly, except that it solves the check of stage 3 for the coefficient $`R^{+}_{12}`$. In an opened column it draws the values of $U_0,\ldots,U_5$, and solves the two checks for those of $G$ and $V$. It tracks $S$ as the verifier does. So it gives probability $q'^{-421}$ to each passing view that meets the verifier's equations, as $80+53+6+3+75+34\cdot 6=421$. Every message but $R$ is uniform. And $R$ is uniform on a hyperplane, with at least four symbols in each 128-byte piece, so three of them are free given all that precedes. This gives the min-entropy.

*The prover's view.* Fix such a view. A run shows it exactly when the prover, fed its challenges, sends its messages and columns. So fix the challenges, and draw the masks in seven steps, after slot 177. In each step the new masks map bijectively to a piece of data that reads no later mask.

1. The 53 pads of stage 2 shift its 53 symbols. This also fixes $\mathsf{a}$ and $\mathsf{b}$, given the challenges.
2. Slot 176 is place 12 of $U_4^{+}$. It moves $t'=\langle\lambda\mathsf{a}+\mathsf{b},W^{+}\rangle$, with the factor $`(\lambda\mathsf{a}_{12}+\mathsf{b}_{12})\mathsf{e}_4\ne 0`$.
3. The pads $\pi_1,\ldots,\pi_6$ shift the six symbols of stage 3.
4. The pad $\pi_0$ moves $n_3$, with the factor $`\mathsf{a}_{40}\ne 0`$.
5. The 35 low coefficients of each $U_i$ give its values at the 34 opened points and at any one more.
6. $G$ shifts $R$.
7. $V$ shifts $g$.

The pieces are therefore jointly uniform. For a true statement the claim on $S$ holds, so $n_0=\langle\mathsf{b},R^{+}\rangle+\lambda t'+\lambda^2S$, which is a bijection between $t'$ and $n_0$ because $\lambda\ne 0$. The check of stage 3 then fixes $n_1$, and the column checks fix the opened values of $G$ and $V$. So the view corresponds to one value of 421 uniform symbols.

*Refusals.* The weight of $\pi_{41}$, in slot 204, is a product of four challenges. If it is nonzero, then $`\mathsf{a}_{40}`$ is a nonzero multilinear polynomial in the three challenges that fold the $U_i$, and $`\mathsf{e}_4`$ is another. The weight $`\mathsf{b}_{12}`$ of $\pi_{28}$ is a product of 16 linear factors, each in one challenge, and they include those four. If it is nonzero, at most two values of $\lambda$ fail. So the test fails with probability at most $(3+3+16+2)/q'$, whatever the messages and the first challenge. In the compiled proof, each of the 36 searches for a nonce fails with probability at most $\mathrm{e}^{-128}$ on fresh answers, for prover and $\mathrm{Sim}$ alike.

*Columns.* Fix the witness and a view, or a prefix of one, and a point $x_0$ that it does not open. Let $\Xi$ be the polynomial of degree 34 that vanishes at the opened points, or $\Xi=1$ if none is named yet. For any symbols $\delta_0,\ldots,\delta_5$, add $\delta_i\Xi$ to $U_i$. Add $\delta'\Xi$ to $G$, with $`\delta'=\lambda\sum_{i<5}\mathsf{e}_i\delta_i+\lambda^2\delta_5`$, or $\delta'=0$ if $\lambda$ is not yet drawn. Add $(\sum_i\delta_iz_i+\delta'z_6)\Xi$, of degree at most 38, to $V$, or nothing if the multipliers are not yet drawn. This permutes the masks. It changes only low coefficients of the $U_i$ and $G$, which stages 2 and 3 read through $R$ alone, and it keeps $R$, $g$ and the opened columns. It moves the first six symbols of column $x_0$ by $\delta_i\Xi(x_0)$, with $\Xi(x_0)\ne 0$. So these 768 bits are uniform given the view. ∎

For the same instance, Lean proves that the views are equal and that the column is uniform (`key_hide`, `Fr.col_unif`), and, for the test, a coarser count of $64/q'$ (`key_stops`).

### What published coding bounds give

The low threshold of 88 columns is what lets 34 openings suffice. In characteristic 2, the proximity bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) needs agreement above the Johnson bound. That is 293 columns at the degree 79 of the combination, or 285 at the degree 75 of the polynomials. Applied as in Section 6 of [the page on folded openings](../short-proofs/folded-tower-openings.md), it guarantees 73–75 of the 132 bits ([row_coding.py](../../code/keys/hash-key-blinding/bounds/row_coding.py)), a weaker guarantee for the same protocol. The host's proofs rest on the same test. For the spend proof and the baseline's proof, that section gets 37 to 46 bits from published bounds, depending on how they are applied. For batch and block proofs it gets 114 and 108.

We could instead size the key proof on Theorem 1 of [Feneuil and Rivain's SmallWood](https://eprint.iacr.org/2025/1085). With five mask polynomials its union bound gives all 132 bits. [We compute](../../code/keys/hash-key-blinding/bounds/row_coding.py) about 22 kB in place of 15.6, or 13 kB more per group, and twice the column calls.

### Measurements

The table is for one group with $r=2$. The baseline is sized for 2 of 16 signers and $2^{64}$ signatures per key.

| | Baseline | Blinded key |
|-|-|-|
| Device: cycles, computing once; with slow flash | | 78M; 118M |
| Device: cycles, computing twice; with slow flash | 223M; 363M | 140M; 210M |
| Device: RAM with the stack; flash | 4.5 kB; 23 kB | 17.4 kB; 44 kB |
| Device: reply | 16.7 kB | 15.7 kB |
| Host, before approval | 0 | 33 ms, and 0.4 ms per dummy |
| Host, after approval | 99 ms | 0.2 ms |
| Upload, with the spend proof | 145.2 kB | 142.4 kB |
| Mempool check | 3.3 ms | 3.1 ms |
| Batch: hash calls; time | 1,323; 4.8 ms | 1,400; 5.0 ms |
| Block proof for 1,024 groups | 101.5 kB | 101.5 kB |

The device rows are means for the signers alone, on an emulated Cortex-M4 ([ours](../../code/keys/hash-key-blinding/device/), [the baseline](../../code/signing/stateless-hash-signer/)). Our plain form makes every call once, and then recomputes the columns in order to open them. The *self-checking* form tests every constraint on the witness, makes the commitment and the messages twice from the seed, and compares each tree before it opens a column. The baseline takes 334 million cycles with the third pass that its own page counts. Inside a whole wallet firmware, with all checks on a request and the self-tests, our two forms take 115 and 177 million cycles, about 18 kB of RAM and 82 kB of flash.

The other rows come from [the host's programs](../../code/keys/hash-key-blinding/host/), on one core of a Xeon 8375C. Times are medians, over 1,024 groups for our host, 64 for the baseline's and three runs for a batch. The host's times leave out the spend proof. The baseline's upload is [its two records](../../code/shared/wallet-proof/tests.out), of 73,326 and 71,966 bytes, each less its 32-byte item, as we count the spend proof in both columns. The block proof's size is a mean of 24. With three or four key proofs per group, the upload grows to 158 or 174 kB. The baseline's circuits then outgrow the wallet proof's format, and [we compute](../../code/keys/hash-key-blinding/host/blocks.out) 159 or 170 kB for them. The same programs run sessions, late dummies and the repeatable mode against a model of the signer.

[The code](../../code/keys/hash-key-blinding/) also has a reference prover, whose bytes the device matches, and the simulator $\mathrm{Sim}$. Simulated proofs of random statements, made with no witness, pass under the programmed hash, and fail on another message, on another statement and under the real hash.

### Faults

Protecting our signer against faults is an open problem. The following attacks work against it, and the first two are of the kind that [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) mount on deterministic signatures. The counts are from [our runs on the emulator](../../code/keys/hash-key-blinding/device/faults.out), and are lower bounds, since we try only a few ways of recovering the key.

- Two programs, or two paths through one program, give the key away if they run on equal masks. Each run opens other columns of the same polynomials. Two accepted proofs give the key to the host, who knows $\alpha$, and three give it to any observer. This is why the least nonce matters, as it does for FAEST ([note 000011](../../../000011-bitcoin-upgrade/17-faest-pitfalls.md)).
- A fault makes such a second path when a request is repeated with equal randomness. One instruction skipped once gave the host the key in 970 of 2,000 runs, and in none of 2,000 against the self-checking form. A stuck bit of memory gave it in 766 of 1,000 runs, and in 694 despite the self-checks. If the bit is already stuck during a known-answer test at reset, 15 remain.
- Fresh randomness is no cure. If every mask call returns the same answer, one accepted key proof exposes the key. Of 5,028 instructions outside the inner loops, 23 give the key within three approvals if they stay skipped. One of these, in the code that places the masks, exposes it to any observer in two accepted key proofs on one blinded key. Against the self-checking form and its known-answer test we found two among 10,120, both in the routine that sends the reply, and each gives the host secret bytes in one approval.
- The key is not the only target. One skipped instruction in the checks on a request can redirect a payment's change, unless those checks run twice ([skips.out](../../code/shared/device-shell/skips.out)). With the checks run twice, one skip can still hide a payee from the screen, or show or send part of a spending secret. Running twice does not stop an instruction that stays skipped.

The baseline claims no resistance to faults either, but it shows its signatures only to the host. One further pitfall needs no fault: a device must clear an approval when it refuses a request, or the approval passes to the next one. All of this concerns an emulator, and says nothing of memory protection or power analysis.

### What Lean checks

[The Lean proofs](../../lean/keys/hash-key-blinding/) model the instance's verifier, prover and hash calls. For the key proof, the theorems apply to any constraints and sizes that pass a mechanical check. Lean's kernel performs that check on the constraints of our measurements, for network 1 and the chain identifier of the ledger on which they run (`chain_ok`); the same check rejects six planted faults (`chain_faults`). Hence the theorems below are proved for the instance without that hypothesis. We test that Lean's verifier is the one we measure. Given the hash calls of actual key proofs, it accepts two honest ones and rejects eleven from a cheating prover, in agreement with verify_keccak.py ([KeyProofRun.out](../../lean/runs/KeyProofRun.out)).

- As an interactive proof, the key proof is knowledge sound with error $2^{-132}$ per challenge, its constraints imply the relation, and it is hiding (`key_safe`, `key_hide`). Unless the signer refuses, the compiled verifier accepts some proof on the calls of its run (`key_released`).
- The core of Theorem 1 is `key_euf`, for $N$ uniform keys with adaptive leaks, a fresh uniform $\kappa$ in each run, and $c$ classical forward calls to a random function. Except with probability $c\varepsilon+3c^2p/4+Ncp$ and a smaller term, every blinded key and message with an accepted key proof have one that decodes to a witness, and never to the secret of an intact key that did not sign its message. A second opening of a blinded key is a collision of BLAKE3 (`two_keys`).
- The core of Theorem 2 is `key_unl`. In the same model, $n$ key proofs, each with a fresh hidden $\omega$ and with any $o$ and $d$ in its mask calls (`keyU_mask`), differ by at most $n(2c+1231n)p$ from those of a simulator that is given only the public words. That $v'$ hides the key is the PRF step of the paper proof.

The theorems on the link and the ledger take a mechanical check of all the circuit files as a hypothesis. Run as compiled code, it passes on the files behind our measurements and on those of the variants, and it refuses 13 altered files ([circuits](../../code/keys/hash-key-blinding/circuits/)). So these theorems are proved, trusting that run. The link's circuit is sound and complete for its relation (`link_sound`, `link_fills`). `stepT` corresponds to Theorem 6(a). In it, the three wallet formats share a random function, and devices sign when asked to. Its extraction term is $2c\varepsilon+5c^2p/6$, which with generic collisions added comes to 127.5 bits, as opposed to 127.6 for ours.

The concluding theorem, `imageE_end`, bounds extraction for the history proof and at each of the three levels. Each of these bounds treats one primitive as ideal and comes in at a little above 128 bits. Suppose all four extractions succeed and identifiers in the transparent pool (Zcash's public coins) are not reused, which the pool's own checks ensure up to a collision of SHA-256 (`AccF.pays_end`). Then, collisions excepted, accepted blocks create no value, and, if each run of an honest device passed the device's checks on its request, every spent honest note has $\max(1,t)$ key proofs decoding to members' keys, each of which is either approved or on a message the member never signed. `imageE_theft` bounds the second case for members whose keys are intact, using `stepT` at the lowest level. Consider a variant with no batch level and with the link on $(v_0,v_r)$, the binding key and $\varepsilon=2^{-134}$. For that variant, the analogues are `imageS_end` and `imageS_theft`, and its value claim uses no key proof (`whole_L`). Unless there is a collision or a forgery under its binding key, a group appears only in versions its host signed. The one exception is when $t\ge r$: the group may then also appear as the first group of its range on members' key proofs alone (`whole_K`).

These theorems do not compose the levels. Beyond their scope lie the last clause of (KS), key derivation by KMAC, backward calls in the games with signers, running time, the checks a device makes on a request, sessions and late dummies. Their signer is the model of the prover, and that the device's code agrees with it is tested, not proved. Lean's own model of the ledger has counterparts of Lemma 2 and Theorem 4 (`cv_hash`, `main_E`). The other results of this page are proved on paper only.

## 10. Related work

The key proof is modeled on the scheme of [Bellebaum](https://eprint.iacr.org/2025/1193). There, a key is blinded by committing to it, and a signature proves knowledge of the key pair and the opening. Post-quantum key blinding for anonymity networks appears in [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963). [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) derive it from MPC-in-the-head signatures. Following the blinded Picnic that Eaton, Stebila and Stracovsky sketch, they apply the cipher a second time, under a key hashed from the public key and the blinding, and prove knowledge of both keys. Our key proof has the same two steps. Their security proofs cover quantum queries. [Eaton, Lepoint and Wood](https://eprint.iacr.org/2023/380) analyze the security notions, and [Celi et al.](https://eprint.iacr.org/2023/1524) survey signatures with randomizable keys. [Fleischhacker et al.](https://eprint.iacr.org/2015/395) sign under a rerandomized key and prove in zero knowledge that it comes from one of two parties, much as our link does for a policy. For [watch-only addresses in Bitcoin](../../../000011-bitcoin-upgrade/16-naest.md), NAEST blinds FAEST keys using additional AES calls. This requires a dedicated verifier, and [the paper on Schnorr's tricks](../../../000006-faest/schnorr-tricks/README.md) explains the obstacle to using FAEST's standard verifier.

Closest to our link is the anonymous attestation of [Chen et al.](https://eprint.iacr.org/2024/650), which joins a device's proof to a host's by a symmetric commitment to the key. There the device fixes the blinding from the message, and one key signs. The link also proves, from symmetric primitives, that a hidden key belongs to a set. This is the step behind the ring signatures of [Derler, Ramacher and Slamanig](https://eprint.iacr.org/2017/1154), [Katz, Kolesnikov and Wang](https://eprint.iacr.org/2018/475) and [Goel et al.](https://eprint.iacr.org/2021/1656), and behind the shorter EPID signature of [Boneh, Eskandarian and Fisch](https://eprint.iacr.org/2018/261). In Zerocash, [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) bind a fresh signing key in the statement, and in Zexe, [Bowe et al.](https://eprint.iacr.org/2018/962) delegate proving with randomized keys. Sapling and Orchard sign under such keys, and have binding signatures, with which Section 5 can be compared.

The proof of Theorem 1 also combines known steps. [Katz](https://eprint.iacr.org/2009/220) and [Dodis, Haralambiev, López-Alt and Wichs](https://eprint.iacr.org/2010/154) use a compressing key map to resist leakage, and [Hofheinz and Nguyen](https://eprint.iacr.org/2018/958) use one for tight security over many keys. [Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) sign honestly and extract a second key from the forgery. For quantum attackers they suggest commit-and-open proofs, whose tight extraction is due to [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). [Kulkarni and Xagawa](https://eprint.iacr.org/2024/1069) and [Kosuge and Xagawa](https://eprint.iacr.org/2025/1999) prove strong unforgeability for MPC-in-the-head signatures.

[Chase et al.](https://eprint.iacr.org/2017/279), [Zhang et al.](https://eprint.iacr.org/2024/868) and [Feneuil and Rivain](https://eprint.iacr.org/2025/061) make signatures from proofs about symmetric primitives. [Bettaieb et al.](https://eprint.iacr.org/2024/088), [Aranha et al.](https://eprint.iacr.org/2025/1261) and [Benadjila and Feneuil](https://eprint.iacr.org/2026/078) fit proof-based signatures on small devices. [Aardal et al.](https://eprint.iacr.org/2024/311), like Fiore and Nitulescu, treat extraction beside a signer. [Boneh and Komlo](https://eprint.iacr.org/2022/1636) hide a threshold and its signers, and [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) build thresholds from hash-based signatures and STARKs. [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) study mixed signing randomness under faults, and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) study provers whose randomness can be reset.
