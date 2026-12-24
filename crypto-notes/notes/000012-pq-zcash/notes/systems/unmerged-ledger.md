# An unmerged ledger: 22 kB payments and no block prover

[Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, merges the proofs of many payments into one. This page studies a ledger in which nobody merges. Each payment carries its own proofs, and validators check them one by one. No circuit has to compute a Fiat–Shamir hash, so that hash can be modeled as a random oracle. What remains is to make one hash-based payment small.

Ours takes 21.6 kB to spend two *notes* (shielded coins) and make two, against [7.0 kB](../../code/shared/tachyon-sizes/) for an unmerged Tachyon payment. A *memo*, which encrypts the new note to its payee and is required here, adds 1.2 kB. A 2 MB block then holds 87 payments, or 1.2 per second. [A prototype](../../code/systems/unmerged-ledger/) makes the wallet's proof in 51 ms and checks a payment in 20 ms. For a slightly longer variant it takes 30 ms and 2.0 ms. For this size, the signing device must itself make a proof, and the *nullifiers* that mark notes as spent must be kept forever.

We prove safety and sketch a proof of privacy, against classical attackers, with the Fiat–Shamir hash a random oracle, validators that check every proof, no faults, a name of its own for each build of the signer, the circuits assumed correct, Zcash's pool of public coins assumed sound, and assumptions on SHAKE128, AES and the memo's encryption. The bound on freezing a note is for a chain with no upgrades. That bound and privacy also need shapes of proof at which honest provers rarely give up.

## 0. Two proofs and a link

We start from [the flat design](flat-ledger-theorems.md), our ledger without recursion, and remove its *block prover*, who replaces a block's proofs by a single one. Validators now see whole proofs, so the security argument extracts witnesses without rewinding. That lets the ledger's hashes shrink from 57 or 64 bytes to 32.

A payment has two proofs. The *host*, an untrusted computer, makes the *wallet proof* $\pi$ that the notes exist and the values balance. This is [our proof of a lean payment](../short-proofs/lean-payment-proof.md), on a circuit of SHAKE128 calls, and here takes 11.8 kB. The *device*, which holds the seed and approves payments, makes [our AES proof signature](../signing/aes-proof-signature.md) $\sigma$. It proves knowledge of the AES-256 key behind the account's public key $ak$, and with $ak$ hidden takes 9.5 kB.

The two proofs must agree on $ak$ without showing it. To open an ordinary commitment, one of them would have to compute the other's primitive. [The signature's hidden-key instance P5](../signing/aes-proof-signature-hiding.md) has a 240-byte commitment that each opens in its own way, and we call it the *link*.

Read 16-byte blocks as elements of $\mathrm{GF}(2^{128})$. Extend the two blocks of $ak$ by three check blocks, and hide all five under a mask $g$:

```math
c=g+(ak,\mathrm{Hk}_{\mu}\,ak).
```

Here $`\mathrm{Hk}_{\mu}`$ is the Hankel matrix with entries $\mu$. For uniform $\mu$, it sends any fixed nonzero vector to a uniform one. Each party proves this equation for its own key and mask. With free masks that would say nothing, so each also ties its mask down, using the primitive that it already proves. The device shows that its mask is five AES blocks under some key $\rho$. The host shows that its mask opens a commitment in the manner of [Naor](https://doi.org/10.1007/bf00196774)'s,

```math
y=h^{\mathsf{pad}}(s)+(g,\mathrm{Hk}_{\nu}\,g),
```

where $h^{\mathsf{pad}}$ stretches a 256-bit seed to ten blocks with SHAKE128, and $\nu$ is a random constant. The validator computes $\mu$ as the oracle's value at $y$.

Now count. To open $y$ to two masks, a pair of seeds must pass five check blocks. There are $2^{511}$ pairs, and each passes with probability $2^{-640}$. So the host's mask is fixed before $\mu$ is known. Each of the device's $2^{256}$ masks then fixes a difference between the two keys. If that is not zero, the three check blocks in $c$ agree with probability $2^{-384}$. So for all but a $2^{-128}$ fraction of $\mu$, both proofs speak of one key.

Neither proof reads the other. Once a payment is laid out, [signing and proving can go in either order](../../goals.md#r6).

## 1. Specification

The rules and symbols are those of Section 3 of [the flat design](flat-ledger-theorems.md), except as stated. As there, the device approves a *plan*, which says which notes of one account are spent and who is paid. The host makes a *version* of it by choosing a fee and an *anchor* $l$, a recent state of the chain, and proving it.

**Hashes.** $H$ is a random oracle, with disjoint tags for its uses, and no relation calls it. The wallet proof queries it on whole strings, and the signature and $\mu$ in the blocks of the signature's [suite C](../signing/aes-proof-signature-hiding.md). $h^{\mathsf{t}}$ is SHAKE128 on at most 167 bytes, with the key first and the tag $\mathsf{t}$ last. We omit obvious tags. Its output is one 32-byte word, or five under the tags nf, dm and pad. $E$ is AES-256. The chain's identifier $pid$ has 31 bytes, a value 7, $`l_{\mathrm{max}}`$ 4, an index 2, the bits $r$ 2 and $j$ 1. No tag ends another, so an input shows its tag, and the tag and the length fix its fields.

**Keys.** $H(\text{seed},\text{role},pid,\text{account})$ gives a view root $vr$, and a seed for the signer's AES key $z$ and the key $z'$ of its randomness. From $vr$ come $ok$, which recovers change, $hk$ for the host's randomness and $lk$ for the link's. Address $`u<J`$ takes a nullifier key $nk$ and a KEM key pair $(dk,ek)$ from $(vr,u)$. Then

```math
ak=(E_z(0),E_z(1)),\qquad pk=h(nk,ak,uw,pid).
```

The *upgrade word* $uw$, reserved for a later change of signature scheme, is 0 in wallets and free in the relation.

**Epochs.** A note has one nullifier in each *epoch*, and $\mathrm{era}(t)$ is the epoch of block $t$. A *branch*, the rules between two upgrades, may fix the ends of epochs. It does so for good, at least $\gamma+\Lambda=4{,}608$ blocks apart and at least as far in advance, where $\gamma$ is a lag and $\Lambda$ is an anchor's life. Anchor $l$ has index $e=\mathrm{era}(l-\gamma)$. We put $p=1$ if its life reaches past epoch $e$, and $p=0$ otherwise. No epoch need ever end, and then nullifiers are *static*.

**Notes.** A note of value $v$ and randomness $rcm$, made as output $j$ of plan $a$, has

```math
ow=h(rcm,pk),\qquad cm=h(ow,a,j,v,pid),\qquad kx=h^{\mathsf{k}1}(nk,cm)\oplus h^{\mathsf{k}2}(rcm,cm).
```

The commitment $cm$ is made odd. The nullifier $nf_f$ for epoch $f$ is word $f\bmod 5$ of $h^{\mathsf{nf}}(kx,cm,pid,\lfloor f/5\rfloor)$, with bit 0 set to the complement of bit 1.

**Plans.** A plan has $`n\in\{2,4,8,16\}`$ inputs and $n$ outputs. The bit $r_i$ says that input $i$ is real, rather than a dummy, and $`c_i=r_i\,cm_i`$. Let $id$ be $H$ of the first input from the *transparent pool* (Zcash's public coins), or 0 if there is none. The plan's digest is

```math
a=h^{n}(\theta,C,ow_0,w,cap,l_{\mathrm{max}},r),\qquad C=\Big(c_1+id\prod_i(1+r_i),\ c_2,\ldots,c_n\Big).
```

These sums are XORs, so $id$ enters only if no input is real. For $n>2$, $C$ is chained through $h^{\mathsf{D}}$, five words to a call. The value $\theta$ is random, output 0 is the change, $w$ is its value before the fee, $cap$ is the highest fee and $`l_{\mathrm{max}}`$ is the last anchor. Let $`cm'_j`$ be the commitment of output $j$, and $vbal$ the value that leaves the shielded pool. The transaction identifier is

```math
m=H(pid,\text{branch},n,vbal,\text{expiry},\text{transparent part},cm'_1,\ldots,cm'_{n-1},\text{memo},a).
```

**The link.** Put $(s,\rho)=H(lk,ak,a)$, 32 bytes each, and let $g$ be five fixed blocks encrypted by $`E_{\rho}`$. Then $y$, $\mu=H(y)$ and $c$ are as in Section 0. The constant $\nu$ comes from $H$, once for the chain, after the tags of $h$ are fixed.

**Payments.** A version has the flat design's fields, here 187 bytes and the memo. The memo's cipher adds $t_D\ge 128$ bits. The change's randomness comes from a digest $\eta$ of the first payee's symmetric ciphertext, which is here taken under $H$. The version's *body* is $(y,c,\pi,\sigma)$, and a second identifier covers both. Headers hash the bodies, their lengths, and the columns that wallets read (S9 of [the flat design's supplement](flat-ledger-theorems-details.md)).

**State.** Five words fit one SHAKE128 call, so trees are 5-ary. Every node's hash names its kind of tree and its height. Commitments go in one append-only tree of 14 levels, with empty leaves 0 and root $rt_l$. $S_f$ is the number of leaves when epoch $f$ begins. A block has room for 2 MB, 320 nullifiers and 320 commitments, so the tree lasts at least 45 years. The rule on room also refuses a version whose commitments no longer fit in the tree. Fees are charged per nullifier.

$F_f$ is the set of nullifiers filed in epoch $f$. When the epoch ends, they are sorted between the sentinels 0 and $2^{256}-1$ into an *epoch tree*, five to a leaf. Adjacent leaves share one entry, so that every gap lies within a leaf, and the last leaf and any padding are filled with $2^{256}-1$. These trees stop at a height set by the circuit, and the nodes there, the *tops*, are public and are listed by epoch. The height is chosen so that even full blocks give at most 992 tops over all past epochs, and a branch fixes no epoch beyond those that its circuits can read.

**The wallet proof.** Its statement is

```math
x=(\text{type},l,e,p,rt_l,(S_f),\text{tops},\text{nullifiers},a,y,c,\mu,id,(cm'_j),\mathrm{fee},vbal),
```

where the type is a hash of the circuit, its parameters and $\nu$. The relation $`R_{\pi}`$ has five clauses.

1. A real input has $cm$, made odd, computed from its own $(nk,rcm,v,a',j)$ and the version's one $(ak,uw)$, and a path from position $pos$ to $rt_l$. It shows $`nf^d=nf_{e+d}`$ for $d\le p$. A dummy has $v=0$, and derives its nullifiers in the same way from $h^{\mathsf{dm}}(s',0,pid,\cdot)$, for a seed $s'$.
2. A real input has some $\beta\le e$ with $`S_{\beta}\le pos`$. For each $`\beta\le f<e`$, its $nf_f$ lies strictly between two neighbors in a leaf under a top of epoch $f$. The circuit makes one lookup for each epoch that it can read, whatever the note's age. Only those with $`f<\beta`$ or $f\ge e$ may end at a free entry in place of a top.
3. The outputs are well formed and the values balance, as in the flat design's clause 3. In particular $\mathrm{fee}\le cap$, and $w$ and all notes' values are below $2^{51}$.
4. $a$ is computed as above.
5. $y$ and $c$ are computed from $ak$, a free $g$ and a 32-byte $s$. The call $h^{\mathsf{pad}}$ reads $s$ alone.

**The signature** $\sigma$ is P5's, on the message $m$, with $(c,\mu)$ in place of a public key. The chain accepts one parameter set. A signer searches for nonces that give it usable challenges, and all builds, for devices and hosts alike, must search the full range of each nonce. If they gave up at different points, a failure could show which build was signing.

**The validator** runs the flat design's tests, with $`0<\mathrm{fee}<2^{51}`$ and $`|vbal|<2^{51}`$, files the nullifiers, and requires that the pool's balance stay nonnegative. Its tests of format include that each public commitment is odd and that the two low bits of each shown nullifier differ. The circuit leaves this to it for those words only, and must itself set bit 0 of each hidden $nf_f$ in clause 2. It computes $id$ and $\mu$ and verifies $\sigma$ and $\pi$. Taking $\mu$ from the prover would allow theft, since a thief could pick $g$ after $\mu$ so that its own $c$ also opens to the victim's key.

**The device** runs the flat design's Approve, which recomputes the plan and shows it to the user. It builds $y$ and $c$, signs with a request digest taken from the plan, and sends $\sigma$ alone. It signs nothing else, and no plan without a real input. For such a deposit the host signs, under a throwaway $(z,z')$ from the plan's randomness $ck_0$.

**The host** is the flat design's, with a count of tries in the key of its random tape. It rebuilds $y$ and $c$, rehashes the tops, and repeats the proofs' nonce searches to check them. A higher fee, a newer anchor or a reorganization needs only a new $\pi$. A host that has lost its files makes a new plan, which is linkable to the old one.

## 2. Safety and privacy

Let $T$ be the total work of all parties, their queries to $H$ included, and put $`q=T/2^{128}<1`$. There are $U$ honest accounts, $n_P$ honest plans, and at most $N$ honest proofs and tries at a proof. An account takes four queries to set up, a signature more than $2^{12}$ and a try $2^{17}$. So $U\le T/4$, there are at most $T/2^{12}$ signatures, and we count $N\le T/2^{17}$.

### The wallet proof

There are two variants of the wallet proof. The *dense* variant uses the Keccak front of the lean payment proof, while the [*structured* variant](unmerged-ledger-stages.md) has a faster verifier. Both open their commitment with [the projected-quotient test](../short-proofs/projected-quotient-testing.md).

**Assumption (layout).** For each type and each statement that passes the tests of format, the circuit's equations hold exactly on the encodings of witnesses for $`R_{\pi}`$. The proof is the model protocol of its variant, with at least 64 data rows, at a shape where every round has error at most $\mathrm{eps}=2^{-127}$. For (Z) below, for freezing and for privacy, the shape also meets the conditions of [the stop bound](unmerged-ledger-hiding.md), and the prover follows the three rules stated with it.

We [compute such shapes](../../code/systems/unmerged-ledger/params.out) for static nullifiers at each of the four values of $n$, and [test the circuits](../../code/systems/unmerged-ledger/test.out) on false witnesses. Each of the epoch shapes in Section 4 reaches this $\mathrm{eps}$ and meets the conditions of the stop bound.

**Proposition (payment proof).** Under this assumption there are a simulator Sim, which takes a statement alone and may program $H$ under the tags of $\pi$, and a polynomial-time extractor, with the following properties. In both, other parties may program $H$ under other tags.

- **(X)** The attacker obtains $\mathrm{Sim}(x)$ for up to $N$ statements of its choice, true or false, and outputs pairs $(x,\pi)$ at any time. The extractor takes the log of $H$ up to the check of a pair, with Sim's queries and programmed values. It finds a witness for every accepted pair whose $x$ was not given to Sim before, except in two events. One is a lucky answer to a query under a tag of $\pi$, which has probability at most $\mathrm{eps}$ for each such query, given the past. The other is a clash, where an answer meets an earlier answer or input. It has probability at most $`1.5\,(T_{\pi}/2^{128})^2+2^{-768}`$, for $`T_{\pi}`$ queries and programmed values under these tags.
- **(Z)** The attacker adaptively submits up to $N$ statements with witnesses. It receives either honest tries on fresh uniform randomness, where an abort counts as an output, or simulated ones. It tells the two apart with advantage at most $\mathsf{zk}=N2^{-119}+q^2/2^{15}$.

*Proof.* This is Proposition (hiding, SE) of [the lean payment proof](../short-proofs/lean-payment-proof.md) with its Lemma (Keccak front), or Proposition (compiled proof) of the structured variant's page. The values of $H$ under other tags are independent of those under the tags of $\pi$, so whoever programs them counts as part of the attacker. In (X), the term for guessing a simulated column is $NT/2^{1024}\le 2^{-768}$. In (Z), one try stops with probability below $2^{-119}$, and the other terms are at most $N(2T/2^{256}+2T/2^{1024})$. ∎

### The other assumptions

For $\sigma$ we rely on the proofs of Theorem 3, its Corollary (b) and Theorem 4(b) of [the signature](../signing/aes-proof-signature.md), under its build hypothesis, in the form in which Theorem 7 of [its supplement](../signing/aes-proof-signature-hiding.md) applies them to P5. Two facts follow from them. Signatures on true statements can be simulated without knowing their witnesses. Moreover, setting aside a clash and a lucky challenge, which has probability $2^{-128}$ per query, a witness can be extracted from any valid signature on a statement and message that no signer was queried on. The figure $2^{-128}$ for P5 is in part 8 of the supplement's Section S1. Nonces have at most three bytes, so a signing reads far fewer than the $2^{120}$ points that the corollary allows.

The second fact also holds if the simulator answers requests on false statements. Starting at Game 2, the proof of Theorem 3 samples each view using only the statement. Its two events, the way it reads the log and its two cases depend only on how that game's simulator treats the oracle, which is the same for any statement. Its leaf digests are fresh, it programs the opened leaves and no other point, and it queries nodes and challenges as the signer does. A valid signature under one of the simulator's roots repeats that statement and message, and every other one is extracted.

Under our bounds on $U$ and on the number of signatures, the simulation errors total $`3\delta_{\mathrm{sim}}<0.95\,q^2`$. Each key is derived from a seed by way of an extra query, and counting the seeds the same way yields $`3(TU+U^2)/2^{256}<0.95\,q^2`$. We set $\mathsf{ds}=2q^2$. The count in Section 0 is Lemma 5 of the supplement, valid for any functions $h$ and $E$:

**(P)** Except with probability $2^{-129}$ over $\nu$, each $y$ opens to at most one $g$. Then, except with probability $2^{-128}$ for each query that gives a $\mu$, the witnesses of $\pi$ and $\sigma$ for one $c$ have the same $ak$.

Let $\mathsf{cr}$ be the probability that our reduction, which runs the attacker and extracts its witnesses, obtains two different calls of $h$ whose outputs agree on the word at one position, bit 0 aside. Let $\mathsf{prp}$ be the advantage against $E$ as a pseudorandom permutation on at most five fixed blocks, and $\mathsf{inv}$ the probability of finding an AES key for one $ak$. Lemma 4 of the signature gives $`\mathsf{inv}\le 2.01\,\mathsf{prp}`$.

The rest is as in S8 of [the flat design's supplement](flat-ledger-theorems-details.md). Besides correct circuits, which Assumption (layout) states, we assume no faults and (Tr), a sound transparent pool. The term $\mathsf{prf}$ is the advantage against $h$ as a pseudorandom function, here for a capacity of 256 bits. For memos, $\mathsf{spr}$ is the advantage in telling real ciphertexts from fillers, $\mathsf{del}$ counts failed decryptions, and $\mathsf{sp}=2^{-t_D}$ spurious ones.

### Safety

In the flat design's game, the attacker plays all hosts, payers and miners. It can clone devices, ask for any number of approvals, which are logged, and reveal seeds at will. It tries to create value (Sup), spend twice (Dbl), alter an approved payment (Dev), or have an output missed by its owner's scan (Lost). Against an unrevealed account it also tries to steal a note (Thf), or to freeze one by making an honest spend fail (Frz). An opening is now $o=(ak,uw,nk,rcm,v,a,j)$, and Thf concerns any opening with the account's $ak$. A shown $nf^d$ counts as a note's nullifier only for its own epoch, $e+d$.

**Theorem 1 (safety).** Under these assumptions, let validators check every proof, and put

```math
\varepsilon_0=T\,\mathrm{eps}+2q^2+\mathsf{cr},\qquad\varepsilon_1=\varepsilon_0+\mathsf{ds}+2^{-129}+U\,\mathsf{inv}.
```

Sup, Dbl or Dev occurs with probability at most $\varepsilon_0$, even if the attacker knows every seed. With Thf included, the bound is $\varepsilon_1$. To this Lost adds $`UJ\,\mathsf{del}`$, and Frz adds $\mathrm{stop}=q/2^8$, if the shapes meet the conditions of the stop bound, the chain has no upgrades and the honest spend's block is granted its proof of work and any rule on timestamps.

*Proof.* Exclude lucky challenges in $\pi$ and $\sigma$, and the second event of (P). Each query has one tag, so it is charged only the largest of these errors, $\mathrm{eps}$. Exclude clashes of $H$ too. Under the tags of $\pi$, of $\sigma$ and $\mu$, and of each other use, $t$ queries clash with probability at most $1.5\,t^2/2^{256}$, up to the term $2^{-768}$. The numbers $t$ sum to at most $T$, so all clashes together cost less than $2q^2$. Extract a witness for each mined version, and suppose that no two calls of $h$, in witnesses or made in the clear, collide as in $\mathsf{cr}$. We follow the four steps of the flat design's Theorem A.

1. *Paths are true.* Nodes name their tree and height, so equal nodes have equal children. Descending from $rt_l$, the leaf at $pos$ is $cm$, which is odd and so not empty. It is a commitment from epoch $\beta$ or later, and the witness that made it has the same call under cm, so the same value. Descending from a top of epoch $f$ ends at a true leaf. No filed value lies between neighbors, and padding has no gaps, so $nf_f\notin F_f$ for $`\beta\le f<e`$. One $cm$ has one opening, through the calls for $cm$, $ow$ and $pk$.
2. *Plans are fixed.* One $m$ has one string of signed data, so one $n$ and one $a$. One $a$ has one call under $h^n$ and one chain under $h^{\mathsf{D}}$. The bits $r$ say whether the first word is $c_1$ or $id$. So $a$ fixes $`ow_0,w,cap,l_{\mathrm{max}}`$, all $c_i$ and, if no input is real, $id$.
3. *Nothing repeats.* Take the first repeated input or commitment in the validator's order. Let a note be filed in epoch $f$, and be spent again at index $e$. Its leaf came first, so $f\ge\beta$. If $`f<e`$, that epoch ended by the anchor, against step 1. Otherwise the second spend shows $nf_f$ and is refused, since $e\le f\le\mathrm{era}(t)\le e+p$ at its block $t$. A repeated commitment has the same $a$ and $j$, so it comes from a second version of one plan. That version spends a note again, which is an earlier repeat, or has no real input. Then $`vbal\le-w\le-\mathrm{fee}<0`$, so both versions have transparent inputs. Their $id$ is the same, so the first of these repeats, against (Tr).
4. *Nullifiers name their notes.* If an input shows $`nf^d=nf_{e+d}(o)`$ for a note $o$, then two calls of $h$ agree on the same word, so they are one call. Its tag is nf, so the input is real, and $c_i=cm(o)$ makes its opening $o$.

Sup, Dbl, Dev and Lost now follow as they do there, and none of the first three uses $\sigma$.

In a theft, step 4 shows that the $ak$ in the witness of $\pi$ is the victim's. If the victim's device logged $m$, steps 2 and 4 give $c_i=cm(o)$ in its log, so the spend was approved. Otherwise that device was never asked to sign $m$. Exclude the first event of (P). If another device or host signed $(c,\mu,m)$, its own key is a witness for $\sigma$, and otherwise the oracle's log gives one. Either way, by (P) it holds an AES key for the victim's $ak$.

To make this an inverter, simulate one account's signatures until its seed is revealed, as in Corollary (b). The device computes $s$, $\rho$, $y$, $\mu$ and $c$ from $lk$, $ak$, the request and $H$. So its statements are true, and the inverter knows them without $z$. The simulation programs only tags of $\sigma$, which (X) allows. Its errors sum over all accounts to $\mathsf{ds}$. The corollary charges a lucky challenge to the key that it concerns, which P5 hides. Here these events and those of (P) are paid for once, in the real game. Leaves are hashed under a digest of the statement and message, so for a triple that nobody signed, the tree is read from the attacker's queries alone, whoever is simulated. Only $\mathsf{inv}$ takes the factor $U$.

For Frz, consider the first input on chain that shows a nullifier of one of the request's notes. Outside Thf, its $m$ would be mined and logged with that note, which the game excludes. So no $F_f$ holds $nf_f(o_i)$. Nullifiers have two different low bits and so lie strictly between the sentinels, and the paths and gaps exist. The search for a dummy's seed ends, because each seed that is passed over uses up a value already taken. The four steps also apply to the versions of the next block, so the pool's balance is the value of the unspent leaves and stays nonnegative. What remains is that a prover gives up. The stop bound gives $T/2^{137}+T/2^{250}$ for $\pi$, over all the tries that the attacker could explore. Each request for $\sigma$ fails with probability below $2^{-250}$. The sum is below $q/2^8$. ∎

For an ideal $h$, two calls have at most five words of 255 bits on which to agree, so $\mathsf{cr}$ is about $5q^2$, leaving aside the extractor's calls. Then $\varepsilon_0$ [reaches](../../code/systems/unmerged-ledger/figures.out) 1/2 near $T=2^{125}$.

Suppose instead that a device cuts its nonce searches short, like the device in Section 9 of [the signature](../signing/aes-proof-signature.md). A request then fails with probability roughly $2^{-39}$. This kind of failure recurs whenever the inputs are the same, though a new plan gets another attempt. But an attacker acting as the host can look for requests that fail, and then the bound on Frz no longer holds. Theorem 2 also needs all builds to give up at the same point.

### Privacy

Theorem B of the flat design says that a simulator can reproduce the attacker's view from a listed leak $L$. Each secret is marked in advance as *open*, if it may be disclosed, or *closed*. We use that game, as adapted to a proving device in Theorem B′ of [S5](flat-ledger-theorems-details.md), with these changes.

- The rules on marks use an account's $ak$ wherever they used $bl$ and the account key. The move Pak discloses $(ak,nk)$ and is allowed only with $ak$ open. $L$ then records which account it is, because all of that account's addresses share $ak$. Pak does not open the $nk$ of any other address.
- The move Job, hiring a prover, exposes $s$ and $g$, though not $\rho$, $\sigma$ or the memo. The mask $g$ and $c$ between them give $ak$. This is why $s$ and $g$ are marked as their plan is, and a plan can be open only if $ak$ is open and its real inputs have open $nk$ and $rcm$.
- A version counts as an honest wallet's own, of kind (a), if the wallet released its pair $(m,x)$.
- A plan is *answered* from the point at which some move has shown a signature on its $m$. A version of an open plan counts as a misuse if the plan is not answered, or if the version has the plan's $a$ with a different $m$.
- $L$ shows which signatures have the same plan, firmware build and noise (the signer's added randomness).

**Theorem 2 (privacy; sketched).** Under the same assumptions,

```math
|\mathrm{Real}-\mathrm{Ideal}|\le\Delta+\varepsilon_1+5\,\mathsf{cr}+n_P\,\mathsf{inv},
```

```math
\Delta=4\,\mathsf{prf}+n_P\,\mathsf{prp}+\mathsf{spr}+UJ\,\mathsf{del}+T\,\mathsf{sp}+\mathsf{zk}+\mathsf{ds}+\mathsf{cr}+16q^2+n_P2^{-123},
```

where $`5\,\mathsf{cr}`$ stands for the success of a reduction to collisions with mean time $5T$.

*Proof sketch.* Hops (1) and (2) of Theorem B, which replace derived randomness and memos, stand. Hop (3) simulates $\pi$ for closed plans, once for each release and try, and each $\sigma$ when it is shown, keeping the queries for its tape private. All builds search the same range of nonces, so the simulator need not know which one signed. Hop (4) replaces $h$ under closed keys by random functions, in three layers: $ok$; then $\theta,nk,rcm,s',s$; then $ow,kx$. A closed plan's $y$ is now uniform. Its $\rho$ is then used only to encrypt the five blocks that mask $c$, so $c$ can be made uniform too, whether or not $ak$ is open. That costs $\mathsf{prp}+10/2^{128}$ for each plan.

Hop (5) *plants* each uniform value that a witness might have to explain, as a hash under a tag that no relation uses. We plant the five words of a call together, and plant $pk$ under a closed $nk$ where the flat design plants $ak$. A payment to an address not yet shown is independent of the random value under its $pk$, and redrawing that value gives the collision that costs $`5\,\mathsf{cr}`$.

It remains to rule out a version that misuses an honest wallet's values, compared by role and epoch. In this last game the signatures of closed plans are simulated on false statements, which extraction from $\sigma$ allows.

If the version's $x$ is new, extract from $\pi$. A planted value gives a collision. With an open $nk$, steps 1 and 4 put the account's $ak$ in the witness. Then either an answered plan has this $m$, and the version keeps to it by step 2, or no signature on $m$ was shown, and $\sigma$ with (P) gives a key for $ak$, as in a theft. If $x$ was released but $m$ is new, extract from $\sigma$. A uniform $c$ has a witness with probability at most $2^{-128}$, and $n_P2^{-123}$ covers this and the terms $10/2^{128}$. For an open plan the honest witness of $\pi$ and (P) give a key for the signer's $ak$. That is an account's, or the throwaway key of a deposit, which is the term $`n_P\,\mathsf{inv}`$. ∎

The term $16q^2$ is the $T^22^{-252}$ of Theorem B. The sketch takes that count from there, along with the move-by-move comparison of the last game with the ideal world, and works through neither again for this ledger.

For an ideal $h$, the term $`5\,\mathsf{cr}`$ is linear in $q$, since only the mean time of its finder is bounded. That finder's collision is in a single word, a planted $pk$, an $ow$ or a $cm$. Among $t$ calls, two collide on one word of 255 bits with probability at most $(t/2^{128})^2$, so the first collision takes at least $\tfrac{2}{3}2^{128}$ calls on average. That is a work factor, by the remark after Lemma 4 of [the ledger theorem](ledger-theorem-no-oracle.md), and the term is at most $7.5q$.

Take also $t_D=128$, $\mathsf{prp}=T2^{-255}$, $n_P\le T/2^{12}$ (each plan is signed), and $\mathsf{prf}=3.5q^2$, the bound that S8 assumes, read at this capacity. Then the terms other than $\mathsf{spr}$ and $\mathsf{del}$ [sum](../../code/systems/unmerged-ledger/figures.out) to about $10.5q+47q^2$, which reaches 1/2 near $T=2^{123}$. At the heuristic failure rate that S8 quotes for ML-KEM-768, $`UJ\,\mathsf{del}`$ is at most $`UJ\,q/2^{36.8}`$.

The term $\mathsf{spr}$ gives out sooner, because its proof replaces one memo entry at a time (Section 9 of the flat design). If a forged tag passes with probability $2^{-128}$ per try, that part of the bound is $T2^{-128}$ times the number of entries. For $2^{30}$ entries, about 29 years of full blocks of two-input payments, it reaches 1/2 at $T=2^{97}$, or at $2^{69.7}$ with the flat prototype's ChaCha20-Poly1305.

Beyond Pak, the known leaks are the seven lines in Section 5 of the flat design. Here a nullifier may last forever (line 1), the chain keeps all of a mined version (line 3), and a hired prover no longer sees the signature early (line 4).

### Quantum attackers

We have only a sketch, for supply integrity. Suppose that (X) holds at $N=0$ for superposition queries, with quantum RAM. Suppose also that the extractor measures its simulated oracle once, at the end, as in Definition 2 of [our standalone proof](../short-proofs/standalone-leaf-proof.md). Then the four steps run on classical data, and need only collision resistance of $h$. The error is open.

Theft, and privacy against a later quantum reader, are open too, since the signature's quantum theorems do not cover P5. The link binds $ak$ statistically, so it can hide $ak$ only computationally, through $E$ and $h$.

## 3. Joining the chain

A block is valid only if all its bodies verify. A bad body that its header names condemns it, and a missing one leaves it pending. A validator that has checked the bodies may drop them once the block is final. A newcomer then has three choices.

**Replay.** It can check every body, and the theorems cover it. A year of blocks full of two-input payments takes 9 core-days in the dense variant and 0.8 in the structured one. Nobody is paid to archive the bodies.

**Trust.** It can accept versions without bodies below a trusted checkpoint, or when they are $D$ blocks deep. This must be the client's choice, since as a consensus rule it would let value be minted. Against such a client, a majority of miners can mint, burn and redirect value, up to the pool's balance.

Assume ideal proof of work, fixed difficulty, and no delay or eclipse. Assume also that a proportion $`b<1/2`$ of miners is malicious, where those who skip checks count as malicious. The second choice then adds an error of $2^{24}(4b(1-b))^D$ over 40 years ($2^{24}$ blocks). The proof looks at the last honest block under a bad branch and counts the malicious blocks, $A$, and the honest ones, $B$, that follow it. The branch must reach a point where $A\ge D$ and $A\ge B$. The product $(2b)^{-A}(2(1-b))^{-B}$ is a martingale starting from 1, and at such a point it is at least $(4b(1-b))^{-D}$. A depth of one day, $D=1{,}152$, puts the error at $2^{-172}$ for $b=1/3$ and at $2^{-44}$ for $b=0.4$. Network delay wastes honest blocks, which in effect raises $b$. Heuristically, the bounds become vacuous once it wastes 36% or 15% of them.

**Verify one proof** that the dropped bodies were valid. This needs no honest majority, but puts $H$ in a circuit, so all our claims, supply integrity included, become heuristic. It helps only if such proofs are made from the first block on, and nobody is paid to make that proof either.

## 4. Costs

The measurements below come from [the prototype](../../code/systems/unmerged-ledger/), run with static nullifiers and no memo on one core of a Xeon Platinum 8375C with AVX-512 and GFNI. We report [mean](../../code/systems/unmerged-ledger/sizes.out) sizes, because the Merkle paths depend on which columns are opened. The throughput and storage values are worked out from the sizes and [times](../../code/systems/unmerged-ledger/ledger_times.out) by [a script](../../code/systems/unmerged-ledger/figures.py).

| | Dense | Structured |
|---|--:|--:|
| Payment (kB) | 21.6 | 22.8 |
| Payments per block | 92 | 87 |
| Proving (ms) | 51 | 30 |
| Proving, with the checks of $\pi$ before release (ms) | 80 | 41 |
| Checking a payment (ms) | 20 | 2.0 |
| Checking a block of these (s) | 1.8 | 0.17 |
| Checking the worst block (s) | 3.1 | 0.20 |

Checking covers both proofs, and about half a millisecond of that time goes to the signature. Filled with Tachyon payments, the same block would hold roughly 285 unmerged ones or 2,600 merged ones.

**The device** signs in [88 million cycles](../signing/aes-proof-signature-hiding.md) and 54 kB of RAM on an emulated Cortex-M4, for a signature of 9,458 bytes. A shorter one of 8,909 bytes takes 125 million. With self-tests and a wallet around it, the signer [takes](../../code/signing/aes-proof-signature-flat-design/device/whole.out) 125 and 162 million. That wallet is [the recursive design's firmware](../../code/shared/device-shell/), whose 3 million cycles before the signer starts stand in for this ledger's Approve. All these builds cut their nonce searches short, which Section 1 does not allow. Searching the full range would change the worst case and not these means.

**Memos** cost 1,161 bytes for each output other than the change, fillers included, with ML-KEM-768 and 18 bytes of text, and the change adds seven. They bring a two-input payment to 22.8 kB, or 24.0 in the structured variant, and blocks then carry 87 or 83. This is the cost for a *stateless* wallet, one whose files are merely a cache. A *stateful* wallet, which depends on its files, needs [58 bytes](../wallets/file-keeping-wallet.md) to pay someone it has paid before, on a ledger whose rules are adapted to it. Not counting memos, dense payments with 4, 8 and 16 inputs measure 23.5, 26.0 and 29.8 kB. Their memos have 3, 7 and 15 entries however few the payees, and bring them to 27.0, 34.2 and 47.3 kB.

**The chain** gains 840 GB a year at full blocks, while the same number of Tachyon payments would add about 270 GB unmerged and 37 GB merged. Without the bodies, growth is 9 GB a year, or 51 GB including stateless wallets' memos. A stateless wallet that ignores the bodies has about 140 MB a day to read, and 0.5 TB when restoring from its seed in year 10. With blocks full of the largest payments, the daily amount rises to 430 MB.

**Epochs** are costly, since an input has to prove its absence from all past epochs. The space they save validators is small: static nullifiers make up 0.3% of a payment, or 2.5 GB a year, and hosts still need the trees of past epochs from an archive. Their benefit is privacy. A payment that is broadcast but not mined is linked by its nullifiers to any later spend of the same notes, until those nullifiers expire. The table below gives [computed](../../code/systems/unmerged-ledger/epochs.py) sizes for the dense variant. The larger circuits commit to one inner state of each call rather than two, and are ten layers deep, as the proofs about the stages allow.

| Epoch (blocks) | Retries link for up to | An epoch's nullifiers (GB) | Calls in year 10 | Payment in year 10 (kB) | In year 40 |
|---|--:|--:|--:|--:|--:|
| Static | forever | 2.5 per year | 44 | 21.6 | 21.6 |
| $2^{19}$ | 459 days | 2.5 | 190 | 26 | 34 |
| $2^{15}$ | 32 days | 0.09 | 2,398 | 46 | 80 |
| 4,608 | 8 days | 0.006 | 16,824 | 95 | – |

The dense verifier's time grows with the number of calls, at about 0.45 ms each. With epochs of $2^{15}$ blocks a payment in year 10 would take it over a second to check. The tops allow for only 992 epochs, and the shortest epochs use them up in year 11.

**Junk proofs** are cheap. One that forces a validator through the whole check costs its author 9 ms of grinding in the structured variant and nothing in the dense one. The proof $\pi$ does not depend on $m$ and can be resent under many signatures, so validators cache their refusals of $\pi$ by $(x,\pi)$. They cache no other refusal under that key, since a bad signature on an honest pair would then block the honest payment.

## 5. Limits and related work

Besides [merging](../../goals.md#r26) and [scale](../../goals.md#r32), this ledger gives up [threshold custody](../../goals.md#r12), [sync by a service without keys](../../goals.md#r15), [finding payments without a scan](../../goals.md#r28), [a fresh address for each sender](../../goals.md#r20), optional memos, payments of more than 16 inputs and a shielded coinbase. Because a dropped payment links to later spends for so long, it falls short of the privacy that [our wallet games](../wallets/stateful-light-wallet.md) ask of a host with intact files. One approval pays at most once, but we have no theorem against paying a debt twice after losing state. Nor do the theorems cover stateful wallets.

A [fault in our signer](../signing/aes-proof-signature-faults.md) that escapes its checks can reveal $z$, and since validators cannot check how $\sigma$ and $y$ were drawn, both are covert channels.

The prototype takes $H$ to be BLAKE3 calls keyed by public data or earlier outputs, and [we assume](hash-modes.md) that these act as a random oracle. Its wallet proof covers all 24 rounds of SHAKE128, but commits only to the input and two inner states of each call, which leaves runs of 9, 9 and 6 rounds uncommitted. The larger circuits for epochs leave runs of 15 and 9. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show that Fiat–Shamir with a real hash can fail for proofs with uncommitted layers, on circuits built to compute that hash. Our circuits are fixed, but our theorems speak only of an ideal $H$.

The prototype's chain is small, uses static nullifiers and handles payments of all four sizes. Memos are opaque bytes to it, so wallets do not scan, and payers hand their notes over directly. It also departs from Section 1 in having one payment to a block and no rule on room, in drawing a plan's randomness from a counter, and in repeating the nonce searches of $\pi$ but not those of $\sigma$. Its signer is the reference implementation, which does nothing to resist faults.

[Chiang et al.](https://eprint.iacr.org/2025/113) also build anonymous ledger transactions from symmetric primitives. Theirs are in the spirit of Monero, and use AES and VOLE-in-the-head proofs. MatRiCT ([Esgin et al.](https://eprint.iacr.org/2019/1287)) and MatRiCT+ ([Esgin, Steinfeld and Zhao](https://eprint.iacr.org/2021/545)) build payments of that kind from lattices. In these designs a spent coin hides in a ring. With static nullifiers our ledger has instead the shape of Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), where it hides among all notes.

[Bellebaum](https://eprint.iacr.org/2025/1193) blinds a public key by committing to it, and signs by proving knowledge of the opening and the secret key. [Baum et al.](https://eprint.iacr.org/2026/164) optimize and analyze FAEST, which like our device signs by proving knowledge of an AES key.

In these notes, [the three-hash ladder](../quantum-proofs/three-hash-ladder.md) gets supply integrity from one oracle with a 47.7 kB proof, and [the standalone proof](../short-proofs/standalone-leaf-proof.md) has quantum bounds at 15.3 kB.
