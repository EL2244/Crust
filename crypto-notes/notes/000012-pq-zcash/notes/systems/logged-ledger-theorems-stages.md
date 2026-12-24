# The logged ledger's two stages: a sharper bound, a quantum bound and the costs

This page continues [the theorems of the logged design](logged-ledger-theorems.md), which we call the main page. [The logged design](logged-design.md) is a shielded ledger that keeps a few digests of every proof on chain, so that validators derive the challenges themselves and no circuit calls a random oracle. In its *first stage*, a block proof checks the wallets' proofs directly. A one-way upgrade, the *switch*, starts the *second stage*, in which anyone can also merge proofs. The main page proves both stages safe with one extraction theorem. What more can we prove as long as nothing is merged?

In the first stage, a reduction can read every wallet's proof out of the block proofs in a single run. That allows a cheaper extractor, and the classical bound on creating value rises from 117 bits to 120, against 111 in the second stage. These figures are for ideal oracles, and for collisions that cost $2^{240}$ on our wide hashes.

It also brings quantum attackers within reach. We adapt [our quantum reduction for a ledger without recursion](../quantum-proofs/quantum-ledger-reductions.md), at a cost of 1.4 kB in a wallet's 188 kB upload. The bound on creating value then stays below 1/2 up to $2^{63}$ quantum queries, and that on theft up to $2^{60}$. The first has a proof, and the second a proof sketch. These figures use ideal values for the hash, estimated running times and a full chain with $2^{44}$ approvals, and count neither mining nor *scans*, in which wallets search the chain for their payments. Honest work counts as the attacker's, so the scans of a billion accounts lower both figures to about $2^{54}$ on our low estimate, and on our high one make the bounds vacuous. Both end at the switch. We also give the parameters and [scripts](../../code/systems/logged-ledger-theorems-stages/README.md) behind these figures, compare what the two stages cost, and ask which of the design's drawbacks are forced.

We use the main page's notation, its Theorems M (extraction), A (safety) and B (privacy), its clauses 1–6 of the proved relation and its rules V1–V12 for the validator V. Sections S1–S5 are in [the supplement on soundness](logged-ledger-theorems-soundness.md), and S6–S8 in [the supplement on pruning and wallets](logged-ledger-theorems-pruning.md). [The list of assumptions](logged-design-premises.md), which includes correct circuits, applies throughout.

## The ledger in brief

A transaction, or *bundle*, is a list of *actions*, each with an input note and an output note. An input may be a *dummy* of no value. The actions pair off into *groups*, and an untrusted computer, the *host*, makes one *group proof* for each. The groups form a *ring*. Each passes a hidden running sum to the next, inside a hash called its *descriptor*, and the ring closes only if the bundle balances. Miners can also be paid in *mints*, notes that need no proof.

A group proof shows that its real inputs are leaves of the note tree at an *anchor* $l$, a recent state of the chain with root $rt_l$. A note has a different nullifier in each *epoch* of about a month, and $`\mathcal{N}_f`$ is the set of nullifiers recorded in epoch $f$. Validators test the recent sets themselves. Each of the $e$ older sets is kept as a sorted Merkle tree, the *epoch tree*, and the proof opens these to show that an input has not been spent since it was made. A proof's *type* fixes its circuit, and with it a capacity $K\ge e$. Each upgrade starts a new *branch* of the rules, with types of its own.

A *device* holds the seed. It approves a payment with an *approval proof*, bound to the txid $m$, which shows that a commitment $rk=\mathrm{Com}(vk;k)$ contains the image $vk$ of some secret key. A *solo* account has one key, and a *shared* one several. A group can take one key's *seat*, by proving that the same $rk$ contains that key.

Each of these proofs is compiled from an interactive oracle proof (IOP). Round $i$ ends in a digest $d_i$ of $d=60$ bytes, under a fixed hash $H$. An oracle $G$ turns the digests into a challenge, together with $b_i$ *grinding bits* that must be zero. The challenge is *bad*, which means lucky for a cheater, with probability at most $\varepsilon_i$. The digests form the *stub* and stay on chain, and from them V derives the proof's *record*, its statement and challenges. The rest of the proof is its *body*, which the procedure Check tests against the record with no oracle. Up to eight groups of a bundle, an *octet*, share one stub.

A body holds *ports*, values that stay off chain: $rk$, the descriptors and the nullifiers at full width. The chain shows only 32-byte *names* of the last two. A *block proof*, made with a second oracle $G'$, shows that the bodies pass Check, that the names are the hashes of their ports (the test *Tie*), and that a group and its approval have the same $rk$ (the test $\varphi$). In the second stage, a *merge proof* can check the bodies in its *slots* instead. The block proof then sees only a merged group's *head*, the part that is hashed into $d_1$.

Theorem A bounds six events. Part (a) holds even if the attacker knows every seed, and covers the creation of value (Sup), a double spend (Dbl) and a departure from an approved payment (Dev). Part (b) adds theft (Thf), a frozen note (Frz) and an output that its owner cannot find (Lost), with a set $\mathcal{K}$ of $U$ honest keys fixed in advance. Part (c) says that owners find the change and the records of their own spends, and part (d) lets the attacker choose its victims late.

## S9. The first stage and quantum attackers

### What the first stage adds

The first stage has two additions, which serve only the quantum proof.

**A digest of the history.** Wherever a statement has the root $rt_l$, it also has $zid_l$, a 32-byte digest under $G'$ of the history below its anchor. This digest joins two hash chains, with links of 40 bytes. One runs over the leaves of the note tree, each with its position, and the other over $`\mathcal{N}_0,\ldots,\mathcal{N}_{e-1}`$. No circuit opens it.

**An encrypted witness.** The witness of a group gains a 32-byte key $ke$. Its ports gain a 32-byte salt $\nu$, a 64-byte tag $tg$ and a ciphertext $ce$, and clause 6 of the relation says that

```math
tg\Vert pad=H_{\mathrm{st}}(ke,\nu;1),\qquad sw=ce\oplus pad.
```

The *short witness* $sw$ is the witness without $ke$, the account's digest $kd$, and the inputs' paths in the note tree and the epoch trees. It has a fixed width, and has the fields of a seat whether or not the group takes one. An input's unused field is fixed: a real input puts $mk$, the key from which its note's nullifiers are derived, in the field for a dummy's secret $s$, and a dummy takes $e$ as its epoch of birth $\beta$. The prover never publishes $ke$. Whoever learned it and held the body could read $sw$, and so also see which seat was taken.

The key is laid out so that a reduction can *read* it from the proof, as in S14 of [the quantum reduction's main parameter set](../quantum-proofs/quantum-ledger-reductions-set.md). A committed polynomial of the group proof is a sum of terms $`e_uX^j\varphi_{uj}(\varsigma)`$, where $(e_u)$ is a basis of $`\mathbb{B}=\mathbb{F}_{2^{16}}`$, $\varsigma$ is a fixed polynomial of degree 4, $`j<4`$, and each binary polynomial $`\varphi_{uj}`$ is a bit row. Sixteen of the polynomials, with indices in a set $\mathcal{I}$, hold $ke$: one bit in each of their rows with $j=0$, at the entry $`I^{*}`$ just above the masks. Linear equations tie these bits to the key of clause 6, and no other constraint reads that entry, which the other rows fill with random bits. The sixth challenge includes a vector $\mathsf{a}\in\mathbb{B}^{\mathcal{I}}$, on bytes of its own, and the response's weight on polynomial $i\in\mathcal{I}$ gains $`\mathsf{a}_i`$ times the late modulus. This is the read symbol of [the random-modulus proof](../short-proofs/random-modulus-rows.md).

A party that sees an honest prover's body learns nothing from the symbol, because that prover answers only plain challenges (S2), and on those Lemma 4 of that page makes the quotient of the response by the late modulus uniform. The tag and the ciphertext cost Lemma S7.2 one more term $\mathsf{prf}$, as Lemma S9.1(i) shows. No classical theorem needs either addition, so both can be dropped at the switch.

**Lemma S9.1 (the switch).**

- (i) Given the mechanical checks of the circuits in S2, the first stage's types have the parameters of S10. In that stage the bound of Theorem A has no charge for merge proofs, and Lemma S7.2 has one more term $\mathsf{prf}$. Suppose that the switch meets Lemma S6.4(a), with rules fixed before genesis and a date that is announced in time and never moved, and that slots admit only the new types. Then Theorem A holds across the switch, with $\varepsilon_M$ taken over the types of both stages.
- (ii) Take an event on a chain that lies wholly in the first stage, as must the next block if the event builds one, as Frz does. It keeps the bound proved for the first stage, even if the attacker works after the switch. The terms and assumptions on approvals must then range over all types for which devices answer.

*Proof.* (i) The edits of S2 cover the first stage's tables. Its branches admit no type of merge proof, so by V6 and V7 every content is a full item, and the maximum in Theorem M runs over leaf types and block proofs. In Lemma S7.2, the blind $\theta_g$ is also a field of $sw$. The key $ke$ comes from the host's key $ck_1$ (S7), a hash of the rest of the witness that this proof makes uniform. Once the group proofs are simulated, $ke$ is read only as a prefix of $`H_{\mathrm{st}}`$. One more $\mathsf{prf}$ makes $tg$ and $ce$ uniform, and the proof goes on as it stands.

Across the switch, Lemma S6.4(a) gives Theorem A over all types ever admitted. The steps of Theorem A read clauses 1–5, ports and witnesses, and none reads clause 6 or $zid$, except that Frz meets clause 6 by computing its ports. Notes, names and devices do not depend on how a block packages its proofs, and by V8 no verdict reads another block's cover, except through the parent's header.

(ii) The reductions answer the attacker's queries at all points and charge them by number, so work after the switch is more work of the same kind. A type includes its branch, and step 0 of a block proof (S4) hashes the branch too. So no verdict, selection or record on the chain reads a proof of a later branch. In Theorem M, allow first queries only on the types of the chain's branches. The schedule fixes this set, and it holds every needed spot. A query of a later type is then no fork point, and the maximum runs over the first stage's types. Devices may still answer requests of later branches. These replies are approval proofs of other types, and the hops that remove the honest keys must cover them too. ∎

The main page only sketches Theorem B, and (i) extends to that sketch and to Theorem S7.5 when the schedule of upgrades is fixed before the run. The key $ke$ enters in hop (4) of S8 and $zid$ in the leak, and Proposition I.7 of [the last step of the privacy argument](../zero-knowledge/privacy-theorem-last-step.md) crosses the switch, under its own assumptions. Likewise (ii) extends to S6.3, on validators who join late, if the terms and assumptions on block proofs range over all that they may accept.

### A sharper classical bound

Theorem M has to reach bodies that are buried under merges. With no merges we can use the simpler extractor of [the ledger theorem without merging](ledger-theorem-no-oracle.md), which reruns the attacker from a proof's first challenge until it has seen enough of that proof's $\ell$ columns to decode. The groups of an octet open the same positions, so one set of reruns serves all eight. Theorem M pays for each group separately, and at our parameters it pays another factor of about 8 to tolerate wrong columns. The main term is quadratic in the attacker's work, so if all wide collisions cost the same, this factor of 64 is worth three bits.

As on the main page, $T$ is the total work of all parties, and $`\varepsilon_{\mathrm{s}}`$ is the block proof's error per query. The *work factors* $W_d$, $`W^{*}`$ and $W'$ give the cost of a collision on $d$ bytes, on 62 bytes and on a name.

**Lemma S9.2 (supply integrity without merging).** Suppose that no branch of the chain admits a type of merge proof, that each octet has one stub, and that $T$ covers eight decodings and eight witnesses' shares of the final search for a collision. Then Sup, Dbl or Dev has probability at most

```math
\frac{T}{W'}+\frac{4.25(T+1)^2}{2^{256}}+\sum\frac{T}{W_d}+\frac{2T}{W^{*}}+T\max\big(\varepsilon_{\mathrm{s}},\ 2^{-b_i}c_i\big),
```

even if all seeds are known. The sum and the maximum are over group types and their rounds $i\le r$. The charge of a round is

```math
c_i=8\varepsilon_i+\frac{T}{W_d}+[i=1]\frac{(\ell+1)T}{W^{*}},
```

except that the last round has $\varepsilon_r$ in place of $8\varepsilon_r$.

*Proof.* We apply Theorem 2 of the ledger theorem without merging, with each octet as one proof and one input allowed for each digest. It needs the property (CK): if no earlier challenge is bad, any set of columns that contains accepted last challenges of density above $\varepsilon_r$ decodes to a witness. Group proofs have (CK) by S2.

*The octet as one IOP.* The statement fixes which groups an octet has, and by V6 the block's proofs, read together by (Se), hold the bodies of all of them. Its messages and columns are tuples, its challenges are shared, and it is accepted if every group is. In each round before the last, its bad set is the union of the groups' bad sets. The last round needs no union. A challenge that is accepted for the octet is accepted for every group, so a density above $\varepsilon_r$ passes to each group, and each decodes. The groups share their positions, so there are only $\ell$ columns to fill.

*Collisions.* Two different tuples under the same digests differ in some group. They give a collision in that group's commitment $cr$ to its columns, in the hash of a message, in its chain of digests, or on its path to the octet's digest. Each of these is a collision on at least $d$ bytes. Two different columns at one position give two paths under one $cr$, a collision on at least 62 bytes.

*The run.* Select all groups, as the proof of Theorem A(a) does. Nothing is programmed. Step 1 of Theorem M, which orders the queries, replaces Lemma 3 of that page and costs $2.25T^22^{-256}$, and (Se) gives the reader's error $`\varepsilon_{\mathrm{s}}\mathbb{E}Q'+2(T+1)^22^{-256}`$. The proof of Theorem A(a) shows that the three events are witnessed outside (Sc), a collision of names, which costs $T/W'$. The charges are paid once for each sampled query that survives grinding, and $Q+Q'\le T$ puts them under one maximum with $`\varepsilon_{\mathrm{s}}`$. ∎

### How the quantum reduction works

We build on [the quantum reduction](../quantum-proofs/quantum-ledger-reductions.md) for [the flat ledger](flat-ledger-theorems.md), a design with no recursion that ours extends. In the rest of S9, Theorems S and A2, Lemmas 1–17 and their letters are that reduction's, and Theorems E, K1 and K2 and the results numbered S14 are from [its main parameter set](../quantum-proofs/quantum-ledger-reductions-set.md). Their hash $h$ is our $H$. Their transactions are our octets where query points are concerned, since the groups of an octet share them, and our $N_g$ groups where witnesses are counted. Rule V10 allows fewer than $2^{14}$ inputs in each of $2^{25}$ blocks, and there are at most two groups for every three actions, so $N_g\le 2^{38.42}$. Put $p_0=2^{-256}$.

The attacker is a quantum program on quantum-addressable memory, and it calls the honest parties classically. The whole run takes time $T$ and $Q$ query steps, with $q$ superposed and $q_c$ classical queries to each oracle. It ends by replaying V, and a register *out* then holds the chain, the records and a log of digests. The oracles are ideal, and the reduction keeps their answers in cells. There is one *challenge cell* for each query point $z_i$ of a proof ($q_i$ on the main page) and for each round of a block proof. Digests made with an oracle lie in the *name cells* of [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, a database that records even quantum queries.

The hash $H$ is a fixed function, and it enters through explicit programs that we compile from the attacker. Some look for collisions. Others play [Unruh's](https://eprint.iacr.org/2015/361) *collapsing* game, in which they prepare a superposition of preimages of one digest and try to notice whether it is measured. We write $\mathrm{Col}(f)$ and $\mathrm{Clp}(f)$ for their success probability and their *gap*, or advantage, where $f$ is $H$ or one of its truncations $H_d$ and $`H_{62}`$. $`\mathrm{Col}_j`$ is the probability that a single run shows a collision on $j$ bits.

The reduction has four steps.

**1. Read the block proofs.** A *reading* follows digests back to their preimages in the database. Every query's tag includes a *place*, and a reading looks up at most $\Gamma$ digests in each place, which limits how far one query can move its result. The reading Pf follows a block proof down to its first state, with $\Gamma=2^{13}$, and Bd computes the bodies from what it finds. Let *Cons* be the event that lookups return the logged queries (Lemma 2). Theorem S says that Cons holds and Bd gives passing bodies, except with probability

```math
\kappa=\big(\Lambda'\sqrt{\varepsilon_{\mathrm{s}}}+8\sqrt{2^{13}Q^3p_0}\big)^2+(4Q+29Q^3)p_0.
```

Here $\Lambda=2q+\sqrt{q_c+7N_g+48}$ counts the queries to $G$ and the points that *out* lists, at most seven for each group and three for each of at most 16 approvals, and $\Lambda'$ is the same count for $G'$.

**2. Measure the history.** The reading Rd goes from a query point, through its type, its statement $x$ and $zid$, to a value $Z$. That value lists the circuit's tables, $x$, the note tree's leaves and the sets $`\mathcal{N}_f`$. This reading has $\Gamma=1$. A proof's *label* $\lambda$ consists of its first point $z_1$, the input of $d_1$, and $Z$. The test *Sel* checks that *out* lists $z_1$, that the record agrees with its cells, and that Bd gives it a passing body. For a set $\Theta$ of labels, $`p_{\Theta}`$ is the probability that Sel selects a label in $\Theta$. We will take the false labels for $\Theta$, and need no efficient way to recognize them.

**3. Rewind once.** A *site* is a point together with a value of $Z$. At all sites at once, Lemma 3 splits the final state into parts in which the challenge is fresh, of total weight at most $\Lambda^2$, and a small remainder. Lemma 4 then charges for bad challenges. Lemma 7 measures the *links* below each digest $d_i$, the hash inputs that lead to it, whose values divide a site into *sectors*. It bounds the *energy*, a measure of how much the selected proofs owe to luck, by

```math
\bar{\Psi}=1.0274\big(\Lambda^2\bar{\varepsilon}+64Q^3p_0\max\gamma_i\big)+N_g\sum\gamma_i\big(\mathrm{Clp}(H_d)+(i-1)\mathrm{Clp}(H)\big).
```

Free parameters fix the weights $\gamma_i$, an error $\bar{\varepsilon}>\max 2^{-b_i}\varepsilon_i$ and a threshold $`\mathsf{e}<1`$. The reduction picks one of $N_0$ candidate proofs in superposition, keeps the part with low energy, and rewinds it to fill in its columns, each of which hangs by a chain of $\bar{\ell}$ hashes. A procedure Find then turns a witness for a false label into a collision. The outcome is

```math
p_{\Theta}\le 1.002\,\bar{\Psi}/\mathsf{e}+p_h,
```

where $p_h$ collects the hash terms for the filling and for Find. Theorem K1 proves this when a unitary can flag the labels in $\Theta$, and Theorem K2 proves it by reading $ke$ from the proof.

**4. Search for keys.** If no label is false, every ciphertext holds a valid short witness. Creating value then takes a collision, which may be hidden inside the ciphertexts. We say that a key $ke$ *fits* if it gives the tag $tg$. If only one key fits, the Grover search *Seek* finds it in time $t_K$, which is $(\pi/2)2^{128}$ hash calls plus $5T'$. Here $T'$ is $T$ plus the time of the readings, the block proofs' readers and the decoder. The term $\mathrm{Lev}$, for this leveraging, pays for three collision finders that run such searches. One is for two keys that fit the same tag, and the others are for the collisions X1 and X2 of Lemma S9.5.

Our names have 255 free bits, and the four steps add up to a bound of the form of Theorem E(a):

```math
\varepsilon_E=\kappa+\mathrm{Col}_{255}+1.002\,\bar{\Psi}/\mathsf{e}+p_h+\mathrm{Lev}.
```

We also use the standard bound on quantum search, which we call *Search*. If an oracle's answers are marked independently at rate $\delta$, a program outputs a marked point with probability at most $\Lambda_1^2\delta$. Here $`\Lambda_1=2q'+\sqrt{q'_c+1}\le 2T+1`$, for $q'$ superposed and $`q'_c`$ classical queries to the points that can be marked. To see this, stop at the first marked classical query, and answer the superposed queries as if nothing were marked. That moves the final state by at most $2q'\sqrt{\delta}$ in root mean square. After this change, nothing that the program sees before the stop depends on the marks, so it is left with $`q'_c+1`$ guesses. [Rosmanis](https://arxiv.org/abs/2202.11443) proves a bound of this shape for a single marked point.

### Hypotheses, and what makes a group false

We take the model and the conditions on free parameters of Theorem E, from S13 of its page. Its hypotheses read as follows for this ledger.

- **Circuits.** From block 0, every group type has clause 6, $zid$ and the layout of $ke$ above, which is a mechanical check. The constraints express the relation as in Lemma S2.2, for every parameter id $pid$ and every matrix $M$ of the commitment Com. Those two are drawn first.
- **Block proofs.** On every branch they meet the hypotheses of Theorem S4.3, part (d) included. Among them are (EQ) and (Bind), which say that their circuits are correct and bound to what they hash. This replaces S16 of Theorem E's page.
- **Upgrades.** They meet Lemma S6.4(a), on dates given in advance, and keep clause 6, $zid$ and the layout. With the lemma on pruning (Lemma 3 of S6), this replaces Lemma B(a) of [the flat ledger's supplement](flat-ledger-theorems-details.md).
- **The rest.** The transparent pool is sound, as (Tr) says, and the final replay asks the oracle for the digest of each type. For Frz, the next block's header can meet any consensus rule on timestamps, as in Lemma 17.

A label is *sound* if it could have come from a valid chain, in the following sense.

- Its tables are those that the branch and $l$ fix.
- Its statement passes the tests of format and range in V1, and has the values that V computes from the bundle. These include $id$, which names the first transparent input and takes its date from the transparent part.
- $Z$ has exactly $e\le K$ lists of nullifiers which, read as sets, fit in epoch trees. The label's statement is read with the subroots of these trees.
- The leaves in $Z$ stand at increasing positions below $l$, and give the root $rt_l$.

A key that fits is *valid* if clauses 1–6 hold on $sw$ and the ports, where "is a leaf of $Z$" replaces a path in the note tree and "is not in $`\mathcal{N}_f`$" replaces the opening of an epoch tree. A group is *false* if its label is sound and it has no valid key. This depends on the label alone, whether or not anyone can decrypt.

Rd still has $\Gamma=1$ here. A record lists a layer of each epoch tree, its *subroots*. Sel compares these, padding included, with the ones that V would compute from $Z$, and fails if those are undefined, so their digest $hist$ is never looked up. Rd checks the role of each link, and that positions decrease as it descends. It follows up to $2^{40}$ links in each chain, but Lemma 1 depends only on the density of the values that are looked up, and the $2^{41}$ values of 40 bytes in the two chains have density $2^{-279}$, below $p_0$. All other digests have places of their own.

### The two proofs, octets and rings

Four things differ from set W, the subject of Theorem E: the wallet's proof, the block proof, the shared stub of an octet, and a balance that is spread round a ring.

The reduction asks two things of a wallet's proof. **(CK′)** Fix the tables, the statement, the ports and any string of $\ell$ columns. Each round $`i<r`$ has a bad set of density at most $\varepsilon_i$, fixed by these, the messages up to $i$ and the earlier challenges. The last bad set holds the challenges accepted on the string, if their density is at most $\varepsilon_r$. A transcript that is accepted on the string and has no bad challenge is *good*, and then a decoder finds a witness from the string. **(SY°)** Some round's challenge holds a raw vector $\mathsf{a}$, and an efficient function of the body and record, the *symbol*, equals $`\langle\mathsf{a},\Omega^{*}\rangle+\mathsf{y}_0`$ on good transcripts. Here $`\Omega^{*}`$ is the key in the decoded witness. The string and the transcript before that challenge fix $`\Omega^{*}`$, and fix $`\mathsf{y}_0`$ as a function of the challenge that does not read $\mathsf{a}$.

**Lemma S9.3 (the two proofs).** Assume the hypotheses above, on a chain in the first stage. (a) The group proof meets (CK′) with the errors of S10, and (SY°) in round 6, with symbols in $\mathbb{B}$. So Lemma 7 and Theorems K1 and K2 apply to it. (b) Theorem S holds for the block proof of S4.

*Proof.* (a) In this part the letters are those of the random-modulus page, with $\varsigma$ for its $\sigma$. So $U$ is the table, $y$ the residue, $z$ the response and $m$ the late modulus. Its Theorems 1 and 2 hold for an arbitrary table $U$, so take the string for $U$. The first bad set is fixed by $U$. Outside it, the residue $y$ names at most one pair $`(D^{*},P^{*})`$ and a polynomial $\Xi$. The bad sets of the sumcheck are fixed by the rows $`\mathrm{pp}\,\varphi^{*}`$ of $`\varphi^{*}=P^{*}/D^{*}`$, the right sides of the equations, and the transcript so far. In round 6, Theorem 1 allows any weights that are fixed independently of the projection $\pi$, so the error $\varepsilon_6$ holds for each value of $\mathsf{a}$. The last error is $\mathrm{cov}(A-1)$, by Lemma 3 there, over the raw bytes that choose 40 of 64 strata and a point in each; S10 includes the bias of that draw. Derive's refusals only remove transcripts. Lemma S2.1 keeps all this under our edits. On a good transcript at least $A$ columns agree, and the decoder of Theorem 2 interpolates $`\varphi^{*}`$ from them. With Euclid's algorithm, that takes about $2^{26}$ products for each of fewer than $2^{11}$ polynomials, which count in $T'$. This is (CK′).

For (SY°), let $L$ take the components $`\varphi_{u0}`$ of a fraction, then the coefficient $`\mathsf{c}_u`$ of their polynomial parts at the entry $`I^{*}`$, and return $`\sum e_u\mathsf{c}_u`$. Multiplying by an element of $\mathbb{B}$ mixes the components of each $j$ by a binary matrix, which commutes with taking polynomial parts. So $L$ is $\mathbb{B}$-linear. Let the symbol be $L(z/m)$, for the late modulus $`m=m_{\zeta}(\varsigma)`$. It is read off the quotients of the components of $z$ by $`m_{\zeta}`$. A good transcript has a named pair of small degree and the identity $`D^{*}z=a\cdot P^{*}+m\,\pi\,\Xi`$, with $`a_i=R_i+\mathsf{a}_im`$ on $\mathcal{I}$ and $a_i=R_i$ elsewhere. Divide by $`D^{*}m`$ and apply $L$:

```math
L(z/m)=\sum_{i\in\mathcal{I}}\mathsf{a}_iL(\varphi_i^{*})+L\Big(\sum_iR_i\varphi_i^{*}/m+\pi\,\Xi/D^{*}\Big).
```

The $`L(\varphi_i^{*})`$ are the bits of $`\mathrm{pp}\,\varphi^{*}`$ at $`I^{*}`$, that is, the key of the decoded witness, and $U$, $\rho_1$ and $y$ fix them. The last term is $`\mathsf{y}_0`$. Of round 6's challenge it reads only the bytes that give $\zeta$, $\xi$ and $\pi$. We set the key and $`\mathsf{y}_0`$ to 0 if no pair of small degree is named, and $`\mathsf{y}_0`$ to 0 if Derive fails in a cell that it reads. If the prover sends $z$ shifted by a multiple of $m$, as in Section 6 of that page, the shift is a function of $y$ and the bytes that give $\pi$, and joins $`\mathsf{y}_0`$.

Lemma 7 uses only that Check verifies the links below each digest, which Lemma S9.4 counts. Theorem K1 uses (CK′) and Lemma 16. Theorem K2 also uses (SY°), through Lemma S14.3, whose condition holds since $`4/|\mathbb{B}|<2^{-10}`$.

(b) Theorem S asks for (Pl), (RB) and distinct first points. A round's new state and its challenges are disjoint bytes of an answer, so they can lie in separate cells. A state's place is its number, and the replay hashes step 0 again, with the lengths that the branch fixes. Theorem S4.3(d) gives (RB), with a reading that has a cap on its lookups and skips the round's own cell. By (Bind), the bad sets are determined by the value of Pf. We take them to be empty unless step 0 lists the circuits for $M$. Under Cons, Pf holds V's own step 0, which has everything that Check reads. In the first stage every content is a full item, by V6, so Bd returns all bodies. Two octets with one first point have one statement under Cons, and V3 refuses a repeated statement. ∎

For octets, a union bound would multiply the main term by 8. We avoid that, because one false group is enough for the reduction, and the label already determines which is the first.

**Lemma S9.4 (octets).** Under the hypotheses above, change the reduction as follows.

- A label holds the first-round input $\tau_1$ (Section 4 of the main page) of every group in its octet. The statement fixes their number.
- Sel asks for all their bodies, and $T$ covers eight runs of Bd.
- A sector lists all the hash inputs that are met from $d_i$ downward, in each body.
- A candidate is a pair $(z_1,g)$ of a first point and a group.

Then Lemma 7 holds, with each label counted once and with $2i+2$ in place of $i-1$. Theorem K2 bounds the probability that some selected group is false, with the $\varepsilon_i$ and $\ell$ of a single group and $\bar{\ell}=11$. So does Theorem K1, applied to octets, with $8t_K$ in place of $t_K$.

*Proof.* Below $d_i$, a group's body has the top call of the octet's tree, on $H_d$, and $2i+2$ links on $H$: two more calls of the tree, a digest and a message for each of the rounds $i,\ldots,2$, the input of $`\hat{d}_1`$ and that of $cr$. For Lemma 7, the collapsing program $(i,j)$ draws a candidate. It measures $z_i$, $g$ and Rd, then all links of the groups below $g$, and then the first $j-1$ links of $g$. By Check, the next link is a preimage of $d_i$ or of a digest that has been measured. Order the links of an octet by $(g,j)$. For each label, the terms of the programs' gaps telescope along this order, from nothing measured to the whole sector measured.

Theorem K2 uses the energy of [the faster rewinding](../quantum-proofs/quantum-ledger-reductions-options.md), and in this proof S4.1, S4.2 and S4.5 are lemmas of that page. We build its space on the label $\lambda$. Only the read, the penalty for unfilled columns and Find depend on $g$. Within a sector, the columns and the cells of earlier rounds fix the bad set of $g$. So Lemma 4, Lemma S4.1 and the lemma on the read (S14.3 of Theorem E's page) hold for each pair $(\lambda,g)$. Assign to $\lambda$ its least false $g$, so that Lemma S4.2 counts the label once. The filter of Lemma S4.5 preserves $(\lambda,g)$. We measure both, and fill the columns of $g$.

For Theorem K1, run Seek on all the groups and write down the least $g$ that is flagged. The weights of the different $g$ sum to at most 1. ∎

A ring may have some 2,000 groups, and its balance depends on all of them. But the ciphertexts define every running sum, whether or not anyone opens them. If each group is valid and yet their values do not add up, then two neighbors must open their common descriptor differently. A finder has only to guess and decrypt those two.

Call a hash call *clear* if the game sees it without decrypting, as it does the calls of V and of devices. Short is the event, from the proof of Theorem A, that collects the failures that need no extracted witness. Among them are a matrix $M$ that fails to bind, and (Sc), a collision of clear calls on 255 bits. The *first maker* of a note commitment is the first output that has it. V counts as the maker of mints, and of the *off* action that pads a bundle of odd size.

**Lemma S9.5 (rings).** Lemma 16 holds for each group with a sound label. The key of any witness is valid, or else the witness and $Z$ give a collision. A valid key gives a witness, provided that the second nullifier ports $y_j^1$ are 0 when the bundle does not use them ($p=0$), which Tie tests.

Suppose that Cons holds and the ports pass Tie, as Bd's ports do except with probability $\kappa$. Suppose also that exactly one key fits each group, and that it is valid. Then Sup, Dbl and Dev imply (Sc), X1 or X2. The other events of Theorem A, and a failure of its part (c), imply Short, X1, X2 or Fg.

- **X1:** a collision on 64 bytes among the clear calls and the calls of at most two groups.
- **X2:** a call under cm that gives the commitment of a leaf, or the output that V fills in for an off action, and differs from the call of its first maker.
- **Fg**, a forgery: in the *disputed* bundle, some group $g$ with an approval has $rk=\mathrm{Com}(vk_i;k)$, where the key $i\in\mathcal{K}$ never approved that bundle's $m$. The disputed bundle is the one that the attacker names. For Frz it names an approved payment instead, and we take the first mined bundle that shows a nullifier of one of that payment's real inputs.

The term $\mathrm{Lev}$ is that of Theorem A2, with $N_g$, taken to be at least 4, in place of $N$, with 62-byte commitments, and with the finder for X2 guessing among $4N_g$ inputs and outputs.

*Proof.* A witness's key decrypts to its own $sw$, so it can fail to be valid only at a leaf or a nullifier. Descend from $rt_l$, or from a subroot, along the witness's path and along the tree that $Z$ gives. Equal nodes have equal children or collide. The tree over pads is public too, and pad leaves have no gap. Conversely, a leaf of $Z$ has a path, and a name that is not in $`\mathcal{N}_f`$ lies in a gap, since it is neither 0 nor $2^{256}-1$. The digest $kd$ is recomputed from fields of $sw$. Part (c) of Lemma 16 concerns only the key.

Now each group has the witness that its key gives. We go through steps (i) to (v) in the proof of Theorem A, and sort the calls that they compare. Validity replaces the descents of step (i). Calls under nm, tx, fm, bn, en and ch are compared only when they are clear, and (Sc) covers them.

- *Notes.* The commitment of an output, of a real input or of a named live opening is that of a leaf, or else the one that V fills in for an off action. Outside X2, all calls that give it are its first maker's, so they agree on $ow,\psi,j,v$. Two openings of it then meet in calls under ow, pk, ak and nk, each clear or in one spending group.
- *Rings.* By Tie and (Sc), a group's descriptor $B$ and its successor's copy $B'$ are the same port. The calls of these two groups under B and D then agree on $\sigma,acc,rem$ and $kd$. These are words of $sw$, defined in all groups at once, so the sum round the ring and the count of seats go through. A device's clear calls under B, D and fe meet those of one group, and two bundles with one list $(a_g)$ meet group by group.
- *Nullifiers.* A port meets the clear call of a named opening under nf, or V's call under dm for an off action, in one group.
- *Seats.* A group's calls under po, pn, pp, kd and vk meet the clear calls of the named policy and of devices. At a held seat this gives $rk=\mathrm{Com}(vk_i;k)$, so outside Fg the key logged $m$.

Each comparison other than those under cm is on 64 bytes and involves at most two groups, which is X1. V's call for a mint or an off action is clear, so there the finder for X2 guesses only the other call. The lists of mints are in *out*, and their leaves are under $zid$. Sup, Dbl and Dev use only steps (i) to (iv), which read no approval, ciphertext or honest prover. ∎

### The quantum bound

That leaves forgeries. An approval proof carries no encrypted witness, and it needs none. As on the main page, we simulate the honest approvals and replace each honest $vk_i$ by a random string, which almost surely has no secret key. A forged approval then proves a false statement. Theorem K1 applies if we can flag such statements, and a second Grover search does that.

The search *Who* draws $k$, solves $My=rk\oplus P(k)$ for $y$, looks $y$ up among the $vk_i$, and amplifies by Lemma 11(a). Run in $j$ copies, it takes time $t_W$, which is $j(\pi/2)2^{128}$ steps plus $5T'$. If $rk$ is some $\mathrm{Com}(vk_i;k)$, it finds such an opening with probability at least $\varkappa=1-0.75^j$.

For part (b) below, the game runs a wallet's Scan only at the actions that the attacker names. Let $U$ also bound the unrevealed seeds that are read, and let $N_A\le T/2^{12}$ bound the number of distinct approvals by keys in $\mathcal{K}$. The terms $\mathsf{prf}$ and $\mathsf{prp}$ are the advantages against keyed $H$ and against AES of a quantum program that makes classical calls, the setting that [Zhandry](https://eprint.iacr.org/2012/182) calls standard security. The program simulates the oracles and has time $\tilde{O}(T)$. This is the reading (Qt) of the assumption after Theorem S7.5. As in Proposition V of [the quantum privacy argument](../quantum-proofs/quantum-ledger-privacy.md), put $`\delta_1=2^{b_1+11-8d}T+\mathsf{prf}_1`$, where $`\mathsf{prf}_1`$ is the advantage on a single key. Last, $\mathsf{cor}$ is the KEM's failure rate, and the $U'$ pairs (account, $par$) of Theorem A have eight KEM keys each.

**Theorem S9.6 (quantum safety in the first stage).** Assume the hypotheses above, on a chain in the first stage.

(a) Even if all seeds are known, Sup, Dbl or Dev has probability at most $\varepsilon_E$, with the changes of Lemmas S9.4 and S9.5.

(b) Under the assumptions of Theorem A, the probability of any of its six events, or of a failure of its part (c), is at most

```math
\varepsilon'_E+p_a+8Q^2Up_0+2\sqrt{N_A\delta_1}+2\,\mathsf{prf}+U(\mathsf{prp}+2^{-119})+8U'\Lambda_1^2\mathsf{cor}+2\,\mathrm{Col}_{8d}+T^22^{-250}.
```

Lost for payments to the addresses of shared accounts lies outside this bound, since its term in $\mathsf{cor}$ would be larger. The two new terms are these.

- $p_a$ is $1/\varkappa$ times the bound of Theorem K1 for the approval types, without its term in $\Lambda^2$. It has its own free parameters, $N_0=16$ candidates and $2i-1$ links in round $i$. Its $\bar{\ell}$ is the longest chain, which is 5 for the type in S10. It has $t_W$ in place of $t_K$ and $\mathrm{Col}(H)+U2^{-119}$ in place of $`4\,\mathrm{Col}(H)`$, and Find takes time $T'$.
- $`\varepsilon'_E`$ is $\varepsilon_E$ with one term in $\Lambda^2$ that serves both kinds of proof. That term is $`1.03\Lambda^2\max\big(\bar{\varepsilon}/\mathsf{e},\ \bar{\varepsilon}_a/(\mathsf{e}_a\varkappa)\big)`$, where the subscript $a$ marks the approval's parameters.

*Proof of (a).* We follow the proof of Theorem A2. By Lemma S9.3(b), Cons holds, all bodies pass Check and Tie and all labels are sound, except with probability $\kappa$. By Lemmas S9.3(a) and S9.4, some group is false with probability at most $1.002\bar{\Psi}/\mathsf{e}+p_h$. A group with two keys costs one term of $\mathrm{Lev}$. Otherwise Lemma S9.5 leaves X1 and X2, which cost the other two terms, and (Sc). That is a collision on the 255 free bits among the calls of one run, so it costs $`\mathrm{Col}_{255}`$. The points of approval proofs have cells of their own, and play no part. ∎

*Proof sketch of (b).* Each event can be tested in time $T$, so we can change the game before any rewinding. Lemma P1 of the quantum privacy argument makes $G$ uniform under the honest seeds, and then under the keys $tn$ from which devices derive their provers' randomness, at $4Q^2Up_0$ each. One $\mathsf{prf}$ makes that randomness uniform. Whenever its key is derived from a new input, we overwrite the approval's challenges, by hop (3) in the proof sketch of Proposition V. A second $\mathsf{prf}$, on the columns' salts, and the simulator (Z1) remove the witness, and $\mathsf{prp}$ makes the $vk_i$ random. Now $M$ and the $vk_i$ are drawn first. By Lemma 2 of the main page, except with probability $U2^{-119}$, no $\mathrm{Com}(vk_i;k)$ opens to another key or to the image of a secret key. The overwritten challenges lie in the program's workspace, as in Theorem B2(b) of the quantum privacy argument.

Let *out* hold the chain, with the block that Frz builds if V accepts it without testing the pool's balance. It also logs the simulated approvals and the honest provers. It lists every group, and the disputed bundle's *untouched* approvals, those that do not share their first query with a simulated one. These must agree with their cells.

Outside the events that $\varepsilon_E$ pays for, Lemma S9.5 leaves only Fg and the rest of Short, and $\varphi$ gives approval $g$ the same $rk$. Suppose first that this approval is touched. Its body and a simulated approval then share $m$ and $d_1$. Either they collide, in a single run, or they have the same $rk$. In that case the simulated approval was key $i$'s, by binding, so key $i$ did approve $m$.

Otherwise the approval is untouched, and the $rk$ in its label is some $\mathrm{Com}(vk_i;k)$. Who flags only such labels, each with weight at least $\varkappa$. They have no witness, so by Theorem S3.2, applied to the whole table, Find meets two different chains for one column. The proof of Theorem K1 uses the certainty of its flag only to bound the flagged weight $y_1$ from below. Here $`y_1\ge\varkappa N_{\Theta}`$, so that proof bounds $`\varkappa p_{\Theta}`$. Lemma 3 bounds the sites of groups and untouched approvals in one sum. Weighting them by $1/\mathsf{e}$ and $`1/(\mathsf{e}_a\varkappa)`$ gives the single main term.

A failed decryption (Miss) needs an answer of $G$ that makes an encapsulation fail, since payers draw their randomness from $G$ (S7). Search bounds this for each of the $8U'$ keys, which are independent of those answers, and we average the rate over the keys. An honest prover gets stuck (Stop) if two nonces give one digest, a collision in a single run, or if it runs out of tries, which Search bounds. For that we try the secrets of dummies action by action, as in S15 of Theorem E's page. ∎

### Privacy

Theorem B compares the real ledger with an ideal one, as an environment $\mathcal{Z}$ sees them. Its sketch has two halves. The views are within a distance $\Delta$ until the first *halt*, a bad event such as a forged payment, and soundness makes halts unlikely. The first half needs no soundness, so it can follow [the quantum privacy argument](../quantum-proofs/quantum-ledger-privacy.md) in either stage. The second needs Theorem S9.6, unless the attacker turns quantum only after its last move, as in Theorem S7.5. Like Theorem B, all three parts below have only a sketch. The letters are those of Theorem B and S8, and $\mathcal{Z}$ makes its queries in $D$ layers.

**Theorem S9.7 (quantum privacy).** Take the assumption after Theorem S7.5, in its reading (Lt) for (a), and (Qt) for (b) and (c).

(a) Theorem S7.5 also holds for shared accounts, if $C_k$ bounds all hidden keys.

(b) Let $\mathcal{Z}$ be quantum throughout and make its moves classically, let every released proof go to $\mathcal{Z}$ itself, and let all parties be invertible. Do not count Stale, the event that a simulated proof's first query is not new, as a halt. Then the views up to the first halt are within

```math
\Delta_q=\Delta+4DQN_Gp_0+2\sqrt{N_R\delta_1}+33Q^3p_0.
```

Here $N_G$ bounds the hidden keys, including $tn$, the members' shares, $ss'$ and $dg$. $N_R$ bounds the simulated octets and approvals, and $\delta_1$ has $`4\,\mathsf{prf}_1`$ in place of $`\mathsf{prf}_1`$. In $\Delta$, the games have quantum time, the matching terms $\mathrm{Col}$ replace $T/W'$ and $T/W_d$, $2^{-250}$ replaces $2^{-251}$, and $`\mathsf{bld}_2`$ replaces $`2T/W^{*}`$. For any $t_0$, we put $`\mathsf{bld}_j=jT/t_0+\mathrm{Col}(H_{62})+Tp_0`$, with the collision found in time $T'+t_0$.

(c) In the first stage, in the game of (b) and under the hypotheses of Theorem S9.6, the real and ideal worlds are within

```math
\Delta_q+\varepsilon'_E+p_a+U(\mathsf{prp}+2^{-119})+\mathrm{Col}_{8d}+\mathrm{Col}(H_{62})+\mathsf{bld}_5+T^22^{-254}+N_c^22^{-128}.
```

*Proof sketch.* (a) Lemma P1 asks only that any given point is unlikely to be among the hidden ones. So one member's unseen share is enough to hide the list of members.

(b) Follow Proposition V. Honest calls commute with the queries, and by Lemma 2 the game's classical digests are distinct, except with probability $33Q^3p_0$. We overwrite the challenge at the first read of every point whose grinding bits vanish, as in Lemma 2 of [the flat design's parameter set](flat-parameter-set.md). The path to an octet's first digest has four secret prefixes in turn: the digest's key, the group's own digest $`\hat{d}_1`$, and two nodes of the octet's tree. Hence the $`4\,\mathsf{prf}_1`$.

(c) Take the run of Theorem B2(b), and log all the digests of the game. List every group of the bundles that are not honest releases. For the first forged bundle, also list the approvals that were untouched when it was judged, and let Fg speak of an untouched approval. Calls meet as in Lemma S9.5, with planted values and disclosed notes counting as clear makers. Two equal $vk$ would break binding. The rest is as in Theorem S9.6(b). ∎

The condition on released proofs comes from Section I.6 of [the last step of the privacy argument](../zero-knowledge/privacy-theorem-last-step.md), and the case where wallets hand proofs privately to an honest merger or block prover is open. Part (b) does not bound the probability of a halt, so in the second stage only (a) gives privacy. The terms $`\varepsilon'_E+p_a`$ in (c) lead the rows for theft below. Part (c) says something only if $\mathcal{Z}$ runs most accounts itself, since $T$ includes the honest wallets' scans, and enough classical work makes the quantum bound vacuous, as we see below.

### Figures for the quantum bound

The theorems are about the fixed $H$, and they give no number until Clp and Col have values. We put in the values of an ideal hash. This is only a convention, since our circuits compute $H$ and AES, and no circuit computes an ideal function. We take the worst of the four bounds in Section 8 of [the quantum reduction](../quantum-proofs/quantum-ledger-reductions.md), for random functions and ideal sponges, and put $\mathsf{prf}$ and $\mathsf{prp}$ at $4T^2p_0$ per key.

The running times of the compiled programs are estimates. So is the honest work, which counts because the reduction reruns it. Following S3 of [that reduction's first supplement](../quantum-proofs/quantum-ledger-reductions-segments.md), we charge $2^{26}$ steps per group on a chain filled to capacity, at eight units of time per step, so $T>2^{67}$ however small $q$ is. An approval takes $2^{18}$ steps. [We compute](../../code/systems/logged-ledger-theorems-stages/quantum_digits.py) the value of $\log_2q$ at which Theorem S9.6 reaches each probability, without its term in $\mathsf{cor}$. The last column is rounded up, and the others down.

| Bound | Further honest work | 1/2 | $2^{-10}$ | $2^{-20}$ | Bound at small $q$ |
| --- | --- | --: | --: | --: | --: |
| (a), supply | $2^{44}$ approvals | **63.7** | 56.8 | 45.4 | $2^{-31}$ |
| | $2^{53}$ approvals | 61.7 | 50.8 | 38.9 | $2^{-22}$ |
| | $2^{20}$ accounts scan, $2^{68}$ steps | 63.3 | 53.6 | 42.0 | $2^{-27}$ |
| | $2^{30}$ accounts scan, $2^{78}$ steps | 54.5 | none | none | about 1/8 |
| (b), theft | $2^{44}$ approvals | **60.7** | 55.2 | 45.1 | $2^{-31}$ |
| | $2^{53}$ approvals | 59.6 | 50.4 | 38.5 | $2^{-22}$ |
| | $2^{30}$ accounts scan, $2^{78}$ steps | 53.8 | none | none | about 1/8 |

The first figure is close to what the round errors allow. After grinding they are $2^{-131.5}$ for a group and $2^{-133}$ for a block proof, and each is multiplied by about $4q^2$, which gives 1/2 at $q=2^{64}$. Theft is three bits lower because the device does not grind, so its round error is $2^{-125.4}$. The worst of the four hash bounds is nearly always the cautious one, which takes the collapsing gap as a square root. The other three would give 63.8, 59.2 and 53.8 in the first row. Reading the key matters in the last column: with Theorem K1 alone, the supply bound never falls below about $2^{-15}$.

### Where the quantum bound stops

**Enough classical work makes it vacuous.** From $2^{78.7}$ steps the bound is above 1/2 for every $q$. That is $2^{60.7}$ approvals, and no device keeps count of its approvals. The term that passes 1/2 is $2^{19}Q^3p_0$ in $\kappa$, since the table counts every further step in $Q$. For work that asks neither oracle, such as mining, [we compute](../../code/systems/logged-ledger-theorems-stages/quantum_sizes.py) a limit of $2^{80.5}$, set by $`\mathrm{Col}_{255}`$. Beside $q=2^{60}$ queries, the limit is $2^{72.9}$ steps for (a) and $2^{69.8}$ for (b).

The scans in the table are [our low estimates](../../code/systems/approval-count-bounds/honest_work.py) for forty years. The high one for $2^{30}$ accounts is $2^{83}$. Mining is not counted. At $2^{18.7}$ steps for one solution of Equihash, forty years of it reach $2^{78.7}$ steps at $10^9$ solutions per second, and $2^{80.5}$ at $10^{9.5}$. If the proof of work is ideal, Claim (mining) in S3 of [the first supplement](../quantum-proofs/quantum-ledger-reductions-segments.md) takes it out of $T$ on the conditions stated there. The flat design's bound behaves alike. [The page on many approvals](approval-count-bounds.md) sketches a form that counts hash calls in place of time, and is less sensitive to this work.

**The reduction is slow.** The finders that search for keys make over $2^{129}$ calls, however small the attacker is. The table takes Col and Clp at the sizes of these programs, which [we compute](../../code/systems/logged-ledger-theorems-stages/quantum_sizes.py) in units of time. One finder in $\mathrm{Lev}$ takes $2^{133}$, and its success is multiplied by $N_g^2/2\approx 2^{76}$, or by $2^{21}$ in a form that takes $2^{152}$. In the first form, the entries $2^{-31}$ in the last column need that success below about $2^{-107}$, where the worst ideal value is about $2^{-110}$. The programs in $p_h$ and $p_a$ also fill columns. At the free parameters chosen for the cautious hash bound, they take from about $2^{140}$ at small $q$ to $2^{160}$ where the bound reaches 1/2, and for the other three up to $2^{164}$. All of them need quantum-addressable memory, since on plain quantum circuits the ideal values would exceed 1.

**The oracles are ideal.** Lemma 0 of the page on many approvals sketches why the figures survive when the oracles are chained, as in S5, from a one-block call that is a quantum random oracle. That a BLAKE2b call is one is an assumption.

**Some results stay classical.** These are the ones on victims chosen late (Theorem A(d)), on validators who join late (S6.3), and on founding shared accounts and paying once (S7.1–S7.4). We also assume that nobody searched for a $pid$ whose matrix fails to bind. We expect that a Grover search would raise that term to $\Lambda^2U2^{-119}$, which for $2^{30}$ keys is vacuous near $q=2^{43}$.

**The switch ends it.** The first block of the second stage ends Theorems S9.6 and S9.7(c), even for notes that were made before it. A head gives Sel no body to rewind, and one false bundle is enough to create value. A quantum bound on safety in the second stage is an open problem.

## S10. Parameters, classical bounds and costs

### The parameters

Each proof below divides its $\ell$ columns into 64 equal strata, and opens at most one column in each. The table gives upper bounds on the errors, and the group's are those of its worst capacity.

| Proof | $\ell$ | Columns opened | $-\log_2\varepsilon_i$ | Grinding bits $b_i$ |
| --- | --: | --: | --- | --- |
| Group | 65,536 | 40 | 119.5, 125, 119.7, 120.7, 115.6, 116, 111.5 | 18 six times, then 20 |
| Approval | 1,024 | 37 | 133.2, 125.4, 125.8 | 0, 0, 0 |
| Merge, four slots | 65,536 | 32 | 143.8, 126.4, 119.7, 118.4, 119.0, 124.4, 114.3, 115.5 | 10, 20, 14, 14, 14, 9, 18, 17 |
| Merge, one slot | 65,536 | 23 | 152.5, 126.4, 119.7, 118.4, 115.7, 112.3 | 10, 19, 14, 14, 17, 20 |

The group proof encodes rows of length 6,496, and its analysis asks for agreement on 9,493 columns. Its errors are those of [the random-modulus proof](../short-proofs/random-modulus-rows.md) at the first tuple in F4 of [the flat design's parameter set](flat-parameter-set.md). For round 1 we charge $2^{-119.5}$, the bound that Lean checks (`rows_hold`), although F4 computes less than $2^{-226}$. The approval's errors come from Theorem S3.2, and S4 computes $`\varepsilon_{\mathrm{s}}=2^{-133}`$ for the block proof.

For the four-slot merge proof we use the letters of S2, where $k=1{,}640$, $\bar{m}=244$ and $q=2^{128}$ is the size of the field. We take $j=36$, which covers the grids of S2 with $j=31$ and $j=35$, $\bar{r}=696$ and $\Theta=2k+3\bar{r}-1$. Theorem 1G of [the page on polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md) gives

```math
\varepsilon_1=2^{-31(\bar{r}+1)}\binom{\ell}{2k+2\bar{r}+1}\Big/\binom{\Theta-\bar{r}}{2k+\bar{r}}.
```

The errors of rounds 2 to 7 are at most 3, 315, $5(\lvert\Pi_2\rvert-1)$, $2\bar{m}-2$, 12 and $k+16\bar{r}-1$, each divided by $q-2^{64}$. The last error is $(\Theta/\ell)^{32}(1+2^{-10})$, where the factor covers the bias in drawing strata. The one-slot proof takes $\bar{r}=194$, with $k$ in place of $2k$, 63 in place of 31 and 23 in place of 32. It has one round for rounds 5 to 7, with the largest of their errors. [A script](../../code/systems/logged-ledger-theorems-stages/bits/options.py) evaluates these formulas.

### The classical bounds

The table gives $\log_2T$ where a bound reaches 1/2, and in parentheses where it reaches $2^{-20}$. [We compute it](../../code/systems/logged-ledger-theorems-stages/bits/table.py) for classical attackers, with $2^{30}$ keys and ideal values for $\mathsf{prf}$ and $\mathsf{prp}$, searching over the free parameters of Theorem M.

The *full* columns take every collision at its generic cost, as [TurboSHAKE's designers](https://eprint.iacr.org/2023/342) claim: $2^{255.5}$, $2^{248}$ and $2^{240}$ for 64, 62 and 60 bytes, and $2^{127.5}$ for names. The *capped* columns rely only on the cost for the 60-byte digests, and take $2^{240}$ for all three wide hashes. The oracles are ideal, except in the *bridged* columns. There they are built from BLAKE2b calls on a weakly ideal cipher, which by Theorem S5.2 makes a rerun four times as long.

| Bound | Capped | Capped, bridged | Full | Full, bridged |
| --- | --- | --- | --- | --- |
| First stage, supply, by Lemma S9.2 | **120.2 (106.8)** | 119.2 (104.9) | 124.0 (106.8) | 122.8 (104.9) |
| First stage, supply, by Theorem M | 117.2 (106.5) | 116.2 (104.8) | 124.5 (106.5) | 123.2 (104.8) |
| First stage, theft: Theorem A(b) | **114.2 (104.5)** | 113.2 (103.4) | 119.2 (104.9) | 118.2 (104.1) |
| First stage, privacy: the sketched Theorem B | 114.2 (104.4) | 113.2 (103.1) | 119.2 (104.6) | 118.2 (103.5) |
| Second stage, supply and theft | **111.1 (101.4)** | 110.1 (100.4) | 116.4 (104.9) | 115.5 (104.0) |
| Second stage, privacy | 111.1 (101.4) | 110.1 (100.4) | 116.4 (104.6) | 115.4 (103.5) |
| [Flat design, set A](flat-parameter-set.md), supply, by Lemma S9.2's extractor | 120.2 (106.9) | 119.2 (104.9) | 122.1 (106.9) | 121.1 (104.9) |

The first stage's bold figures at 1/2 can be checked by hand. The leading term is about $2^{-b_1}\ell T^2/2^{239.5}$, the cost of rerunning the attacker to fill $\ell$ columns. A group has $2^{16}$ columns and 18 grinding bits, which gives 120. Theft also needs the approval proof, with $2^{10}$ columns and no grinding, which gives 114. In the second stage the lead passes to round 2 of the four-slot merge proof, where further reruns recover the bodies in its slots. In the capped column, [we compute](../../code/systems/logged-ledger-theorems-stages/bits/reruns.py) that recovering one slot takes about $n_c=2^{21}$ reruns, and that extracting witnesses takes $2^{15.6}QT$ on average, with $Q$ queries. In the last column the two figures are $2^{18.2}$ and $2^{12.9}QT$ at probability 1/2.

**The KEM.** The table leaves out the term $\mathsf{miss}$ for failed decryptions, which only Lost pays. For solo accounts it is $`2^{33}T\,\mathsf{cor}`$. At the failure rates that FIPS 203 estimates for ML-KEM-512, -768 and -1024, it reaches 1/2 at 104.8, 130.8 and 140.8 bits. With shared accounts it is $T^2\mathsf{cor}$, and our bound on Lost falls to 68.9, 81.9 and 86.9 bits. Section 9 of the main page says what honest work does to these figures, and how the form of the term that counts queries avoids it. The quantum term of Theorem S9.6(b) is $2^{33}\Lambda_1^2\mathsf{cor}$, or about $2^{35}q^2\mathsf{cor}$ for $q$ superposed queries. It reaches 1/2 at $\log_2q=51.4$, 64.4 and 69.4, so it comes before the 60.7 of S9 only with ML-KEM-512.

**Privacy.** These rows also leave out the KEM's terms, which Theorem B multiplies by $2^{73}$ or more. To keep 114 bits, $\mathsf{cca}$, $\mathsf{wano}$ and $\mathsf{wcpr}$ together must stay below [about $2^{-76}$](../../code/systems/logged-ledger-theorems-stages/quantum_sizes.py) at $T=2^{114}$, which is an assumption. The bounds on $\mathsf{cca}$ by [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604) (their Section 3.3) do not give it, since they charge the failure rate at least once for each hash query. At the rates above, $2^{73}T\,\mathsf{cor}$ reaches 1/2 at 64.8, 90.8 and 100.8 bits, below every row for privacy. Section 7 of the main page prices the factor $2^{73}$ at the KEM's nominal strengths.

The rows take $N_c=2^{40}$ planned payments, memos, keys and addresses in all. The bound passes $2^{-20}$ near $N_c=2^{53}$ and 1/2 near $2^{63}$, unless wallets draw [wider randomness](approval-count-bounds.md).

**Victims chosen late.** Theorem A(d) guesses the victim, and among $2^{30}$ solo keys it gives 94 (75) bits in every column. For 9-of-16 accounts [it gives](../../code/systems/approval-count-bounds/tables.out) 84 bits among $2^{26}$ accounts and 80 among $2^{30}$, at probability 1/2 only.

**Honest work.** $T$ includes the honest parties' work, which [we estimate](../../code/systems/approval-count-bounds/honest_work.py) at $2^{68}$ for a full chain, without mining. The scans of $2^{30}$ accounts would add $2^{78}$ to $2^{83}$, and $2^{64}$ approvals $2^{76}$ to $2^{82}$. That is far below every figure in the table, but it is past the 75 for late victims, and can pass the 80. [The page on many approvals](approval-count-bounds.md) recovers those with the form of Theorem M that counts only the proofs' queries.

### Variations

Theorem A is stated for the parameters above, but [Theorem M's formula](../../code/systems/logged-ledger-theorems-stages/bits/options.py) shows what others would buy. Start from the second stage's 115.5 bits in the last column. Digests of 56, 58 or 62 bytes would give 108.3, 112.3 or 115.7, and note commitments of 60 or 61 bytes, in place of 62, would give 111.8 or 113.8. Raising the four-slot proof's $b_2$ from 20 to 22, and the one-slot proof's with it, gives 116.5, for [about 80 ms](../../code/systems/logged-ledger-theorems-stages/grinding/grind.out) more grinding per merge on one core of a Xeon 8488C. The six-round parameters of [the flat ledger's theorems](flat-ledger-theorems.md) give 112.1 bits with ideal oracles, or 111.1 bridged, and need collisions to cost only $2^{228}$, the generic cost for their 57-byte note commitments. On that weaker assumption, the capped column loses six bits at 1/2.

Three other variations lie outside the theorems, and are sketches without proofs.

**Published coding bounds.** In place of the Reed–Solomon bounds cited above, all four proofs could be sized by the proximity gap of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) at half the code's distance (their Theorem 4.1). A group proof would then have six rounds, and a merge proof could still check another. [A size model](../../code/systems/logged-ledger-theorems-stages/coding-bounds/totals.py) gives uploads of 517 kB, 955 bytes on chain per merged payment at 910 per block and 2,288 at 75, and a loss of 1.5 bits in the capped, bridged column.

**A tag against late victims.** The approval's statement could carry a 2-byte tag, under a further secret that the key's leaf binds from genesis. We expect that this removes the guess in Theorem A(d) for bundles that carry it, with ideal values for $\mathsf{prf}$ on one key and $\mathsf{prp}$ on chosen blocks, provided that all later branches keep it. It would cost constraints, bytes and device time, and a leaked seed or a fault would then mark the key's past payments.

**Lighter wallets.** Block headers hash the last 20 bytes of each memo part separately (S1), so a wallet whose addresses are used only once could scan just those. Its later fetches would identify it to servers, and a second payment to an address would be publicly linked to the first. Alternatively, the second stage could adopt [the recursive wallet](../wallets/stateful-light-wallet.md), which gives up parts of our goals for [wallets that keep no state](../../goals.md#r39). Appendix C of [the design](logged-design.md) prices it.

### What the stages cost

[The prototype](../../code/systems/logged-design) runs real proofs on a chain with a made-up history. Each epoch tree has 38 subroots, as 910 payments per block would make, where V10 allows up to 342. Here we compare the two stages in bytes. [The design](logged-design.md) gives times, memos, the device and the comparison with our other designs.

| Proof | Body |
| --- | --- |
| Group, at $K=128$, 256, 512 (to years 10, 20, 40), second stage | [124.6, 155.3, 216.6 kB](../../code/systems/logged-design/chain/payment/test_M.out) |
| Approval | 30.4 kB |
| Merge, four slots | [232 kB](../../code/systems/logged-design/chain/times.out) |
| Merge, one slot | 109 kB |

A group's body is about 1.4 kB longer in the first stage. Take a payment with two inputs, a payee and change, at $K=256$. It [uploads](../../code/systems/logged-design/chain/times.out) 186 kB, or 188 kB in the first stage. Its bundle and stubs take 847 bytes on chain, of which the ten digests are 600. Bundles of 3, 4, 8 and 16 actions take 1,158, 1,258, 1,722 and 2,646 bytes. A four-slot merge proof logs 30 bytes, plus 513 for digests that a batch of merges can share.

[A model of a block's bytes](../../code/systems/logged-design/bytes/tables.py), fitted to 445 measured block proofs, gives these lengths and the next table. [The prototype's blocks](../../code/systems/logged-design/chain/run_times.out) come within 1% of it. The table leaves out memos and block headers. Like the 847 above, it includes 9 bytes per payment, the average for the second nullifiers that a bundle shows near the end of an epoch. In the second stage, one merger handles the whole block and, where that is shorter, ends with a one-slot merge proof.

| Payments in the block | 1 | 16 | 75 | 910 |
| --- | --: | --: | --: | --: |
| On-chain bytes per payment, first stage | 26,300 | 3,602 | 1,615 | 946 |
| The same, second stage | 23,100 | 2,380 | 1,230 | 902 |
| The same, [computed](../../code/shared/tachyon-sizes/tachyon_sizes.py) for [Tachyon](../../01-tachyon.md) | 6,998 | 1,867 | 992 | 775 |
| Block proof in kB, first stage | 25 | 44 | 58 | 90 |
| The same, second stage | 22 | 23 | 25 | 38 |

Merging cuts a third of the bytes from a block of 16 but only 5% from a block of 910, where bundles and stubs make up most of the total. And that saving depends on large mergers, since each one logs its own digests. In the model, a block of 910 costs 965 bytes per payment with mergers of 16 payments, 1,030 with mergers of 4, and 1,071 if merges share no digests. They start to fall behind direct proving at 613, 294 and 229 payments per block, in that order.

What merging mainly saves is the miner's work. Without it, whoever proves the block needs all the uploads, 171 MB for a block of 910. With it, the merging can be done once for all miners, and a miner receives 1.3 MB, before memos, from a single merger.

## S11. What is forced

The design gives up several things that Tachyon has. Would any ledger that keeps its oracle out of circuits have to? [The page on untraceable steps](../zero-knowledge/untraceable-steps-barriers.md) gives partial answers, for classical parties and an ideal oracle, and states the full hypotheses.

Suppose that a proof is one message, and that it is zero-knowledge because a simulator with no trapdoor can program some fresh inputs of the oracle, its *points*. If validators asked none of these points, they would accept the simulated proof under the real oracle, and anyone could make the payment. So they almost always ask at least one, and that query is a trace.

**Rerandomizing** (Corollary 4 there). Suppose also that all later steps are keyless, and that nobody can prove the payment from their other inputs alone. Then whoever holds the released proof and those inputs can tell whether a block was made from it, or from another such proof on the same inputs. That page sketches why our group proofs meet these hypotheses. Approval proofs do not, as they repeat their points on a repeated request. Points that are posted whether used or not, challenges shared among wallets and proofs with no oracle also lie outside the result. It does not force us to show merge trees or anchors, which was our choice.

**Sync** (Corollary 5). In this design a wallet proves for itself that its note is unspent, and the corollary limits how a sync service could do so on its behalf. Suppose that anyone can sample requests, and that a keyless service answers in one message and cannot tell its client's payment from a stranger's. Call an oracle query the service's *own* if reruns on other sampled requests would not repeat it. Validators almost never ask such a query, or the service would recognize its client's block. So a service that is told which queries were asked before it ran could answer the rest of its own from private randomness, and the soundness of its proof cannot rest on fresh challenges from the oracle. A service whose queries are posted on chain, or that runs the oracle in a circuit or under encryption, lies outside the result.

Without a service, our host pays 46 hash calls per past epoch. Must a proof that reads a small table for each epoch, and verifies no proof about hash calls, pay at least one? [The lower bounds for absence over many epochs](../sets/absence-oracle-floors.md) prove bounds of this kind in their own games.

**Shared accounts** (Corollary 6). Suppose that each signer sends such a proof, which the other signers, the host and the block provers cannot make for it. Then validators ask at least as many points as there are signers. Hiding a threshold $`t\le t^{*}`$ therefore costs at least $`t^{*}`$ points per bundle, counting the block's own, provided that a block can consist of such bundles alone, with no member in common. Our solo bundles already have more points than any bundle of their size has signers, so this does not force what a second signer, real or pretended, [adds to a bundle](../../code/shared/logged-design/block_bytes.py): 180 bytes, or 311 if it also needs a third action. Combined shares, signatures checked in circuits, interactive signing and points posted in other blocks lie outside the result.

**New validators.** By the model above, a validator who joins late reads 344–393 GB for each year of history, at 910 payments per block and without memos. With proofs of this kind, must a newcomer who trusts no earlier validator ask a point of every independent payment? Theorem 8 of [the page on named spends](../commitments/named-spends-nizk.md) proves a related bound, when payments are also hidden from the newcomer.

### Lean and tests

[Lean](../../lean/systems/logged-ledger-theorems) checks the implications behind the classical 120 and 111 bits of Theorem A(a), as `stage1_tied` and `both_tied`. Theorem A-L of [the list of assumptions](logged-design-premises.md) gives their conditions. Assuming correct circuits and the bounds on the collision finders, they count queries, the pointers in them and reruns in place of time. They hold for any decoders of bodies and witnesses that meet those conditions (for `both_tied`, the bodies in slots are parsed from the merge proof's word), and for any reader of block proofs that is sound round by round, at $2^{-133}$ after grinding. [`stage1_read` and `both_read`](../../lean/systems/logged-design-premises/Checks/ReadBounds.lean) fix all of these, with bodies read from the calls of the item types of S4 and witnesses by fixed forms of degree at most 4 in the decoded rows. `stage1_refused` and `both_refused` extend the first two theorems to an oracle that answers in bytes and redraws or refuses barred challenges. Toys that mine a payment, with a toy hash and witnesses in the clear, meet the hypotheses of the first two (`paid_120`, `paid_111`) and of the two that fix the decoders (`paid_read_120`, `paid_read_111`). For the oracle that answers in bytes, only idle parties are shown to meet them.

For Lemma S9.3(a), [the Lean proofs of the random-modulus test](../../lean/short-proofs/random-modulus-rows) check column knowledge for an arbitrary table, the identity behind the symbol and the linearity of $L$ (`modulus_row_knowledge_b16`, `read_linear`). The other quantum results are paper proofs and sketches.

[A symbolic model](../../code/systems/logged-ledger-theorems-stages/ring_events.py) tests the case analysis of Lemma S9.5, on toy chains in which the attacker can plant collisions. Every Sup, Dbl, Dev or Thf that it examined came with one of the collisions or forgeries that the lemma lists. Appendix B of [the design](logged-design.md) describes the prototype's tests.

### Related work

[Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove hash-based arguments sound in the quantum random-oracle model, when their Merkle trees use the oracle. Our wallets' trees cannot, which is why S9 rewinds. [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) rewind the quantum prover of an interactive argument that commits with a collapsing hash, and [Chiesa et al.](https://eprint.iacr.org/2025/947) extend this to IOPs. Turning a forgery into a false statement is the lossy identification of [Abdalla, Fouque, Lyubashevsky and Tibouchi](https://eprint.iacr.org/2013/856), which generalizes a signature of [Katz and Wang](https://doi.org/10.1145/948109.948132). [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) carry it to quantum oracles, and [Baum et al.](https://eprint.iacr.org/2026/164) to FAEST's keys, which we follow. [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) blind public keys built on AES. [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) and [Pan and Zeng](https://eprint.iacr.org/2023/1682) show how to reprogram a quantum oracle adaptively, as our simulated approvals need.

The barriers above are in the spirit of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542), on incrementally verifiable computation from random oracles, and of [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350), on how far signatures can be aggregated without proving statements about their hash. [Goel, Green, Hall-Andersen and Kaptchuk](https://eprint.iacr.org/2021/1656) and [Chiang et al.](https://eprint.iacr.org/2025/113) build private payments from symmetric primitives alone. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) and [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) aggregate hash-based signatures, and [Bünz, Mishra, Nguyen and Wang](https://eprint.iacr.org/2024/474) accumulate proofs without homomorphic commitments. [Diamond and Posen](https://eprint.iacr.org/2023/1784) develop proofs over towers of binary fields, the setting of ours.
