# The logged design: merging proofs with no random oracle in any circuit

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, anyone can merge the proofs of many payments into one. The usual way to do that with hashes is recursion, in which one proof runs the verifier of another. But that verifier draws its challenges from a random oracle, and a circuit cannot call an oracle. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no general succinct argument for computations that call it. So [recursive designs](../../07-recursion.md) put a concrete hash in the circuit, and assume that a witness can be extracted from an accepted proof. Can a shielded ledger merge proofs and still prove extraction?

It can, if it leaves a little of every proof on chain. A payment posts the digests from which its challenges are derived, about 0.6 kB. Validators ask the oracle themselves, and circuits check the rest. Merges post their digests too, in a public *log* that gives the design its name.

The ledger runs in two stages. In the *first stage*, a block proof checks the wallets' proofs directly, as in [the flat design](flat-design.md), our ledger without recursion. The main addition is a signing device that makes a small proof of its own, which allows [signing and proving in either order](../../goals.md#r6). A one-way upgrade, the *switch*, starts the *second stage*. From then on *strangers*, who share no secret with the payers, can merge proofs, merge the merges up to 16 levels deep, and cut a payment out again with no new proof.

Against classical attackers, with ideal oracles and correct circuits, we prove from collision resistance that no value is created. The bound gives 120 bits in the first stage and 111 in the second. The bound on theft from victims fixed in advance, which also rests on AES and a pseudorandom function, gives 114 and 111. In the first stage, again with ideal oracles and correct circuits, we also bound the creation of value by quantum attackers that call honest parties classically, if the hash resists collisions. Its wide outputs must do so, and be *collapsing*, a quantum strengthening of binding, against programs that make over $2^{129}$ quantum calls. For privacy, and for theft by quantum attackers in the first stage, we have sketches. A quantum bound for the second stage is open.

The price is paid in bytes and visibility. A wallet uploads 156–249 kB, by the age of the chain, and its payment takes about 1 kB of a full block before memos. Validators do some work for every payment, and everyone can see the tree of merges.

## Five ideas

### 1. Leave the digests on chain

A hash-based proof is an interactive protocol whose challenges are drawn by Fiat–Shamir. The prover commits to a table in a Merkle tree, sends a message in each round, and at the end opens a few columns of the table. Round $i$ is hashed to a digest $d_i$, and the next challenge is the oracle's answer on the digests so far.

So the verifier falls into two halves. *Derive* reads only the statement and the digests, which we call the *stub*. It asks a random oracle $G$ for the challenges, and writes them with the statement and stub into a *record*. *Check* tests everything else, the long *body*, against the record, and needs only a fixed hash function $H$. We keep the stub on chain and have every validator run Derive. A circuit can run Check, so one block proof can stand in for all the bodies. A wallet proof of 155 kB leaves just seven digests behind.

Wallets hand their bodies to strangers, so they mask their proofs and salt the columns for zero knowledge. A body can then be simulated by programming $G$, and the proofs that check it need no hiding of their own.

This changes how a witness is extracted. Usually the extractor reads the committed table off the attacker's oracle queries. Our Merkle trees use $H$, which circuits compute, so there are no queries to read. Instead the extractor rewinds. It reruns the attacker with fresh challenges until it has seen enough columns to decode, and if two openings disagree it has a collision of $H$. This is how Kilian's interactive protocol is analyzed, and [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) give bounds for it and for its form with many rounds.

Rewinding is slow. An attacker who does work $T$ might finish any one of about $T$ proofs that it began, so each useful rerun can take about $T$ tries, and extraction costs about $T^2$. To rule out attackers with $2^{120}$ work, collisions must then take $2^{240}$. That is why each digest has 60 bytes, and the stub 420.

### 2. Keep nullifiers short by opening the first digest

The squaring would seem to hit every hash on chain. A 32-byte nullifier, the value that marks a note as spent, has collisions at $2^{128}$ work, which after rewinding would be worth only 64 bits. So the wallet proof computes a 64-byte value $y$, and the chain shows a 32-byte hash of it, its *name*. The value $y$ is a *port*: it is hashed into the first digest $d_1$ and shared with the proof that checks this one, but it stays off chain.

This helps only if a collision of names can be found without rewinding, and the block proof makes that possible. No circuit ever checks a block proof. So its own Merkle trees can use a second oracle $G'$, and its witness can be read off the queries of a single run. We make it open the first digest of every wallet proof, and test that the names on chain are the hashes of the ports inside. This test is called *Tie*. If merging has already discarded the body, the block prover needs only the *head*, the preimage of $d_1$, which has 292 bytes or more.

Two ports with one name now show up after work $T$, and 32 bytes suffice. The price is that block proofs cannot be merged.

### 3. Log one evaluation of each merge

A *merge proof* has four *slots*, or in a smaller form just one. A slot holds a wallet's proofs or another merge proof, and the merge proof shows that their bodies pass Check. Making it needs no secret, so anyone can be a *merger*. Its one body replaces those in its slots, and its digests go into the log, so that validators can derive its challenges too.

The trouble is extraction. The extractor needs many bodies of a wallet proof, and each is now inside the witness of a merge proof. To get that witness it needs many bodies of the merge proof, each inside a further witness, and so on. The cost would multiply at every level.

So we make each merge proof post a tiny piece of its witness. Suppose that the witness were just two field elements, $\Omega_0$ and $\Omega_1$. After committing to them, the merger gets a challenge $\xi$, posts $\omega=\Omega_0+\Omega_1\xi$ and proves it correct. Rerun the attacker from the query that drew $\xi$, with a fresh answer, and a second pair $(\xi,\omega)$ gives the whole witness by interpolation. The extractor has only read the chain, so it does not matter how deep in the tree this merge lies.

The real witness is a matrix, and $\omega$ is one 16-byte *evaluation* of it at a random point. Reruns on lines through that point interpolate the matrix, bodies included. Rewinding then nests just two deep at any allowed height: an outer loop gathers columns, as before, and an inner loop reads the body that holds them. Each slot declares a *weight*, which grows with the number of proofs below it, and the weights tell the extractor how many reruns to make. [Merging and cutting proofs](../recursion/merging-cutting-proofs.md) develops this argument, and handles mergers who post false evaluations.

A payment can also be taken out of a merge, as when a rival block has already mined it. A merge proof depends on a child's record only through a hash, the *label*, and one field element, the *slot value*. For a *live* slot, validators compute both. To *cut* the slot, we post them along with its weight and drop the child, which takes 51 bytes and no proof. A false slot value cannot harm the other slots, because it enters only one equation of its own. The weight cannot be changed, because it was hashed before the first challenge. A slot that never held anything is *void*.

![A block with five payments. Four fill the slots of one merge proof, and one of those slots is cut. The block proof checks the merge proof, opens the heads of the three live payments, and checks the fifth payment directly.](figures/logged-design-1.svg)

The block keeps the shaded parts of the figure. Its block proof has three kinds of *item*. A *top* item checks the merge proof at the root of a tree. A *head* item opens the first digest of a merged payment. A *full* item checks an unmerged payment directly. The log and the block proofs together are the block's *cover*.

Merging takes about 0.1 s per payment. A four-slot merge proof [logs 30 bytes](../../code/systems/logged-design/bytes/tables.py), plus 513 for its eight rounds of digests. A batch of merge proofs can share those 513 bytes, by posting for each round the root of a Merkle tree over their digests.

### 4. Blind the spending key with AES

The spending key lives on a *device*, which shows the user a *plan* of the payment and asks for *approval*. An untrusted *host* computer makes the large proof. With curves, the two meet at a rerandomized key $\mathsf{rk}$. The device signs under it, the host proves that it belongs to the account, and neither waits for the other. We can get the same shape from AES.

Let $F(k)$ and $P(k)$ be AES-256 under the key $k$ on three and on seven fixed blocks, with $F$ cut to 47 bytes. The device holds a key $\mathsf{ask}$, and its public key is $\mathsf{vk}=F(\mathsf{ask})$. For a random key $\alpha$, and a public matrix $M$ drawn from an oracle, put

```math
\mathsf{rk}=P(\alpha)\oplus M\,\mathsf{vk}.
```

This is [Naor](https://doi.org/10.1007/bf00196774)'s commitment to $\mathsf{vk}$. It hides because $P(\alpha)$ is pseudorandom, and it binds by counting. To open it both to an honest $\mathsf{vk}$ and to a different $F(z)$, an attacker needs $M(\mathsf{vk}\oplus F(z))=P(\alpha)\oplus P(\alpha')$. There are $2^{768}$ triples $(\alpha,\alpha',z)$, and over the choice of $M$ each satisfies this 896-bit equation with probability $2^{-896}$. So for each honest key, at most a fraction $2^{-128}$ of the matrices allow it.

The host proves that $\mathsf{rk}$ commits to a key of the account. The device's *approval proof*, which is bound to the transaction id (txid), shows that $\mathsf{rk}$ commits to $F(\mathsf{ask})$ for some $\mathsf{ask}$. The merge proof or block proof that checks the two also tests that they have the same $\mathsf{rk}$, which never goes on chain. Neither proof reads the other, so once the txid and the signers are fixed they can be made in either order.

A thief cannot make the approval proof because the key is *lossy*. Here we follow [Baum et al.](https://eprint.iacr.org/2026/164), who build on an idea of [Katz and Wang](https://doi.org/10.1145/948109.948132). Fix the victims, simulate their approval proofs, and then replace each $\mathsf{vk}$ by a random string, which goes unnoticed if AES is secure. At most $2^{256}$ of the $2^{376}$ strings have a preimage under $F$, so $\mathsf{vk}$ almost surely has none. A new approval proof for that key would then prove a false statement. Lemma 2 of [the ledger's theorems](logged-ledger-theorems.md), which is [proved in Lean](../../lean/systems/logged-ledger-theorems) as `short_real`, bounds the failure of this step and of binding together by $2^{-119}$ per key.

The price is a device that proves. Its reply is 30 kB long and needs 181 million cycles on an emulated Cortex-M4; its three digests add 180 bytes to the chain. The device is also fragile. Each row of its committed table is a polynomial with 69 coefficients, and a proof opens 37 of its values. Two proofs that answer different challenges on the same randomness nearly always open 69 or more between them, and interpolation [gives $\mathsf{ask}$](../../code/systems/logged-design/chain/approval/reuse.cpp). An undetected fault can cause that, as in the attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) on deterministic signatures.

### 5. Pass the sum around a ring

A transaction, or *bundle*, is a list of *actions*, each with one input and one output. With curves, validators check the balance by adding value commitments. Hash commitments do not add, so we take the sum inside the proofs. To let one circuit serve bundles of every size, we split a bundle into *groups* of two actions, each with its own *group proof*, and arrange the groups in a *ring*.

Each group commits to its state in a *descriptor*, a port whose name goes on chain. Its proof opens the previous group's descriptor, adds its own inputs to a running sum $\sigma$, subtracts its outputs and commits to the result. Group 0 follows the last group, so the sum must return to where it began, which says that the bundle balances. The account travels around the ring in the same way, so all inputs belong to one account.

The ring also counts signers. A *solo account* has one key. A *shared account* lists up to 16 keys, whose positions we call *seats*, and needs $t$ of them to spend. Each group can take one seat, with that member's approval proof. The state holds a bit mask $\mathsf{acc}$ of the seats taken so far, so that none counts twice. It also holds a countdown $\mathsf{rem}$, which starts as $t$ one-bits, loses one with each seat, and must be zero when the ring closes.

![A ring of three groups. Groups 0 and 1 each take a seat and have an approval proof, and group 2 takes none. Each group opens the previous descriptor and computes its own.](figures/logged-design-2.svg)

The figure shows a bundle of five or six actions, signed by the members in seats 0 and 2.

A third input needs a second group, which doubles the upload. In blocks of 75 to 910 payments it adds 330–490 bytes on chain before memos, against about 190 for Tachyon. Of those, 180 are a second approval proof's digests. A solo account makes that proof under a throwaway key, so that it looks like an account with two signers.

## What it costs

Our figures are for a *reference payment* with two inputs, a payee and change, and no memo, on a chain between 10 and 20 years old. A full block has 910 payments, about twelve per second, and a block of 75 is one per second. The table sets the two stages beside the flat design, [the recursive design](recursive-design.md), whose hash-based proofs anyone can merge at any depth, and Tachyon.

| | Recursive, 128 kB variant [81 kB variant] | Flat | First stage | Second stage | Tachyon |
| --- | --- | --- | --- | --- | --- |
| Upload, kB | 128 [81] | 287 | 188 | 186 | 7.0 |
| On-chain bytes per payment, in a full block | 567 [472] | 767 | 946 | 902–1,030 | 775 |
| In a block of 75 | 1,785 [1,150] | 1,571 | 1,615 | 1,230–1,353 | 992 |
| In a block of 16 | 7,070 [4,092] | 4,735 | 3,602 | 2,380–2,477 | 1,867 |

The second stage ranges from one merger for the whole block to one for every four payments. [A script](../../code/systems/logged-design/bytes/tables.py) computes the two stages' on-chain bytes from a fit to the lengths of 445 block proofs, and [whole blocks](../../code/systems/logged-design/chain/run_times.out) from our prototype come within 1% of it. The recursive design makes three new notes per payment, and its full block has 500 payments. The flat design is at [set A](../short-proofs/shorter-proofs-priced.md), its parameters with the random-modulus test and the one-row block proof, with the standard signature, and Tachyon's sizes are [counted from its formats](../../code/shared/tachyon-sizes/tachyon_sizes.py).

So recursion has the smaller uploads and full blocks, while the logged design does better in blocks of 16. Against the flat design, the first stage costs about 180 more bytes per payment in a full block, and about 40 more in a block of 75. It also gives up the flat design's standard signature, and its option of a wallet that keeps state.

The host proves a reference payment in about 0.35 s on one server core, apart from building Merkle paths. The device needs 181 million cycles, or about 3 s at 64 MHz, and the two can work at the same time.

A real payment here must also carry a memo, which adds 1.7 kB with ML-KEM-1024. Our wallets are *stateless*, meaning that their files are only a cache, and they find their payments by trying to decrypt every memo. With full blocks they read 2–3 GB per day, and a restore reads 7–10 TB for each decade of chain.

### Is merging worth it?

Merging helps most where the block proof dominates. In a block of 16 it takes a payment from 3.6 kB to about 2.4. It also relieves the miner. To prove a full block directly, a miner must hold 171 MB of bodies and spend about 42 core-seconds. One who is handed a finished tree receives 1.3 MB and spends about 4.

The work has only moved, though, and it has grown: merging a full block and proving it once take about 80 core-seconds together. A full block shrinks by at most 5%, and with small mergers it grows. Merging also costs 3 to 9 bits in the bounds on supply and on theft from fixed victims, and shows the tree. Mergers are unpaid, and there is no relay for their proofs, which reach only the miners who choose them.

## The ledger

The hash $`H_{\mathsf{tag}}(y,y';i)`$ is TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)) on two 64-byte words and a number, with 64 bytes of output. We write $`[y]_j`$ for the first $j$ bytes of $y$, and $\mathsf{name}(y)$ keeps 255 bits of $`H_{\mathsf{nm}}(y)`$. A third oracle $G''$ supplies constants such as $M$. The identifier $\mathsf{pid}$ is a digest of the choices made at genesis. A *branch* is the set of rules in force from one upgrade to the next. Appendix A has the encodings and constants.

**Keys and notes.** An account's *policy* is a threshold $t$, a tree of keys with root $\mathsf{root}$, and a commitment $\mathsf{hv}$ to its *viewing root* $\mathsf{vr}$, the secret from which its viewing keys derive. Beside each key are a constant $\mathsf{alg}$ and an *upgrade word* $\mathsf{uw}$, which is reserved for a later change of signature scheme. An address hides the account under a blinding value $\beta$ and adds a nullifier key $\mathsf{nk}$. A note has a value $v$ and randomness $\mathsf{rcm}$, and a pair $(\psi,j)$ that says where it was made. The word $\mathsf{wd}(\mathsf{cm},b)$ is a note commitment with an epoch number $b$ appended.

| Value | Definition |
| --- | --- |
| Leaf of the key tree | $`H_{\mathsf{kd}}(H_{\mathsf{vk}}(\mathsf{alg}\,\Vert\,\mathsf{vk}),\mathsf{uw})`$, one for each seat |
| Account | $`\mathsf{kd}=H_{\mathsf{po}}(\mathsf{root},\mathsf{hv};2^t-1)`$ |
| Address key | $`\mathsf{pk}=H_{\mathsf{pk}}(H_{\mathsf{ak}}(\beta,\mathsf{kd}),H_{\mathsf{nk}}(\mathsf{nk},\mathsf{pid}))`$ |
| A note's owner | $`\mathsf{ow}=H_{\mathsf{ow}}(\mathsf{rcm},\mathsf{pk})`$ |
| Its commitment | $`\mathsf{cm}=[H_{\mathsf{cm}}(\mathsf{ow},\psi\Vert j\Vert\mathsf{pid};v)]_{62}`$, and $c=\mathsf{wd}(\mathsf{cm},0)$ |
| Its key for nullifiers | $`\mathsf{mk}=[H_{\mathsf{k}1}(\mathsf{nk},c)\oplus H_{\mathsf{k}2}(\mathsf{rcm},c)]_{32}`$ |
| Its nullifier in epoch $f$ | $`\mathsf{nf}_f=\mathsf{name}(y_f)`$, where $`y_f=H_{\mathsf{nf}}(\mathsf{mk}\Vert\mathsf{pid},c;f)`$ |
| The same for a dummy input with seed $s$ | $`y_f=H_{\mathsf{dm}}(s\Vert\mathsf{pid},0;f)`$ |

**Bundles.** A bundle's $n$ actions fill $C=\lceil n/2\rceil$ groups, and validators pad an odd $n$. Action $(g,j)$, for $j=0,1$, has an input, an output and an opaque *memo part*. Output $(0,0)$ is the change, and the fee comes out of it. The first $R$ groups have approval proofs. An amount $v^{\mathsf{bal}}$, which may be negative, moves to the *transparent pool* of public coins.

The descriptor also fixes what the user approved. Let $`D_g^{*}`$ be a hash of the change's owner, the value $w$ of the group's output 0 before the fee, a fee cap $\mathsf{feemax}$, a last anchor $`\ell_{\mathrm{max}}`$, the bundle's first transparent input and the two inputs' words $c$. With a blinding value $\theta$, the descriptor of group $g$ and its name are

```math
B_g=H_{\mathsf{B}}(\theta\Vert\sigma\Vert\mathsf{acc}\Vert\mathsf{rem},\,H_{\mathsf{D}}(D_g^{*},\mathsf{kd};3);\,n+2^{12}g),\quad a_g=\mathsf{name}(B_g),
```

and the group's outputs take

```math
\psi_g=[H_{\mathsf{psi}}(H_{\mathsf{list}}(a_0,\ldots,a_{C-1};C);g)]_{32}.
```

The txid covers all the $a_g$, the count $R$, and everything else except the anchor, fee, change, nullifiers, proofs and signatures. So a host can prove again at a newer anchor or a higher fee, up to $`\ell_{\mathrm{max}}`$ and $\mathsf{feemax}$, with no new approval.

**Time.** Block $h$ lies in *epoch* $\lfloor h/E\rfloor$, and an epoch lasts 28 days. As [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose, a note has a different nullifier in each epoch, which lets validators forget old ones. When epoch $f$ closes, its nullifier set $T_f$ is sorted into an *epoch tree*. About four days later validators drop the set and keep only the tree's *subroots*, its nodes at a fixed height. A spender proves that the note's nullifier is absent from every closed epoch since its birth.

An *anchor* $\ell$ is the state after $\ell$ blocks, against which a proof is made. Its note tree has root $`\mathsf{rt}_{\ell}`$ and leaves $\mathsf{wd}(\mathsf{cm},b)$, where $b$ is the note's birth epoch. It sees $e=\lfloor\max(\ell-\mathsf{lag},0)/E\rfloor$ closed epochs, whose subroots are chained in a digest $`\mathsf{hist}_e`$. In the first stage it also has a digest $`\mathsf{zid}_{\ell}`$, made by an oracle over those leaves and sets.

An anchor can be used for $\mathsf{life}$ blocks, so the bundle might land in epoch $e$ or $e+1$. Put $p=1$ if block $\ell+\mathsf{life}-1$ lies past epoch $e$, and $p=0$ otherwise. Each input shows $`\mathsf{nf}^d=\mathsf{nf}_{e+d}`$ for $0\le d\le p$.

To hide a note's age, every input's proof of absence is padded to $K$ epochs, the *capacity* of the *proof type*. The three capacities last until years 10, 20 and 40 of the chain, with uploads of 156–157, 186–188 and 248–249 kB.

## Statements

**The proof of group $g$.** The public inputs are the bundle with its memo parts hashed, $`\mathsf{rt}_{\ell}`$ and the subroots. If $g>0$, then $\mathsf{fee}$ and $v^{\mathsf{bal}}$ are read as 0. The ports are $y_j^0,y_j^1,B,B'$ and $\mathsf{rk}$. Primes mark the previous group, $g'=g-1\bmod C$. The inputs have values $v_j$ and the outputs $u_j$. The proof shows these *conditions*.

1. **Inputs.** Each input has $`b<2^{12}`$. A real input's $\mathsf{cm}$ is computed on the account $\mathsf{kd}$, and $\mathsf{wd}(\mathsf{cm},b)$ has a path to $`\mathsf{rt}_{\ell}`$. A dummy has $v=0$ and $c=0$. Both have $`y^d=y_{e+d}`$ for $d\le p$.
2. **History.** For a real input and each $f$ with $`b\le f<e`$, $`\mathsf{nf}_f`$ lies strictly between two neighbors in a leaf under a subroot of $T_f$. (The circuit also admits the node over pads only, which such a leaf reaches only through a collision.)
3. **Value.** Output $j$ is computed from $`\mathsf{ow}_j,\psi_g,j`$ and $u_j$, where $u_0=w-\mathsf{fee}$. The ranges are $\mathsf{fee}\le\mathsf{feemax}\le w$, and $`w,v_j,u_j<2^{51}`$, and $`\ell\le\ell_{\mathrm{max}}<2^{56}`$. The sum is $\sigma=\sigma'+v_0+v_1-u_1-w-v^{\mathsf{bal}}\bmod 2^{64}$.
4. **Ring.** $B=B_g$, and $B'$ is computed in the same way from $\theta',\sigma',\mathsf{acc}',\mathsf{rem}',g'$, any $`D^{*}`$ and the same $\mathsf{kd}$.
5. **Seat.** $`\mathsf{kd}=H_{\mathsf{po}}(\mathsf{root},\mathsf{hv};\mathsf{tm})`$ for an odd $`\mathsf{tm}<2^{16}`$, and $`\mathsf{rk}=P(\alpha)\oplus M\,\mathsf{vk}`$. The pair $(\mathsf{acc},\mathsf{rem})$ starts from $(\mathsf{acc}',\mathsf{rem}')$, except that group 0 needs $\mathsf{rem}'=0$ and starts from $(0,\mathsf{tm})$. A group that takes no seat leaves the pair as it is. One that takes a seat needs $`g<R`$ and a path from the leaf of $\mathsf{vk}$ at that seat to $\mathsf{root}$. It turns that seat's bit of $\mathsf{acc}$ from 0 to 1, changes no other bit, and halves $\mathsf{rem}$, rounding down.
6. **Encrypted witness,** in the first stage only. Three more ports $\nu,\mathsf{tg},\mathsf{ce}$ and a key $\mathsf{ke}$ satisfy $`\mathsf{tg}\Vert\mathsf{pad}=H_{\mathsf{st}}(\mathsf{ke},\nu;1)`$, and $\mathsf{ce}\oplus\mathsf{pad}$ is the witness without $\mathsf{ke}$, $\mathsf{kd}$, the note paths and the reads of condition 2. Dummies have $b=e$.

Condition 6 is there only for the quantum analysis, which [uses it](../quantum-proofs/flat-ledger-quantum-variants.md) to define a false group without extracting anything. The prover draws $\mathsf{ke}$ and gives it to nobody.

**Tie** runs outside the group proof. It tests that $`\mathsf{nf}_j^d`$ (for $d\le p$), $a_g$ and $`a_{g'}`$ are the names of $y_j^d$, $B$ and $B'$, and that $y_j^1=0$ if $p=0$.

**The approval proof of group $`g<R`$.** The public inputs are the txid and $g$. The proof shows that $`\mathsf{rk}=P(\alpha)\oplus M\,F(\mathsf{ask})`$ for some $\mathsf{ask}$ and $\alpha$.

In slots and block proofs, a group travels with its approval proof exactly when $`g<R`$. It *passes* if its proofs pass Check on one $\mathsf{rk}$.

## The validator

A miner may take its reward as *mints*, notes of public value that a block lists and that join the note tree 100 blocks later. To validate block $h$, in epoch $x$, first append the mints that are due. Then apply these *rules*, the first three bundle by bundle.

1. **Form.** All lengths fit, the branch is current, and the expiry is 0 or at least $h$. The counts satisfy $`2\le n<2^{12}`$ and $\min(C,2)\le R\le\min(C,16)$. The amounts satisfy $`\mathsf{floor}\le\mathsf{fee}<2^{51}`$, where $\mathsf{floor}$ is the minimum fee, and $`\lvert v^{\mathsf{bal}}\rvert<2^{51}`$. The anchor satisfies $`\ell\le h<\ell+\mathsf{life}`$, and some proof type has capacity for $e$ epochs.
2. **Nullifiers.** Input by input, test that $`\mathsf{nf}^d\notin T_{e+d}`$ for $d\le p$, and then insert $\mathsf{nf}^{x-e}$ in $T_x$. Append the outputs.
3. **Challenges.** Derive every record from the validator's own roots and the proof types that the branch and $\ell$ fix. The *grinding bits* of each oracle answer, which make a small proof of work, must be zero.
4. **Cover.** Every group of every bundle either is one full item of a block proof, or has one head item and fills exactly one live slot. Every merge proof either fills exactly one live slot or is one top item. Nothing else is live. The first stage has full items only.
5. **Merge proofs.** Recompute their labels, records and slot values from the leaves up (Appendix A).
6. **Weights.** Test the declared weights in the same order (Appendix A).
7. **Block proofs.** They verify on these records. They show that full items pass and satisfy Tie, that heads open $d_1$ and satisfy Tie, and that tops pass Check.
8. **Room.** The block keeps within its *room* for new notes, its caps and the end of the pool's life (Appendix A).
9. **Money.** A transparent input is taken only once ever, and signs the txid. Transparent outputs less inputs equal $v^{\mathsf{bal}}$. The coinbase, with the mints that it lists, takes at most the subsidy and the fees, less what is burned: the minimum fees, and a price for mints (Appendix A). Each branch sets its own subsidy, and these rules put no bound on it. The shielded pool's balance, which is all mints ever listed less $\sum(v^{\mathsf{bal}}+\mathsf{fee})$ over all bundles so far, is not negative.
10. **Headers.** The header names its height and parent, covers all bytes, and holds $\mathsf{rt}$ and $\mathsf{hist}$ for anchor $h+1$, with $\mathsf{zid}$ if block $h+1$ is in the first stage.

## Security

The full statements and proofs are in [the ledger's theorems](logged-ledger-theorems.md) and its supplements, whose sections are numbered [S1–S5](logged-ledger-theorems-soundness.md), [S6–S8](logged-ledger-theorems-pruning.md) and [S9–S11](logged-ledger-theorems-stages.md). There a slot's weight is called its *size*, and its slot value its *native value*. The ten rules are V1–V12 there, in the same order: rules 1 and 2 take two numbers each, and rules 5 and 6 together are V7 and V8.

### Safety

The attacker is a classical program that plays every host, merger and miner. It holds every viewing root, and may call devices without limit, clone them and roll them back. The theorems take [a numbered list of hypotheses](logged-design-premises.md), of which these are the main ones.

- $G$, $G'$ and $G''$ are random oracles. Replacing them by BLAKE2b is a heuristic, and [Bartusek et al.](https://eprint.iacr.org/2019/997) and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) give proof systems for which such a step fails.
- The circuits are correct: their constraints express the statements above, Check and Tie. This comes down to finite facts about their tables, which we check or test with programs (Appendix B).
- The transparent pool is sound.
- Seeds are uniform, independent and 32 bytes long. (With 16 bytes, guessing one of $2^{30}$ seeds would cap the bound on theft at [97 bits](../../code/systems/logged-design/losses/losses.out).) Devices run conforming firmware (Appendix C), suffer no faults and leak nothing but their answers.
- Only one $\mathsf{pid}$ is tried at genesis, and each branch name stands for one set of rules.
- The rules of every upgrade, the switch included, are fixed before genesis. They keep the timing, tree depth and room, and use this design's proof types. An upgrade's date is announced in time and never moved.

Three things can go wrong for an honest user. *Theft* is the spending of a note when fewer than $t$ of its account's seats approved that spend. A seat also counts as approving if its seed does not stay secret, or if its leaf was not made as specified. *Freezing* means that a payment of unspent notes, approved on a device whose seed stays secret and with a valid approval proof for every seat that it takes, cannot be proved or is refused by the validator, although it is still current and meets the public rules on form, fees, transparent inputs, room and caps. To be current it must be unexpired and on its own branch, and have a usable anchor up to $`\ell_{\mathrm{max}}`$ that holds those notes and that some proof type serves. An output is *lost* if a device approved it for an honest address and it was mined, but its owner's scan does not find it.

These events are judged by what devices approved, which is what users meant only if the screens are true and users read them. All three concern notes, and Appendix C says what we know for transparent coins.

**Theorem A (safety).** Let $T$ be the total work of all parties, and take the hypotheses above.

(a) Consider the event that the chain creates value in the shielded pool, spends a note twice, or holds a bundle that has an approved txid but departs from the approved plan. Its probability is bounded by statistical terms, mainly the soundness errors of the proofs, and by the success of explicit programs that find collisions of $H$, or of its truncations, in expected time quadratic in $T$. This holds even if the attacker knows every seed.

(b) Fix in advance which seeds stay secret, and consider accounts in which all but at most $t-1$ of the keys come from those seeds. Then theft, freezing and lost outputs have the same bound, with further terms for the approval proofs' own errors and collisions, the binding of $\mathsf{rk}$, $H$ as a pseudorandom function (PRF), AES-256 as a pseudorandom permutation, and decryption failures of the KEM.

The proof follows the five ideas. The first three give a witness for every group on chain, or else a collision (Theorem M of the ledger's theorems). With witnesses and no collision, every real input is a true leaf and is spent once, and every ring balances. A ring must also take $t$ distinct seats, and an approval proof for an honest seat is false unless that device made it.

Funds also survive the loss of a wallet's files. A seed and an archive of the chain restore a solo account (S6.2). A shared account needs $t$ seeds and a stored roster of its members, who must have founded it safely (Appendix A).

To evaluate the bound, we take the generic cost of collisions in $H$: $2^{127.5}$ for names, and $2^{240}$ for outputs of 60 bytes or more. We take the PRF and AES as ideal and allow $2^{30}$ keys. A figure of 120 bits means that the bound reaches 1/2 at $T=2^{120}$.

| Bits, against classical attackers with ideal oracles | First stage | Second stage |
| --- | --- | --- |
| Supply integrity and the rest of part (a) | 120 | 111 |
| Theft and freezing, with victims fixed in advance | 114 | 111 |
| The same, with a solo account chosen adaptively | 94 | 94 |

The first column is for chains that lie wholly before the switch. After it, the second applies to all notes. The 114 is set by the approval proof, which has 1,024 columns and no grinding, and the 94, from part (d) of the full theorem, by having to guess the victim. Appendix C gives the bounds at advantage $2^{-20}$, and treats lost outputs and shared accounts chosen adaptively.

The soundness errors rest on bounds for Reed–Solomon codes that these notes prove, such as the [random-modulus test](../short-proofs/random-modulus-rows.md) for group proofs and the [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) for merge proofs. If the proofs were sized by the published bound at half the code's distance, uploads would nearly triple (Appendix C).

### Privacy

For privacy we have a sketch, which moves from the real ledger to an ideal one by a series of games. [Its last step](../zero-knowledge/privacy-theorem-last-step.md), that the final game agrees with the ideal world up to the first of a list of bad events, is proved on one branch, in a model of wallets and honest mergers.

**Theorem B (privacy; a sketch).** Take the hypotheses of Theorem A(b), with upgrade dates set before genesis, and a KEM that is CCA-secure and anonymous, and for which decapsulating a ciphertext made for another key gives a pseudorandom result (the games are stated after S7.5). Fix in advance which accounts are corrupt. Let the others have honest hosts and stateless wallets that validate the chain, and let their requests and links to devices be unseen. Then an efficient program can simulate a classical attacker's view from a listed leak and from the wallets' behavior, meaning the choices that they make and the answers that they pass on. This holds even if wallets are dropped, cloned, restored or shown different forks.

The leak includes $n$, $R$, $v^{\mathsf{bal}}$, the fee, expiry, anchor and transparent part, and which nullifiers and plans repeat. After the switch it includes the merge trees. Much else can be inferred, and Appendix C lists what we know of.

Take the PRF and AES as ideal, and a full chain with $2^{40}$ plans and memo parts. [The sketch's bound](logged-ledger-theorems.md#7-privacy) on the distance between the real and simulated views is then at best $2^{-46}$, plus the KEM's advantages times a reduction loss of $2^{73}$ or more. It becomes vacuous near $2^{63}$ plans and parts.

To see what the loss of $2^{73}$ leaves, take one advantage to be $T$ over the [core-SVP cost](../../conventions.md#block-sizes) of the KEM's lattice problem, about $2^{118}$, $2^{182}$ and $2^{256}$ for ML-KEM-512, -768 and -1024. That term then [reaches 1/2](../../code/systems/logged-design/losses/losses.out) at 44, 108 and 182 bits. The first is less than the honest work on a full chain (Appendix C), so with ML-KEM-512 the bound says nothing. That is a loss of the reduction and not an attack. The second is below the 114 and 111 bits of Theorem A(b).

Hiding is computational. Against someone who records proof bodies, privacy rests on AES-256 and the PRF, and so does safety from theft if they also hold viewing keys. The design does not pass our [fixed game for privacy](../zero-knowledge/privacy-game.md) as it stands: the first stage needs seven added restrictions on the attacker, and a simpler wallet than the one specified here.

### Quantum attackers

Our rewinding is a classical argument. The first stage has a different one, adapted from the flat design, which uses the encrypted witness of condition 6 (S9). It is proved for supply integrity and sketched for theft. It assumes that devices are called classically, and that $H$ is collision resistant and *collapsing*, a quantum strengthening of binding. The reduction searches for the key $\mathsf{ke}$, so these properties must hold against programs that make over $2^{129}$ quantum calls. That is asked only of outputs of 60 bytes or more. Names and other 32-byte digests, which could not resist such programs, need only be free of collisions within the attacker's own run. The PRF and AES likewise face only programs that make no such search.

With ideal values put in for $H$ and AES, [the bound reaches 1/2](../../code/systems/logged-ledger-theorems-stages/quantum_digits.py) at $2^{63}$ quantum queries for supply integrity, and at $2^{60}$ for theft from victims fixed in advance.

That bound counts honest work as the attacker's time. The figures allow $2^{44}$ approvals, and the bound is vacuous from about $2^{61}$ ([other ways to count](approval-count-bounds.md) reach further). They leave out wallets' scans and mining, which would lower them or make them vacuous.

The switch ends this argument for all notes, since the block proof no longer holds a merged group's body and one false bundle can create value. A quantum bound for merging is an open problem.

## What it gives up, and what is open

Set beside Tachyon, the design gives up five things.

- **Very short proofs.** A block proof has 22–90 kB for 1 to 910 payments, against 17.7 kB for Tachyon. A payment alone in its block takes 23–26 kB, against 7.0.
- **Full recursion.** Merge trees and cuts are visible, and nullifiers can be told from outputs. Nobody can rerandomize a proof or lift it to a newer anchor, and there is no sync service to prove on a wallet's behalf that its notes are unspent.
- **Commitments that add.** One party builds the whole bundle. Values are hidden only computationally, and there is no balance check outside the proofs.
- **Cheap signatures.** A device proves where it would have sent a 64-byte signature, and a threshold above two shows in $R$.
- **Light wallets and unlinkable addresses.** Wallets scan the whole chain, and an account's addresses can be linked because they share eight KEM keys.

Appendix C asks which of these losses are forced. [One more proof](../zero-knowledge/logged-design-hiding.md) could hide anchors, or trees up to a stated size, though only from those who see nothing but final blocks.

The design also ages. A new validator reads all history, which we compute at 344–393 GB per year of full blocks before memos. The proof types end in year 40 and the pool in year 80, and going on takes upgrades that Theorem A does not cover.

The network is the weakest part. The plain relay rules of Appendix A charge nothing for a payment that is never mined, so they do not resist a flood. We give [a relay policy](../wallets/pool-relay-flooding.md) that makes a flood pay fees, given miners who follow it, fast links and peers who do not lie. But an attacker with 128 network addresses can still shut wallets out for free.

Three more problems are open: to pay mergers, to let several parties fund one bundle, and to make a device that withstands faults.

## Appendix A. Encodings, roles and the wallet

This appendix completes the rules. It fixes the validator's verdicts, and leaves to an implementation the byte layouts of numbers, blocks and proofs, and the tables of each proof type.

Integers are little-endian, bit 0 is the lowest bit of byte 0, and $\Vert$ joins bytes. Hash calls fill short fields with zeros. Encodings and tags are injective. Ranges hold in the integers, and only $v^{\mathsf{bal}}$ may be negative.

The value $\mathsf{name}(y)$ is $`[H_{\mathsf{nm}}(y)]_{32}`$ with bit 0 replaced by the complement of bit 1, so that a name is never all zeros or all ones. Names compare as integers.

A Merkle path lists pairs of a bit and a sibling from the leaf up, and has exactly the stated length. A step gives $H(\text{node},\text{sibling};i)$ on bit 0 and $H(\text{sibling},\text{node};i)$ on bit 1, where $i$ is the height reached, counted from 1. The bits, lowest first, are the leaf's position.

### Constants

The numbers in the rules are parameters. Those marked (L) are fixed at genesis for the life of the chain, and the others are set by each branch. So $`n<2^{12}`$ stands for $`n\le n_{\mathrm{max}}`$, and the 15 ancestors that rule 5 allows are $d_L-1$. The theorems take fixed values (number 4 in [the list of hypotheses](logged-design-premises.md)).

| Name | Value | Use |
| --- | --- | --- |
| $E$; $\mathsf{lag}$; $\mathsf{life}$ | $2^{15}$; 512; 4,096 | Timing, in blocks. Since $\mathsf{lag}+\mathsf{life}\le E$, a bundle mined in epoch $x$ has $e\le x\le e+p$ |
| $d_I$ (L); $d_H$ | 15; 25 | Levels of the note tree for the position in a block; for the block's height |
| $d_C$ (L); $d_T$ (L) | 19; 28 | Height of an epoch tree's subroots; height of its root |
| $d_P$ (L) | 4 | Depth of the key tree. There are $2^{d_P}$ seats, and as many bits in $\mathsf{acc},\mathsf{rem},\mathsf{tm}$ |
| $d_S$ | 3 | Up to $2^{d_S}$ groups of a bundle share a stub |
| $d_R$; $d_L$ | 8; 16 | Most levels under a root that merge proofs share; most merge proofs on a live path |
| $`n_{\mathrm{max}}`$ (L) | 4,095 | Most actions in a bundle |
| $`R^{*}`$; $`R_{\mathrm{max}}`$ (L) | 2; 16 | The bounds on approval proofs in rule 1 |
| Bits (L) | 51; 64; 56 | Of values; of $\sigma$; of $`\ell_{\mathrm{max}}`$ |
| Mints (L) | 1,024; 256; 100 | Most in a block; most that share one $\psi$; delay in blocks |
| Room | $2^{14}$ | Rule 8: a block's actions and appended mints together number less than this |
| Epochs (L) | 1,023 | Rule 8: the end of the pool |
| Weights (L) | 8; 32; $2^{14}$ | Rule 6 |
| Caps | 4 MB; $2^{13}$; 64; its groups + 256; 128; 8 s | Rule 8: the most that a block may have of bytes; groups; block proofs; live merge proofs; slow items; checking time. The last two are defined under Compiled proofs |
| $\mathsf{price}$; $`\mathsf{floor}_0`$ | Left open; $831\cdot\mathsf{price}$ | Minimum fee per byte; per mint |
| Widths (L) | 62; 60 | Bytes of $\mathsf{cm}$; of a stub's digests |
| Capacities $K$ | 128, 256, 512 | Epochs that an input can prove, always below 1,023 |
| Grinding bits, by round | 18, 18, 18, 18, 18, 18, 20; 0, 0, 0 | Group proof; approval proof |
| The same for merge proofs | 10, 20, 14, 14, 14, 9, 18, 17; 10, 19, 14, 14, 17, 20 | Four slots; one slot |
| $\delta$ | Each validator's choice | The deepest undo. Deeper forks split the network |

### Hash calls and keys

**The hash.** One call of $H$ takes 128 bytes, a number below $2^{51}$ (0 if omitted) and a tag. Secrets stand first and the tag stands last. The tags vk, tx, fm, list, rt, ms and en, and first digests, take longer inputs, whose lengths are fixed by the proof type or stated in the number. The tags st and tape give longer outputs. Merge proofs use domain bytes of their own.

The numbers are set as follows. Under fm the number is the length of the memo part or, for the digest $\tau$ below, $2^{38}$ plus the length of the transparent part. Under dg it is $2^{32}i$ in round $i$, plus $2^{36}g$ for an approval proof's first digest. Under oct it is $2^{34}i+2^{32}\cdot\text{height}+\text{nonce}$, with a 32-bit nonce. The uses list, psi and mint share one tag, bn, with their numbers offset by $0$, $2^{39}$ and $2^{38}$.

**The oracles.** $G$, $G'$ and $G''$ are made of whole one-block BLAKE2b-512 calls. A call takes a tag, then either a *role* or a 40-byte link to the previous call, and then 80 bytes of data. Long inputs are chained through the links, and digests keep 32 bytes. Each call names its oracle, and the proofs' queries go under a letter of their own. Each use has its own role, and no inner link ever leaves the party that computed it.

$G'$ serves block proofs, in single blocks with a layout of their own, and $\mathsf{zid}$. $G''$ serves constants. No relation, Check, Tie, circuit, KEM or transparent signer calls an oracle or the cipher inside it.

**Branches and types.** The identifier $\mathsf{pid}$ has 31 bytes. The first branch starts at genesis, and each lasts from its first height until the next one starts. The rules number blocks from 0, but the dates in the word $\mathsf{id}$ below count from 1, so that they are positive. A proof type is named by a digest of $\mathsf{pid}$, the branch, the proof's role and all its tables, caps and weights.

A branch's name is 4 bytes of a digest of its start, parent, stage, rules and types' tables. That guards against accidents only, which is why the theorems assume that one name has one set of rules. Our prototype uses a whole 32-byte digest, which should narrow the assumption but does not remove it (Appendix B). It can fail when branch records are loaded after genesis: two nodes of [our extended validator](validator-further-theorems.md) can share a branch's name and disagree on the next upgrade, and payments are then valid on both sides.

**Widths.** Every field has exactly its width, and a primed field is as wide as the unprimed one. With $\mathrm{LE}16$ for a two-byte integer, $\mathsf{wd}(\mathsf{cm},b)=\mathsf{cm}\Vert\mathrm{LE}16(b+2^{12})$.

| Bytes | Fields |
| --- | --- |
| 1 | $j$ |
| 2 | $\mathsf{acc},\mathsf{rem}$ |
| 8 | $`w,\mathsf{feemax},\ell_{\mathrm{max}},\sigma`$ |
| 16 | Slot values and $\omega$ |
| 32 | $\beta,\mathsf{nk},\mathsf{rcm},s,\theta,\alpha,\mathsf{ask},\psi$; labels; a proof's blinding $\mathsf{key}$; the wallet's $\mathsf{vr},\mathsf{sa},\mathsf{ok},\mathsf{og}$ and host key |
| 48 | $\mathsf{vk}$ |
| 64 | $\mathsf{ow},\mathsf{hv},\mathsf{uw},\mathsf{tg}$ |

**The AES maps.** The block $`\mathsf{blk}_j`$ has bit $i$ of $j$ in byte $4i$. $F(z)$ is AES-256 under $z$ of blocks 0 to 2, with the 48th byte set to 0. Dropping that byte saves one S-box, and leaves the approval proof with $2{,}112=33\cdot 64$ of them. $P(k)$ is AES-256 under $k$ of blocks 0 to 6. The matrix acts by $`(M\,\mathsf{vk})_j=\sum_{i<3}m_{i+j}\mathsf{vk}_i`$ in $`\mathbb{F}_{2^{128}}`$, in the proofs' tower basis, where $m_0,\ldots,m_8$ are the first 16-byte words of $G''(\mathsf{pid})$.

**Policies.** A policy has $N\le 16$ key leaves. They fill the seats below $N$ in strictly rising order as byte strings, compared from the first byte. A seat $q\ge N$ holds the *pad* $`H_{\mathsf{pp}}(0,0;q)`$, and the tree's nodes use the tag pn. A solo account has $t=N=1$, and a shared one has $2\le t\le N$. Devices and hosts set the upgrade word $\mathsf{uw}$ to 0. The relation leaves both $\mathsf{uw}$ and $\mathsf{hv}$ free.

### State

**Notes.** There is one tree of depth $d_I+d_H$, under the tag node. Empty leaves are 0 and are hashed up like the others. Block $h$, in epoch $x$, fills positions $0,1,\ldots$ of subtree $h$ with words $\mathsf{wd}(\mathsf{cm},x)$. The mints that are due come first, and then the outputs in order of bundle, group and $j$.

**Mints.** Entry $`i<1{,}024`$ of block $h$'s list is $(\mathsf{ow},r,v)$, where $`v<2^{51}`$ and $r$ is 12 bytes that only wallets read. A list of any other form makes the block invalid. The entry's $\mathsf{cm}$ takes $`\psi=[H_{\mathsf{mint}}(h;\lfloor i/256\rfloor)]_{32}`$ and $j=i\bmod 256$.

**Epoch trees.** Sort $T_f$ as $z_1,\ldots,z_m$, put $z_0=0$, and let every later $z_i$ be all ones. For $i\le\lfloor m/3\rfloor$, leaf $i$ is $`H_{\mathsf{leaf}}(z_{3i}\Vert z_{3i+1},z_{3i+2}\Vert z_{3i+3};0)`$, so each gap between neighbors lies within one leaf. Later leaves are pads, which hash four all-ones values. Nodes use the tag file. The subroots are the nodes at height $d_C$ that have some leaf $i\le\lfloor m/3\rfloor$ below them.

Validators keep $`\mathsf{rec}_f=(f,\text{format},d_C,\text{number of subroots},\text{root},\text{subroots})`$ for each closed epoch. These are chained by $`\mathsf{hist}_0=G(\mathsf{pid})`$ and $`\mathsf{hist}_{f+1}=G(f,\mathsf{hist}_f,G(\mathsf{rec}_f))`$, and anchor $\ell$ takes $`\mathsf{hist}_e`$.

Circuits pad condition 2 to $2K$ reads, $K$ for each input. This changes no verdict. Idle reads climb the empty tree, and the circuit also admits the node that has only pads below it, which holds no gap. Honest dummies take $b=e$.

**The end of the pool** (rule 8). A block $h$ that has bundles or lists mints needs $`h+100<2^{d_H}`$, and block $h+100$ must lie in an epoch below 1,023. Other blocks are exempt. Those from height $2^{d_H}$ on change neither $\mathsf{rt}$ nor $\mathsf{zid}$, and $\mathsf{hist}$ and $\mathsf{zid}$ read $e$ as at most 1,023.

**Pruning.** Let $L$ be the greatest length of chain that the validator has ever adopted, where a move to another fork counts once all of it has passed. The validator never undoes to a length below $L-\delta$. It drops

- the set $T_f$ once $L\ge(f+1)E+\mathsf{lag}+\mathsf{life}-1+\delta$,
- anchor $\ell$ once $L\ge\ell+\mathsf{life}+\delta$, and
- block $h$'s mints once $L>h+100+\delta$.

It keeps the headers from block $L-\delta-1$ on, the note tree's frontier, every $`\mathsf{rec}_f`$ and the unspent transparent coins. In the first stage it keeps the last link of $\mathsf{zid}$'s chain over the leaves, and every link of its chain over the $T_f$, which take at most 41 kB. It keeps the pool's balance, which is all mints listed less $\sum(v^{\mathsf{bal}}+\mathsf{fee})$, and tests it after each block. For each block from $L-\delta$ on, it also keeps what undoes that block: the nullifiers inserted, the coins taken and made, and the earlier frontier, link and balance.

### Bundles and money

**The descriptor's plan.** Let $c_0,c_1$ be the words $c$ of the group's inputs, and let $\mathsf{id}$ identify the bundle's first transparent input. Let $`\mathsf{ow}^{*}`$ be $`\mathsf{ow}_0`$ in group 0, and 0 in the others. Then

```math
D_g^{*}=H_{\mathsf{D}}(H_{\mathsf{D}}(H_{\mathsf{fe}}(H_{\mathsf{fe}}(\mathsf{ow}^{*},w\Vert\mathsf{feemax}\Vert\ell_{\mathrm{max}};0),\mathsf{id};1),c_0;1),c_1;2).
```

The 64-byte word $\mathsf{id}$ encodes, injectively, that input's outpoint and, if the transaction that made it took no coin, its nonzero height. It is 0 exactly when there is no transparent input, so that no value is taken in. It makes each deposit unique, and the txid binds the other inputs.

**Identifiers.** A memo part has fewer than $2^{19}$ bytes, its length is written in shortest LEB128, and its digest is $`\mu=[H_{\mathsf{fm}}(\text{part})]_{32}`$. The *core* of a bundle leaves out stubs and transparent signatures, and has $\mu$ and the length in place of each part. Proofs and covers read only cores. With $`\tau=[H_{\mathsf{fm}}(\text{expiry}\Vert\text{transparent part less signatures})]_{32}`$,

```math
\mathsf{txid}=[H_{\mathsf{tx}}(\mathsf{pid},\mathsf{branch},n,R,v^{\mathsf{bal}},\tau,(a_g),(\mathsf{cm}),(\mu))]_{32},
```

where $(\mathsf{cm})$ lists all outputs but the change and $(\mu)$ lists all parts. The *wtxid* is $G$ of the core, the stubs and those signatures. Neither identifier reads a cover, and a cache must be keyed on all the bytes that its verdict read.

**Contents.** A bundle is a whole transaction, and the coinbase is not a bundle. A bundle shows $C$ names $a_g$, and $n$ each of outputs, parts and inputs, each input with $p+1$ nullifiers. It has $\lceil C/8\rceil$ stubs of seven digests and $R$ stubs of three.

If $n$ is odd, validators fill in action $(C-1,1)$ from $s=\mathsf{ow}=v=0$, for the statements and Tie only. That action has no bytes. It is never tested against the nullifier sets, inserted, appended, counted or hashed into an identifier.

**Transparent value.** A positive $v^{\mathsf{bal}}$ leaves the shielded pool. Transparent inputs must be unspent, mature and correctly dated, and no $\mathsf{id}$ is made twice (clause C6 of [S6](logged-ledger-theorems-pruning.md)). Transparent and coinbase outputs are nonnegative.

**Fees.** The minimum fee is $\mathsf{floor}=\mathsf{price}\cdot(\text{bytes of bundle and stubs})>0$, counted in one fixed encoding. The transparent part fixes the number and length of its signatures, with none if it has no inputs, and strangers cannot alter them. All minimum fees are burned, and so is $`\mathsf{floor}_0`$ for each mint that a block lists past the first.

**Blocks.** A block holds bundles, stubs, the log of merge proofs, their shared roots and the block proofs, but no head or body. The header hashes these by columns. For light readers, it hashes separately the transparent parts, the list of mints and the last 20 bytes of each memo part.

### Compiled proofs

Here we split the group, approval and merge proofs into stubs and bodies. In all three, the prover's messages are hashed with $H$, which a circuit can check, and the challenges come from $G$ on the resulting digests. We write $\mathsf{ty}$ for a proof's type, and $b$ for the number of grinding bits in a round.

**Types.** Anchor $\ell$ takes the least capacity $K\ge e$. If there is none, notes wait for an upgrade, and so do new mints, which are still appended. No validator refuses payments in the last blocks of the last capacity, although their outputs must wait too.

A slot's *kind* is void, a group type with or without the approval type, or a merge type. A merge proof may have any merge type of the current branch. One of capacity $K$ admits that branch's groups of this capacity and the one before, and its merge proofs of this and all earlier capacities.

**Group proofs** have seven rounds. The statement enters as the digest $`\mathsf{nx}=G(\text{core},\mathsf{rt}_{\ell})`$, and the prover's messages form a chain:

```math
\begin{aligned}\mathsf{cr}&=H_{\mathsf{rt}}(\mathsf{rk}\Vert\text{upper layer of the column tree}),\\ \chi_1&=H_{\mathsf{dg}}(\mathsf{key}\Vert\mathsf{nx}\Vert y_0^0\Vert y_1^0\Vert y_0^1\Vert y_1^1\Vert B\Vert B'\Vert\mathsf{cr};1),\\ \chi_i&=H_{\mathsf{dg}}(\chi_{i-1},H_{\mathsf{ms}}(\mathsf{nx}\Vert\text{message }i;i);i).\end{aligned}
```

The port $\mathsf{rk}$ lies one hash deeper than the others, so they can be opened without it.

Groups $8o,\ldots,8o+7$ have one prover and share a stub. In each round, $\chi_i$ climbs a three-level Merkle tree from position $g\bmod 8$, under the tag oct. Siblings are free words, and honest provers put 0 for absent groups. Only the top call holds the round's grinding nonce, and its output is truncated to $d_i$. With $`\mathsf{lk}_0=0`$, the query of round $i$ is

```math
G(\mathsf{ty},\mathsf{nx},\mathsf{hist}_e,\mathsf{lk}_{i-1},(d_1,o,1),\ldots,(d_i,o,i)).
```

Disjoint bytes of the answer give the grinding bits, a 32-byte *link* $`\mathsf{lk}_i`$ and the challenges. Derive also refuses the few challenges that a type bars. Provers take the least nonce below $2^{b+11}$ that works, though validators do not test this. A group's record includes $g$.

A head consists of $\mathsf{key}$, the ports other than $\mathsf{rk}$, $\mathsf{cr}$, and the first round's siblings and nonce. It *opens* if its lengths fit and $\chi_1$ climbs to $d_1$, for the validator's own $g$ and $p$.

**Approval proofs** have three rounds, and one type per branch. They are compiled in the same way, with the txid for $\mathsf{nx}$ and $g$ for $o$, but with no $\mathsf{hist}$, shared tree, nonce or head. So $`\chi_1=H_{\mathsf{dg}}(\mathsf{key}\Vert\mathsf{txid},\mathsf{cr};g,1)`$ and $`d_i=[\chi_i]_{60}`$.

**Merge proofs** have four slots and eight rounds, or one slot and six. A merge proof's *header* holds each slot's kind, weight and label, and a reserved field for pay, which must be null.

A proof's last link depends on its whole stub, so labels are built from last links. Each of the three forms has its own role.

- A group's label is $G$ of its last link and $g$.
- With an approval proof, it is $G$ of that label, the approval proof's last link and $g$.
- A merge proof's label is $G$ of its last link, its type and all its slot values, in order.

The type computes a slot value from the header, the slot's number, the child's records and the merge proof's challenges. The subroots enter a merge proof only here. A cut slot shows its kind, which cannot be void, its weight, and any label and value. A void slot has label 0 and the value computed on no records.

In place of a digest, round $i$ posts $\Delta_i=(\text{root},\text{depth},\text{position})$, which is what lets a batch share roots. Check tests that the untruncated hash of messages 1 to $i$ climbs from that position to the root, by a path in the body. Validators test that the root has 64 bytes, that the depth is at most $d_R$ and the same in all rounds, and that the position is below $2^{\text{depth}}$. A block lists each pair of root and depth once, and pointers into this list enter no query.

The query of round $i$ is $`(\mathsf{lk}_{i-1},i,\mathsf{ty},\Delta_i,\text{nonce})`$, with $`\mathsf{lk}_0=\mathsf{ty}`$. The header is inserted before $\Delta_1$, and the evaluation $\omega$ before $\Delta_3$. Validators test that the nonce is below $2^{b+8}$. The log drops its low six bits, and validators take the least six that make the grinding bits zero.

**Rule 5 (merge proofs).** Work from the leaves up. Each type must be current, and each slot's kind must be admitted and, if the slot is live, equal to the child's. Recompute the live labels, then the record as in rule 3, then the live slot values. Every merge proof must have a live group somewhere below it, at most 15 ancestors, and a first query that, with its nonce, is unique in the block. Every listed root must be used.

**Rule 6 (weights).** Let $S$ be the sum of the weights of a merge proof's slots. Every merge proof needs $S\le 2^{14}$. A void slot weighs 0, and a slot over a group, live or cut, weighs 8. A slot over a live merge proof with sum $S$ weighs $S+\lceil S/32\rceil$, and one over a cut merge proof weighs more than 8.

For example, a merge of four groups has $S=32$ and weighs 33 in its parent's slot. The small surcharge is the extractor's margin at that level (Lemma 1 of [the ledger's theorems](logged-ledger-theorems.md)).

**Block proofs.** A block proof covers a nonempty list of at most $2^{13}$ items. Three or more full items of one kind are *stacked*. Tops and other full items are *slow*. The list must fit one of 105 fixed *shapes*, the largest of which holds $2^{21}$ hash calls, counting each stacked item's calls rounded up to a multiple of 64. It must also keep the limits of [S4](logged-ledger-theorems-soundness.md): 64 classes of item, 128 slow items, eight tables of subroots, degree 32 in the first step and 1,000 rounds.

A block proof hashes all that it reads of each record, and a null field for pay. No item is cut or skipped, and no verdict reads another block's cover, except through the parent's header.

**Checking time.** The cap of 8 s in rule 8 applies to a sum of fixed charges, so that all validators reach the same verdict. Let $\Sigma_e$ be the total number of subroots in the epochs below $e$.

| For each | Charge, µs |
| --- | --- |
| Group | 350 |
| Approval proof | 150 |
| Stacked full item | 300 |
| Slow item | 8,500, plus $\lceil\Sigma_e/17\rceil$ if it is a full item |
| Block proof | 5,000, plus 8,000 for each stacked kind |
| Distinct $e$ among a block proof's full items | $500+\lceil\Sigma_e/32\rceil$ |
| Distinct pair of stacked kind and $e$ in a block proof | $\lceil\Sigma_e/40\rceil$ |
| Merge proof | 400 |
| Distinct capacity among the live groups in a merge proof's own slots | 300 |
| Distinct $e$ among those groups | $\lceil\Sigma_e/110\rceil$ |

So a stacked reference payment is charged 800 µs, and a block of 910 of them 0.74 s. On 142 blocks of many shapes, our validator [took 0.20–0.88 of the charge](../../code/systems/logged-design/checking-time/fit.py) to check the proofs on one server core. A slower machine can take much longer (Appendix B).

### The device, the host and shared accounts

**The device** is a function of its seed and one request. It keeps no other state, so cloning it or rolling it back changes none of its answers.

Each key is $G$ of the seed, a role, $\mathsf{pid}$ and the key's name, except the keys for viewing and signing transparent coins, which [S6](logged-ledger-theorems-pruning.md) defines. A seed serves this ledger only, and keys come from it alone. The key $\mathsf{ask}$ is read only by $F$, by the derivation of the prover's randomness, and by the prover as its witness.

A seed has five solo accounts, and the device refuses any others. Only the fifth gives out *handles*, the addresses to which mints are paid. A *wallet format* is a named, released version of the wallet of the next section. Every call tests types and exact widths, tests that its wallet format is on the device's list, and shows the account. Giving out $\mathsf{vk}$, or giving $\mathsf{vr}$ to a paired host, takes the user's approval.

The main call is *Approve*. It takes one policy, the plan, a group $g$ with its $\alpha$, the name of a wallet format, and a *firmware id*, which is a plain hash of the firmware and its tables. Each input names its own format, and later firmware and host code may drop a format only for payees. The device does not take the host's word for the txid. It works in four steps.

1. **Rebuild every group.** Inputs and change are computed on the policy's keys. Every other output, with its memo part, is computed from a whole address, under the format and $\mathsf{pid}$ that the address names, or else is a *filler* of value 0 that is hashed whole. The device parses the transparent part and computes $\mathsf{id}$. It sets $`\sigma_{C-1}=0`$ and the other sums by condition 3, uses one $`\ell_{\mathrm{max}}`$ throughout, and puts $w=u_0$ and $\mathsf{feemax}=0$ in the groups after group 0. A digest binds its passes over the request to one another.
2. **Test the request.**
   - The $\mathsf{pid}$, branch and firmware id are ones that the firmware holds, so a new branch needs new firmware. All the formats named are listed, and the payees' keys are well formed.
   - The policy is well formed, with no leaf equal to any seat's pad. A solo key rebuilds its policy from the seed and takes no other. Exactly $t$ distinct members' seats are taken, in groups below $R$, and the device's own is taken in group $g$.
   - Real inputs differ in $\mathsf{cm}$. The ranges of condition 3 hold, and so does rule 1 on lengths, $n$, $R$ and $v^{\mathsf{bal}}$.
   - In the integers, the inputs sum to $w$ plus the other outputs plus $v^{\mathsf{bal}}$. Transparent outputs less inputs, at the values given, equal $v^{\mathsf{bal}}$. With the minimum fee taken at $p=1$, $\mathsf{floor}\le\mathsf{feemax}\le w$.
   - Everything can be shown on the screen. This test, and any refusal beyond those stated, reads only formats, lengths and the fields to be shown other than the txid (number 24 in [the list of hypotheses](logged-design-premises.md)).
3. **Show the plan.** The screen gives each payee's fingerprint, value and text, then $v^{\mathsf{bal}}$, the transparent part, $\mathsf{feemax}$ and the last height at which the bundle can be mined ($`\ell_{\mathrm{max}}+\mathsf{life}-1`$, or the expiry). It also gives the branch, the key's role, the account or its name, $t$, $N$, the seat and the txid.
4. **Prove.** After all the tests and the user's approval, the device computes $\mathsf{vk}$ and $\mathsf{rk}$, makes the approval proof, and replies with the stub and the body less $\mathsf{rk}$. The body is sent packed. All parties run Check on the unpacked body, and block proofs also test the packed shape.

The same randomness must never meet two different challenges, so it is derived from everything that the proof depends on. It is the output of $H$ under a key made from the seed, the key's name, $\mathsf{ask}$, the type, the firmware id, the txid, $g$, $\alpha$ and a digest of the request.

A *deposit* is a bundle with no real input. We describe a signed one, and S6 defines another kind. A signed deposit's $\mathsf{kd}$ belongs to a throwaway account, which the device takes untested, with $t=1$ and only seat 0 taken, in group 0. The change goes to the device's own solo account, the one that holds the transparent key. The host holds the throwaway account's key, and makes the approval proof for that seat. The device runs the other tests, proves nothing, and signs the transparent inputs. It signs only with the key of the account shown, and only under an expiry (clause C4 of S6). One owner must hold all the transparent inputs of a bundle (C2), because the device cannot check a coin's own value, only the sum that validators test.

**The host** can be stateless too. It is a function of the policy, the chain, the user's *intent*, its *build* (a hash of its code) and 32 fresh bytes. All its randomness is $G$ under a host key derived from $\mathsf{vr}$.

A plan's randomness gives the order of inputs and outputs, the wallet's string $r$, the fillers, $\theta_g$, $\alpha_g$ and the throwaway keys. It hashes all the host's inputs except the chain, so a wiped host that is given the same ones makes the same plan. Each $\alpha_g$ also reads $g$ and $\mathsf{vk}$. The intent holds everything else that the txid reads. It also holds the key names and values of transparent coins, the signers and their firmware ids, any root that a retry must extend, and whether the plan is *lent* to another prover. A lent plan needs a real input and holds no $\mathsf{ask}$.

The host sets $R=\max(t,\min(C,2))$, puts signer $i$ in group $i-1$, and takes $\mathsf{vk}=0$ from group $R$ on. For a group below $R$ that takes no seat, and for group 0 of a signed deposit, it makes the approval proof itself while planning, under a throwaway key. That proof's randomness hashes the host key, type, build, txid, $g$, $\alpha$ and key. Requests and addresses have one encoding each. In transit a request is padded to a length fixed by $n$ and the transparent part, as if the account had 16 members.

A dummy's seed $s$ hashes the plan, the input's position and a counter, which takes the first of $2^{31}$ values that makes the nullifiers distinct and not yet inserted. A group proof's randomness hashes the type, build, fresh bytes, statement and all witnesses but $\mathsf{ke}$. Before each proof, the host rehashes $\mathsf{hist}$ against the header of its own chain and tests the relation. Afterwards it runs Check.

A *release* is a bundle sent out with its stubs and bodies. The host needs all the approval proofs to release. It must either hold them, or hold the devices' and run the build that made the plan, which can remake its own throwaway ones exactly. It releases nothing if, at the tip of the chain, a real input's nullifier has been inserted or a transparent input spent. If it already holds a release, it sends that one again.

**Founding a shared account.** The danger here is that a host shows different members different policies, or a lower threshold than they meant. Each member contributes a key leaf and a 32-byte share. These entries, with the account's name and $t$, form the *roster*, and $\mathsf{vr}$ is its hash. Each member stores the roster where no host can write.

Each device then writes its own entry in, at a seat below $N$, and shows a 32-byte digest of $\mathsf{kd}$ and the stored bytes. All the members compare this digest on their screens, check the name, $t$ and $N$, and check that their seats differ. On approval the device gives out a tag, derived from its seed, the name and the digest. It shows no address unless it is given the tag for the digest that it recomputes. Hosts test the members' keys against the leaves. Theorem S7.1 says what this achieves.

In Approve, a member's device rebuilds its own leaf and share, computes $\mathsf{vr}$ from the roster, and requires $\mathsf{id}=0$ and a real input. So a false roster can move only notes that already belong to it.

### The default wallet

Validators treat memo parts as opaque, so this section is outside consensus. Its aim is that a seed and the chain should be enough to find everything received and sent. Number the outputs by $J=2g+j$. Part $J>0$ tells a payee about its note, and part 0 tells the payer about the change and what was paid.

We write $`G_{\cdot}`$ for $G$ with a separate role for each use. Every role but that of $\mathsf{og}$ reads $\mathsf{par}$, an 8-byte digest of $\mathsf{pid}$ and the wallet format's name. A payee's part takes $\mathsf{par}$ from the address, an input's keys take it from the input's own format, and all else takes it from the request. A note's value and the amount $w$ each have only 51 bits, and the wallet writes them in 7 bytes, both in memo parts and in deriving the change's $\mathsf{rcm}$.

**Addresses.** The viewing root $\mathsf{vr}$ gives a key $\mathsf{ok}$ for change, a key $\mathsf{og}$ for outgoing parts, the host key, and eight ML-KEM key pairs $`(\mathsf{dk}_i,\mathsf{ek}_i)`$. An address starts from 16 random bytes, its *locator* $\mathsf{lb}$, which gives $`(\beta,\mathsf{nk},\mathsf{sa},i)=G_{\cdot}(\mathsf{vr},\mathsf{lb})`$. The payer gets the *address string* $`(\mathsf{par},\mathsf{pk},\mathsf{ek}_i,\mathsf{lb},\mathsf{sa})`$, which has 1.7 kB with ML-KEM-1024. Screens show its 32-byte *fingerprint*.

**A payee's part.** Let $r$ be 16 bytes of the plan's randomness. The payer encapsulates to $\mathsf{ek}$ with randomness $`G_{\cdot}(\mathsf{og},\text{string},r,J)`$, which gives a ciphertext $\mathsf{ct}$ and a key $\kappa'$. Many addresses share one KEM key, so we bind the part's key $\kappa$ to the ciphertext and the whole string:

```math
\mathsf{he}=[H_{\mathsf{en}}(\mathsf{ek})]_{32},\quad\gamma=H_{\mathsf{en}}(\mathsf{sa},\mathsf{ct},\mathsf{he},\mathsf{pk},\mathsf{lb}),\quad\kappa=[G_{\cdot}(\kappa',\gamma)]_{32}.
```

The note has $`\mathsf{rcm}=[H_{\mathsf{ch}}(\kappa\Vert\psi,\mu;J)]_{32}`$. A filler encapsulates to a throwaway key.

**The change's part** holds a 58-byte *send record* for each other output: 7 bytes for its value and whether it is a filler, then the payee's fingerprint and 19 bytes of text. The change has $`(\beta,\mathsf{nk})=G_{\cdot}(\mathsf{vr},r)`$ and $`\mathsf{rcm}=[H_{\mathsf{ch}}(\mathsf{ok},H_{\mathsf{en}}(r,w,\text{masked records});0)]_{32}`$.

The parts have these fields, in order.

| Part | Field | Masked by XOR with |
| --- | --- | --- |
| $J>0$ | The value and 24 bytes of text | $`[H_{\mathsf{pd}}(\kappa\Vert\psi;J)]_{31}`$ |
| | $\mathsf{ct}$ | nothing |
| | $\mathsf{lb}\Vert 0^3$ | $`[G_{\cdot}(\kappa',\mathsf{he},\psi,J)]_{19}`$ |
| 0 | The send records | $`G_{\cdot}(\mathsf{vr},r)`$ |
| | $w\Vert 0^9$ | $`[H_{\mathsf{pd}}(\mathsf{ok},\psi\Vert r;0)]_{16}`$ |
| | $r$ | nothing |

A mint has no memo part. It pays a handle $(\mathsf{ow},r)$ of the fifth solo account or of a shared account. There $r$ has 12 bytes, and the note's keys are $`G_{\cdot}(\mathsf{vr},r)`$.

**Scan** tries each part of exactly the right length as change, or under each of the eight KEM keys. Decapsulating unmasks the locator, from which the wallet rebuilds the address string, and so $\kappa$ and the value. It tests the zero bytes, that $\mathsf{lb}$ gives this key's $i$, the value's range and $\mathsf{cm}$. A restore scans all accounts under every released format. [S7](logged-ledger-theorems-pruning.md) defines fingerprints and the test of a send record against an address. [A variant](approval-count-bounds.md) widens $\mathsf{lb}$ and $r$ to 30 bytes.

The word $\mathsf{sa}$ appears in just one address string, and that gives two levels of disclosure. In the sketch of Theorem B, someone who holds $`\mathsf{dk}_i`$ learns which payments used that key, and their locators. They learn the value and text only if they also know the string. The other fields would not be enough for this, because $\mathsf{pk}$ is seen by anyone who proves a spend from the address or is shown one payment to it (Proposition S8.3).

**Defaults.** The anchor $\ell$ is chosen last, 10 blocks below the tip. For $`\ell_{\mathrm{max}}`$, the anchor at planning time is rounded down to a multiple of 1,024, and 2,048 is added. The fee and its cap depend on $n$ and the bytes. There is no expiry unless transparent inputs are signed. Inputs lie at least 10 blocks deep. Except in retries, restores and *sweeps*, which gather its notes into one, the wallet passes over notes that appear in a release that it holds, or has checked in the relay pool.

### Relay

These rules too are outside consensus. A relay tests rules 1–6 and the transparent inputs, on its own tables. It runs Check on the bodies, with one $\mathsf{rk}$ for a group and its approval proof, or opens the heads, and it tests Tie. It refuses cores without their memo parts, anything that the caps would bar from a block that also holds a top, and anything larger than half the byte cap. A payer may make a block proof for its own payment, but only on the user's word, and relays pool such payments apart.

A miner tests its template as it would a block, and splits a long ring over several block proofs. It should also fetch the bodies of the oldest and the best-paying groups that its template omits.

A relay carries a whole upload for a fee that is paid only if the payment is mined, so these rules do not resist a flood. They also price a payment by its bytes alone, although one that brings its own block proof uses up scarcer places under the caps. [Our relay policy](../wallets/pool-relay-flooding.md) takes up both problems. With its rules on those places switched off, such payments [hold honest ones back](../../code/systems/logged-ledger-theorems-pruning/starvation.sh) in both stages, and in one test a block takes 22 of 75 honest payments in place of all. Neither the policy nor these rules broadcast merge proofs. The policy only pulls them, between peers who have agreed to that.

An honest merger follows a fixed rule, to limit what its tree shows. At each tick of its own clock it takes all the gossiped bundles, or a subset drawn beforehand with secret randomness, and sorts them by fee band, wtxid and $g$. Two cut copies of one top can be united slot by slot with no proof, taking equal bundles once, if rules 2–5 and 9 still hold.

### Upgrades and the two stages

**What an upgrade may change.** A new branch takes a new name, and may change the timing, proof types, block proofs, merge proofs, caps, prices and subsidy. It may never change the choices made at genesis, the constants marked (L), conditions 1–5, the approval proof's relation, Tie, the test that two proofs share $\mathsf{rk}$, the formats of state, Scan or mints that are not yet appended. The tests made by rules 1–10 and by devices stay as they are, on the new branch's constants. It must also keep these limits.

- The note tree's depth never falls, and $d_H\le 31$. Our quantum figures take 25.
- A bundle with $n=31$, which 16 signers need, fits in a block beside a full list of mints.
- The room is below $2^{15}$, and $\mathsf{price}>0$, $`1\le R^{*}\le 16`$ and $\mathsf{life}\le 2^{15}$.
- Every epoch tree is small enough for the types' lists of subroots and for a dummy's $2^{31}$ tries.
- There are at most $2^{46}$ slots, groups, approval proofs and items in all.

A branch that moves the ends of epochs, $\mathsf{lag}$, $\mathsf{life}$, the depth or the room, or changes the kinds of leaf in the note tree, follows Lemma [S6.4(b)](logged-ledger-theorems-pruning.md). That lemma says whose rule closes an epoch and whose rule prunes, and Part 3 of [the hypotheses](logged-design-premises.md) has the details.

**Crossing an upgrade.** Starting heights rise and are the same on all forks. Firmware lists only announced branches. When a start is announced, validators discard their verdicts on all blocks from the one before it. A header reads anchor $h+1$ under the rules of block $h+1$. Validators keep the earlier tables, and the states of $\mathsf{zid}$, for $\delta$ blocks past the start.

Unmined bundles, approval proofs and covers of the old branch become invalid, though a reorganization below the start revives them. So hosts plan and release on the next block's branch, and by a rule of their own ask for no approval in its last 20 blocks. At twelve per second, that delays about 18,000 payments. A date that is set late therefore needs 20 blocks' notice beyond the undo depth, a margin that [our extended validator](validator-further-theorems.md) does not test.

A user who approves again a payment that the upgrade made invalid risks paying twice. The retry can share an input note with every earlier try, or follow the general rule for paying once (Appendix C), whose theorem asks that the upgrade keep the timing and have its date fixed in advance. For that the host must be told an *anchor bound*, a height no lower than any anchor at which an earlier try was planned, proved or sent. It then waits until every such try with the default $`\ell_{\mathrm{max}}`$ has expired, and shows the send records on chain. The bound is kept off the disk, and lapses at the next approval.

Our prototype has a third way, for a solo account whose plan is neither lent nor seen by others. All the earlier approvals must precede the upgrade, with a true anchor bound more than ten blocks below it. The host scans up to the root at the upgrade, shows the send records found, and proves only on roots that extend it. Whether this stops a second payment is open (S7).

**What the theorems cover.** Theorem A holds across upgrades whose rules were fixed before genesis and that keep the timing, depth, room and kinds of leaf, on this design's own proof types and block proofs (S6.4(a)). The switch is such an upgrade. The bound takes the worst type ever admitted. A date may be set after genesis if it is announced in time and never moved. The sketch of Theorem B covers the same upgrades with dates set before genesis, and [a further sketch](../zero-knowledge/privacy-theorem-last-step.md) treats later dates.

Going past year 80 needs an upgrade under S6.4(b). For such upgrades, on a schedule whose dates are fixed in advance, [Lean proves](../../lean/systems/logged-ledger-theorems) that pruning stays correct (`branch_pruned`, `branch_trail`), and bounds supply integrity under the hypotheses of Theorem A-L (`branch_spec`). To read that bound for the design takes the five further conditions listed with that theorem. Going past year 40 needs new proof types, and no theorem covers those. The same goes for other block proofs or weights, rules devised after genesis, and rules that read the upgrade word or add kinds of account or ways to spend.

**The first stage** runs from block 0, and all its branches carry two additions for the quantum analysis. The first is $`\mathsf{zid}_{\ell}`$, a 32-byte digest of two $G'$ chains with 40-byte links. One chain runs over all the leaves below anchor $\ell$, with their positions, and the other over $`T_0,\ldots,T_{e-1}`$. It is hashed into $\mathsf{nx}$, and headers hold it as rule 10 says.

The second is condition 6. Since $\mathsf{zid}$ fixes the history, we can call a group *false* if no key decrypts its ports to a witness that is valid for that history, and this definition needs no extractor. The three new ports follow $B'$ in $\chi_1$. The key $\mathsf{ke}$ and the nonce $\nu$ are 32 random bytes each, and $\mathsf{ke}$ lies at a fixed entry of the prover's committed table, which linear equations tie to condition 6 and no other constraint reads. The proof's last response carries a masked combination of that entry. On the challenges that honest provers answer it shows nothing of the key, but it lets the quantum reduction read the key ([S9](logged-ledger-theorems-stages.md)). The encrypted string has a fixed width, with $s=\mathsf{mk}$ for real inputs. Validators also record the last state of each block proof's transcript.

The switch turns merge proofs on and drops both additions. No later branch turns merge proofs off.

## Appendix B. The prototype, measurements and tests

[Our prototype](../../code/systems/logged-design) has a ledger, wallet, host, merger, miner and *reference device* in Python, over C++ libraries for all four proofs at full size. It also has a transparent pool, firmware for an emulated device and a second validator. Its format departs from Appendix A in a few places, which the last section of this appendix lists.

### Sizes and times

Times are for one core of a Xeon 8488C with the AVX-512 and GFNI instructions, and are medians.

| Proof | Size, kB | Proving, s | Check, ms |
| --- | --- | --- | --- |
| Group proof, $K=128$ (to year 10) | 124.6 | 0.26 | 1.5 |
| Group proof, $K=256$ (to year 20) | 155.3 | 0.37 | 2.0 |
| Group proof, $K=512$ (to year 40) | 216.6 | 0.51 | 2.8 |
| Approval proof, on a host | 30.4 | 0.004 | 0.26 |
| Merge proof, four slots | 232 | 0.18 | 2.4 |
| Merge proof, one slot | 109 | 0.1 | 0.8 |

An upload is a group proof, an approval proof and the bundle. The [group proof's sizes](../../code/systems/logged-design/chain/payment/test_M.out) are for the second stage and $p=1$. The first stage adds 1.4 kB to the proof, and $p=0$ takes 128 bytes off it. The times are for the second stage too, and the first stage's group proofs take 0.27, 0.33 and 0.51 s. [The proving time](../../code/systems/logged-design/chain/times.sh) varies by a factor of 1.5 to 4 from run to run, with the luck of the grinding, and leaves out building Merkle paths. The prover takes 166, 225 and 343 MB of memory. These runs use a synthetic history with 38 subroots per epoch, which is what full blocks of reference payments make, although an epoch can hold 342. On a processor with only AVX2, our build emulates the wider instructions, and a group proof [takes](../../code/systems/logged-design/chain/times_avx2.out) 3, 5 and 9 s to make and about 30 ms to check, and a four-slot merge proof 3 s and 60 ms. [The flat design's prover](flat-ledger-theorems.md), which has kernels written for AVX2, makes a proof of the same kind in 1.1–1.6 s.

The next table is for [whole blocks](../../code/systems/logged-design/chain/run_times.out) of reference payments, proved on four cores and validated on one. In the second stage one merger makes the whole tree. Sizes are from the fit of the main text, since single block proofs vary by about 0.3 kB.

| Payments in the block | Stage | 1 | 16 | 75 | 910 |
| --- | --- | --- | --- | --- | --- |
| Block proof, kB | First | 25 | 44 | 58 | 90 |
| | Second | 22 | 23 | 25 | 38 |
| On-chain bytes per payment | First | 26,300 | 3,602 | 1,615 | 946 |
| | Second | 23,100 | 2,380 | 1,230 | 902 |
| Block proving, core-seconds | First | 0.46 | 4.0 | 8.2 | 42 |
| | Second | 0.30 | 0.36 | 0.51 | 4.1 |
| Building the tree, core-seconds | Second | – | 1.1 | 5.6 | 78 |
| Validation, ms per payment | First | 9.4 | 1.2 | 0.66 | 0.54 |
| | Second | 3.9 | 0.93 | 0.75 | 0.67 |

So merging shortens the block proof at each of these sizes, but in a full block the bundles and their stubs dominate. The on-chain bytes leave out headers and memos. They include 9 bytes for the average cost of the second nullifiers that a bundle shows when $p=1$. Validation is timed with warm caches and nearly empty nullifier sets.

We also [ran the second stage](../../code/systems/logged-design/chain/traffic.py) at twelve payments per simulated second, with fresh proofs and no network latency. It mined 6,970 payments in eight blocks, at 907 bytes each apart from those 9. A miner who held no bodies received 0.8 Mbit per second, against 18 with them. Merging and block proving were off the clock, so this run measures bytes and not the rate that miners can keep up, which Appendix C takes up.

### The device in emulation

Our firmware implements Approve on an emulated Cortex-M4, for $n\le 8$ and $t\le 4$. It uses 116 kB of flash and [45 kB of RAM](../../code/signing/shorter-device-replies/run_chain.out), stack included. It [takes](../../code/systems/logged-design/chain/run_device.out) 181 million cycles for the reference payment, and 209 million for eight actions. That includes Approve's tests and some self-tests, and computing the proof twice as a guard against faults.

The same runs show what the free order buys. Approving before, during or after the host's proving gives the same bytes, and a 2-of-3 payment was proved between its two approvals. One approval with a distant $`\ell_{\mathrm{max}}`$ served nine proofs, across three epochs, a change of capacity and two fee increases.

Computing the proof twice detects a fault that hits one of the two computations, but not the same fault hitting both. Because the device's reply is determined by the request, an attacker can send the same request twice. If the same bit of the txid flips in both computations of the second reply, after the prover's randomness has been derived, the two replies open one table at different columns. On the host's prover, this [exposed the spending key](../../code/systems/logged-design/chain/approval/reuse.cpp) in 997 of 1,000 trials. [In emulation](../../code/systems/logged-design/chain/device_faults.py), a single register bit flipped at the same point of both computations, chosen at random, recovered the key in 17 of 200 runs. A single fault never did, in 200 runs, and neither did skipping one prover instruction at every execution, in 1,000. Skipped in the same way, 166 of Approve's 10,120 instructions made the screen show a different txid. After the press, the device refused in 154 of those cases, sent another reply in eleven and the honest reply in one. The firmware also uses its keys in computations before the user approves, so a person holding the device can probe or disturb those computations without a button press.

### Tests of the circuits

Theorem A assumes that the circuits are correct. [S2–S4](logged-ledger-theorems-soundness.md) prove this for constraints of a stated form, and what remains is a list of finite facts about the circuits' tables. [Programs check many of them](../../code/systems/logged-ledger-theorems-soundness) on the prototype's own tables. For example, the constraints of a group proof fix every bit that they read, once the witness is given, and the maps of AES are those of FIPS 197. The equations of a merge proof's slot match Check one by one, on one record of each kind. That a group proof's equations are those of conditions 1–6 is tested by comparing its verdicts with the relation's, and in the first stage [the validator in Lean](lean-validator-trust.md) looks in the tables for the equations of conditions 1–5, and [the extended validator](validator-further-theorems.md) for those of condition 6 too. For block proofs, Lemma S4.2 constructs constraints that express Check, Tie and the opening of heads. The prototype's [constraints hold](../../code/systems/logged-design/chain/seal/test_items.out) exactly when Check and Tie accept, on 762 real groups of which 216 are false, and [likewise](../../code/systems/logged-design/chain/seal/test_tops.out) for heads and tops.

We also attack the proofs directly. None of the false statements in our tests was accepted. The group proof has 97 families of constraints, or 108 in the first stage. For each of them, at a capacity of 64 epochs, [we broke that family alone](../../code/systems/logged-design/chain/payment/test_families.cpp) and forced the prover to go on. Check refused every such proof, and accepted it once the family was left out. We also [flipped a bit in every byte](../../code/systems/logged-design/chain/flips.py) of a release in each stage and of a merged object, 560,000 in all, and relays refused every one. [Provers that fail a single test of Check](../../code/systems/logged-design/chain/forged.out), 84 in all, were refused in every slot and, for group and approval proofs, in block proofs. So were 464 blocks that moved honest proofs or forced false ones. Block proofs pass [like tests](../../code/systems/logged-design/chain/seal/test.out), with about 7,800 alterations and 76 proofs forced on false items.

A group proof's Check reads neither the txid nor $\mathsf{zid}$, so it still passes if a test alters them in a given statement. They are bound elsewhere. Validators compute the txid from the core, the core and $\mathsf{zid}$ are hashed into $\mathsf{nx}$, and the approval proof reads the txid.

Soundness errors are too small to test, so we compute them. Given correct constraints, the block proof's error is $2^{-133}$ per query on all 105 shapes (S4). [A script](../../code/systems/logged-design/seal-shapes/certify.py) checks this shape by shape, taking the formulas for the rounds' errors as given.

We prove that the group proof's masks hide its witness on *plain* challenges, meaning all but a rare few that the prover recognizes and skips (S2). The tests of the implementation are narrower than that theorem. At every capacity, no constraint reads a masked entry. At a capacity of 64, [the masks of the random-modulus test](../../code/systems/logged-design/chain/payment/test_rank.cpp) have full rank on one plain string of challenges and fall short on one that is not plain, and [simulated proofs](../../code/systems/logged-design/chain/payment/test_simulator.cpp) pass under programmed challenges. The approval proof's two families of masks pass [a like test of rank](../../code/systems/logged-design/chain/approval/rank.cpp), with fewer columns. Each rank is for one family of masks taken alone, so these tests would miss a leak that shows only in the joint view, or only on other challenges.

### Symbolic models

We also ran the rules at toy sizes, with ideal hashes and proofs, against random and scripted attackers. These models test the design and not its exact wording, and [their README](../../code/systems/logged-design/README.md) says what each one leaves aside.

[A model of the ledger](../../code/systems/logged-design/ledger-model), with up to seven actions per bundle, found nothing that contradicts Theorem A in 1,600 runs. We tested whether it would notice a flaw by deleting 318 rules one at a time. Random runs, at most 12 each, tried 314 of the deletions, of which 167 caused a loss and 38 tripped a check. Under aimed attacks, 40 more led to a loss and 25 to a tripped check. [Each of the remaining 48 has a reason](../../code/systems/logged-design/ledger-model/aimed_kept.txt). Of these, 24 fall if the rules that back them up are also deleted. Another three fix a form that no guarantee requires, namely an odd $\mathsf{tm}$, an empty $\mathsf{acc}$ at the start of the ring, and the label and value of a void slot.

[A second model](../../code/systems/logged-design/game-model) plays the games for the ledger, founding and paying once. It met no violation of safety in 2,600 runs. It found faults in founding as soon as members ignored the name, $t$ or $N$ on their screens, and none when they compared everything. Including its privacy games, it has 369 rules. If the rules are deleted one at a time, 286 of them fall to an attacker, six of those only to a check that restates the rule. [The others each have a reason](../../code/systems/logged-design/game-model/deletions_kept.txt). Most are backed by a second rule, serve only to bound work, or fall in the first model or the prototype's tests. We argue that no event of these games needs the maturity of transparent coins, the host's habit of skipping notes that a held plan uses, or the device's tests that an input's keys come from $\mathsf{vr}$ and that a deposit is in group 0.

[A model of privacy](../../code/systems/logged-design/privacy-model) runs the real and simulated views of Theorem B side by side, in both stages and with up to four groups per bundle. They matched on all 1,610 scripts with sound proofs. When any one of the leak's 36 items was left out, the views differed or the simulator stopped. Of 79 other changes to wallet, rules, functionality and halting events, 55 made the views differ or a halting event occur under sound proofs, five of them only after a lucky guess. Most of the rest drop a hash input backed up by another. Four wallet rules, we argue, have no bearing on privacy there, namely the throwaway account of a deposit, withholding throwaway keys from a borrower, $\mathsf{he}$ in a part's key and pad, and Scan's test of a part's length.

### Lean

[Lean checks](../../lean/systems/logged-ledger-theorems) the implications behind the 120 and 111 bits for supply integrity (`stage1_tied`, `both_tied`). Their hypotheses include correct circuits, and that the collision finders built from the given attacker succeed no more often than the cost of a collision allows. They count queries and the earlier answers that queries quote, but neither running time nor hash calls, for example those behind approvals and the openings that the attacker outputs.

The decoders that read witnesses out of proofs are parameters, and with a bad one the assumed bound on collisions can fail although no collision is found. Hence [two further theorems](../../lean/systems/logged-design-premises) fix them to read given cells and to read witnesses by given forms of degree at most 4, which we take from the circuits (`stage1_read`, `both_read`). At both figures, a toy with exactly uniform challenges and without the real circuits or parsers satisfies the hypotheses and mines a payment (`paid_120`, and `paid_111` under one merge proof of one slot; `paid_read_120` and `paid_read_111` with the decoders fixed). Theorem A-L in Part 2 of [the hypotheses](logged-design-premises.md) gives the statement and all its conditions.

We also wrote validators for the first stage in Lean itself, with [a reduction for supply integrity](lean-supply-reduction.md), [a theorem that adds the device and payer](lean-validator-trust.md) and [further theorems](validator-further-theorems.md). These are reductions for the prototype's byte format, and their figures in bits also assume the cost of collisions.

### The prototype's format, validators and wallets

Before memos, the prototype's payments take the on-chain bytes of Appendix A's format. It departs from that format in five ways. It uses the [30-byte locators and plan strings](approval-count-bounds.md), names branches differently, and charges more things to the checking time. It burns $`\mathsf{floor}_0`$ for a coinbase's coins as well as its mints, past the first. And it takes its schedule of branches at genesis, with one timing and one $R^{*}$ for all.

**Branches named by digest.** Two rival branches with one name accept each other's approval proofs. So the prototype chooses, at genesis, to name a branch by the whole 32-byte digest of its record. Txids, proof types, block proofs, header hashes and screens read that name at no cost on chain. In [a test](../../code/systems/logged-design/chain/rivals.py), six rival branches all accepted one approval proof when names were numbers, and none did when names were digests.

We expect Theorems A and B and the quantum bound to keep their figures with these names, on ideal oracles. In sketch, the validators' records and tables are hashed first, which gives fewer than $2^{32}$ digests. A later query must hit one of them to make a rival record or table, which adds $T\cdot 2^{-224}$ to the classical bounds. The assumption that a name has one set of rules becomes narrower, but it stays. Validators and firmware must take every rule from the record, and a record holds constants and tables, not code. So rivals that differ only in code still share approval proofs, as forks of one branch do.

**Transparent coins** follow [S6](logged-ledger-theorems-pruning.md). Proposition S6.7 shows from collision resistance that no coin is made or taken twice, and bounds the theft of coins. For lost or frozen coins S6 has a conjecture. Coins move only inside bundles, and so only while the shielded pool takes bundles. A deposit is authorized by one of two *routes*: a signature, or the bundle's own proofs. Both routes link an account's transparent spends, and neither is open to shared accounts. [The sizes](../../code/systems/logged-ledger-theorems-pruning/route_bytes.py) are these.

| | Bytes added | On-chain bytes in a full block |
| --- | --- | --- |
| Withdrawal | 63 | 965–1,009 |
| Deposit by the bundle's own proofs | 278 | 1,180–1,224 |
| Signed deposit | 17,271 | about 18,200 |

The signature is SLH-DSA-SHA2-128f, which FIPS 205 specifies for $2^{64}$ signatures per key. An account has one key and no counter, so Proposition S6.7 takes that limit as an assumption. The proposition also multiplies a forger's advantage by the number of keys. If that advantage is $T/2^{128}$, the term alone [reaches 1/2](../../code/systems/logged-design/losses/losses.out) at 97 bits for $2^{30}$ keys, below the 114 and 111 for theft of notes. The other route, which S6 calls the *ring route*, adds no limit on signatures. But it lies outside Theorem B and the theorem on paying once.

**Checking time.** In blocks that hold bundles, the 8 s cap also charges for signatures, transparent inputs and the closing of an epoch. A close is charged 0.65 µs per nullifier in the first stage and 0.4 in the second, shared equally among 512 blocks. That comes to 0.05–0.08 s per block at twelve payments per second, and under 0.7 s for an epoch that used all its room. [We compute](../../code/systems/logged-design/checking-time/fit.py) that $2^{13}$ stacked groups still fit beside the largest close, at 7.5 s.

| Seconds on one core, at $K=256$ | With GFNI | AVX2 build | Second validator |
| --- | --- | --- | --- |
| Check 910 payments, first stage | 0.49 | 3.1 | 0.95 |
| Check 910 payments, second stage | 0.61 | 12 | 1.5 |
| Close an epoch of 60 million nullifiers, first stage | 15 | 17 | – |
| The same, second stage | 6 | 10 | – |

[The second validator](../../code/systems/logged-design/chain/compare_proofs.sh) checks the proofs with code of its own. In the last two columns, merging costs validators far more than in the first. A block of 910 is charged 0.74 s in the first stage and 0.68 s in the second. So by scaling, a block of such payments at the 8 s cap would take up to 7.2 s with GFNI, 10–18 s in the second validator, and 33–144 s in the AVX2 build. Miners lose too without GFNI. That build [takes](../../code/systems/logged-design/chain/run_times_avx2.out) four times as long to prove a block of 910, and 13 times as long to merge it.

**Tests.** With real proofs, all 1,350 scripted cases [pass](../../code/systems/logged-design/chain/run_real.out). They run on epochs of 16 blocks, nearly all at a capacity of 64. The second validator is a separate C++ implementation of the block rules, whose code for the slots of merge proofs follows the first's. When proofs are assumed to pass, its verdicts match the first validator's on 50,380 blocks, about 63% of which are refusals. When it also checks the proofs, it matches on 6,550 blocks with real proofs, about half of them refusals. We measured what the tests miss by altering the source at one place per trial. They let through 10 of 322 changes to the validator, 25 of 188 to the rules of the second validator, none of 52 to its proof checks, and 19 of 195 to the host, device and wallet. For each of these, we argue from the source that it changes no verdict ([first validator and wallet](../../code/systems/logged-design/chain/mutants_kept.txt), [second validator](../../code/systems/logged-design/chain/validator/mutants_kept.txt)).

Both validators trust the branch record. They take the group proofs' tables, with the copy of $M$ in them, on the digest that it holds. So whoever writes the record answers for $M$, for conditions 1–6 and for enough room, and [the extended validator](validator-further-theorems.md) tests the last two for itself. The first validator rebuilds the block proof's circuits and the approval proof's table, and compares them with the files. The second tests the files' digests and ranges, and then takes whatever equations they hold.

**What the screens prevent.** The reference device shows the account's name, $t$ and $N$ whenever it founds an account, gives out a key, shows an address or approves, and in founding it shows the seat. It refuses a request that leaves a payee's send record blank, or has $\alpha=0$. With these protections removed, [three attacks](../../code/systems/logged-design/chain/suite_founding.py) succeed.

- Two members spend from an account that was founded at $t=2$, under a name that meant 3 of 4.
- Two members who share one seed, and so one seat, lose the funds.
- After a payment with a blank send record, a wiped host pays again, even with a true anchor bound and after the full wait.

The screens help only if they are read. Each theft is refused when a scripted user reads them, and mined otherwise. Likewise, only the user stops a fee cap as large as the change, which loses that note, or a withdrawal to a route that the branch does not admit, which freezes the coin until an upgrade.

The firmware covers Approve alone, for one branch and for payments with no transparent input, so the screens that stop the first two attacks are the reference device's. It shows $t$, $N$, the seat and a digest of the account's name. Of 33 malicious requests it refuses 30 and signs three. One has a blank send record, which it shows. One has a policy with another seat's pad as a leaf, which makes a seat that nobody can fill. One has $\alpha=0$, which links relayed bodies, although the host chooses $\alpha$ in any case. None of the three moves funds without approval or leaks a key.

**Paying once.** A wiped host that is given a true anchor bound waits for earlier tries to expire, and shows past send records before a retry (Appendix C). It [still pays twice](../../code/systems/logged-ledger-theorems-pruning/pay_twice.py) if the user does not say that this is a retry, gives a false or stale bound, or ignores the records. The prototype's host departs from S7 in three ways. It keeps rosters in its own files, it marks old plans where S7 erases them, and it trusts files that it has just loaded.

## Appendix C. Further costs, limits and related work

### More on costs

**Bytes.** The payments of a block share its block proof, so they cost most on a quiet chain. This table extends the main one, from the same sources. In the row with random sizes, payments and blocks arrive at random times.

| On-chain bytes per payment | Recursive, 128 kB variant [81 kB variant] | Flat | First stage | Second stage |
| --- | --- | --- | --- | --- |
| Alone in a block | 107,800 [60,200] | 66,000 | 26,300 | 23,100 |
| In a block of 5 | 21,800 [12,300] | 13,700 | 8,440 | 5,520 |
| Random sizes, 910 on average | 632 [508], past its cap of 500 | 809 | 973 | 900–1,027 |
| A memo adds, with ML-KEM-1024 | 1,920 | 1,648 | 1,702 | 1,702 |
| With that memo, in a full block | 2,487 [2,392] | 2,415 | 2,648 | 2,604–2,732 |
| With that memo, in a block of 75 | 3,705 [3,070] | 3,220 | 3,317 | 2,932–3,055 |

When a payment is alone in its block, our lead over the flat design lies in the block proof, because the smallest block proof of that design is sized for 16 payments and [takes 65 kB](../../code/shared/keccak-block-proof/means.out). Once blocks are full, the memo outweighs every other item and pulls all four columns to within 15% of each other.

The payee's memo part has 1,618 bytes, of which 1,568 are the ciphertext, and the change's part has 90. Their lengths take 3 more, and our figures without memos already count 9 bytes for these fields, which [leaves 1,702](../../code/systems/approval-count-bounds/lengths.py). With ML-KEM-768 a memo adds 1,222 bytes, and with ML-KEM-512 it adds 902. Those sets save the same 480 and 800 bytes in the other columns, and shorten an address by 384 and 768. With the largest memos, a block at the 4 MB cap holds about 1,500 payments, whose block proofs take 174 kB in the first stage.

A Tachyon payment is 6,998 bytes when alone in its block, and 4,314 in a block of 5. With only one input, it comes to 583 bytes in a full block. We pad a payment like that to two inputs, so for us a lone input saves nothing. Tachyon makes memos optional, and its payment flow includes a ciphertext only at first contact. Using ML-KEM-1024, a short memo would add 1.6 kB at first contact and under 0.1 kB on a repeat payment.

**Work.** A relay spends 2.5 ms admitting a reference payment. In the first stage, a full block costs a miner 171 MB. In the second stage, it is 170 MB if the miner does its own merging, 54 MB when it draws on mergers that take four payments apiece, and 1.3 MB when it draws on one merger. [The comparison of our designs](design-premises-and-costs.md) puts these figures, and the ones in Appendix B, next to those of the other designs. Our device proves, but it still uses fewer cycles than the hash-based signers of the recursive and flat designs. That said, the three differ in strength and in their self-tests. On validators, the recursive design is clearly ahead. Other than its work outside the circuit, its validator checks one proof per block. Ours derives the challenges of each payment and spends 0.5–0.6 s on a full block.

**Shared accounts.** A 2-of-$`N`$ payment needs two groups, and so at least three actions. It uploads 373–376 kB, and in a block of 910 it takes 1,230–1,480 bytes before its memo, which has two ciphertexts. A 3-of-5 payment uploads 560–565 kB, takes 430–560 bytes more, and has four ciphertexts. If a signer drops out, everyone must approve a new plan. Keys cannot be reshared. If every copy of the roster is lost, then losing one seed as well loses the funds.

**Scanning.** At ten payments per second, [we compute](../../code/systems/logged-design/scan/scan.py) that a stateless wallet reads 1.7 GB per day if it takes only the columns that it scans, and 2.3 GB if it takes whole blocks. That is about as much as in the flat and recursive designs. Scanning takes five core-minutes per day for each of a seed's five accounts, and about 320 core-hours each for a restore in year ten. A wallet that also validates the chain, as Theorem B asks, reads 2.8 GB per day at twelve per second. At that rate the blocks grow by 1 TB per year, and the sorted nullifiers of the epoch trees by 25 GB.

**Reads of past epochs.** Validators keep only the subroots of a past epoch, so the host must find the reads of condition 2 elsewhere, and Theorem B does not cover asking a server. The host can build each epoch's tree when the epoch closes and cache that epoch's read, of 1.3 kB, for each unspent note, or it can keep the nullifiers back to its oldest note's birth. The trees' nodes would add 33 GB per year. With no nodes kept, a read rebuilds the tree under one subroot. From the measured time to close an epoch, [we estimate](../../code/systems/logged-design/scan/past_reads.py) 0.17 s for that, and up to 85 s for the 512 reads at $K=256$. Keeping the nodes from height 8 up takes 0.13 GB per year and brings those reads to about 0.04 s. The bound on freezing takes a prover who has the whole chain. If no archive keeps an epoch's nullifiers, every older note whose owner lacks that read is frozen.

### How the bounds depend on the assumptions

The main text takes the oracles as ideal, and collisions on our wide hashes to cost $2^{240}$. The table varies both. Each entry gives $\log_2T$ where the bound of Theorem A reaches 1/2, and in parentheses where it reaches $2^{-20}$, rounded down. [We compute it](../../code/systems/logged-ledger-theorems-stages/bits/table.py) for classical programs without advice, with the PRF and AES ideal, $2^{30}$ keys, and the proof types up to year 40. The figures for theft cover freezing too, which in the first stage's column needs the next block to come before the switch as well.

| Cost of a collision | Oracles | First stage, supply | First stage, theft | Second stage, both | Solo victim chosen adaptively | Flat design, supply |
| --- | --- | --- | --- | --- | --- | --- |
| $2^{228}$ | Ideal | 114 (104) | 108 (98) | 105 (95) | 90 (75) | 114 (104) |
| | BLAKE2b | 113 (103) | 107 (97) | 104 (94) | 89 (75) | 113 (103) |
| $2^{240}$ | Ideal | **120** (106) | **114** (104) | **111** (101) | **94** (75) | 120 (106) |
| | BLAKE2b | 119 (104) | 113 (103) | 110 (100) | 94 (75) | 119 (104) |
| Generic for each width | Ideal | 124 (106) | 119 (104) | 116 (104) | 94 (75) | 122 (106) |
| | BLAKE2b | 122 (104) | 118 (104) | 115 (104) | 94 (75) | 121 (104) |

**Collisions.** Rewinding squares the attacker's work, so the twelve bits from $2^{228}$ to $2^{240}$ buy six bits of supply integrity. The lower cost is all that [the flat design's original parameters](flat-design.md) need, and the higher is the generic cost for a 60-byte digest. The last two rows rely on the full claim of [TurboSHAKE's designers](https://eprint.iacr.org/2023/342), which gives $2^{240}$, $2^{248}$ and $2^{255.5}$ for 60, 62 and 64 bytes. The figures lean on those costs in full, since we bound each collision finder's success by its expected time divided by the cost.

The first stage's supply column uses a cheaper extractor, which serves chains with no merges (Lemma [S9.2](logged-ledger-theorems-stages.md), after Theorem 2 of [our ledger with no oracle in any circuit](ledger-theorem-no-oracle.md)). In the rows at $2^{240}$, the extractor for merges would give three bits less. The last column applies the cheaper one to [the flat design's set A](flat-parameter-set.md), with its 287 kB uploads, under that page's hypotheses and counting one type of block proof. Note commitments are compared inside rewound witnesses, so their width matters too. Ours have 62 bytes and that design's 61, which is the difference between 124 and 122.

**Oracles.** The BLAKE2b rows build the oracles from the chains of calls in Appendix A. They follow [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) in modeling BLAKE2b's block cipher as *weakly ideal*, or random apart from one known symmetry, which is still a heuristic. By Theorem [S5.2](logged-ledger-theorems-soundness.md), each rerun of the attacker then takes four times as long, because it includes two simulators, and for $T\le 2^{124}$ the bound grows by $2^{-69}$. This needs the cipher to be independent of $H$ and called as Appendix A says, with every call counted in $T$. The theorem carries over the probabilities of events that one run decides, but not statements about extraction.

**Victims.** Each key adds $2^{-119}$ to the bound on theft. So with no limit on the number of keys, the figures for theft at $2^{-20}$ are at most 98. A victim who is chosen adaptively must be guessed, which multiplies nearly all of the bound by the number of keys. For a shared account we must also guess which members stay honest. Among $2^{26}$ accounts that each need 9 of 16 members, that leaves 84 bits, and nothing at $2^{-20}$. The flat design does better here, since the number of keys multiplies only its signature's term.

**Honest work** counts in $T$. [We estimate it](../../code/systems/approval-count-bounds/honest_work.py) at $2^{68}$ on a full chain, without mining or wallets' scans. So [the bound on theft starts](../../code/systems/approval-count-bounds/tables.py) near $2^{-57}$ before the attacker does anything, and near $2^{-27}$ for solo victims chosen adaptively. The scans of a billion accounts would add $2^{78}$ over forty years of full blocks, and $2^{83}$ on a chain filled to its caps. That raises the first to $2^{-47}$ or more, and takes the second past $2^{-20}$, unless we use [a form of the bound that counts the proofs' queries apart from other work](approval-count-bounds.md).

**Lost outputs.** The table leaves out the KEM's decryption failures, which matter only for lost outputs. Let $\mathsf{cor}$ be the failure rate of the worst wallet format ever released. For solo accounts the term is $`2^{33}T\,\mathsf{cor}`$, a union bound over $T$ encapsulations to each of the eight keys of $2^{30}$ pairs of an account and a wallet format. The last member to contribute to a roster can also search over the shared account's keys, so there the term is $T^2\mathsf{cor}$. We take the failure rates from FIPS 203, where they are heuristic estimates ([Barbosa et al.](https://eprint.iacr.org/2025/1562)).

| | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
| --- | --- | --- | --- |
| Failure rate | $2^{-138.8}$ | $2^{-164.8}$ | $2^{-174.8}$ |
| Bits from this term alone, solo accounts | 104.8 | 130.8 | 140.8 |
| The same, with shared accounts | 68.9 | 81.9 | 86.9 |

So this term decides what we can prove about lost outputs if there are shared accounts, or if wallets use ML-KEM-512. Honest work counts here too. With shared accounts, a full chain alone [puts the term](../../code/systems/approval-count-bounds/tables.out) at $2^{-2.8}$, $2^{-28.8}$ and $2^{-38.8}$ for the three sets. The scans of $2^{78}$ steps make it vacuous for ML-KEM-512 and [raise the other two](../../code/systems/logged-design/losses/losses.out) to $2^{-8.8}$ and $2^{-18.8}$. At $2^{83}$ only ML-KEM-1024 keeps a bound, of $2^{-8.8}$. [A form of the term](logged-ledger-theorems.md#9-figures-and-prototype) that counts only the queries for KEM keys and encapsulations avoids this, and starts at $2^{-65.8}$, $2^{-91.8}$ and $2^{-101.8}$.

### The proof systems

All four proofs commit to Reed–Solomon codewords over binary fields, with 128-bit challenges apart from some shorter multipliers. A proof's size depends on how many columns it must open, and so on how sharply we can bound the probability that a false table passes. We size them by bounds that these notes prove.

- Group proofs use the [random-modulus test](../short-proofs/random-modulus-rows.md).
- Merge proofs use the [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), inside [our construction for merging and cutting](../recursion/merging-cutting-proofs.md).
- Block proofs adapt [the flat design's](../short-proofs/flat-block-proof.md), and rest on [our multilevel openings](../short-proofs/multilevel-reed-solomon-rows.md), the [projected-quotient test](../short-proofs/projected-quotient-testing.md) and [a level-by-level analysis of folding](../short-proofs/folded-tower-openings.md).
- Approval proofs use the count in Lemma [S3.1](logged-ledger-theorems-soundness.md), which sharpens the union bound in Theorem 1 of [Feneuil and Rivain](https://eprint.iacr.org/2025/1085). [Note 000005](../../../000005-pq-voprf/writeup/app/nizk.tex) has a count that is sharper still.

What would the design cost on published bounds alone? We [compute sizes](../../code/systems/logged-ledger-theorems-stages/coding-bounds/totals.py) for a variant on paper, with six digests per stub. With the bounds of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), or of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), uploads about double.

With the proximity gap of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) at half the code's distance (their Theorem 4.1), an upload grows from 186 kB to about 520, and a lone payment from 23–26 kB to over 100. A merged payment takes 955 bytes in a full block and 2,288 in a block of 75, against 902 and 1,230. Without merging, the latter is 4,097 against 1,615. The second stage's bound loses 1.5 bits, and an approval proof takes 65 kB. These figures take the least sizes for block proofs and leave out condition 6. But a merge proof can still check another, so the construction survives.

### The quantum bound

Theorem [S9.6](logged-ledger-theorems-stages.md) treats a chain in the first stage, and an attacker who queries the oracles in superposition and calls devices classically. It reduces supply integrity to the collision resistance and collapsing of $H$. A hash is collapsing, in the sense of [Unruh](https://eprint.iacr.org/2015/361), if no efficient attacker can tell whether its input was measured once its output has been. That lets a reduction read an opened column and still go on to rerun the attacker. [Chiesa, Ma, Spooner and Zhandry](https://eprint.iacr.org/2021/334) prove Kilian's protocol secure from such a hash by rewinding a quantum prover.

The argument follows Theorem E of [the flat design's quantum reduction](../quantum-proofs/quantum-ledger-reductions-set.md), with Lemmas 16 and 17 of [its main page](../quantum-proofs/quantum-ledger-reductions.md). Lemma S9.3 fits it to our group and block proofs. The running times are estimates, and the extension to theft and freezing is a sketch. It needs circuits that really contain condition 6, which costs 1.4 kB of upload. The reduction is also slow. It searches for the key $\mathsf{ke}$, so it runs for over $2^{129}$ steps however small the attacker is, and it uses quantum-addressable memory.

The theorem gives no number until those properties of $H$ have values. We put in the values for a random function. That is only a convention, since our circuits compute $H$ and no circuit computes a random function. With $2^{44}$ approvals, the bound on supply integrity then reaches 1/2 at $2^{63}$ quantum queries, as [the flat design's](../quantum-proofs/quantum-ledger-reductions.md) does. It reaches $2^{-20}$ at $2^{45}$ queries, and for fewer queries it levels off between $2^{-32}$ and $2^{-31}$.

Classical work counts as the attacker's time, even when it is honest, and no device keeps count of its approvals. With $2^{53}$ approvals, the bound levels off between $2^{-23}$ and $2^{-22}$. With $2^{78}$ steps, our low estimate for the scans of a billion accounts, the figures for supply and theft fall to $2^{54}$ and $2^{53}$ queries. From $2^{78.7}$ steps the bound is vacuous. The flat design's behaves alike. We also sketch [a version that counts hash calls in place of time](approval-count-bounds.md), which is less sensitive to this work.

Lemma 0 of that page sketches why the oracles may be chained from a one-block call that is itself a quantum random oracle. The BLAKE2b rows above are classical. The theorem does not cover victims chosen adaptively, upgrades dated after genesis, founding, paying once, a $\mathsf{pid}$ found by search, or new validators who skip memos and accept covers other than those mined (Proposition [S6.3](logged-ledger-theorems-pruning.md)). It does not bound lost outputs of shared accounts. For solo accounts the figures leave out the KEM's failures, whose term reaches 1/2 at $2^{51}$, $2^{64}$ and $2^{69}$ queries for the three sets.

### What Theorem A asks of people and of the setup

**Reading the screen.** The theorem says that notes move only as devices approved. For that to be what a user meant, they must compare the payee's whole fingerprint with the one that the payee's device showed. They must also read the values, texts, withdrawals, fee cap, last height, branch and account. The device sees no chain, so heights and receipts are the host's word. A mint that is paid to a handle made under another $\mathsf{pid}$ is lost.

**Conforming firmware.** Firmware *conforms* if it serves only the specified calls, as specified, and its firmware id names one deterministic program (number 23 in [the list of hypotheses](logged-design-premises.md)). This must hold of every firmware that ever reads the seed. The prover's randomness is derived from the seed, the request and that id. So two different programs under one id could answer different challenges on the same randomness, which reveals $\mathsf{ask}$. For the same reason, the hash that makes the ids must be collision resistant.

**Genesis.** The matrix $M$ must really come from the oracle. With $M=0$, the value $\mathsf{rk}$ says nothing about $\mathsf{vk}$, and any key could approve for any account. So whoever loads the circuit files must recompute $M$ and compare, as [our validator in Lean](lean-validator-trust.md) does. Whoever makes the choices at genesis could also try many values of $\mathsf{pid}$, which multiplies the term for a bad matrix by the number of tries. If only their work limits that number, then with $2^{30}$ keys the bound on theft gives at most 88 bits.

**Room.** If a branch has too little room for new notes, more mints can fall due than any block may hold. The chain then [halts for good](../../code/systems/logged-design-premises/room_halt.sh). The constants of Appendix A exclude this.

**Freezing and restoring.** The bound on freezing is for payments with a real input, from accounts as in Theorem A(b), whose signers' devices have given out their public keys. A restore needs current firmware and host code that list every wallet format ever released. A shared account needs $t$ seeds whose own entries are in the roster (Proposition [S6.2](logged-ledger-theorems-pruning.md)). A note worth less than the minimum fee cannot be spent alone.

**Later rules.** Rules devised after genesis, which year 40 will need, lie outside Theorems A and B. [A theorem in Lean about an extended validator](validator-further-theorems.md) (`loaded`) goes part of the way. It carries the first stage's reductions for supply integrity and theft to branches that are loaded after genesis, as data for one fixed program. It is for the prototype's format with some added rules. Its bounds take the cost of collisions as a hypothesis, and for theft they keep the advantages against the hash and AES as unbounded terms. It concerns safety only, so a validator that refused everything would satisfy it.

### The transparent pool

The theorems take the transparent pool as an interface, and [S6](logged-ledger-theorems-pruning.md) gives one instance, which our prototype implements. There coins are made only by bundles and coinbases, and collision resistance alone shows that none is made or taken twice (Proposition S6.7(a)). The coins and the shielded pool's balance together grow by at most the subsidy in each block. That is a statement about the public balance of rule 9. It takes Theorem A to show that the notes inside the pool add up to no more.

On one branch, theft of coins from owners whose seeds are fixed in advance as secret has probability at most the bound of Theorem A(b), plus the advantage of forging a signature times the number of keys, for at most $2^{64}$ signatures per key (S6.7(b)). We conjecture that this holds across the upgrades that Theorem A covers, and that the bounds on lost outputs and freezing extend to coins too. Theorem B and the theorem on paying once cover only coins that are spent by signature. A purely transparent payment, with no bundle, lies outside all these results.

### What leaks

The sketch of Theorem B says that an attacker learns no more than the leak and the wallets' behavior. It does not say that these are harmless. These are the inferences that we know of.

**From one bundle.** Nullifiers can be told from outputs, and all the inputs belong to one account. A shared account never deposits, and never pays with $n=2$. A threshold above two shows in $R$. The anchor shows how long the payment waited. The lengths of memo parts tell wallet formats apart, and a payer who makes its own block proof stands out. A mint shows its value, and two mints to one handle are linked.

**From two tries.** A second bundle that spends the same note within 4–32 days, depending on where the epoch ends, still shows one of the same nullifiers. So two such bundles are linked by anyone who sees both, although at most one can be mined. A host can prove again under the same txid until $`\ell_{\mathrm{max}}`$, by default 21–43 hours after planning, and the result can be mined for 3.6 days more. After that it needs a new plan, as it does when the fee cap is used up, or the signers, firmware or branch change. The real inputs link the new plan to the old, and so show which inputs were dummies. Old nullifiers under a new txid can also betray a wiped or cloned wallet.

**By tampering.** An attacker who forks a note out of a wallet's chain can test whether a payment spends it, by seeing whether the wallet proves that payment again. Anyone who holds an address can plant tiny notes on it, and a miner can do the same to a handle. The size of a sweep then counts those notes, and a hired prover can recognize them.

**From inside.** An account's addresses share eight KEM keys, so four payers who compare their addresses find two with the same key with probability 59%. A hired prover sees the account and its signers. Every member of a shared account holds the viewing root, which also opens the records of past payments. In the first stage, whoever records a body holds its witness, encrypted under a 32-byte key.

**From the cover.** A tree shows which payments a merger took together, and so roughly when they arrived. With honest mergers, [a simulation](../../code/zero-knowledge/logged-design-hiding-proofs/arrival_leak.py) puts this at 2–4 bits of the arrival time, and their trees also show the backlog. Anyone who saw a dropped payment can match it to a cut slot. Even in the first stage, block proofs that are made at the ticks of a clock show arrival in the same way.

The least is shown by a miner who holds all the bodies and builds the whole cover, in sorted order, when it proves the block. Such a cover is computed by a public rule from the payments mined, and given Theorem B it shows no more than their leak and which of them came with block proofs of their own (Proposition [S8.2](logged-ledger-theorems-pruning.md)). But nothing enforces that rule. Whoever makes a cover can write into it anything that they saw, so the only guarantee is that the chain shows no more than relays and mergers saw.

**What the theorem leaves out.** It does not cover timing, network addresses, wallets that query servers, or secrets that are disclosed adaptively. Nor does it cover malicious firmware, which could signal through the 180 bytes of its stub. It needs even the lengths and times of requests to be unseen. [Its model](../zero-knowledge/privacy-theorem-last-step.md) allows honest mergers only a few fixed moves, and lets the attacker see the release of any payment with a transparent part. Two users with the same leak and behavior look alike only if their choices do not depend on hidden randomness, and only until a handle or a locator repeats. Among $m$ handles that has probability at most $m^2\cdot 2^{-97}$, and among $m$ locators $m^2\cdot 2^{-129}$.

The distance between the real and simulated views is set mainly by the wallet's 16-byte random strings, which can repeat. At $2^{40}$ plans and memo parts that costs about $2^{-46}$, or $2^{-45}$ if $T$ includes $2^{78}$ steps of scanning. It passes $2^{-20}$ near $2^{53}$, counting parts posted by anyone on any fork, unless wallets use [wider strings](approval-count-bounds.md). Our reduction multiplies the KEM's advantages by $2^{73}$, and the probability of its likeliest ciphertext by $2^{112}$. Apart from those terms, and at $2^{40}$, the bound gives the bits of Theorem A(b) to within 0.7.

**Quantum readers.** Suppose that an attacker records everything now and gets a quantum computer later. Theorem S7.5 sketches privacy against it for solo accounts in both stages, with ideal oracles and with quantum forms of the assumptions on the PRF, AES and the KEM. Theorem [S9.7](logged-ledger-theorems-stages.md) extends the sketch to shared accounts. For an attacker who is quantum throughout, it sketches the first stage only. It needs the attacker to see every payment when it is made, and says something only if few accounts are honest. Both bounds are stated in terms of those assumptions.

### The network

At twelve payments per second, bodies arrive at 18 Mbit per second. Someone has to receive and prove them, and since a miner does not know when it will find a block, it must keep remaking its block proof. [We simulated](../../code/systems/logged-design/network/simulate.py) several ways to share that work. The simulation has ideal proofs, the proving times of Appendix B and no fee market. These figures are from one seed, without memos. Provers have eight cores, and the last row's merging has 32.

| Who does the work | Seconds between intakes of new payments | Cores kept busy | On-chain bytes per payment | Mean wait, s |
| --- | --- | --- | --- | --- |
| First stage: each miner holds all the bodies | 10 | 2.9 | 972 | 87 |
| | 30 | 1.3 | 972 | 96 |
| First stage: one prover, for all miners, makes a block proof of the new arrivals | 10 | 1.1 | 1,372 | 89 |
| | 75 | 0.6 | 946 | 125 |
| Second stage: each miner merges the new arrivals into its tree | 10 | 1.5 | 911 | 91 |
| | 30 | 1.5 | 902 | 106 |
| Second stage: one merger does that for all miners | 10 | 1.1, and 0.4 at each miner | 914 | 91 |
| Second stage: each miner builds a whole new tree, which shows least | 10 | 8.5 | 901 | 86 |

Merging saves half of the work of a miner who remakes its block proof every 10 s, because it need not check the same bodies again. At 30 s, proving directly is the cheaper. The first stage can also serve miners who hold no bodies, but each intake then adds a block proof, so it must trade bytes against delay.

Miners who have neither the bodies nor such help can include only the few payments that they fetch. If half the miners are like that, the first stage's mean wait rises from 87 s to 224, and with memos the backlog keeps growing. Memos leave little slack in any case, since blocks of 4 MB then carry only 20 payments per second. With twelve per second, [a queue model](../wallets/pool-relay-flooding.md) gives a mean wait of four minutes if a miner builds a block in 15 s, and waits that grow without bound if it needs 32 s. So we think of the first stage as a design for about ten payments per second, on servers with GFNI.

**What mergers can spoil.** Each merger logs its own digests, so small mergers cost bytes. If they take 16 payments each, merging loses to direct proving from 613 payments per block, and if they take four, from about 290. Cuts cost bytes too. When half of a tree of 910 is cut, each remaining payment takes 1.0–1.1 kB, and when seven eighths are cut, 1.3–1.8 kB. Rule 6 limits a tree to about 1,740 groups, so two large trees may not merge.

A stranger can even bury a payment. It merges the payment with one of its own, gets its own mined elsewhere so that it must be cut, and repeats. After 16 rounds the victim lies alone under 16 merge proofs, which [take 9.5 kB](../../code/systems/logged-ledger-theorems-pruning/route_bytes.py) and can be merged no further. Any relay rule that admits merges with new payments, and keeps what cuts leave, allows this for the small payments that it admits (Proposition [S6.6](logged-ledger-theorems-pruning.md)).

Burying does not spoil the wallet's own release, though. A miner who has the bodies of jointly valid payments can prove them afresh, within the caps, except with about the probability in Theorem A(a) (Proposition S6.5(a)).

**Incentives and waits.** Only miners are paid. The bytes of a cover pay no fee, so a miner with 64 to 910 payments can pad its block with 1.8–3.2 MB for free.

We can bound a payment's wait only under strong conditions (S6.5(b)). The payment must be small, have no rival that spends the same notes or coins, and stay available to miners. Some miners must fetch omitted payments without being paid to, and prove them in time whatever their peers do. They must also win a share of the blocks, which at a full backlog is more than half. A wallet that is refused can make its own block proof, which takes it to 10–31 times the bytes of its bundle. But the cap of 64 block proofs admits only 0.85 such payments per second.

### Paying once

Suppose that a user approves a payment, and the host then loses its files. The payment may still be waiting in some relay's pool. If the user pays again and the host picks other notes, both payments can be mined. Nothing is spent twice, but the debt is paid twice.

A stateless wallet can wait this out. Let $`h^{*}`$ be a true anchor bound, so that none of the user's hosts has yet planned, proved or sent a payment at a later anchor, on any fork. By default a plan's last anchor is at most 2,048 blocks later, and an anchor lives for 4,096. So by anchor $`h^{*}+6{,}144`$, which is 5.3 days on, every earlier plan is either mined or dead.

The rule is that a user who is in doubt says so. The host then erases its cached secrets, voids its requests and waits for such an anchor $\ell_0$. It scans all accounts up to $\ell_0$, under every wallet format, and shows the send records and transparent parts of all the change that it finds. If the user still wants to pay, the host proves the new plan only on roots that extend $`\mathsf{rt}_{\ell_0}`$, so that no fork can bring in a payment that the scan missed.

By Theorem [S7.4](logged-ledger-theorems-pruning.md), if both payments are then mined, the user was shown the first one's record, except with about twice the probability in Theorem A(b). [Lean checks](../../lean/systems/logged-design-premises) the core of the argument, given witnesses (`once`, `wait_suffices`), and a toy chain meets its hypotheses (`once_met`). The theorem is for solo accounts of one secret seed, honest hosts with valid chains, atomic writes and fresh randomness, earlier plans with the default deadline, and a retry whose plan is neither lent nor seen. An earlier deposit's plan must be unseen too. It does not help if the loss goes unnoticed, if the user ignores the records, or if a clone makes a plan after $`h^{*}`$.

Five days is long. It is an open problem whether a host whose files are intact can safely skip most of the wait, by making the retry share an input with each earlier plan.

### What is forced

Would any ledger that keeps its oracle out of circuits have to give up what this one does? We can prove a little, and it comes from one observation. Suppose that a wallet's proof is one message, and that it hides its witness because a simulator with no trapdoor can program some fresh inputs of the oracle, its *points*. If validators asked none of those points, they would accept a simulated proof under the real oracle, and anyone could make the payment. So they almost always ask one, and that query is a trace of the proof. [The page on untraceable steps](../zero-knowledge/untraceable-steps-barriers.md) makes this precise, for classical parties and an ideal oracle, and has the full hypotheses.

**Rerandomizing** (Corollary 4 there). Suppose also that later steps use no key, and that nobody can prove the payment from their other inputs alone. Then whoever holds the released proof and those inputs can tell whether a block was made from it, or from another such proof on the same inputs. That page sketches why our group proofs meet these hypotheses. Approval proofs do not, since a repeated request repeats their points. Proofs with no oracle, challenges shared among wallets, and points that are posted whether used or not also lie outside the result. It does not force us to show trees or anchors, which was our choice.

**A sync service** (Corollary 5) is not ruled out, but it is constrained. Take a service with no key that answers in one message, on requests that anyone can sample, and that cannot tell its client's payment from a stranger's. Call one of its oracle queries its *own* if reruns on other sampled requests would not repeat it. Validators can almost never ask such a query, or the service would recognize its client's block. So the soundness of its proof cannot rest on fresh challenges from the oracle: if told which queries were asked before it ran, it could make up the answers to the rest of its own. A service lies outside the result if its queries are posted, if it hides a client only among its own clients, if it takes several rounds, or if it runs the oracle in a circuit or under encryption.

Having no service, our host pays 46 hash calls per past epoch. Is at least one needed, when each epoch has a small table and the proof checks no other proof about hashes? [Our lower bounds for absence over many epochs](../sets/absence-oracle-floors.md) are results of that kind, in games of their own.

**Hidden thresholds** (Corollary 6). Suppose that each signer sends such a proof, which the other signers, the host and the block provers cannot make for it. Then validators ask at least as many points as there are signers. So hiding any threshold up to $`t^{*}`$ costs at least $`t^{*}`$ points per bundle, counting the block's own, provided that a block can consist of such bundles alone, with no member in common. Our solo bundles already have more points than any bundle of their size has signers, so this forces nothing on our format. Combined shares, signatures checked in circuits, interactive signing and points posted in other blocks lie outside the result.

**New validators.** With proofs of this kind, must a new validator who trusts no earlier one ask a point of every independent payment? Theorem 8 of [the page on named spends](../commitments/named-spends-nizk.md) proves a related bound, when the payments are also hidden from the newcomer. Even if the answer is yes, one point per payment is far less than our new validators read.

### Options

These variations lie outside the design and its theorems. Except where a linked page goes further, they are sketches with estimated costs.

- **A shorter reply.** [A smaller approval proof](../signing/shorter-device-replies.md) takes the device's reply from 30 kB to 22.
- **A signature inside the group proof** ([option I for our AES proof signature](../signing/aes-proof-signature-flat-design.md), in S9 there) saves the approval proof's stub, and gives a shorter reply in fewer cycles. But the device must sign first, miners receive more bytes per merged payment, and the bound on theft becomes a heuristic. With SLH-DSA-128f as the signature, the group proof's Check [would take 2,300–2,800 calls](../../code/systems/logged-design/bytes/slot_calls.py), and our largest slot has room for 2,240.
- **More grinding** in merge proofs buys the second stage one, two or three bits, for [about 0.08, 0.4 or 1.7 s](../../code/systems/logged-ledger-theorems-stages/grinding/grind.sh) more per merge proof. The last needs wider nonces.
- **A secret tag on approval proofs** ([S10](logged-ledger-theorems-stages.md)) should remove the loss from guessing the victim, with the PRF and AES taken as ideal, for payments that carry it and if all later branches keep it. It needs a wider key leaf from genesis, and costs bytes and device time. A leaked seed or a fault would then mark the key's past payments on chain.
- **Hidden anchors.** [One more proof per block](../sets/anchor-lifting.md) hides anchors from classical readers of the chain, up to a public window and the epochs' boundaries, if everyone who handled them is honest. It adds under 3 bytes per payment in a full block, and 12–18 in a block of 75. A bug in its circuit could create value.
- **Shared roots for wallets,** like those of merge proofs, would leave fewer digests on chain (compare [shared digests for challenges](../recursion/shared-challenge-digests.md)). But a group proof would take seven timed round trips, the choice would show, and it would not be safe to replay.
- **One-use addresses** could be unlinkable. Or they could let a wallet scan only the last 20 bytes of each memo part. But anyone who holds such an address could find the payer's bundle, a second payment to it would be linked to the first, and a light wallet's fetches would identify it to servers.
- **A stateful wallet.** The second stage could adopt [the recursive wallet](../wallets/stateful-light-wallet.md), which believes its servers, and reads megabytes per day in place of gigabytes. A repeat payment would need only 56 bytes of memo. With one first contact in five, a payment in a full block would average 1.3–1.4 kB in place of 2.6–2.7, before the state that the wallet posts. Its payments could be told from the others, and its payers' privacy bound would be weaker.

The last two give up parts of our goals for [wallets that can lose their state](../../goals.md#r39).

### Related work

Notes, nullifiers and mints follow Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)) and Sapling, and actions and bundles follow Orchard. From Tachyon we take nullifiers that change by epoch, pruning and the capped fee. Moving spend authority inside the proof is one of its documentation's ideas for a post-quantum upgrade. Within these notes, stubs and ports are developed in [a ledger theorem with no oracle in any circuit](ledger-theorem-no-oracle.md) and the flat design, and logged evaluations in [merging and cutting proofs](../recursion/merging-cutting-proofs.md) and [blind logs](../recursion/blind-log-rewinding.md). The ring of sums comes from the recursive design.

**Keeping the oracle with the verifier.** [Chalkias, Garillot, Kondi and Nikolaenko](https://eprint.iacr.org/2021/350) half-aggregate Schnorr signatures by keeping each one's first message, from which the verifier derives its challenge. A stub does the same for a proof of several rounds. [Aardal et al.](https://eprint.iacr.org/2024/311) aggregate Falcon signatures in this spirit, and [Chen](https://eprint.iacr.org/2025/1905) builds a SNARK from folding with no Fiat–Shamir hash in its circuits. [Bünz and Chen](https://eprint.iacr.org/2023/620) also separate deriving the challenges from checking the long messages, and [Chiesa, Guan, Knabenhans and Yu](https://eprint.iacr.org/2025/902) analyze Fiat–Shamir over general commitment schemes. Our lower bounds are in the spirit of the one by Chalkias et al., and of [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) on incrementally verifiable computation.

**Merging.** [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) show that recursion loses almost nothing when circuits may call the oracle and extraction needs no rewinding. [Paneth and Pass](https://eprint.iacr.org/2026/662) merge proofs to great depth by tagging each with a weight, the number of leaves below it, much as our slots do. [Goyal](https://eprint.iacr.org/2024/737) builds batch arguments from which statements can be deleted, and [Paslis, Ràfols and Zacharakis](https://eprint.iacr.org/2026/1553) derive a shared challenge from a Merkle root. Singling out a committed word by one random evaluation is the DEEP technique of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Ports resemble the hidden inputs that proofs share in Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962)) and in SNARKBlock ([Rosenberg, Maller and Miers](https://eprint.iacr.org/2021/1577)).

**The approval proof** proves the relation that [Bellebaum](https://eprint.iacr.org/2025/1193) uses to blind keys with symmetric primitives. Its commitment and the move to false statements follow Lemma 26 and Theorem 39 in the analysis of FAEST by [Baum et al.](https://eprint.iacr.org/2026/164), and before them the lossy identification of [Abdalla, Fouque, Lyubashevsky and Tibouchi](https://eprint.iacr.org/2013/856). [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) blind keys built on AES-128, with signatures of 26–52 kB, and [Chiang et al.](https://eprint.iacr.org/2025/113) build anonymous payments from ring signatures on AES.

**Rings and signers.** [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) make threshold signatures by counting signers inside a STARK, and [Boneh and Komlo](https://eprint.iacr.org/2022/1636) build threshold signatures that hide the threshold from the public. [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125) let signers make one hash-based proof together, by interacting, for as little as 200 bytes more per signer. Our groups share a stub much as proofs share challenges in the work of [Garreta et al.](https://eprint.iacr.org/2024/661) and of [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808).

**The block proof** has techniques in common with the ring switching of [Diamond and Posen](https://eprint.iacr.org/2024/504) and the data-parallel circuits of [Liu et al.](https://eprint.iacr.org/2024/387). [Kostrzewa et al.](https://eprint.iacr.org/2025/1764) also check batches of Keccak calls by sumcheck, [Baum et al.](https://eprint.iacr.org/2026/109) approach Keccak's rounds from both sides, and [Dao et al.](https://eprint.iacr.org/2026/762) run sumcheck over the monomial basis.

**Wallets and the network.** [Wadhwa et al.](https://eprint.iacr.org/2025/194) analyze inclusion lists, which oblige a block's producer to take the transactions listed. [Kiayias et al.](https://eprint.iacr.org/2026/217) also make a retry safe by letting the first transaction expire. For the properties of ML-KEM, [Almeida et al.](https://eprint.iacr.org/2024/843) verify CCA security and correctness, [Bao and Pan](https://eprint.iacr.org/2026/396) treat anonymity, and [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086) study how its ciphertexts look to an observer.
